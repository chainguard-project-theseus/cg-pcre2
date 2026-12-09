#!/bin/sh
# ci/bench-vm.sh --project PROJECT [--suite S|none] [--arches "arm64 amd64"]
#     [--zones Z,...] [--max-run D] [--keep] [-- ARGS...] | --selftest
# Reportable benchmark numbers (bench/README.md, "Running it"): one GCE
# spot VM per architecture, c4a-standard-16 (Axion, arm64) and
# c4-standard-16 (Emerald Rapids, amd64), each running `ci/bench.sh S
# ARGS` on this tree in a Wolfi container, side by side.
# `make bench-vm PROJECT=... NAME=S ARGS=...` runs it.
#
# For each architecture it:
#   1. creates the VM (Ubuntu 24.04, a spot VM that GCE deletes after
#      --max-run, with no service account, so nothing on it holds a
#      credential), trying each zone until one has capacity;
#   2. copies this tree over (tracked and untracked files as they are on
#      disk) with `gcloud compute scp`;
#   3. runs ci/bench.sh in cgr.dev/chainguard/wolfi-base with the packages
#      of .chainguard/ci/env/dev.yaml, but the proof tools and claude;
#   4. copies target/remote-out/bench back with vm.txt (the machine type,
#      zone, CPU, kernel, and whether it was a spot VM and was preempted),
#      then deletes the VM. A VM that is preempted or never comes up is
#      retried once, in a new VM.
#
# Every exit, an interrupt included, stops the workers, waits for a create
# in flight, and deletes every VM labelled with the run (bench-run=<run>);
# further signals cannot cut that short. A create cut off before it
# recorded its PID is the gap, which --max-run bounds.
#
# Results: target/vm-out/<run>/<arch>/ (<suite>/ with the suite's files,
# vm.txt and the log), and for the consumers suite <run>/scorecard.md
# over both architectures (bench/consumers/scorecard.sh). The exit status
# is the runs' (1 when any failed), else the scorecard's.
#
# PROJECT also comes from BENCH_VM_PROJECT. Needs gcloud authenticated for
# it, with compute instance rights and SSH to the VMs (the default
# network's port 22).
set -eu

die() { echo "bench-vm: $*" >&2; exit 2; }

# Customize: the command a VM runs for SUITE and its arguments; SUITE none
# runs ci/bench.sh's own benchmark program.
bench_cmd() {
  _s=$1
  shift
  [ "$_s" = none ] && _s=
  printf 'sh ci/bench.sh %s' "$(echo "$_s $*" | sed 's/^ *//')"
}

machine_of() { case $1 in arm64) echo c4a-standard-16 ;; amd64) echo c4-standard-16 ;; *) return 1 ;; esac; }
# The proof tools and claude are not needed to measure, and not all are in
# Wolfi.
skip_pkg() { case $1 in verus* | kani* | theseus-* | claude) return 0 ;; esac; return 1; }

# packages FILE: the environment.packages of a check environment file, in
# either YAML list form, one per line.
packages() {
  awk '
    /^  packages:[ ]*\[/ { s = $0; sub(/.*\[/, "", s); sub(/\].*/, "", s)
      n = split(s, p, ","); for (i = 1; i <= n; i++) { gsub(/^ +| +$/, "", p[i]); print p[i] }; exit }
    /^  packages:[ ]*$/ { inl = 1; next }
    inl && /^    - / { s = $0; sub(/^    - /, ""); sub(/[ ]*#.*/, ""); print; next }
    inl && /^    #/ { next }
    inl { exit }' "$1"
}

# ------------------------------------------------------------- selftest
selftest() {
  tmp=$(mktemp -d)
  trap 'rm -rf "${tmp:?}"' EXIT
  printf 'version: 1\nenvironment:\n  packages: [rust-1.99, git, verus~1, kani~2, theseus-proved-port~3, claude]\n' > "$tmp/inline.yaml"
  printf 'version: 1\nenvironment:\n  packages:\n    - rust-1.99\n    # a comment\n    - git # why\n    - verus~1\n  vars:\n    A: "1"\n' > "$tmp/block.yaml"
  for f in inline block; do
    got=$(packages "$tmp/$f.yaml" | while read -r p; do skip_pkg "$p" || printf '%s ' "$p"; done)
    [ "$got" = "rust-1.99 git " ] || die "selftest: $f list read as '$got', want 'rust-1.99 git '"
    echo "ok: the $f package list"
  done
  [ "$(machine_of arm64)" = c4a-standard-16 ] && [ "$(machine_of amd64)" = c4-standard-16 ] ||
    die "selftest: machine types"
  ! machine_of riscv64 > /dev/null || die "selftest: an unknown architecture has a machine type"
  echo "ok: machine types"
  [ "$(bench_cmd none --reps 9)" = "sh ci/bench.sh --reps 9" ] &&
    [ "$(bench_cmd consumers --only grep)" = "sh ci/bench.sh consumers --only grep" ] ||
    die "selftest: the VM's command is '$(bench_cmd none --reps 9)', '$(bench_cmd consumers --only grep)'"
  echo "ok: the VM's command"
  rc=0
  (unset BENCH_VM_PROJECT; sh "$0" > "$tmp/log" 2>&1) || rc=$?
  if [ "$rc" != 2 ] || ! grep -q 'needs a project' "$tmp/log"; then
    die "selftest: no project was not refused ($rc)"
  fi
  echo "ok: no project is refused"
  interrupt_test
  echo "bench-vm selftest: ok"
}

# interrupt_test: runs against a fake gcloud, stopped while the amd64 VM
# runs the suite and the arm64 VM's create is in flight, and signalled
# again while cleanup waits for that create: once with SIGTERM to the
# launcher's PID alone (`kill PID`), and once with SIGINT to its process
# group (a Ctrl-C). Either way no VM is created after the first signal,
# and every VM created is deleted.
interrupt_test() {
  st=$tmp/fake fx=$tmp/fx
  mkdir -p "$tmp/bin" "$st/live" "$fx/.chainguard/ci/env"
  : > "$st/events"
  printf 'version: 1\nenvironment:\n  packages: [busybox]\n' > "$fx/.chainguard/ci/env/dev.yaml"
  # git and tar only package the tree, which the fake gcloud never reads.
  # shellcheck disable=SC2016 # expanded by the fake git
  printf '#!/bin/sh\ncase "$*" in "rev-parse --show-toplevel") echo "$FAKE_ROOT" ;; rev-parse*) echo 0000000 ;; esac\n' > "$tmp/bin/git"
  printf '#!/bin/sh\nexit 0\n' > "$tmp/bin/tar"
  # A VM is a file in live/ holding "ZONE RUN"; each call appends to events.
  cat > "$tmp/bin/gcloud" << 'EOF2'
#!/bin/sh
st=$FAKE
read -r _ _ _ _ pg _ < /proc/$$/stat
echo "$pg" > "$st/pgid"
ev() { echo "$*" >> "$st/events"; }
case "$1 $2 $3" in
  "compute project-info describe") exit 0 ;;
  "compute instances create")
    n=$4 z= l=
    shift 4
    while [ $# -gt 0 ]; do
      case $1 in --zone) z=$2; shift ;; --labels) l=$2; shift ;; esac
      shift
    done
    ev "create-start $n $z"
    case $n-$z in
      *-amd64-*-z1) ev "create-fail $n $z"; echo "no capacity" >&2; exit 1 ;;
      *-arm64-*) sleep 4 ;;
    esac
    echo "$z ${l##*bench-run=}" > "$st/live/$n"
    ev "created $n"
    exit 0 ;;
  "compute instances describe") [ -f "$st/live/$4" ]; exit ;;
  "compute instances delete") ev "delete $4"; rm -f "$st/live/$4"; exit 0 ;;
  "compute instances list")
    r=
    for a; do case $a in --filter=labels.bench-run=*) r=${a#*bench-run=} ;; esac; done
    for f in "$st"/live/*; do
      [ -f "$f" ] || continue
      read -r z fr < "$f"
      [ "$fr" != "$r" ] || printf '%s\t%s\n' "${f##*/}" "$z"
    done
    exit 0 ;;
esac
case "$1 $2" in
  "compute ssh")
    n=$3
    [ -f "$st/live/$n" ] || exit 255
    case "$*" in
      *"docker run"*)
        # The suite: it runs until the VM is gone.
        ev "bench $n"
        i=0
        while [ -f "$st/live/$n" ] && [ "$i" -lt 30 ]; do sleep 1; i=$((i + 1)); done
        exit 255 ;;
    esac
    exit 0 ;;
  "compute scp") exit 0 ;;
esac
echo "fake gcloud: unknown call: $*" >&2
exit 1
EOF2
  chmod +x "$tmp/bin/gcloud" "$tmp/bin/git" "$tmp/bin/tar"
  interrupt_run term
  # The Ctrl-C needs its own process group with SIGINT not ignored, which
  # a shell started with SIGINT ignored cannot give its child.
  if ! command -v setsid > /dev/null; then
    echo "SKIP bench-vm interrupt int: no setsid"
    return 0
  fi
  prc=0
  setsid sh -c 'trap "exit 7" INT; kill -INT $$; exit 1' || prc=$?
  if [ "$prc" != 7 ]; then
    echo "SKIP bench-vm interrupt int: SIGINT is ignored here"
    return 0
  fi
  interrupt_run int
}

# interrupt_run term|int: one run in interrupt_test's fixture, sent the
# signal twice: mid-run, and again while cleanup waits.
interrupt_run() {
  sig() { if [ "$1" = int ]; then kill -INT "-$(cat "$st/pgid")"; else kill -TERM "$(cat "$st/pid")"; fi; }
  rm -f "$st"/live/* "$st/pgid"
  : > "$st/events"
  # The signal: once the amd64 suite runs and the arm64 create started.
  (
    i=0
    until grep -q '^bench .*-amd64-1$' "$st/events" && grep -q '^create-start .*-arm64-1 ' "$st/events"; do
      i=$((i + 1))
      [ "$i" -lt 30 ] || { echo "timeout" >> "$st/events"; exit 0; }
      sleep 1
    done
    echo interrupt >> "$st/events"
    sig "$1"
    # A second signal while cleanup waits for the create in flight.
    i=0
    until grep -q 'waiting for a VM create' "$tmp/run.log"; do
      i=$((i + 1))
      [ "$i" -lt 10 ] || exit 0
      sleep 1
    done
    echo interrupt2 >> "$st/events"
    sig "$1"
  ) &
  killer=$!
  rc=0
  if [ "$1" = int ]; then
    PATH=$tmp/bin:$PATH FAKE=$st FAKE_ROOT=$fx setsid sh "$0" --project fake --suite none \
      --arches "amd64 arm64" --zones z1,z2 > "$tmp/run.log" 2>&1 || rc=$?
  else
    PATH=$tmp/bin:$PATH FAKE=$st FAKE_ROOT=$fx sh "$0" --project fake --suite none \
      --arches "amd64 arm64" --zones z1,z2 > "$tmp/run.log" 2>&1 &
    echo "$!" > "$st/pid"
    wait "$!" || rc=$?
  fi
  wait "$killer" || :
  fail() { cat "$tmp/run.log" "$st/events"; die "selftest: interrupt $1: $2"; }
  grep -q '^interrupt$' "$st/events" || fail "$1" "the run never reached the interrupt"
  grep -q '^interrupt2$' "$st/events" || fail "$1" "the run never reached the second signal"
  [ "$rc" = 130 ] || fail "$1" "the run exited $rc, want 130"
  late=$(awk '/^interrupt$/ { f = 1; next } f && /^create-start /' "$st/events")
  [ -z "$late" ] || fail "$1" "created after the interrupt: $late"
  m=$1
  sed -n 's/^created //p' "$st/events" | while read -r n; do
    grep -qx "delete $n" "$st/events" || fail "$m" "$n was created and never deleted"
  done || exit 2
  grep -q '^created .*-arm64-1$' "$st/events" || fail "$1" "the arm64 create in flight did not finish"
  # The second signal went out while cleanup still waited for that create.
  awk '/^interrupt2$/ { s = 1 } /^created .*-arm64-1$/ { exit !s }' "$st/events" ||
    fail "$1" "the second signal came after the arm64 create finished"
  [ -z "$(ls "$st/live")" ] || fail "$1" "left running: $(ls "$st/live")"
  case $1 in
    term) echo "ok: SIGTERM to the launcher, twice, creates no VM after it and deletes every VM made" ;;
    int) echo "ok: SIGINT to the process group, twice, creates no VM after it and deletes every VM made" ;;
  esac
}

# -------------------------------------------------------------- options
project=${BENCH_VM_PROJECT:-} suite=consumers arches="arm64 amd64"
zones="us-central1-a,us-central1-b,us-central1-c,us-east4-a,us-east4-b,us-east4-c"
maxrun=2h keep=0
while [ $# -gt 0 ]; do
  case $1 in
    --selftest) selftest; exit 0 ;;
    --project) project=${2:?--project wants a project}; shift ;;
    --suite) suite=${2:?--suite wants a suite}; shift ;;
    --arches) arches=$(printf '%s' "${2:?--arches wants a list}" | tr ',' ' '); shift ;;
    --zones) zones=${2:?--zones wants a list}; shift ;;
    --max-run) maxrun=${2:?--max-run wants a duration}; shift ;;
    --keep) keep=1 ;;
    --) shift; break ;;
    -h | --help) sed -n '2,/^set -eu/p' "$0" | sed '$d; s/^# \{0,1\}//'; exit 0 ;;
    *) die "unknown option '$1' (--help lists them)" ;;
  esac
  shift
done
[ -n "$project" ] || die "needs a project: --project PROJECT or BENCH_VM_PROJECT"
case $suite in "" | -* | *[!a-z0-9-]*) die "bad suite name '$suite'" ;; esac
for a in $arches; do machine_of "$a" > /dev/null || die "unknown architecture '$a' (arm64, amd64)"; done
command -v gcloud > /dev/null || die "gcloud is not installed"
# Credentials first: an expired login otherwise reads as no zone having
# capacity.
gcloud compute project-info describe --project "$project" --format='value(name)' > /dev/null 2> "${TMPDIR:-/tmp}/bench-vm-auth.$$" || {
  sed -n '1,3p' "${TMPDIR:-/tmp}/bench-vm-auth.$$" >&2
  rm -f "${TMPDIR:-/tmp}/bench-vm-auth.$$"
  die "gcloud cannot reach project $project (gcloud auth login?)"
}
rm -f "${TMPDIR:-/tmp}/bench-vm-auth.$$"

root=$(git rev-parse --show-toplevel)
cd "$root"
image=cgr.dev/chainguard/wolfi-base:latest
pkgs=$(packages .chainguard/ci/env/dev.yaml | while read -r p; do skip_pkg "$p" || printf '%s ' "$p"; done)
[ -n "$pkgs" ] || die ".chainguard/ci/env/dev.yaml lists no packages"
run=$(date -u +%Y%m%d-%H%M%S)-$(git rev-parse --short=7 HEAD)
out=$root/target/vm-out/$run
mkdir -p "$out"
work=$(mktemp -d)
cmd=$(bench_cmd "$suite" "$@")

# The tree as it is on disk: tracked and untracked files, not ignored ones.
{ git ls-files -z; git ls-files -z --others --exclude-standard; } |
  tar --null -T - -czf "$work/src.tgz"

# The VMs this run made, "NAME ZONE" per line. Every VM also carries the
# label bench-run=$run, which cleanup lists by.
: > "$work/vms"
# The per-architecture workers' PIDs, while they run.
pids=
# shellcheck disable=SC2329 # called from the EXIT trap
cleanup() {
  # A second Ctrl-C must not cut the deletes short.
  trap '' INT TERM HUP
  # Stop the workers first: started with `&`, they ignore SIGINT, and one
  # left running would retry in a new VM after the delete below.
  : > "$work/stop"
  if [ -n "$pids" ]; then
    # shellcheck disable=SC2086 # one word per PID
    kill $pids 2> /dev/null || :
    # shellcheck disable=SC2086
    wait $pids 2> /dev/null || :
  fi
  # A create still in flight finishes first, so the listing below has it.
  for f in "$work"/creating-*; do
    [ -f "$f" ] || continue
    p=$(cat "$f") i=0
    echo "bench-vm: waiting for a VM create to finish"
    while kill -0 "$p" 2> /dev/null && [ "$i" -lt 300 ]; do sleep 1; i=$((i + 1)); done
  done
  { cat "$work/vms"
    gcloud compute instances list --project "$project" --filter="labels.bench-run=$run" \
      --format='value(name,zone.basename())' 2> /dev/null || :; } | awk 'NF == 2 && !s[$1]++ { print $1, $2 }' > "$work/all"
  if [ "$keep" = 1 ]; then
    echo "bench-vm: --keep: left running:" && cat "$work/all"
  else
    dpids=
    # Not `while read`: busybox sh's read spins in a trap run by a signal.
    # shellcheck disable=SC2046 # VM names and zones are single words
    set -- $(cat "$work/all")
    while [ $# -ge 2 ]; do
      gcloud compute instances delete "$1" --zone "$2" --project "$project" --quiet > /dev/null 2>&1 &
      dpids="$dpids $!"
      shift 2
    done
    # shellcheck disable=SC2086 # one word per PID
    [ -z "$dpids" ] || wait $dpids || :
  fi
  rm -rf "${work:?}"
}
trap cleanup EXIT
trap 'exit 130' INT TERM HUP

g() { gcloud "$@" --project "$project" --quiet; }
gssh() { _n=$1 _z=$2; shift 2; g compute ssh "$_n" --zone "$_z" --strict-host-key-checking=no --ssh-flag=-oConnectTimeout=15 --ssh-flag=-oServerAliveInterval=30 --command "$*"; }

# create ARCH NAME: creates the VM in the first zone with capacity and
# writes that zone to $work/zone-ARCH (empty when none had). The create runs
# in the background with its PID in $work/creating-ARCH, for cleanup to
# wait on.
create() {
  : > "$work/zone-$1"
  for z in $(echo "$zones" | tr ',' ' '); do
    [ ! -e "$work/stop" ] || return 0
    g compute instances create "$2" --zone "$z" --machine-type "$(machine_of "$1")" \
      --provisioning-model=SPOT --instance-termination-action=DELETE --max-run-duration="$maxrun" \
      --image-family "ubuntu-2404-lts-$1" --image-project ubuntu-os-cloud \
      --boot-disk-size=100GB --boot-disk-type=hyperdisk-balanced \
      --no-service-account --no-scopes --labels "purpose=bench,bench-run=$run" > /dev/null 2> "$work/create-$1.err" &
    echo "$!" > "$work/creating-$1"
    crc=0
    wait "$!" || crc=$?
    rm -f "$work/creating-$1"
    if [ "$crc" = 0 ]; then
      echo "$2 $z" >> "$work/vms"
      echo "$z" > "$work/zone-$1"
      return 0
    fi
    echo "$z: $(tail -n 1 "$work/create-$1.err")" >&2
  done
}

# attempt ARCH NAME: one VM's whole run; 0 done, 1 the bench failed, 3 the
# VM was lost or never came up.
attempt() {
  a=$1 n=$2 d=$out/$a
  create "$a" "$n"
  z=$(cat "$work/zone-$a")
  [ -n "$z" ] || { echo "no zone of $zones had a $(machine_of "$a")"; return 3; }
  echo "created $n in $z ($(machine_of "$a"), spot)"
  i=0
  until gssh "$n" "$z" true > /dev/null 2>&1; do
    i=$((i + 1))
    [ "$i" -lt 30 ] || { echo "no SSH after 5 minutes"; return 3; }
    sleep 10
  done
  gssh "$n" "$z" 'sudo systemctl stop apt-daily.timer apt-daily-upgrade.timer unattended-upgrades snapd > /dev/null 2>&1; sudo apt-get update -qq > /dev/null && sudo DEBIAN_FRONTEND=noninteractive apt-get install -y -qq docker.io > /dev/null && mkdir -p work' || return 3
  # The image, pulled with retries: a registry that does not answer is the
  # VM's trouble, not the suite's.
  gssh "$n" "$z" "for i in 1 2 3; do sudo docker pull -q $image > /dev/null && exit 0; sleep 15; done; exit 1" ||
    { echo "could not pull $image"; return 3; }
  g compute scp "$work/src.tgz" "$n:src.tgz" --zone "$z" --strict-host-key-checking=no > /dev/null || return 3
  gssh "$n" "$z" 'tar xzf src.tgz -C work' || return 3
  # The machine as GCE and the kernel report it.
  # shellcheck disable=SC2016 # expanded on the VM
  gssh "$n" "$z" 'm=http://metadata.google.internal/computeMetadata/v1/instance; h=Metadata-Flavor:Google; echo "machine: $(curl -sf -H $h $m/machine-type | sed "s|.*/||")"; echo "zone: $(curl -sf -H $h $m/zone | sed "s|.*/||")"; echo "spot: $(curl -sf -H $h $m/scheduling/preemptible | tr A-Z a-z)"; echo "cpu: $(grep -m1 "model name" /proc/cpuinfo | sed "s/.*: //")$(grep -m1 "CPU part" /proc/cpuinfo | sed "s/.*: / part /")"; echo "nproc: $(nproc)"; echo "kernel: $(uname -r)"' > "$d/vm.txt" || return 3
  rc=0
  gssh "$n" "$z" "sudo docker run --rm --privileged --network host -v \$HOME/work:/work -w /work $image sh -c 'for i in 1 2 3; do apk add --no-cache $pkgs > /dev/null && break; [ \$i = 3 ] && exit 1; sleep 15; done && $cmd'" || rc=$?
  # Lost while running: GCE preempted (and so deleted) it.
  if ! g compute instances describe "$n" --zone "$z" --format='value(status)' > /dev/null 2>&1; then
    echo "preempted: true" >> "$d/vm.txt"
    echo "the VM was preempted"
    return 3
  fi
  # Packed from inside, so a suite that failed early still sends back an
  # (empty) directory.
  if ! gssh "$n" "$z" 'sudo mkdir -p work/target/remote-out/bench && sudo tar czf out.tgz -C work/target/remote-out/bench .' ||
    ! g compute scp "$n:out.tgz" "$d/out.tgz" --zone "$z" --strict-host-key-checking=no > /dev/null ||
    ! tar xzf "$d/out.tgz" -C "$d"; then
    echo "could not copy the results back"
    return 3
  fi
  rm -f "$d/out.tgz"
  echo "preempted: false" >> "$d/vm.txt"
  [ "$rc" = 0 ] || return 1
}

# one ARCH: up to two attempts, the second only after a lost VM.
one() {
  a=$1
  mkdir -p "$out/$a"
  for t in 1 2; do
    rc=0
    attempt "$a" "bench-$run-$a-$t" || rc=$?
    # No retry once the run is stopping.
    [ "$rc" = 3 ] && [ "$t" = 1 ] && [ ! -e "$work/stop" ] && { echo "retrying in a new VM"; continue; }
    return "$rc"
  done
}

echo "bench-vm: run $run, project $project, suite '$suite', args '$*'"
echo "bench-vm: results in $out"
for a in $arches; do
  mkdir -p "$out/$a"
  (rc=0; one "$a" > "$out/$a/log" 2>&1 || rc=$?; echo "$rc" > "$out/$a/rc") &
  pids="$pids $!"
done
# shellcheck disable=SC2086 # one word per PID
wait $pids
pids=

status=0
for a in $arches; do
  rc=$(cat "$out/$a/rc" 2>/dev/null || echo 3)
  echo "== $a: exit $rc ($(tr '\n' ' ' 2>/dev/null < "$out/$a/vm.txt"))"
  [ "$rc" = 0 ] || { status=1; tail -n 15 "$out/$a/log"; }
done
[ "$status" = 0 ] || exit 1
if [ "$suite" = consumers ] && [ -f bench/consumers/scorecard.sh ]; then
  tsvs=
  for a in $arches; do tsvs="$tsvs $(ls "$out/$a/$suite"/consumers-*.tsv)"; done
  # shellcheck disable=SC2086 # one word per file
  sh bench/consumers/scorecard.sh --arches "$(for a in $arches; do case $a in arm64) printf 'aarch64 ' ;; amd64) printf 'x86_64 ' ;; esac; done)" $tsvs > "$out/scorecard.md" || status=$?
  cat "$out/scorecard.md"
fi
exit "$status"
