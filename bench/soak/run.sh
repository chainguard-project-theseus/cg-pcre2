#!/bin/sh
# bench/soak/run.sh [--minutes N] [--warmup N] [--band PCT] | --selftest
# The soak run (README.md): cg-pcre2 and Wolfi's libpcre2-8 side by side,
# for --minutes, sampling resident memory (RSS) and throughput every
# minute, then each sample series' trend after the --warmup minutes.
# `ci/bench-vm.sh --suite soak` runs it on the bench VMs, and
# `make bench NAME=soak ARGS=...` anywhere else (not reportable). ci/bench.sh sets CG_PCRE2_LIB, CG_PCRE2_ROOT and
# CG_PCRE2_BENCH_OUT.
#
# On each library, at once, each on its own half of the CPUs:
#   nginx    Wolfi's nginx with the consumer benchmark's 50 regex
#            locations (bench/consumers/nginx.sh, `pcre_jit off`), under
#            the benchmark's wrk load, run as back-to-back 60 s runs;
#            each sample is the run's requests per second and the RSS of
#            the master and its workers after it
#   churn    six processes of churn.c, one per mode (reuse, dfa,
#            compile, serial, copy, threads), each filling one of the
#            library's caches with new subjects and patterns; each sample
#            is the process's RSS and its rounds in that minute
# Each nginx's answer to every path is compared on both libraries before
# and after the soak, and each churn mode's result hashes for the rounds
# both libraries reached: any difference fails the run with MISMATCH.
#
#   --minutes N  the soak's length (240, the playbook's 4 hours)
#   --warmup N   minutes left out of the trend (60)
#   --band PCT   the noise band for both verdicts (2)
#   --selftest   check trend.sh's verdicts on made-up series, and the
#                churn hash comparison on made-up outputs
#
# Results in $CG_PCRE2_BENCH_OUT: samples-<arch>.tsv (library, series,
# minute, RSS KiB, throughput), soak-<arch>.md (trend.sh's report) and
# <library>-<file>-<arch>.txt, each churn output and nginx's answers and
# error log, which every exit writes, a failure's included. Exit
# status 1 when a cg-pcre2 series grows or slows, or on MISMATCH.
set -eu

die() { echo "soak: $*" >&2; exit 1; }

: "${CG_PCRE2_LIB:?run through ci/bench.sh: make bench NAME=soak}"
: "${CG_PCRE2_ROOT:?run through ci/bench.sh}" "${CG_PCRE2_BENCH_OUT:?run through ci/bench.sh}"
here=$CG_PCRE2_ROOT/bench/soak
modes="reuse dfa compile serial copy threads"

# agree PCRE2_OUT CG_OUT: prints nothing when every round that both churn
# outputs checked has the same hash on each, and round 1 is in both;
# else the first round that differs, or that round 1 is missing.
agree() {
  awk -v cg="$2" '$1 == "check" { if (FILENAME == cg) b[$2] = $3; else a[$2] = $3 }
    END {
      if (!(1 in a) || !(1 in b)) { print "round 1 is missing"; exit }
      # The hashes compare as strings: busybox awk reads a hash such as
      # 12e8069047359598 as a number (inf), and inf != inf there.
      for (r in a) if ((r in b) && (a[r] "") != (b[r] "") && (first == "" || r + 0 < first + 0)) first = r
      if (first != "") print "round " first " differs"
    }' "$1" "$2"
}

# save: what the run has so far, into the results. It runs on every exit,
# so a failure at any point (a process, a comparison) leaves its evidence.
save() {
  [ ! -f "$work/run/samples" ] || cp "$work/run/samples" "$out/samples-$arch.tsv"
  for l in pcre2 cg-pcre2; do
    for f in $(cd "$work/run/$l" 2> /dev/null && ls churn.* answers.* error.log 2> /dev/null); do
      cp "$work/run/$l/$f" "$out/$l-$f-$arch.txt"
    done
  done
}

selftest() {
  tmp=$(mktemp -d)
  trap 'rm -rf "${tmp:?}"' EXIT
  # Both under a cg-pcre2 directory, as a checkout named after the project.
  mkdir -p "$tmp/cg-pcre2/pcre2" "$tmp/cg-pcre2/cg-pcre2"
  a=$tmp/cg-pcre2/pcre2/churn b=$tmp/cg-pcre2/cg-pcre2/churn
  printf 'check 1 aa\ncheck 2 bb\ncheck 10 cc\ncheck 20 12e8069047359598\n' > "$a"
  printf 'check 1 aa\ncheck 2 bb\ncheck 20 12e8069047359598\n' > "$b"
  [ -z "$(agree "$a" "$b")" ] || die "selftest: agreeing outputs did not agree (a hash awk reads as a number?)"
  # Rounds 2 and 10 differ; busybox awk lists 10 before 2, so a loop that
  # takes the first key it meets names round 10.
  printf 'check 1 aa\ncheck 2 bx\ncheck 10 cx\n' > "$b"
  [ "$(agree "$a" "$b")" = "round 2 differs" ] || die "selftest: round 2's difference was not found first"
  printf 'sample 1 1 1 1\n' > "$b"
  [ "$(agree "$a" "$b")" = "round 1 is missing" ] || die "selftest: an output with no checks agreed"
  echo "ok: the churn comparison finds a differing round and an empty side"
  # save from an EXIT trap, as the run sets it: a failure keeps its exit
  # status and still copies what exists; cg-pcre2 has no directory.
  mkdir -p "$tmp/w/run/pcre2" "$tmp/o"
  printf 'pcre2\tnginx\t1\t100\t5\n' > "$tmp/w/run/samples"
  echo 'check 1 aa' > "$tmp/w/run/pcre2/churn.reuse"
  echo '/ route=1' > "$tmp/w/run/pcre2/answers.before"
  rc=0
  (work=$tmp/w out=$tmp/o arch=test; trap save EXIT; exit 3) || rc=$?
  [ "$rc" = 3 ] || die "selftest: a failing run exited $rc under the save trap, want 3"
  for f in samples-test.tsv pcre2-churn.reuse-test.txt pcre2-answers.before-test.txt; do
    [ -s "$tmp/o/$f" ] || die "selftest: the save trap did not write $f"
  done
  echo "ok: a failing run keeps its status and saves its samples and outputs"
  sh "$here/trend.sh" --selftest
}

minutes=240 warmup=60 band=2
while [ $# -gt 0 ]; do
  case $1 in
    --selftest) selftest; exit 0 ;;
    --minutes) minutes=${2:-}; shift ;;
    --warmup) warmup=${2:-}; shift ;;
    --band) band=${2:-}; shift ;;
    -h | --help) sed -n '2,/^set -eu/p' "$0" | sed '$d; s/^# \{0,1\}//'; exit 0 ;;
    *) die "unknown option '$1' (--help lists them)" ;;
  esac
  shift
done
case $minutes in "" | *[!0-9]* | 0*) die "--minutes wants a positive number, not '$minutes'" ;; esac
case $warmup in "" | *[!0-9]*) die "--warmup wants a number of minutes, not '$warmup'" ;; esac

# The packages: nginx and wrk's build as bench/consumers/nginx.sh's,
# taskset (util-linux-misc), GNU date.
missing=
for p in coreutils curl nginx-mainline luajit luajit-dev openssl-dev util-linux-misc; do
  apk info -e "$p" > /dev/null 2>&1 || missing="$missing $p"
done
if [ -n "$missing" ]; then
  if [ "$(id -u)" != 0 ] || ! command -v apk > /dev/null 2>&1; then
    die "missing packages:$missing (and no apk as root to install them)"
  fi
  echo "apk add$missing"
  i=0
  # shellcheck disable=SC2086 # one word per package
  until apk add --no-cache $missing > /dev/null; do
    i=$((i + 1))
    [ "$i" -lt 3 ] || die "apk add failed three times:$missing"
    sleep 15
  done
fi

# lib.sh gives `on`, `fetch` and `prove`.
arch=$(uname -m)
work=$CG_PCRE2_ROOT/target/bench/soak
out=$CG_PCRE2_BENCH_OUT
rm -rf "$work/run"
mkdir -p "$work/run" "$out"
CB_DIR=$CG_PCRE2_ROOT/bench/consumers CB_WORK=$work CB_TSV=/dev/null CB_REPS=1
export CB_DIR CB_WORK CB_TSV CB_REPS
# shellcheck source=bench/consumers/lib.sh
. "$CB_DIR/lib.sh"

nginx=/usr/bin/nginx
readelf -d "$nginx" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  die "$nginx is not linked against libpcre2-8.so.0"
prove "$nginx" -V

# wrk, pinned as nginx.sh pins it.
wrk_version=4.2.0
wrk_sha256=e255f696bff6e329f5d19091da6b06164b8d59d62cb9e673625bdcd27fe7bdad
wrk=$work/wrk-$wrk_version/wrk
if [ ! -x "$wrk" ]; then
  tarball=$(fetch "https://codeload.github.com/wg/wrk/tar.gz/refs/tags/$wrk_version" \
    "$wrk_sha256" "wrk-$wrk_version.tar.gz")
  rm -rf "$work/wrk-$wrk_version"
  tar -xzf "$tarball" -C "$work"
  (cd "$work/wrk-$wrk_version" &&
    CFLAGS=-I/usr/include/luajit-2.1 make -j"$(nproc)" WITH_LUAJIT=/usr \
      WITH_OPENSSL=/usr VER=$wrk_version > build.log 2>&1) ||
    { tail -n 20 "$work/wrk-$wrk_version/build.log"; die "wrk build failed"; }
fi
churn=$work/churn
cc -O2 -Wall -Wextra -Werror -pthread -o "$churn" "$here/churn.c" -lpcre2-8 ||
  die "churn.c build failed"

# The CPUs, split by physical core into two halves, one per library, so
# the libraries share no core; each half is nginx's 4, wrk's 2 and
# churn's 2. Fewer than 16 CPUs: no pinning (not reportable anyway).
halves=$(for c in /sys/devices/system/cpu/cpu[0-9]*; do
  [ -f "$c/topology/thread_siblings_list" ] || continue
  echo "${c##*cpu} $(sed 's/[-,].*//' "$c/topology/thread_siblings_list")"
done | sort -n | awk '
  !($2 in core) { core[$2] = n++ }
  { cpus[core[$2] % 2] = cpus[core[$2] % 2] (cpus[core[$2] % 2] == "" ? "" : " ") $1 }
  END { print cpus[0]; print cpus[1] }')
pin() {
  # pin HALF FROM COUNT: COUNT CPUs of HALF (1 or 2) from the FROM-th, as
  # a taskset list, or "" without pinning.
  echo "$halves" | sed -n "$1p" | awk -v f="$2" -v n="$3" \
    'NF >= 8 { for (i = f; i < f + n; i++) printf "%s%s", $i, (i < f + n - 1) ? "," : "" }'
}
on_cpus() {
  # on_cpus LIB CPUS CMD...: CMD on LIB, pinned to CPUS when there are.
  _l=$1 _c=$2
  shift 2
  if [ -n "$_c" ]; then on "$_l" taskset -c "$_c" "$@"; else on "$_l" "$@"; fi
}

# tree PID KEY: KEY (VmRSS or VmHWM) of PID and its descendants, in KiB.
tree() {
  cat /proc/[0-9]*/stat 2> /dev/null | awk -v root="$1" '
    { s = $0; sub(/.*\) /, "", s); split(s, f, " "); up[$1] = f[2] }
    END {
      want[root] = 1
      do { more = 0; for (p in up) if (!(p in want) && (up[p] in want)) { want[p] = 1; more = 1 } } while (more)
      for (p in want) print p
    }' | while read -r _q; do
    sed -n "s/^$2:[[:space:]]*\\([0-9]*\\) kB\$/\\1/p" "/proc/$_q/status" 2> /dev/null || :
  done | awk '{ s += $1; n++ } END { if (n) print s; else print 0 }'
}

# The nginx configuration of bench/consumers/nginx.sh, `pcre_jit off`.
conf() {
  mkdir -p "$1/tmp"
  user=
  [ "$(id -u)" != 0 ] || user='user root;'
  {
    cat << CONF
$user
worker_processes 4;
pid $1/nginx.pid;
error_log $1/error.log warn;
pcre_jit off;
events { worker_connections 4096; }
http {
  access_log off;
  keepalive_requests 1000000;
  client_body_temp_path $1/tmp/body;
  proxy_temp_path $1/tmp/proxy;
  fastcgi_temp_path $1/tmp/fastcgi;
  uwsgi_temp_path $1/tmp/uwsgi;
  scgi_temp_path $1/tmp/scgi;
  server {
    listen 127.0.0.1:$2;
    location / { return 404 "route=none\n"; }
CONF
    sed -e '/^#/d' -e '/^$/d' "$CB_DIR/nginx/routes.txt" |
      awk -F '\t' '{ printf "    location %s \"%s\" { return 200 \"route=%d\\n\"; }\n", $1, $2, NR }'
    echo "  }"
    echo "}"
  } > "$1/nginx.conf"
}
answers() {
  while read -r p; do
    printf '%s %s\n' "$p" "$(curl -sg --path-as-is "http://127.0.0.1:$1$p" < /dev/null)"
  done < "$CB_DIR/nginx/paths.txt"
}

echo "soak: $(date -u +%Y-%m-%dT%H:%M:%SZ), $arch, nproc $(nproc), $minutes minutes, warmup $warmup, band $band%"
echo "soak: libpcre2 $(apk info -W /usr/lib/libpcre2-8.so.0 2> /dev/null | sed -n 's/.* is owned by //p'), nginx $("$nginx" -v 2>&1 | sed 's/.*\///')"
echo "soak: CPU halves: $(echo "$halves" | paste -sd '|' -)"

# shellcheck disable=SC2329 # the EXIT trap calls it
stop_all() {
  for l in pcre2 cg-pcre2; do
    [ -f "$work/run/$l/nginx.pid" ] && kill -QUIT "$(cat "$work/run/$l/nginx.pid")" 2> /dev/null || :
  done
}
trap 'save; stop_all' EXIT

half=0
for l in pcre2 cg-pcre2; do
  half=$((half + 1))
  d=$work/run/$l
  port=$((18190 + half))
  conf "$d" "$port"
  on_cpus "$l" "$(pin "$half" 1 4)" "$nginx" -p "$d" -e "$d/error.log" -c "$d/nginx.conf" < /dev/null ||
    { cat "$d/error.log" >&2; die "nginx did not start on $l"; }
  n=0
  until curl -sf -o /dev/null "http://127.0.0.1:$port/healthz"; do
    n=$((n + 1))
    [ "$n" -lt 100 ] || { cat "$d/error.log" >&2; die "nginx: no answer on $l"; }
    sleep 0.1
  done
  answers "$port" > "$d/answers.before"
done
cmp -s "$work/run/pcre2/answers.before" "$work/run/cg-pcre2/answers.before" ||
  die "MISMATCH nginx: the answers differ on libpcre2 and cg-pcre2 before the soak"

# The samples: LIB SERIES MINUTE RSS_KIB THROUGHPUT, one per line.
: > "$work/run/samples"
half=0 pids=
for l in pcre2 cg-pcre2; do
  half=$((half + 1))
  d=$work/run/$l
  port=$((18190 + half))
  for m in $modes; do
    on_cpus "$l" "$(pin "$half" 7 2)" "$churn" "$m" "$minutes" > "$d/churn.$m" 2> "$d/churn.$m.err" &
    pids="$pids $!"
  done
  (
    i=0
    while [ "$i" -lt "$minutes" ]; do
      i=$((i + 1))
      on_cpus pcre2 "$(pin "$half" 5 2)" "$wrk" -t4 -c128 -d60s \
        -s "$CB_DIR/nginx/requests.lua" "http://127.0.0.1:$port" \
        -- "$CB_DIR/nginx/paths.txt" > "$d/wrk.last" 2>&1 || { cat "$d/wrk.last"; exit 1; }
      rps=$(sed -n 's/^Requests\/sec: *//p' "$d/wrk.last")
      printf '%s\tnginx\t%s\t%s\t%s\n' "$l" "$i" "$(tree "$(cat "$d/nginx.pid")" VmRSS)" "${rps:-0}" >> "$work/run/samples"
      [ $((i % 10)) != 0 ] || echo "soak: $l minute $i"
    done
  ) &
  pids="$pids $!"
done
rc=0
# shellcheck disable=SC2086 # one word per PID
for p in $pids; do wait "$p" || rc=1; done
[ "$rc" = 0 ] || die "a soak process failed (see $work/run)"

for l in pcre2 cg-pcre2; do
  port=18191
  [ "$l" = pcre2 ] || port=18192
  d=$work/run/$l
  echo "soak: $l nginx peak RSS $(tree "$(cat "$d/nginx.pid")" VmHWM) KiB"
  answers "$port" > "$d/answers.after"
  for m in $modes; do
    awk -v l="$l" -v m="$m" '$1 == "sample" { printf "%s\t%s\t%s\t%s\t%s\n", l, m, $2, $3, $5 }' \
      "$d/churn.$m" >> "$work/run/samples"
  done
done
# The evidence and the trend first, so a MISMATCH below still leaves them.
save
rc=0
sh "$here/trend.sh" --warmup "$warmup" --band "$band" "$out/samples-$arch.tsv" > "$out/soak-$arch.md" || rc=$?
cat "$out/soak-$arch.md"
echo "results: $out/samples-$arch.tsv, $out/soak-$arch.md"

# Then every comparison, each reported, before the run fails.
mismatch() { echo "soak: MISMATCH $*" >&2; rc=1; }
cmp -s "$work/run/pcre2/answers.after" "$work/run/cg-pcre2/answers.after" ||
  mismatch "nginx: the answers differ on libpcre2 and cg-pcre2 after the soak"
cmp -s "$work/run/pcre2/answers.before" "$work/run/pcre2/answers.after" ||
  mismatch "nginx: libpcre2's answers changed during the soak"
for m in $modes; do
  # The rounds both libraries reached give the same hashes.
  bad=$(agree "$work/run/pcre2/churn.$m" "$work/run/cg-pcre2/churn.$m")
  if [ -n "$bad" ]; then
    mismatch "churn $m: $bad between libpcre2 and cg-pcre2"
  else
    n=$(awk '$1 == "check"' "$work/run/cg-pcre2/churn.$m" | wc -l | tr -d ' ')
    echo "soak: churn $m: the results agree ($n checked rounds on cg-pcre2)"
  fi
done
exit "$rc"
