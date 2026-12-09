#!/bin/sh
# ci/on-request-test.sh: fixture tests for the on-request bench check's
# script, ci/bench.sh, and for the on-request checks' labels. It also runs
# the self-tests of bench/consumers/scorecard.sh and ci/bench-vm.sh.
#
# The labels: every check under `when: {requested: true}` in
# .chainguard/ci/*.yaml has its label in ci/setup-labels.sh's RUN_LABELS
# (ci/run:CHECK or ci/run:FILE/CHECK), every RUN_LABELS word names such a
# check, and bench is advisory. So a requested check added without its
# label, or bench.yaml losing `when: {requested: true}` or
# `advisory: true`, fails here.
#
# The schedules: the checks with `trigger: cron` are exactly the ones this
# script lists, each with its `schedule:` line. So a scheduled check that
# loses its trigger or its schedule, or whose schedule changes, fails here.
#
# The bench check runs on request only, and a real run builds the release
# library and takes minutes, so this script copies the real ci/bench.sh
# into a planted tree (a copy, so the fakes below replace the build
# without touching the repository), with a fake cargo and cc on PATH and
# the real scripts/link-so.sh and scripts/target-dir.sh in the tree, and
# holds:
#   - a malformed suite name fails before anything is built, and so does
#     an unknown one, naming the suites there are;
#   - a suite runs bench/SUITE/run.sh with its arguments, CG_PCRE2_LIB,
#     CG_PCRE2_ROOT, CG_PCRE2_BENCH and CG_PCRE2_BENCH_OUT;
#   - a library built without the pinned code alignment fails;
#   - the default run runs the program four times (pcre2 and cg-pcre2,
#     interp and jit), prints the comparison table and passes when the
#     counts agree, and fails with MISMATCH when one differs.
# `ci/bench.sh --selftest` checks the same paths with real builds, by
# hand. The lint check on-request-tests runs this one; it
# needs pcre2-dev, whose /usr/include/pcre2.h ci/bench.sh checks for.
set -eu

REPO_ROOT=$(cd "$(dirname "$0")/.." && pwd)
fail_count=0
pass() { printf 'PASS %s\n' "$1"; }
fail() { fail_count=$((fail_count + 1)); printf 'FAIL %s\n' "$1"; }

plant=$(mktemp -d)
trap 'rm -rf "$plant"' EXIT
mkdir -p "$plant/ci" "$plant/bin" "$plant/bench/demo" "$plant/scripts"
cp "$REPO_ROOT/ci/bench.sh" "$plant/ci/"
cp "$REPO_ROOT/scripts/target-dir.sh" "$plant/scripts/"
: > "$plant/bench/cg-pcre2-bench.c"

# A fake cargo: `cargo build ... -v` prints the rustc command of
# cg-pcre2-capi with both alignment flags, or without -align-loops=64 when
# FAKE_DROP_ALIGN is set (after a line with a NUL and a 0xff byte when
# FAKE_NUL_LOG is set), and leaves the staticlib where cargo would, under
# CARGO_TARGET_DIR (or CARGO_BUILD_TARGET_DIR) when set; `cargo metadata`
# names that directory, as the real one does; every other call does
# nothing.
cat > "$plant/bin/cargo" <<'EOF'
#!/bin/sh
case " $* " in
  *" metadata "*)
    t=${CARGO_TARGET_DIR:-${CARGO_BUILD_TARGET_DIR:-target}}
    case $t in /*) ;; *) t=$(pwd)/$t ;; esac
    printf '{"packages":[],"target_directory":"%s","version":1}\n' "$t" ;;
  *" build "*)
    loops=' -C llvm-args=-align-loops=64'
    [ -z "${FAKE_DROP_ALIGN:-}" ] || loops=
    t=${CARGO_TARGET_DIR:-${CARGO_BUILD_TARGET_DIR:-target}}
    mkdir -p "$t/release"
    : > "$t/release/libcg_pcre2_capi.a"
    [ -z "${FAKE_NUL_LOG:-}" ] || printf 'warning: a NUL \000 and a byte \377 in the log\n'
    echo "     Running \`rustc --crate-name cg_pcre2_capi --edition=2024 -C llvm-args=-align-all-functions=6$loops\`" ;;
esac
exit 0
EOF
# A fake cc: it writes, at its -o path, a program that answers --version
# (naming cg-pcre2 under LD_LIBRARY_PATH, as the real one does through the
# library) and prints one TSV line per run, with count 42, or 43 for the run
# given --perturb.
cat > "$plant/bin/cc" <<'EOF'
#!/bin/sh
out=
while [ $# -gt 0 ]; do
  [ "$1" = -o ] && { out=$2; shift; }
  shift
done
# `cc --version`, from ci/bench.sh's environment report.
[ -n "$out" ] || { echo "cc (fake)"; exit 0; }
cat > "$out" <<'PROG'
#!/bin/sh
if [ "${1:-}" = --version ]; then
  if [ -n "${LD_LIBRARY_PATH:-}" ]; then echo "10.47 fake (cg)"; else echo "10.47 fake"; fi
  exit 0
fi
lib= mode= count=42
while [ $# -gt 0 ]; do
  case $1 in
    --lib) lib=$2; shift ;;
    --mode) mode=$2; shift ;;
    --perturb) count=43 ;;
  esac
  shift
done
printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$lib" "$mode" sherlock 100 MB/s "$count"
PROG
chmod +x "$out"
EOF
# The real scripts/link-so.sh, with the fake cc below as its linker: it
# writes each library where the real script puts it, so the cases with a
# moved target directory check the real script's choice (#1403).
cp "$REPO_ROOT/scripts/link-so.sh" "$plant/scripts/"
# A suite that checks the environment ci/bench.sh gives it.
cat > "$plant/bench/demo/run.sh" <<'EOF'
set -eu
[ -f "$CG_PCRE2_LIB/libpcre2-8.so.0" ] && [ -x "$CG_PCRE2_BENCH" ]
[ -f "$CG_PCRE2_ROOT/bench/cg-pcre2-bench.c" ] && [ -d "$CG_PCRE2_BENCH_OUT" ]
echo "demo suite ran with args: $*"
EOF
chmod +x "$plant/bin/cargo" "$plant/bin/cc"

# expect NAME WANT-STATUS WANT-TEXT COMMAND...: COMMAND, run in the planted
# tree, exits WANT-STATUS (a number, or "nonzero") and prints WANT-TEXT
# (a fixed string; empty matches anything). CARGO_TARGET_DIR,
# CARGO_BUILD_TARGET_DIR, CARGO_BUILD_TARGET and CC are cleared and
# CARGO_HOME is an empty directory, so the caller's never reach the planted
# tree (link-so.sh links with the fake cc); a case that wants one sets it
# with env.
expect() {
  _name=$1 _status=$2 _text=$3
  shift 3
  _rc=0
  _out=$(cd "$plant" && unset CARGO_TARGET_DIR CARGO_BUILD_TARGET_DIR CARGO_BUILD_TARGET CC &&
    CARGO_HOME="$plant/cargo-home" CG_PCRE2_BENCH_OUT="$plant/out" PATH="$plant/bin:$PATH" "$@" 2>&1) || _rc=$?
  case $_status,$_rc in
    nonzero,0) _ok= ;;
    nonzero,*) _ok=yes ;;
    *) if [ "$_rc" = "$_status" ]; then _ok=yes; else _ok=; fi ;;
  esac
  if [ -n "$_ok" ] && [ -n "$_text" ] && ! printf '%s\n' "$_out" | grep -qF -- "$_text"; then
    _ok=
  fi
  if [ -n "$_ok" ]; then
    pass "$_name"
  else
    fail "$_name: got = exit $_rc, want = exit $_status printing '$_text'"
    printf '%s\n' "$_out" | sed 's/^/  /'
  fi
}

# The labels and schedules guard this repository's CI configuration. The
# public copy keeps its own .chainguard/, without ci/, so there they have
# nothing to check.
if [ -d "$REPO_ROOT/.chainguard/ci" ]; then
  echo "=== on-request labels ==="
  # checks_where PATTERN: FILE/CHECK for each check in .chainguard/ci/*.yaml
  # with a property line (four spaces in) matching PATTERN.
  checks_where() {
    awk -v pat="$1" '
      FNR == 1 { inchecks = 0; c = ""; f = FILENAME; sub(/.*\//, "", f); sub(/\.yaml$/, "", f) }
      /^[^ #]/ { inchecks = ($0 == "checks:"); c = ""; next }
      inchecks && /^  [A-Za-z0-9_-]+:[ ]*$/ { c = $1; sub(/:$/, "", c); next }
      inchecks && c != "" && $0 ~ ("^    " pat) { print f "/" c }
    ' "$REPO_ROOT"/.chainguard/ci/*.yaml
  }
  requested=$(checks_where 'when: \{requested: true\}')
  run_labels=$(sed -n 's/^RUN_LABELS="\(.*\)"$/\1/p' "$REPO_ROOT/ci/setup-labels.sh")
  if [ -z "$requested" ] || [ -z "$run_labels" ]; then
    fail "labels: got = requested checks '$requested', RUN_LABELS '$run_labels', want both non-empty"
  fi
  for fc in $requested; do
    c=${fc#*/}
    found=
    for l in $run_labels; do
      if [ "$l" = "$c" ] || [ "$l" = "$fc" ]; then found=yes; fi
    done
    if [ -n "$found" ]; then
      pass "labels: requested check $fc has its label"
    else
      fail "labels: requested check $fc: no ci/run:$c or ci/run:$fc in ci/setup-labels.sh's RUN_LABELS"
    fi
  done
  for l in $run_labels; do
    found=
    for fc in $requested; do
      if [ "$l" = "${fc#*/}" ] || [ "$l" = "$fc" ]; then found=yes; fi
    done
    if [ -n "$found" ]; then
      pass "labels: ci/run:$l requests a check"
    else
      fail "labels: ci/run:$l names no check under when: {requested: true} in .chainguard/ci/"
    fi
  done
  if checks_where 'advisory: true' | grep -qx 'bench/bench'; then
    pass "labels: bench is advisory"
  else
    fail "labels: bench.yaml's bench check is not advisory: true"
  fi

  # Every scheduled check keeps its cron trigger and its schedule. A check
  # that loses either still lowers, so nothing else would notice the run
  # going away. Adding a scheduled check means adding its line here.
  scheduled='bench/bench-weekly 29 5 * * 3
conformance-latest/conformance-latest 37 5 * * 1
fuzz/fuzz-nightly 17 3 * * *
fuzz/fuzz-diff-weekly 7 4 * * 0
miri/miri-tree-weekly 47 4 * * 0'
  want=$(printf '%s\n' "$scheduled" | cut -d' ' -f1 | sort)
  got=$(checks_where 'trigger: cron' | sort)
  if [ "$got" = "$want" ]; then
    pass "schedules: the cron checks are the scheduled ones listed here"
  else
    fail "schedules: checks with trigger: cron: got '$(echo "$got" | tr '\n' ' ')', want '$(echo "$want" | tr '\n' ' ')'"
  fi
  # A here-document, not a pipe, so fail's count is kept. [*], not \*,
  # because awk -v reads backslash escapes.
  while read -r fc cron; do
    re=$(printf '%s' "$cron" | sed 's/\*/[*]/g')
    if checks_where "schedule: \"$re\"\$" | grep -qx "$fc"; then
      pass "schedules: $fc runs at \"$cron\""
    else
      fail "schedules: $fc has no schedule: \"$cron\" line"
    fi
  done << EOF
$scheduled
EOF
else
  echo "=== on-request labels: skipped, no .chainguard/ci ==="
fi

if [ ! -f /usr/include/pcre2.h ]; then
  fail "no /usr/include/pcre2.h: run this where pcre2-dev is installed (the on-request-tests check's environment)"
  exit 1
fi

echo "=== scripts/target-dir.sh ==="
# Fake cargos, each the only command on PATH (target-dir.sh uses shell
# builtins and cargo): one whose `metadata` names a target directory, as a
# config file's build.target-dir makes the real one do (#1438); one whose
# `metadata` fails; one that prints no target_directory; one that names a
# JSON-escaped directory; and none at all.
td_meta=$(mktemp -d) td_fail=$(mktemp -d) td_empty=$(mktemp -d) td_esc=$(mktemp -d) td_none=$(mktemp -d)
printf '#!/bin/sh\necho %s\n' "'{\"packages\":[],\"target_directory\":\"/from/config\",\"version\":1}'" > "$td_meta/cargo"
printf '#!/bin/sh\necho "error: no manifest" >&2\nexit 101\n' > "$td_fail/cargo"
printf '#!/bin/sh\necho %s\n' "'{\"packages\":[],\"version\":1}'" > "$td_empty/cargo"
printf '#!/bin/sh\necho %s\n' "'{\"packages\":[],\"target_directory\":\"/tmp/a\\\\\"b\",\"version\":1}'" > "$td_esc/cargo"
chmod +x "$td_meta/cargo" "$td_fail/cargo" "$td_empty/cargo" "$td_esc/cargo"
td_sh=$(command -v sh)
# awk, which the config scan uses, beside each fake cargo; an empty
# CARGO_HOME, so the caller's own cargo config never reaches a case; and
# CARGO_HOMEs whose config.toml sets build.target in each form cargo reads,
# or only build.target-dir (#1443).
td_tools=$(mktemp -d) td_home=$(mktemp -d) td_hdir=$(mktemp -d)
ln -s "$(command -v awk)" "$td_tools/awk"
printf '[build]\ntarget-dir = "/elsewhere"\njobs = 2\n' > "$td_hdir/config.toml"
td_forms="table quoted dotted dotted-quoted inline inline-first legacy"
for f in $td_forms; do mkdir -p "$td_home/$f"; done
printf '[build]\njobs = 2\ntarget = "x86_64-unknown-linux-gnu"\n' > "$td_home/table/config.toml"
printf '[build]\n"target" = "x86_64-unknown-linux-gnu"\n' > "$td_home/quoted/config.toml"
printf 'build.target = "x86_64-unknown-linux-gnu"\n' > "$td_home/dotted/config.toml"
printf "build.'target' = \"x86_64-unknown-linux-gnu\"\n" > "$td_home/dotted-quoted/config.toml"
printf 'build = { jobs = 2, target = "x86_64-unknown-linux-gnu" }\n' > "$td_home/inline/config.toml"
printf 'build = {target = "x86_64-unknown-linux-gnu"}\n' > "$td_home/inline-first/config.toml"
# The extensionless config, which cargo reads in place of config.toml.
printf '[build]\ntarget = "x86_64-unknown-linux-gnu"\n' > "$td_home/legacy/config"
# Both files: cargo reads only the extensionless one, so a build.target in
# the config.toml beside it is ignored, as cargo ignores it.
td_both=$(mktemp -d)
printf '[build]\njobs = 2\n' > "$td_both/config"
printf '[build]\ntarget = "x86_64-unknown-linux-gnu"\n' > "$td_both/config.toml"
# $HOME/.cargo, which cargo reads when CARGO_HOME is unset.
td_userhome=$(mktemp -d)
mkdir -p "$td_userhome/.cargo"
printf '[build]\ntarget = "x86_64-unknown-linux-gnu"\n' > "$td_userhome/.cargo/config.toml"
# td_expect NAME WANT-STATUS WANT-OUTPUT BIN [VAR=VALUE...]: target-dir.sh,
# run at the repository root with only BIN and awk on PATH, an empty
# CARGO_HOME, and only the given cargo variables set, exits WANT-STATUS
# and prints WANT-OUTPUT (stdout and stderr; a fixed string it must
# contain).
td_expect() {
  _name=$1 _status=$2 _want=$3 _bin=$4
  shift 4
  _rc=0
  _out=$(cd "$REPO_ROOT" && unset CARGO_TARGET_DIR CARGO_BUILD_TARGET_DIR CARGO_BUILD_TARGET &&
    env PATH="$_bin:$td_tools" CARGO_HOME="$td_home" "$@" "$td_sh" scripts/target-dir.sh 2>&1) || _rc=$?
  if [ "$_rc" = "$_status" ] && printf '%s\n' "$_out" | grep -qF -- "$_want"; then
    pass "$_name"
  else
    fail "$_name: got = exit $_rc printing '$_out', want = exit $_status printing '$_want'"
  fi
}
td_expect "target-dir: cargo metadata's target_directory (a config file's build.target-dir)" 0 "/from/config" "$td_meta"
td_expect "target-dir: no cargo on PATH fails rather than guess target" 1 "no cargo on PATH" "$td_none"
td_expect "target-dir: a failing cargo metadata fails rather than guess target" 1 "cargo metadata failed" "$td_fail"
td_expect "target-dir: metadata with no target_directory fails" 1 "named no target_directory" "$td_empty"
td_expect "target-dir: a JSON-escaped directory is refused, not misread" 1 "has a backslash or a double quote" "$td_esc"
td_expect "target-dir: a CARGO_BUILD_TARGET is refused" 1 "CARGO_BUILD_TARGET=x86_64-unknown-linux-gnu puts cargo's output under a triple directory" "$td_meta" CARGO_BUILD_TARGET=x86_64-unknown-linux-gnu
for f in $td_forms; do
  td_file=config.toml
  [ "$f" != legacy ] || td_file=config
  td_expect "target-dir: build.target in \$CARGO_HOME/$td_file ($f form) is refused" 1 "$td_home/$f/$td_file sets build.target" "$td_meta" CARGO_HOME="$td_home/$f"
done
td_expect "target-dir: a config with build.target-dir and no build.target passes" 0 "/from/config" "$td_meta" CARGO_HOME="$td_hdir"
td_expect "target-dir: with both files, only the extensionless config is read" 0 "/from/config" "$td_meta" CARGO_HOME="$td_both"
td_expect "target-dir: with CARGO_HOME unset, \$HOME/.cargo is read" 1 "$td_userhome/.cargo/config.toml sets build.target" "$td_meta" CARGO_HOME= HOME="$td_userhome"
td_expect "target-dir: no awk to scan the config files fails" 1 "no awk to scan" "$td_meta:$td_none" PATH="$td_meta"
# A .cargo/config.toml in a directory above the one it runs in is read too.
td_up=$(mktemp -d)
mkdir -p "$td_up/.cargo" "$td_up/a/b/scripts"
printf '[build]\ntarget = "x86_64-unknown-linux-gnu"\n' > "$td_up/.cargo/config.toml"
cp "$REPO_ROOT/scripts/target-dir.sh" "$td_up/a/b/scripts/"
_rc=0
_out=$(cd "$td_up/a/b" && env PATH="$td_meta:$td_tools" CARGO_HOME="$td_home" "$td_sh" scripts/target-dir.sh 2>&1) || _rc=$?
if [ "$_rc" = 1 ] && printf '%s\n' "$_out" | grep -qF "$td_up/.cargo/config.toml sets build.target"; then
  pass "target-dir: build.target in a .cargo/config.toml above is refused"
else
  fail "target-dir: build.target in $td_up/.cargo/config.toml: got = exit $_rc printing '$_out', want = exit 1 naming it"
fi
# The walk is from the physical directory, as cargo's: run through a
# symlink, the .cargo above the real directory is read, not the one above
# the link.
td_sl=$(cd "$(mktemp -d)" && pwd -P)
mkdir -p "$td_sl/real/repo/scripts" "$td_sl/real/.cargo" "$td_sl/other"
printf '[build]\ntarget = "x86_64-unknown-linux-gnu"\n' > "$td_sl/real/.cargo/config.toml"
cp "$REPO_ROOT/scripts/target-dir.sh" "$td_sl/real/repo/scripts/"
ln -s ../real/repo "$td_sl/other/repo"
_rc=0
_out=$(cd "$td_sl/other/repo" && env PATH="$td_meta:$td_tools" CARGO_HOME="$td_home" "$td_sh" scripts/target-dir.sh 2>&1) || _rc=$?
if [ "$_rc" = 1 ] && printf '%s\n' "$_out" | grep -qF "$td_sl/real/.cargo/config.toml sets build.target"; then
  pass "target-dir: through a symlink, the physical parent's .cargo/config.toml is read"
else
  fail "target-dir: through a symlink: got = exit $_rc printing '$_out', want = exit 1 naming $td_sl/real/.cargo/config.toml"
fi
# A config that includes other files (cargo's include) is refused: the scan
# does not follow it, and an included file could set build.target.
td_inc=$(mktemp -d)
printf 'include = ["cross.toml"]\n' > "$td_inc/config.toml"
printf '[build]\ntarget = "x86_64-unknown-linux-gnu"\n' > "$td_inc/cross.toml"
td_expect "target-dir: a config with include is refused" 1 "$td_inc/config.toml includes other config files" "$td_meta" CARGO_HOME="$td_inc"
rm -rf "$td_up" "$td_tools" "$td_home" "$td_hdir" "$td_both" "$td_userhome" "$td_sl" "$td_inc"
# ci/conformance-diff.sh's lint mode builds nothing, so it must not need
# cargo: with a failing cargo (and a gh that is not logged in, so it checks
# formats only) first on PATH, it still passes.
printf '#!/bin/sh\nexit 1\n' > "$td_fail/gh"
chmod +x "$td_fail/gh"
_rc=0
_out=$(cd "$REPO_ROOT" && env PATH="$td_fail:$PATH" sh ci/conformance-diff.sh lint 2>&1) || _rc=$?
if [ "$_rc" = 0 ] && printf '%s\n' "$_out" | grep -qF 'PASS: every line of'; then
  pass "conformance-diff: lint runs without a working cargo"
else
  fail "conformance-diff: lint without a working cargo: got = exit $_rc printing '$_out', want = exit 0 printing 'PASS: every line of'"
fi
rm -rf "$td_meta" "$td_fail" "$td_empty" "$td_esc" "$td_none"

echo "=== ci/bench.sh ==="
expect "bench: a malformed suite name fails" nonzero "bad suite name" sh ci/bench.sh ../ci
expect "bench: an unknown suite fails and names the suites" nonzero "unknown suite 'nope': no $plant/bench/nope/run.sh (suites: demo)" sh ci/bench.sh nope
expect "bench: a suite runs with its arguments and environment" 0 "demo suite ran with args: --x y" sh ci/bench.sh demo --x y
expect "bench: a library built without the pinned alignment fails" nonzero "without -C llvm-args=-align-loops=64" env FAKE_DROP_ALIGN=1 sh ci/bench.sh demo
expect "bench: a build log with a NUL and a 0xff byte still gives the rustc command" 0 "demo suite ran with args: --z" env FAKE_NUL_LOG=1 LC_ALL=C.UTF-8 sh ci/bench.sh demo --z
expect "bench: the default run passes when the counts agree" 0 "vs pcre2, vs jit" sh ci/bench.sh
tsv="$plant/out/cg-pcre2-bench-$(uname -m).tsv"
runs=$(awk -F '\t' '{print $1 ":" $2}' "$tsv" 2>/dev/null | sort | paste -sd ' ' -)
if [ "$runs" = "cg-pcre2:interp cg-pcre2:jit pcre2:interp pcre2:jit" ]; then
  pass "bench: the default run runs pcre2 and cg-pcre2, interp and jit"
else
  fail "bench: runs: got = '$runs', want = 'cg-pcre2:interp cg-pcre2:jit pcre2:interp pcre2:jit'"
fi
expect "bench: a count that differs fails with MISMATCH" nonzero "MISMATCH sherlock: counts differ" env CG_PCRE2_BENCH_PERTURB=1 sh ci/bench.sh
# #1403: with cargo's target directory moved, the library is linked and
# copied from there. No target/release is left over to copy instead.
rm -rf "$plant/target/release"
expect "bench: a relative CARGO_TARGET_DIR is where the library is linked and read" 0 "demo suite ran with args: --x" env CARGO_TARGET_DIR=tgt sh ci/bench.sh demo --x
if [ -f "$plant/tgt/release/libpcre2-8.so.0" ] && [ ! -e "$plant/target/release" ]; then
  pass "bench: CARGO_TARGET_DIR=tgt links in tgt/release only"
else
  fail "bench: CARGO_TARGET_DIR=tgt: want tgt/release/libpcre2-8.so.0 and no target/release"
fi
outside=$(mktemp -d)
expect "bench: an absolute CARGO_BUILD_TARGET_DIR outside the tree is where the library is linked and read" 0 "demo suite ran with args: --y" env CARGO_BUILD_TARGET_DIR="$outside" sh ci/bench.sh demo --y
if [ -f "$outside/release/libpcre2-8.so.0" ] && [ ! -e "$plant/target/release" ]; then
  pass "bench: CARGO_BUILD_TARGET_DIR links in that directory only"
else
  fail "bench: CARGO_BUILD_TARGET_DIR=$outside: want its release/libpcre2-8.so.0 and no target/release"
fi
rm -rf "$outside"

# The consumer benchmark scorecard decides the release verdict and each
# case's interval, and the VM launcher builds every reportable run; their
# self-tests are plain sh and awk, so they run here, on every pull request.
# ci/consumers-compare.sh, the consumer harness's verdict against
# expected-failures.txt (#1416): a listed list with a pinned pair and a
# plain id, and the failures a run might report.
cc=$(mktemp -d)
printf '# reasons\nlimits:a:false>true   # pinned\nplain-id   # unpinned\n' > "$cc/expected"
printf 'limits:a:false>true\nplain-id\n' > "$cc/all"
printf 'limits:a:false>true\n' > "$cc/plain-passed"
printf 'plain-id\n' > "$cc/pin-gone"
printf 'limits:a:false>compile-error\nplain-id\n' > "$cc/pin-changed"
printf 'limits:a:false>true\nplain-id\nnew-id\n' > "$cc/new"
expect "consumers-compare: every listed id seen passes" 0 "PASS 2 expected failures" sh "$REPO_ROOT/ci/consumers-compare.sh" demo "$cc/all" "$cc/expected"
expect "consumers-compare: an unpinned listed id that passed is a NOTICE and passes" 0 "NOTICE demo: plain-id is in expected-failures.txt but passed" sh "$REPO_ROOT/ci/consumers-compare.sh" demo "$cc/plain-passed" "$cc/expected"
expect "consumers-compare: a pinned pair not seen fails" 1 "FAIL pinned answers not seen: limits:a:false>true" sh "$REPO_ROOT/ci/consumers-compare.sh" demo "$cc/pin-gone" "$cc/expected"
expect "consumers-compare: a changed pair fails naming the pin and the new pair" 1 "FAIL pinned answers not seen: limits:a:false>true (unexpected failures: limits:a:false>compile-error)" sh "$REPO_ROOT/ci/consumers-compare.sh" demo "$cc/pin-changed" "$cc/expected"
expect "consumers-compare: an unlisted failure fails" 1 "FAIL unexpected failures: new-id" sh "$REPO_ROOT/ci/consumers-compare.sh" demo "$cc/new" "$cc/expected"
expect "consumers-compare: no expected-failures.txt and no failures passes" 0 "PASS 0 expected failures" sh "$REPO_ROOT/ci/consumers-compare.sh" demo /dev/null "$cc/absent"
rm -rf "$cc"
expect "consumers: the scorecard's self-test passes" 0 "scorecard selftest: ok" sh "$REPO_ROOT/bench/consumers/scorecard.sh" --selftest
# The interrupt case's SIGTERM run needs no setsid and no SIGINT, so it
# runs here whatever this shell ignores; it must print its ok line.
expect "bench-vm: the launcher's self-test passes, its interrupt case included" 0 "ok: SIGTERM to the launcher, twice," sh "$REPO_ROOT/ci/bench-vm.sh" --selftest

[ "$fail_count" -eq 0 ]
