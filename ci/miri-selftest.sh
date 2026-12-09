#!/bin/sh
# ci/miri-selftest.sh [SCRIPT]: tests of ci/miri.sh's own logic (the
# miri check's first step). cg-pcre2's ci/miri-known.txt has no rows, no
# test file is in `nomiri`, and no thread test is cfg(not(miri)), so the
# real run never reaches most of the script's branches. This runs SCRIPT
# (default ci/miri.sh) in a scratch tree with a stub cargo, curl and
# ci/lib.sh, so no toolchain or network is needed, and shows which runs
# pass and which fail, one case or more for every branch:
#
#   settings      thread_tests not yes or no fails; nomiri naming no
#                 test file fails; a nomiri binary is never run, and its
#                 thread test is not scanned
#   curl          missing curl with no apk, or with apk but not root,
#                 fails; with apk as root it installs curl and goes on
#   listing       a binary whose listing fails, or lists no tests, fails
#   known rows    a row citing no issue, or matching no listed test or
#                 two, fails; a known test is left out of the runs
#   tree borrows  a `tree-borrows` row's test runs under Stacked Borrows,
#                 is left out of the Tree Borrows pass, and must still
#                 fail there; one that passes there fails; a plain row
#                 for a report only Tree Borrows makes fails
#   still fail    a known test that still fails with undefined behaviour
#                 passes; one that passes, or fails another way, fails
#   threads       a thread test is run over the seeds; a known one is
#                 not; one the Miri build leaves out is skipped with a
#                 message; one matching two listed tests fails; no thread
#                 test under thread_tests=yes fails, and one under
#                 thread_tests=no fails; none under no passes
#   sources       no sources under the crate's src or tests fails
#   runs          new undefined behaviour fails its pass;
#                 MIRI_STACKED_BORROWS=0 and MIRI_TREE_BORROWS=0 each
#                 skip their passes, and the default runs all of them
#   watchdog      a test that hangs under Stacked or Tree Borrows fails
#                 its pass at MIRI_SHARD_TIMEOUT, or at MIRI_TIMEOUT,
#                 naming the test, with no process left; a known test
#                 that hangs, even after its undefined behaviour line,
#                 fails rather than counting as still failing, under
#                 either model; the earlier of the two limits holds, and
#                 a pass past MIRI_TIMEOUT stops at once; a shard killed
#                 before its first test, in one, or after one that passed
#                 or failed says which; a limit that is not a whole
#                 number of seconds fails
#   repository    the real, empty ci/miri-known.txt runs every test
#
# It extends kit/miri-test.sh's cases (proved-port, the miri-template
# check) and runs them against cg-pcre2's filled-in script rather than the
# template. A variant of a setting is made with sed on the scratch copy.
# Run it from the repository root.
set -eu

script=${1:-ci/miri.sh}
[ -f "$script" ] || { echo "miri-selftest: no $script" >&2; exit 2; }
top=$(pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
port=$tmp/port
log=$tmp/out

fail() {
  echo "FAIL: $*" >&2
  exit 1
}

capi=$port/crates/cg-pcre2-capi
mkdir -p "$port/ci" "$capi/src" "$capi/tests" "$tmp/bin"
cat >"$port/ci/lib.sh" <<'EOF'
# shellcheck shell=sh
rust_host() { echo stub-host; }
rustup_pinned() { :; }
EOF
cat >"$capi/src/lib.rs" <<'EOF'
#[cfg(test)]
mod tests {
    #[test]
    fn plain() {}

    #[test]
    fn spawns() {
        std::thread::spawn(|| {}).join().unwrap();
    }

    #[test]
    fn known_threads() {
        std::thread::scope(|_| {});
    }

    #[test]
    fn known_ub() {}

    #[cfg(not(miri))]
    #[test]
    fn gated() {
        std::thread::spawn(|| {}).join().unwrap();
    }
}
EOF
cat >"$capi/tests/api.rs" <<'EOF'
#[test]
fn api_call() {}
EOF
cat >"$capi/tests/clink.rs" <<'EOF'
#[test]
fn links_c() {
    std::thread::spawn(|| {}).join().unwrap();
}
EOF

# The stub cargo: `miri setup` and `--no-run` succeed; `--list` prints
# the binary's tests as MOCK_LIB, MOCK_API and MOCK_CLINK name them, or
# fails for the binary MOCK_LIST_FAIL names; a run prints each test ok,
# Miri's undefined behaviour line for one MOCK_UB names (or MOCK_TB_UB,
# under Tree Borrows only), or a plain panic for one MOCK_PANIC names, and
# records the binary in $MOCK_RAN. As libtest does, it starts each test's
# line with `test NAME ... ` unless cargo's -q made it terse, so Miri's
# error line follows that on the same line. A test MOCK_HANG names hangs
# once started (after its undefined behaviour line, if MOCK_UB names it
# too), one MOCK_HANG_AFTER names hangs once it is ok, and the binary
# MOCK_HANG_START names hangs before its first test; each records its
# sleep's PID in $MOCK_HUNG. A test MOCK_IGNORE names is ignored, and
# each listing takes MOCK_LIST_SLEEP seconds; a test MOCK_SLOW names
# takes 3 seconds. A run that is not terse fails unless it runs
# its tests one at a time in the pretty format.
cat >"$tmp/bin/cargo" <<'EOF'
#!/bin/sh
bin= list= exact= names= quiet= one= pretty=
for a in "$@"; do
  case $a in
    setup | --no-run) exit 0 ;;
    -q) [ -n "$exact" ] || quiet=1 ;;
    --test-threads=1) one=1 ;;
    --format=pretty) pretty=1 ;;
    --lib) bin=lib ;;
    --test) bin=next ;;
    --list) list=1 ;;
    --exact) exact=1 ;;
    -*) ;;
    *)
      if [ "$bin" = next ]; then bin=$a
      elif [ -n "$exact" ]; then names="$names $a"
      fi ;;
  esac
done
case $bin in
  lib) tests=$MOCK_LIB ;;
  api) tests=$MOCK_API ;;
  clink) tests=$MOCK_CLINK ;;
  *) echo "stub cargo: no binary $bin" >&2; exit 9 ;;
esac
if [ -n "$list" ]; then
  [ -z "$MOCK_LIST_SLEEP" ] || sleep "$MOCK_LIST_SLEEP"
  for t in $tests; do echo "$t: test"; done
  # A failed listing still prints its tests, so only its exit status
  # says it failed.
  if [ "$bin" = "$MOCK_LIST_FAIL" ]; then echo "stub cargo: cannot list $bin" >&2; exit 3; fi
  exit 0
fi
echo "$bin" >>"$MOCK_RAN"
# The log names the test a shard is in only if its tests run one at a
# time and each prints its name as it starts.
if [ -z "$quiet" ] && { [ -z "$one" ] || [ -z "$pretty" ]; }; then
  echo "stub cargo: a verbose run without --test-threads=1 --format=pretty" >&2
  exit 8
fi
hang() {
  sleep 30 &
  echo "$!" >>"$MOCK_HUNG"
  wait "$!"
}
[ "$bin" != "$MOCK_HANG_START" ] || hang
rc=0
for n in $names; do
  [ -n "$quiet" ] || printf 'test %s ... ' "$n"
  case " $MOCK_SLOW " in
    *" $n "*) sleep 3 ;;
  esac
  case " $MOCK_HANG " in
    *" $n "*)
      case " $MOCK_UB " in
        *" $n "*) echo "error: Undefined Behavior: stub $n" ;;
      esac
      hang ;;
  esac
  case " $MOCK_UB " in
    *" $n "*) echo "error: Undefined Behavior: stub $n"; rc=1; continue ;;
  esac
  case " $MOCK_PANIC " in
    *" $n "*)
      [ -n "$quiet" ] || echo FAILED
      echo "thread 'main' panicked: stub $n"
      rc=1
      [ "$n" != "$MOCK_HANG_AFTER" ] || hang
      continue ;;
  esac
  case "$MIRIFLAGS" in
    *-Zmiri-tree-borrows*)
      case " $MOCK_TB_UB " in
        *" $n "*) echo "error: Undefined Behavior: stub tree borrows $n"; rc=1; continue ;;
      esac ;;
  esac
  case " $MOCK_IGNORE " in
    *" $n "*) if [ -n "$quiet" ]; then echo i; else echo ignored; fi ;;
    *) if [ -n "$quiet" ]; then echo .; else echo ok; fi ;;
  esac
  [ "$n" != "$MOCK_HANG_AFTER" ] || hang
done
exit "$rc"
EOF
printf '#!/bin/sh\nexit 0\n' >"$tmp/bin/curl"
chmod +x "$tmp/bin/cargo" "$tmp/bin/curl"

# A PATH with no curl: the stub cargo, and links to every other tool the
# script runs. $tmp/apk adds a stub apk and an id that says root, and
# $tmp/user a stub apk and an id that does not.
mkdir -p "$tmp/nocurl" "$tmp/apk" "$tmp/user"
cp "$tmp/bin/cargo" "$tmp/nocurl/cargo"
# nproc is not needed: every run sets MIRI_JOBS.
for t in sh awk sed sort comm grep wc tee cat cp mkdir date tr find id dirname env sleep tail; do
  p=$(command -v "$t") || fail "no $t on PATH"
  ln -s "$p" "$tmp/nocurl/$t"
done
printf '#!/bin/sh\nexit 0\n' >"$tmp/apk/apk"
printf '#!/bin/sh\necho 0\n' >"$tmp/apk/id"
printf '#!/bin/sh\nexit 0\n' >"$tmp/user/apk"
printf '#!/bin/sh\necho 1000\n' >"$tmp/user/id"
chmod +x "$tmp/apk/apk" "$tmp/apk/id" "$tmp/user/apk" "$tmp/user/id"

# setting NAME VALUE: the script under test, with NAME="VALUE" in place
# of its own setting.
setting() {
  sed "s|^$1=\".*\"\$|$1=\"$2\"|" "$script" >"$port/ci/miri.sh"
  grep -q "^$1=\"$2\"\$" "$port/ci/miri.sh" || fail "no $1 setting in $script"
}
as_is() {
  cp "$script" "$port/ci/miri.sh"
}

# miri EXPECT WHAT [VAR=VALUE...]: run the script in $port with the
# stubs; EXPECT is pass or fail. PATH= in the arguments replaces the
# stubs' PATH.
miri() {
  expect=$1 what=$2
  shift 2
  : >"$tmp/ran"
  : >"$tmp/hung"
  # The miri check's own MIRI_* settings must not reach the runs here.
  if (cd "$port" && env PATH="$tmp/bin:$PATH" MIRI_JOBS=2 MIRI_STACKED_BORROWS=1 \
    MIRI_TREE_BORROWS=1 MIRI_SEEDS=0..4 MIRIFLAGS= MIRI_SHARD_TIMEOUT= MIRI_TIMEOUT= \
    MOCK_LIB="tests::plain tests::spawns tests::known_threads tests::known_ub" \
    MOCK_API=api_call MOCK_CLINK=links_c MOCK_UB=tests::known_ub MOCK_PANIC= MOCK_TB_UB= MOCK_HANG= MOCK_HANG_START= MOCK_HANG_AFTER= \
    MOCK_IGNORE= MOCK_LIST_SLEEP= MOCK_SLOW= MOCK_HUNG="$tmp/hung" \
    MOCK_LIST_FAIL= MOCK_RAN="$tmp/ran" "$@" sh ci/miri.sh) >"$log" 2>&1; then
    got=pass
  else
    got=fail
  fi
  if [ "$got" != "$expect" ]; then
    cat "$log" >&2
    fail "$what: got = $got, want = $expect"
  fi
  echo "ok $what: $got"
}

# said TEXT: the last run's output holds TEXT, so it failed or passed
# for the reason the case is about. wc -l pads its count on some
# systems, so the run's spaces are squeezed first.
said() {
  tr -s ' ' <"$log" | grep -qF -e "$1" || { cat "$log" >&2; fail "the run did not say: $1"; }
}
not_said() {
  if tr -s ' ' <"$log" | grep -qF -e "$1"; then cat "$log" >&2; fail "the run said: $1"; fi
}
seeded() {
  grep -q "^  $1\$" "$log" || { cat "$log" >&2; fail "$1 is not in the seeds pass"; }
}
not_seeded() {
  if grep -q "^  $1\$" "$log"; then cat "$log" >&2; fail "$1 is in the seeds pass"; fi
}

known() {
  printf '# rows\n\n%s\n' "$1" >"$port/ci/miri-known.txt"
}

# The known list and the still-fail pass.
as_is
known 'tests::known_ub #12 an aliasing violation'
miri pass "a known test that still fails"
said "1 known (ci/miri-known.txt), 5 to run"
said "tests::known_ub still fails (#12)"
said "stacked borrows passed"
said "tree borrows passed"
seeded "lib tests::spawns"
seeded "lib tests::known_threads"
miri fail "a known test that passes" MOCK_UB=
said "delete its ci/miri-known.txt row"
miri fail "a known test that fails without undefined behaviour" MOCK_UB= MOCK_PANIC=tests::known_ub
said "fails without undefined behaviour"
miri fail "new undefined behaviour" MOCK_UB="tests::known_ub tests::plain"
said "stacked borrows failed"
known 'tests::plain no-issue'
miri fail "a row citing no issue" MOCK_UB=
said "tests::plain cites no issue"
known 'tests::gone #1 gone'
miri fail "a row naming no listed test" MOCK_UB=
said "tests::gone matches 0 listed tests"
known 'tests::plain #1 twice'
miri fail "a row matching two listed tests" MOCK_UB= MOCK_API="api_call tests::plain"
said "tests::plain matches 2 listed tests"

# A report only Tree Borrows makes: a `tree-borrows` row.
known 'tests::known_ub #14 tree-borrows a protector violation'
miri pass "a tree-borrows row that still fails there" MOCK_UB= MOCK_TB_UB=tests::known_ub
said "0 known (ci/miri-known.txt), 6 to run"
said "1 known under Tree Borrows only, 5 to run there"
said "test tests::known_ub ... ok"
said "tests::known_ub still fails (#14): error: Undefined Behavior: stub tree borrows"
said "tree borrows passed"
miri fail "a tree-borrows row whose test passes there" MOCK_UB= MOCK_TB_UB=
said "tests::known_ub passes; #14 may be fixed: delete its ci/miri-known.txt row"
known 'tests::known_ub #14 a protector violation'
miri fail "a plain row for a report only Tree Borrows makes" MOCK_UB= MOCK_TB_UB=tests::known_ub
said "tests::known_ub passes; #14 may be fixed"

# The thread tests.
known 'tests::known_threads #13 a data race'
miri pass "a known thread test" MOCK_UB=tests::known_threads
seeded "lib tests::spawns"
not_seeded "lib tests::known_threads"
said "gated is not in the Miri build"
not_seeded "lib tests::gated"
miri fail "a thread test matching two listed tests" MOCK_UB=tests::known_threads \
  MOCK_API="api_call spawns"
said "thread test spawns matches 2 listed tests"
known '# none'
miri fail "thread_tests=yes with no thread test in the build" MOCK_UB= \
  MOCK_LIB="tests::plain tests::known_ub" MOCK_CLINK=c_other
said "no thread tests found, but thread_tests=yes"
setting thread_tests no
miri fail "thread_tests=no with a thread test" MOCK_UB=
said "set thread_tests=yes"
miri pass "thread_tests=no with no thread test in the build" MOCK_UB= \
  MOCK_LIB="tests::plain tests::known_ub" MOCK_CLINK=c_other
said "not in the Miri build"
setting thread_tests maybe
miri fail "thread_tests neither yes nor no" MOCK_UB=
said "not yes or no"

# nomiri.
setting nomiri clink
miri pass "a nomiri binary" MOCK_UB=
if grep -q clink "$tmp/ran"; then fail "the nomiri binary ran"; fi
if grep -q links_c "$log"; then cat "$log" >&2; fail "the nomiri binary's thread test was scanned"; fi
setting nomiri ghost
miri fail "nomiri naming no test file" MOCK_UB=
said "nomiri names ghost, which is not a test file"

# The listing.
as_is
miri fail "a binary whose listing fails" MOCK_UB= MOCK_LIST_FAIL=api
said "listing the tests of --test api failed"
miri fail "a binary that lists no tests" MOCK_UB= MOCK_API=
said "--test api lists no tests"

# The passes MIRI_STACKED_BORROWS and MIRI_TREE_BORROWS select.
miri pass "MIRI_STACKED_BORROWS=0" MOCK_UB= MIRI_STACKED_BORROWS=0
not_said "stacked borrows"
not_said "threads, seeds"
said "tree borrows passed"
miri pass "MIRI_TREE_BORROWS=0" MOCK_UB= MIRI_TREE_BORROWS=0
said "stacked borrows passed"
said "threads, seeds 0..4"
not_said "tree borrows"

# curl.
miri fail "no curl and no apk" MOCK_UB= PATH="$tmp/nocurl"
said "missing curl (and no apk as root to install it)"
miri fail "no curl, apk but not root" MOCK_UB= PATH="$tmp/user:$tmp/nocurl"
said "missing curl"
miri pass "no curl, apk as root" MOCK_UB= PATH="$tmp/apk:$tmp/nocurl"
said "apk add curl"

# No sources.
mv "$capi/src" "$tmp/src"
mv "$capi/tests" "$tmp/tests"
miri fail "no sources under src or tests" MOCK_UB=
said "no sources under"
mv "$tmp/src" "$capi/src"
mv "$tmp/tests" "$capi/tests"

# The watchdog. A hung test is killed at its pass's deadline, with every
# process below it (none of the stub's sleeps is left), and named.
# no_hung: no stub test is still hanging, and the run took well under
# the stub's 30 seconds.
no_hung() {
  [ $(($(date +%s) - began)) -lt 20 ] || fail "the hung run took $(($(date +%s) - began))s"
  [ -s "$tmp/hung" ] || fail "no stub test hung"
  while read -r p; do
    if [ -r "/proc/$p/stat" ] && ! sed 's/.*) //' "/proc/$p/stat" 2>/dev/null | grep -q '^[ZX]'; then
      fail "a hung test's process is left ($p)"
    fi
  done <"$tmp/hung"
}
known '# none'
began=$(date +%s)
miri fail "a hung test under Stacked Borrows" MOCK_UB= MOCK_HANG=tests::plain MIRI_SHARD_TIMEOUT=2
said "stacked borrows: 6 tests in 2 shards, within 2s"
# The sorted list round-robin: shard 0 has tests::known_ub, tests::spawns
# and links_c, shard 1 tests::known_threads, tests::plain and api_call.
said "stacked borrows: shard 1 timed out after 2s, in test tests::plain"
not_said "shard 0 timed out"
said "stacked borrows failed"
no_hung
began=$(date +%s)
miri fail "a hung test in each shard" MOCK_UB= MOCK_HANG="tests::plain tests::spawns" \
  MIRI_SHARD_TIMEOUT=2
said "stacked borrows: shard 0 timed out after 2s, in test tests::spawns"
said "stacked borrows: shard 1 timed out after 2s, in test tests::plain"
no_hung
# Shard 1 passes but is not waited for while the script waits on shard
# 0: a finished shard is not reported as timed out.
began=$(date +%s)
miri fail "a hung test in shard 0 only" MOCK_UB= MOCK_HANG=tests::spawns MIRI_SHARD_TIMEOUT=2
said "stacked borrows: shard 0 timed out after 2s, in test tests::spawns"
not_said "shard 1 timed out"
no_hung
began=$(date +%s)
miri fail "a hung test under Tree Borrows" MOCK_UB= MOCK_HANG=api_call MIRI_SHARD_TIMEOUT=2 \
  MIRI_STACKED_BORROWS=0
said "timed out after 2s, in test api_call"
said "tree borrows failed"
no_hung
began=$(date +%s)
miri fail "a hung test past MIRI_TIMEOUT" MOCK_UB= MOCK_HANG=tests::plain MIRI_TIMEOUT=4
said "in test tests::plain"
not_said "within 900s"
no_hung
began=$(date +%s)
miri fail "MIRI_TIMEOUT after the pass's own limit" MOCK_UB= MOCK_HANG=tests::plain \
  MIRI_SHARD_TIMEOUT=2 MIRI_TIMEOUT=1000
said "within 2s"
said "timed out after 2s, in test tests::plain"
no_hung
began=$(date +%s)
miri fail "a pass that starts past MIRI_TIMEOUT" MOCK_UB= MOCK_HANG=tests::plain MIRI_TIMEOUT=0
said "stacked borrows: 6 tests in 2 shards, within 0s"
said "timed out after 0s"
not_said "within -"
no_hung
# The listing of each of the 3 binaries takes a second, so the first pass
# starts at least 3 seconds after the script: MIRI_TIMEOUT counts from
# the script's start, not the pass's, and a pass already past it is
# stopped at once.
began=$(date +%s)
miri fail "a pass that starts well past MIRI_TIMEOUT" MOCK_UB= MOCK_HANG=tests::plain \
  MOCK_LIST_SLEEP=1 MIRI_TIMEOUT=1
said "stacked borrows: 6 tests in 2 shards, within 0s"
said "timed out after 0s"
not_said "within -"
no_hung
began=$(date +%s)
miri fail "MIRI_TIMEOUT counts from the script's start" MOCK_UB= MOCK_HANG=tests::plain \
  MOCK_LIST_SLEEP=1 MIRI_TIMEOUT=6
not_said "within 6s"
said "in test tests::plain"
no_hung
miri pass "MIRI_TIMEOUT well after every pass" MOCK_UB= MIRI_TIMEOUT=1000
said "tree borrows passed"
began=$(date +%s)
miri fail "a shard that hangs before its first test" MOCK_UB= MOCK_HANG_START=lib MIRI_SHARD_TIMEOUT=2
said "timed out after 2s, before its first test"
no_hung
began=$(date +%s)
miri fail "a shard that hangs after a test" MOCK_UB= MOCK_HANG_AFTER=tests::plain MIRI_SHARD_TIMEOUT=2
said "timed out after 2s, after test tests::plain"
no_hung
began=$(date +%s)
miri fail "a shard that hangs after an ignored test" MOCK_UB= MOCK_IGNORE=tests::plain \
  MOCK_HANG_AFTER=tests::plain MIRI_SHARD_TIMEOUT=2
said "test tests::plain ... ignored"
said "timed out after 2s, after test tests::plain"
no_hung
began=$(date +%s)
miri fail "a shard that hangs after a failed test" MOCK_UB= MOCK_PANIC=tests::plain \
  MOCK_HANG_AFTER=tests::plain MIRI_SHARD_TIMEOUT=2
said "test tests::plain ... FAILED"
said "timed out after 2s, after test tests::plain"
no_hung
began=$(date +%s)
miri fail "MIRI_SHARD_TIMEOUT=0" MOCK_UB= MOCK_HANG=tests::plain MIRI_SHARD_TIMEOUT=0
said "within 0s"
said "timed out after 0s"
no_hung
miri fail "MIRI_SHARD_TIMEOUT not a number" MOCK_UB= MIRI_SHARD_TIMEOUT=15m
said "MIRI_SHARD_TIMEOUT is 15m, not a whole number of seconds"
miri fail "MIRI_SHARD_TIMEOUT a word" MOCK_UB= MIRI_SHARD_TIMEOUT=abc
said "MIRI_SHARD_TIMEOUT is abc, not a whole number"
miri fail "MIRI_TIMEOUT negative" MOCK_UB= MIRI_TIMEOUT=-1
said "MIRI_TIMEOUT is -1, not a whole number"
miri fail "MIRI_SHARD_TIMEOUT with a leading zero" MOCK_UB= MIRI_SHARD_TIMEOUT=010
said "MIRI_SHARD_TIMEOUT is 010, not a whole number"
miri fail "MIRI_TIMEOUT with a leading zero" MOCK_UB= MIRI_TIMEOUT=0900
said "MIRI_TIMEOUT is 0900, not a whole number"
miri fail "MIRI_TIMEOUT too large" MOCK_UB= MIRI_TIMEOUT=99999999999999999999
said "MIRI_TIMEOUT is 99999999999999999999, not a whole number"
miri pass "MIRI_TIMEOUT at its largest" MOCK_UB= MIRI_TIMEOUT=999999999
said "tree borrows passed"
miri fail "MIRI_TIMEOUT one past its largest" MOCK_UB= MIRI_TIMEOUT=1000000000
said "MIRI_TIMEOUT is 1000000000, not a whole number"
miri pass "MIRI_SHARD_TIMEOUT at its largest" MOCK_UB= MIRI_SHARD_TIMEOUT=999999999
said "within 999999999s"
miri fail "MIRI_SHARD_TIMEOUT one past its largest" MOCK_UB= MIRI_SHARD_TIMEOUT=1000000000
said "MIRI_SHARD_TIMEOUT is 1000000000, not a whole number"
miri pass "MIRI_TIMEOUT empty, so unset" MOCK_UB= MIRI_TIMEOUT=
said "within 900s"
known 'tests::known_ub #12 an aliasing violation'
began=$(date +%s)
miri fail "a known test that hangs after its undefined behaviour" MOCK_HANG=tests::known_ub \
  MIRI_SHARD_TIMEOUT=2
said "stacked borrows passed"
said "tests::known_ub (#12) timed out after 2s"
not_said "still fails"
no_hung
# The seeds pass uses 3 of its 5 seconds; the known test's 3 seconds fit
# only in a limit of its own.
miri pass "a slow known test gets its own limit" MOCK_SLOW="tests::spawns tests::known_ub" \
  MIRI_SHARD_TIMEOUT=5 MIRI_TREE_BORROWS=0
said "tests::known_ub still fails (#12)"
not_said "timed out"
known 'tests::known_ub #14 tree-borrows a protector violation'
began=$(date +%s)
miri fail "a tree-borrows row whose test hangs there" MOCK_UB= MOCK_TB_UB=tests::known_ub \
  MOCK_HANG=tests::known_ub MIRI_SHARD_TIMEOUT=2 MIRI_STACKED_BORROWS=0
said "tree borrows passed"
said "tests::known_ub (#14) timed out after 2s"
not_said "still fails"
no_hung

# The repository's own list: no rows, so every test runs, and the thread
# tests are found with it (BusyBox grep -v -x -F -f with an empty file
# selects no line).
cp "$top/ci/miri-known.txt" "$port/ci/miri-known.txt"
miri pass "the repository's empty known list" MOCK_UB=
said "0 known (ci/miri-known.txt), 6 to run"
seeded "lib tests::spawns"
seeded "lib tests::known_threads"

echo "PASS"
