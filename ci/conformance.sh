#!/bin/sh
# ci/conformance.sh testdata [--update] | differential: the conformance
# check (design 8, tests/upstream/README.md).
#
# testdata: build libpcre2-8.so.0, libpcre2-16.so.0, libpcre2-32.so.0 and
# libpcre2-posix.so.3 (scripts/link-so.sh), build upstream's pcre2test from
# tests/upstream/src with tests/upstream/patches applied, with 8-, 16- and
# 32-bit support (config.h, CG_PCRE2_PCRE2TEST_WIDE), against include/pcre2.h
# and those libraries, check that `pcre2test -<bits> -C` reports cg-pcre2's
# version string at each width (so our libraries are the ones loaded), then
# run every testinput the way PCRE2 10.49's RunTest runs it for the 8-, 16-
# and 32-bit libraries (same pcre2test flags and expected output per test
# and width; the three widths run in parallel). Each output and its
# testoutput are normalized (tests/upstream/normalize.awk) and compared one
# pattern block at a time (tests/upstream/blocks.awk).
#
# One ratchet for every width, strict both ways (exit 1):
# tests/upstream/deviations.txt, where each listed block (8-bit keys
# testinputN:<line>, wide ones testinputN-16:<line> and
# testinputN-32:<line>) has a one-line reason naming an active
# docs/abi-changes.md entry:
#
#   - a failing block that is not listed is a regression;
#   - a listed block that passes, or is not a block of this run, is stale;
#   - a listed block without a reason, whose reason does not start with
#     `ABI-nnn:`, or whose ABI-nnn is not an active entry of
#     docs/abi-changes.md, is unexplained.
#
# --update drops the listed blocks that pass or are stale, keeping the
# others and their reasons. It never adds a line (AGENTS.md "Shared
# files"), so it still fails on a regression.
#
# Before the real ratchet, a selftest runs it on fixture lists (an active
# ABI reason, a TODO(#n) reason, no reason, a removed entry, an unlisted
# failure, a listed pass) and fails the check if any gives the wrong
# verdict.
#
# CONFORMANCE_TARGET picks the libraries testdata runs against. port (the
# default) is cg-pcre2, built here, held to the ratchet above. reference
# is Wolfi's libpcre2-8, -16, -32 and -posix installed in /usr/lib
# (ci/conformance-latest.sh upgrades them first): nothing is built but
# upstream's unpatched pcre2test, which links them as ci/conformance-diff.sh's
# reference side does (build_pcre2test_ref), and `pcre2test -C` must not
# name cg-pcre2.
# The testdata describes PCRE2 10.49, so the reference must pass every
# block: one it fails is behaviour a newer release, or a new -rN,
# changed. The ratchet and its selftest are then skipped, and --update is
# refused.
#
# differential [-8] [-16] [-32] [--jit] [--update] [FILE...]: cg-pcre2
# against Wolfi's installed libpcre2-8, -16 and -32 on any pcre2test input,
# at the widths given (all three by default), with the advisory ratchet
# tests/upstream/differential.txt; ci/conformance-diff.sh implements it.
#
# Linux only; runs by hand (`make conformance`) and in CI. Needs
# cargo, cc, git (to apply the patch) and a POSIX awk.
set -eu

# shellcheck source=ci/lib.sh
. "$(dirname "$0")/lib.sh"

usage() { echo "usage: $0 testdata [--update] | differential" >&2; exit 2; }

mode=${1:-testdata}
update=no
case $mode in
  differential)
    exec sh ci/conformance-diff.sh "$@" ;;
  testdata) ;;
  *) usage ;;
esac
case ${2:-} in
  "") ;;
  --update) update=yes ;;
  *) usage ;;
esac
target=${CONFORMANCE_TARGET:-port}
case $target in
  port) ;;
  reference)
    if [ "$update" = yes ]; then
      echo "$0: --update moves the port's ratchet; it has no meaning with CONFORMANCE_TARGET=reference" >&2
      exit 2
    fi ;;
  *) echo "$0: CONFORMANCE_TARGET is '$target', not port or reference" >&2; exit 2 ;;
esac

root=$(pwd)
up=$root/tests/upstream
data=$up/testdata
abi=$root/docs/abi-changes.md
# The reference mode builds nothing of cg-pcre2 and runs without cargo.
if [ "$target" = port ]; then lib=$(sh scripts/target-dir.sh)/release; else lib=/usr/lib; fi
work=$root/target/conformance
start=$(date +%s)

# ------------------------------------------------------------------ build
if [ "$target" = port ]; then
  cargo build --locked --release -p cg-pcre2-capi
  sh scripts/link-so.sh release
fi

rm -rf "$work"
mkdir -p "$work/out"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
if [ "$target" = port ]; then
  build_pcre2test "$build" "$work/pcre2test"
else
  build_pcre2test_ref "$build" "$work/pcre2test"
fi
pcre2test=$work/pcre2test

export LD_LIBRARY_PATH="$lib"
export LC_ALL=C

# RunTest's feature probes: pcre2test -C <feature> exits with the value.
probe() { rc=0; "$pcre2test" -C "$1" >/dev/null 2>&1 || rc=$?; echo "$rc"; }
utf=$(probe unicode)
bsc=$(probe backslash-C)

# Every width must be built in and must load the target's library. A
# pcre2test without 16- or 32-bit support fails here rather than skipping
# the width. The first line of `pcre2test -<bits> -C` is that width's
# pcre2_config(PCRE2_CONFIG_VERSION), which names cg-pcre2 (design 3.2)
# and does not for the reference. 10.49's pcre2test has no `-C version`.
for bits in 8 16 32; do
  if [ "$(probe pcre2-$bits)" != 1 ]; then
    echo "FAIL: pcre2test was built without $bits-bit support" \
      "(tests/upstream/config.h, CG_PCRE2_PCRE2TEST_WIDE)"
    exit 1
  fi
  version=$("$pcre2test" -"$bits" -C 2>&1 | sed -n 1p) || true
  echo "pcre2test -$bits -C: $version"
  case $target,$version in
    port,*"(cg)"*) ;;
    port,*) echo "FAIL: pcre2test did not load cg-pcre2's libpcre2-$bits.so.0"; exit 1 ;;
    reference,*"(cg)"*) echo "FAIL: pcre2test loaded cg-pcre2's libpcre2-$bits.so.0, not the reference"; exit 1 ;;
    reference,*) ;;
  esac
done

# ------------------------------------------------------------------- run
# The tests of one width run in a subshell with these set: bits (8, 16 or
# 32), wsfx (empty at 8 bits, -16 or -32), run (its working directory) and
# results (its PASS/FAIL file). Keys are testinputN<wsfx><opt>:<line>, so
# 8-bit keys are unchanged (testinput2:12, testinput21-dfa:5) and wide ones
# carry the width (testinput2-16:12, testinput21-32-dfa:5).

# run_test N EXPECTED [OPT]: run testinputN (with pcre2test option OPT) and
# compare it with each EXPECTED file (several for the locale test: a block
# passes if it matches any of them). Appends "PASS|FAIL key" lines to
# $results, records the key's input file in $work/inputs-$bits and prints
# the per-file summary.
run_test() {
  n=$1 expected=$2 opt=${3:-}
  name=testinput$n$wsfx${opt:+ ($opt)}
  key=testinput$n$wsfx$opt
  input=$data/testinput$n
  [ "$n" = 3 ] && [ -n "${locale_input:-}" ] && input=$locale_input
  echo "$key $input" >>"$work/inputs-$bits"
  out=$work/out/$key
  rc=0
  # shellcheck disable=SC2086 # $opt is one optional word
  (cd "$run" && timeout 600 "$pcre2test" -q -"$bits" $opt "$input" "$out.raw") \
    >/dev/null 2>"$out.stderr" || rc=$?
  touch "$out.raw"
  if [ "$n" = 2 ] && [ "$rc" = 0 ]; then
    # RunTest appends the -error listing to test 2's output.
    (cd "$run" && "$pcre2test" -q -"$bits" -error -80,-62,-2,-1,0,100,101,191,300) \
      >>"$out.raw" 2>>"$out.stderr" || rc=$?
  fi
  [ "$rc" = 0 ] || echo "  note: pcre2test exited $rc on $name (see target/conformance/out)"
  awk -f "$up/normalize.awk" "$out.raw" >"$out.got"
  : >"$out.res"
  for e in $expected; do
    case $e in /*) ;; *) e=$data/$e ;; esac
    awk -f "$up/normalize.awk" "$e" >"$out.want"
    awk -v prefix="$key" -f "$up/blocks.awk" "$input" "$out.want" "$out.got" >"$out.res1"
    if [ -s "$out.res" ]; then
      # A block passes if it passed against any expected file.
      awk 'NR == FNR { r[FNR] = $1; next }
           { print ((r[FNR] == "PASS" || $1 == "PASS")? "PASS " : "FAIL ") $2 }' \
        "$out.res" "$out.res1" >"$out.res2"
      mv "$out.res2" "$out.res"
    else
      mv "$out.res1" "$out.res"
    fi
  done
  cat "$out.res" >>"$results"
  total=$(wc -l <"$out.res" | tr -d ' ')
  pass=$(grep -c '^PASS ' "$out.res" || true)
  echo "$name: $pass/$total blocks pass"
}

skip() { echo "SKIP testinput$1$wsfx: $2"; }

# run_jit N EXPECTED: run_test N EXPECTED, then again with -jit against the
# same EXPECTED, as RunTest does for the tests it runs under JIT. The -jit
# keys are testinputN<wsfx>-jit:<line>. On aarch64, and on x86-64 Linux
# with BMI1 in the default build, pcre2_jit_compile lets cg-pcre2 map native
# code (design 4.7), so that pass exercises it; elsewhere both passes run
# the same matcher.
run_jit() {
  run_test "$1" "$2"
  run_test "$1" "$2" -jit
}

# run_width BITS: every test RunTest runs for the BITS-bit library, in
# RunTest's order, with its skips.
run_width() {
  bits=$1
  wsfx=-$bits
  [ "$bits" = 8 ] && wsfx=
  run=$work/run$wsfx
  results=$work/results-$bits
  mkdir -p "$run"
  : >"$results"
  : >"$work/inputs-$bits"
  wide=yes
  [ "$bits" = 8 ] && wide=no
  only8="8-bit only (RunTest skips it at 16 and 32 bits)"

  skip 0 "special run whose output RunTest does not compare"
  run_jit 1 testoutput1
  cp "$data/testbtables" "$run/"
  run_jit 2 testoutput2

  # Test 3 needs a French locale, as in RunTest.
  locale_input=
  for loc in fr_FR french fr fr_CA; do
    if echo "/a/locale=$loc" | "$pcre2test" -q -"$bits" 2>/dev/null | grep -q "Failed to set locale"; then
      continue
    fi
    if [ "$loc" = fr_FR ]; then
      locale_input=$data/testinput3
      alts="testoutput3 testoutput3A testoutput3B"
    else
      for f in testinput3 testoutput3 testoutput3A testoutput3B; do
        sed "s/fr_FR/$loc/" "$data/$f" >"$run/$f"
      done
      locale_input=$run/testinput3
      alts="$run/testoutput3 $run/testoutput3A $run/testoutput3B"
    fi
    break
  done
  if [ -n "$locale_input" ]; then
    run_jit 3 "$alts"
  else
    skip 3 "no fr_FR, french, fr or fr_CA locale can be set (RunTest skips it too)"
  fi

  if [ "$utf" = 1 ]; then
    run_jit 4 testoutput4
    run_jit 5 testoutput5
  else
    skip 4 "no Unicode support"; skip 5 "no Unicode support"
  fi
  run_test 6 testoutput6
  if [ "$utf" = 1 ]; then run_test 7 testoutput7; else skip 7 "no Unicode support"; fi
  skip 8 "compiled code sizes, offsets and /B bytecode: internals cg-pcre2 does not share (design 2)"
  if [ "$wide" = yes ]; then
    skip 9 "$only8"; skip 10 "$only8"
    run_jit 11 "testoutput11$wsfx"
    if [ "$utf" = 1 ]; then run_jit 12 "testoutput12$wsfx"; else skip 12 "no Unicode support"; fi
    run_test 13 testoutput13
  else
    run_jit 9 testoutput9
    if [ "$utf" = 1 ]; then run_jit 10 testoutput10; else skip 10 "no Unicode support"; fi
    skip 11 "16- and 32-bit libraries only (RunTest skips it at 8 bits)"
    skip 12 "16- and 32-bit libraries only (RunTest skips it at 8 bits)"
    skip 13 "16- and 32-bit libraries only (RunTest skips it at 8 bits)"
  fi
  if [ "$utf" = 1 ]; then run_test 14 "testoutput14-$bits"; else skip 14 "no Unicode support"; fi
  # Test 15 checks libpcre2's match limits, so like RunTest (which keeps it off
  # JIT) it runs on the backtracking matcher only (ABI-013, cg-pcre2-shim.h).
  export CG_PCRE2_NO_LINEAR=1
  run_test 15 testoutput15
  unset CG_PCRE2_NO_LINEAR
  skip 16 "runs only when JIT is unavailable; cg-pcre2 reports JIT (design 4.7), so RunTest skips it"
  skip 17 "libpcre2's JIT compiler itself (JIT stacks, their limit, what it declines): cg-pcre2's native code shares none of it (ABI-008)"
  if [ "$wide" = yes ]; then
    skip 18 "$only8"; skip 19 "$only8"
  else
    # The POSIX interface (libpcre2-posix.so.3, design 4.8); 19 needs Unicode.
    run_test 18 testoutput18
    if [ "$utf" = 1 ]; then run_test 19 testoutput19; else skip 19 "no Unicode support"; fi
  fi
  run_test 20 testoutput20
  if [ "$bsc" = 1 ]; then
    run_test 21 testoutput21
    run_test 21 testoutput21 -jit
    run_test 21 testoutput21 -dfa
    if [ "$utf" = 1 ]; then run_jit 22 "testoutput22-$bits"; else skip 22 "no Unicode support"; fi
    skip 23 "runs only when \\C is disabled"
  else
    skip 21 "\\C is disabled"; skip 22 "\\C is disabled"
    run_test 23 testoutput23
  fi
  run_test 24 testoutput24
  if [ "$utf" = 1 ]; then
    run_test 25 testoutput25
    run_jit 26 testoutput26
    run_jit 27 testoutput27
  else
    skip 25 "no Unicode support"; skip 26 "no Unicode support"; skip 27 "no Unicode support"
  fi
  skip 28 "EBCDIC (design 2)"
  skip 29 "EBCDIC (design 2)"
  skip heap "heap frame sizes depend on the implementation (design 2)"
}

# The three widths run in parallel, each into its own log, printed in order.
for bits in 8 16 32; do
  (run_width "$bits") >"$work/log-$bits" 2>&1 &
  eval "pid$bits=\$!"
done
for bits in 8 16 32; do
  rc=0
  eval "wait \$pid$bits" || rc=$?
  [ "$bits" = 8 ] || echo
  echo "---- $bits-bit library ----"
  cat "$work/log-$bits"
  if [ "$rc" != 0 ]; then
    echo "FAIL: the $bits-bit run stopped (exit $rc)"
    exit 1
  fi
done
echo
echo "(-jit passes: cg-pcre2 maps native code on aarch64 and, in the default build, on x86-64 Linux with BMI1, design 4.7; this host is $(uname -m).)"

# ---------------------------------------------------------------- ratchet
cat "$work/results-8" "$work/results-16" "$work/results-32" >"$work/results"
cat "$work/inputs-8" "$work/inputs-16" "$work/inputs-32" >"$work/inputs"
bad=no
for bits in 8 16 32; do
  total=$(wc -l <"$work/results-$bits" | tr -d ' ')
  nfail=$(grep -c '^FAIL ' "$work/results-$bits" || true)
  echo "total ($bits-bit): $((total - nfail))/$total blocks pass"
done

# The reference: every block passes, whatever the port's ratchet lists
# (its ABI-nnn entries are the port's deliberate differences; the
# reference has none).
if [ "$target" = reference ]; then
  grep '^FAIL ' "$work/results" | awk '{ print $2 }' >"$work/reference-failures" || true
  if [ -s "$work/reference-failures" ]; then
    nref=$(wc -l <"$work/reference-failures" | tr -d ' ')
    head -50 "$work/reference-failures" | sed 's/^/FAIL: the reference fails /'
    echo "FAIL: the installed reference fails $nref blocks of PCRE2 10.49's testdata: it behaves otherwise than the release the tests describe (target/conformance/reference-failures)"
    exit 1
  fi
  echo "PASS: the installed reference passes every block"
  echo "wall time: $(( $(date +%s) - start ))s"
  exit 0
fi

# ratchet LIST RESULTS WHAT ADVICE: check the PASS/FAIL lines of RESULTS
# against LIST (strict both ways, reasons checked) and print the verdict.
# WHAT names the blocks ("8-, 16- and 32-bit"); ADVICE ends a new
# failure's message. Sets bad=yes on any failure.
ratchet() {
  list=$1 res=$2 what=$3 advice=$4
  rel=${list#"$root"/}
  tag=$(basename "$list" .txt)
  total=$(wc -l <"$res" | tr -d ' ')
  nfail=$(grep -c '^FAIL ' "$res" || true)
  echo "total ($what): $((total - nfail))/$total blocks pass"

  if [ "$update" = yes ]; then
    # Keep comments, blank lines and the listed blocks that still fail.
    awk 'NR == FNR { if ($1 == "FAIL") failing[$2] = 1; next }
         /^#/ || /^$/ || ($1 in failing) { print }' \
      "$res" "$list" >"$work/$tag.new"
    mv "$work/$tag.new" "$list"
    echo "updated $list"
  fi

  # Compare in run order: listed = the list, res = this run.
  grep -v '^#' "$list" | sed '/^$/d' >"$work/$tag.listed"
  awk '{ print $1 }' "$work/$tag.listed" >"$work/$tag.listed-keys"
  # FILENAME, not NR == FNR: the list may be empty.
  awk -v new="$work/$tag.new-failures" -v fixed="$work/$tag.fixed" \
      -v stale="$work/$tag.stale" \
    'FILENAME == ARGV[1] { listed[$0] = 1; next }
     $1 == "FAIL" && !($2 in listed) { print $2 > new }
     $1 == "PASS" && ($2 in listed) { print $2 > fixed }
     { seen[$2] = 1 }
     END { for (k in listed) if (!(k in seen)) print k > stale }' \
    "$work/$tag.listed-keys" "$res"
  touch "$work/$tag.new-failures" "$work/$tag.fixed" "$work/$tag.stale"

  # Every listed block needs a reason, listed once, that starts with an
  # active entry of docs/abi-changes.md (`ABI-nnn:`).
  awk 'NR == FNR {
         if ($1 == "###" && $2 ~ /^ABI-[0-9]+:$/) { id = substr($2, 1, length($2) - 1); next }
         if (id != "" && $0 ~ /^- \*\*Status:\*\* active/) active[id] = 1
         next
       }
       NF < 2 { print $1 ": no reason"; next }
       seen[$1]++ { print $1 ": listed twice"; next }
       $2 !~ /^ABI-[0-9]+:$/ { print $1 ": the reason does not start with ABI-nnn:"; next }
       {
         id = $2; sub(/:$/, "", id)
         if (!(id in active)) print $1 ": " id " is not an active entry of docs/abi-changes.md"
       }' "$abi" "$work/$tag.listed" >"$work/$tag.unexplained"

  # At most 50 lines of each kind; the full lists stay in target/conformance.
  head -50 "$work/$tag.fixed" | sed "s|^|FAIL: listed in $rel but passes: |"
  head -50 "$work/$tag.stale" | sed "s|^|FAIL: listed in $rel but not a block of this run: |"
  sed 's/^/FAIL: unexplained deviation: /' "$work/$tag.unexplained"
  nfixed=$(wc -l <"$work/$tag.fixed" | tr -d ' ')
  nstale=$(wc -l <"$work/$tag.stale" | tr -d ' ')
  rbad=no
  if [ "$nfixed" != 0 ] || [ "$nstale" != 0 ]; then
    echo "FAIL: $nfixed listed blocks pass and $nstale are stale;" \
      "run ci/conformance.sh testdata --update to drop them from $rel"
    rbad=yes
  fi
  if [ -s "$work/$tag.unexplained" ]; then rbad=yes; fi

  if [ -s "$work/$tag.new-failures" ]; then
    nnew=$(wc -l <"$work/$tag.new-failures" | tr -d ' ')
    shown=0
    while read -r k; do
      shown=$((shown + 1))
      if [ "$shown" -gt 50 ]; then
        echo "FAIL: ... and $((nnew - 50)) more (target/conformance/$tag.new-failures)"
        break
      fi
      echo "FAIL: $k fails and is not in $rel"
      if [ "$shown" -le 5 ]; then
        file=${k%%:*}
        input=$(awk -v f="$file" '$1 == f { print $2; exit }' "$work/inputs")
        awk -v prefix="$file" -v show="$k" -f "$up/blocks.awk" \
          "$input" "$work/out/$file.want" "$work/out/$file.got" | sed 's/^/    /' | head -40
      fi
    done <"$work/$tag.new-failures"
    echo "FAIL: $nnew failing blocks are not in $rel ($advice)"
    rbad=yes
  fi
  if [ "$rbad" = no ]; then
    echo "PASS: the failing $what blocks are exactly the $(wc -l <"$work/$tag.listed" | tr -d ' ') listed in $rel, each with its reason"
  else
    bad=yes
  fi
}

# The ratchet's own regression test: on fixture lists and results, each
# case must give its verdict, with its message, or the check fails before
# the real ratchet runs. The real list holds only valid lines, so a
# validator that let a bad line through would otherwise go unnoticed.
# selftest_case NAME WANT LIST-LINE RESULT-LINE [MESSAGE]: WANT is pass or
# fail; a fail must print MESSAGE.
selftest_bad=no
selftest_case() {
  name=$1 want=$2 line=$3 result=$4 msg=${5:-}
  st=$work/selftest/$name
  mkdir -p "$st"
  # Its own list name: ratchet keeps its scratch files under that name.
  printf '# a fixture list\n%s\n' "$line" >"$st/selftest-$name.txt"
  printf '%s\n' "$result" >"$st/results"
  got=pass
  (ratchet "$st/selftest-$name.txt" "$st/results" selftest selftest) \
    >"$st/log" 2>&1 || true
  # ratchet runs in a subshell above, so read its verdict from the log.
  grep -q '^FAIL' "$st/log" && got=fail
  if [ "$got" != "$want" ] || { [ -n "$msg" ] && ! grep -qF -- "$msg" "$st/log"; }; then
    echo "FAIL: ratchet selftest: $name: want $want${msg:+ with \"$msg\"}, got $got:"
    sed 's/^/    /' "$st/log"
    selftest_bad=yes
  fi
}
saved_update=$update
update=no
selftest_case abi-reason pass "selftest:1 ABI-004: an active entry" "FAIL selftest:1"
selftest_case todo-reason fail "selftest:1 TODO(#5): untriaged" "FAIL selftest:1" \
  "selftest:1: the reason does not start with ABI-nnn:"
selftest_case no-reason fail "selftest:1" "FAIL selftest:1" "selftest:1: no reason"
selftest_case removed-entry fail "selftest:1 ABI-005: a removed entry" "FAIL selftest:1" \
  "selftest:1: ABI-005 is not an active entry"
selftest_case unlisted fail "selftest:2 ABI-004: another block" "FAIL selftest:1" \
  "FAIL: selftest:1 fails and is not in"
selftest_case passes fail "selftest:1 ABI-004: an active entry" "PASS selftest:1" \
  "listed in"
update=$saved_update
bad=no
if [ "$selftest_bad" = yes ]; then
  echo "FAIL: the ratchet's selftest failed (target/conformance/selftest)"
  exit 1
fi
echo "ratchet selftest: 6 cases give their verdicts"

ratchet "$up/deviations.txt" "$work/results" "8-, 16- and 32-bit" \
  "a regression: fix it, do not list it"
echo "wall time: $(( $(date +%s) - start ))s"
[ "$bad" = no ] || exit 1
