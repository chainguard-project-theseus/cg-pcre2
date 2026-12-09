#!/bin/sh
# ci/conformance-diff.sh [differential] [-8] [-16] [-32] [--jit] [--update] [FILE...]
# ci/conformance-diff.sh selftest | lint
#
# The differential conformance mode (design 8, tests/upstream/README.md
# "Differential mode"); `ci/conformance.sh differential ...` runs it. It
# compares cg-pcre2 with Wolfi's installed libpcre2-8, -16 and -32 (10.49, JIT
# on) on any pcre2test input, one pattern block at a time:
#
#   - cg-pcre2 side: upstream's pcre2test patched as the testdata mode builds
#     it (tests/upstream/patches, CG_PCRE2_PCRE2TEST_WIDE), against
#     target/release;
#   - reference side: upstream's unpatched pcre2test.c (tests/upstream/src,
#     whose 10.49 internals match Wolfi's library), built with SUPPORT_JIT
#     and CG_PCRE2_PCRE2TEST_WIDE against Wolfi's pcre2.h and
#     /usr/lib/libpcre2-8.so.0, libpcre2-16.so.0 and libpcre2-32.so.0.
#
# Both builds share config.h and link their side's libpcre2-posix.so.3
# (testinput18 and 19), so they differ only in the libraries and the
# patch. Before any comparison, at each width run, the first line of
# `pcre2test -<bits> -C` must name cg-pcre2 on the cg-pcre2 side and must not on
# the reference side.
#
# Widths: -8, -16 and -32 pick the widths to run (default all three), one
# after the other. Each width runs as the testdata mode's run_width does.
#
# Inputs, per width: with no FILE, the testinputs that the testdata mode
# runs at that width (8 bits: 9, 10, 18 and 19; 16 and 32 bits: 11, 12 and
# 13 instead), with the same per-test flags, then every testinput-* file
# in target/corpora (CG_PCRE2_CORPORA overrides the directory; #202). With
# FILEs, only those. --jit adds a pass with `pcre2test -jit` on both sides
# (the real JIT against cg-pcre2's emulation, ABI-008) over the same inputs,
# except testinput15 (RunTest keeps it off JIT) and the -dfa run, plus
# testinput17, the JIT-specific test.
#
# Both outputs go through tests/upstream/normalize.awk (with -v diff=1,
# which also drops the JIT-only lines) and tests/upstream/blocks.awk. A
# block is `<file>:<line>`, `<file>:<line>:jit` in the -jit pass, where
# <file> is the input's basename (testinput21-dfa for the -dfa run) and,
# at 16 and 32 bits, carries the width as deviations.txt's keys do
# (testinput2-16, testinput21-32-dfa, testinput-rebar-16). Each differing
# block's two normalized outputs are written, in diff form, to
# target/conformance-diff/report.txt.
#
# Ratchet: tests/upstream/differential.txt lists the differing blocks, each
# with a one-line reason that starts with an active docs/abi-changes.md
# entry (`ABI-nnn:`) or an open issue labelled kind/bug (`#n:`). It is as
# strict as the testdata mode's deviations.txt, for the files, widths and
# passes this run covered (a corpora line is not checked when the corpora
# are absent, a -16 or -32 line only when its width ran, a :jit line only
# with --jit):
#
#   - a differing block that is not listed fails;
#   - a listed block that agrees, or is not a block of this run, is stale;
#   - a listed line without such a reason fails. An issue is checked with
#     gh when gh is installed and logged in (open, labelled kind/bug);
#     otherwise only its format is, and the run prints SKIP.
#
# Unlike deviations.txt, bugs may be listed: the list is advisory and
# collects findings until they are fixed. --update drops the stale lines of
# the covered files and widths and never adds one.
#
# Before comparing, the run checks itself (`selftest` runs only this), at 8
# and at 16 bits: a reference build that loads cg-pcre2's library fails
# before any comparison, and an output change planted on the cg-pcre2 side (a
# scratch normalizer, CG_PCRE2_DIFF_FILTER) is reported; ratchet lines without
# a reason or citing a closed or non-bug issue fail. `lint` checks the ratchet's reasons only,
# without building (it needs no container; with gh it checks the issues).
#
# Linux only; runs by hand and in the on-request differential check. Needs cargo, cc, git, a POSIX awk and Wolfi's pcre2-dev (which
# brings libpcre2-16-0 and libpcre2-32-0).
#
# Environment (mostly for the self-test): CG_PCRE2_CORPORA (corpora directory),
# CG_PCRE2_DIFF_LIST (the ratchet), CG_PCRE2_DIFF_WORK (work directory),
# CG_PCRE2_DIFF_BIN (reuse the two pcre2test builds in this directory),
# CG_PCRE2_DIFF_REF_LIBPATH (LD_LIBRARY_PATH of the reference side),
# CG_PCRE2_DIFF_FILTER (an extra awk program run on the cg-pcre2 side's
# normalized output), CG_PCRE2_DIFF_NO_SELFTEST=1.
set -eu

# shellcheck source=ci/lib.sh
. "$(dirname "$0")/lib.sh"

usage() {
  echo "usage: $0 [differential] [-8] [-16] [-32] [--jit] [--update] [FILE...] | selftest | lint" >&2
  exit 2
}

self=$0
mode=run
case ${1:-} in
  differential) shift ;;
  selftest) mode=selftest; shift ;;
  lint) mode=lint; shift ;;
esac
jit=no
update=no
widths=
while [ $# -gt 0 ]; do
  case $1 in
    -8|-16|-32)
      case " $widths " in *" ${1#-} "*) ;; *) widths="$widths ${1#-}" ;; esac ;;
    --jit) jit=yes ;;
    --update) update=yes ;;
    --) shift; break ;;
    -*) usage ;;
    *) break ;;
  esac
  shift
done
[ "$mode" = run ] || [ $# = 0 ] || usage
# In RunTest's order, whatever the order of the flags.
case $widths in
  "") widths="8 16 32" ;;
  *) widths=$(for b in 8 16 32; do case " $widths " in *" $b "*) echo "$b" ;; esac; done | paste -sd' ' -) ;;
esac

root=$(pwd)
up=$root/tests/upstream
data=$up/testdata
abi=$root/docs/abi-changes.md
list=${CG_PCRE2_DIFF_LIST:-$up/differential.txt}
work=${CG_PCRE2_DIFF_WORK:-$root/target/conformance-diff}
corpora=${CG_PCRE2_CORPORA:-$root/target/corpora}
filter=${CG_PCRE2_DIFF_FILTER:-}
repo=chainguard-project-theseus/cg-pcre2
unset LD_LIBRARY_PATH
export LC_ALL=C

# ------------------------------------------------------------ ratchet lint
# lint_list LIST OUT: write one line per bad entry of LIST to OUT. A line is
# `<file>:<line>[:jit] <reason>`; the reason starts with an active ABI-nnn
# entry of docs/abi-changes.md or with an issue #n, which gh (when it is
# usable) must show open and labelled kind/bug.
gh_ok() {
  command -v gh >/dev/null 2>&1 && gh auth status >/dev/null 2>&1
}
lint_list() {
  grep -v '^#' "$1" | sed '/^$/d' >"$2.lines" || true
  awk 'NR == FNR {
         if ($1 == "###" && $2 ~ /^ABI-[0-9]+:$/) { id = substr($2, 1, length($2) - 1); next }
         if (id != "" && $0 ~ /^- \*\*Status:\*\* active/) active[id] = 1
         next
       }
       $1 !~ /^[^:]+:[0-9]+(:jit)?$/ { print $1 ": not <file>:<line>[:jit]"; next }
       NF < 2 { print $1 ": no reason"; next }
       seen[$1]++ { print $1 ": listed twice"; next }
       $2 ~ /^ABI-[0-9]+:?$/ {
         id = $2; sub(/:$/, "", id)
         if (!(id in active)) print $1 ": " id " is not an active entry of docs/abi-changes.md"
         next
       }
       $2 ~ /^#[0-9]+:?$/ { next }
       { print $1 ": the reason does not start with ABI-nnn or #n" }' \
    "$abi" "$2.lines" >"$2"
  # The issues, once each.
  awk '$2 ~ /^#[0-9]+:?$/ { n = substr($2, 2); sub(/:$/, "", n); print n }' "$2.lines" |
    sort -un >"$2.issues"
  [ -s "$2.issues" ] || return 0
  if ! gh_ok; then
    echo "SKIP: gh is not available, so the issues cited in $(basename "$1") were checked for format only"
    return 0
  fi
  while read -r n; do
    info=$(gh issue view "$n" --repo "$repo" --json state,labels \
      --jq '.state + " " + ([.labels[].name] | join(","))' 2>/dev/null) || info="MISSING"
    case $info in
      "OPEN "*kind/bug*) ;;
      OPEN*) echo "#$n is not labelled kind/bug" ;;
      MISSING) echo "#$n is not an issue of $repo" ;;
      *) echo "#$n is closed" ;;
    esac
  done <"$2.issues" | while read -r msg; do
    n=${msg%% *}
    awk -v n="$n" -v msg="$msg" '{ k = $2; sub(/:$/, "", k) } k == n { print $1 ": " msg }' \
      "$2.lines"
  done >>"$2"
}

if [ "$mode" = lint ]; then
  out=$(mktemp)
  trap 'rm -f "$out" "$out".*' EXIT
  lint_list "$list" "$out"
  if [ -s "$out" ]; then
    sed 's/^/FAIL: unexplained difference: /' "$out"
    exit 1
  fi
  echo "PASS: every line of $list has its reason"
  exit 0
fi

# Asked only past the lint mode, which builds nothing and runs without cargo.
lib=$(sh scripts/target-dir.sh)/release

# ------------------------------------------------------------------ build
bin=${CG_PCRE2_DIFF_BIN:-}
rm -rf "$work"
mkdir -p "$work/out"
if [ -z "$bin" ]; then
  bin=$work/bin
  mkdir -p "$bin"
  # bt-eager: the backtracking JIT's code on the second call that asks
  # (docs/jit.md 3.7), so a subject matched once or twice still runs it.
  cargo build --locked --release -p cg-pcre2-capi --features bt-eager
  sh scripts/link-so.sh release
  build=$(mktemp -d)
  trap 'rm -rf "$build"' EXIT
  # cg-pcre2 side: exactly the testdata mode's build, all three widths.
  mkdir "$build/p3" "$build/ref"
  build_pcre2test "$build/p3" "$bin/pcre2test-cg-pcre2"
  # Reference side: unpatched, with Wolfi's pcre2.h, against Wolfi's
  # libraries, all three widths (build_pcre2test_ref, ci/lib.sh).
  build_pcre2test_ref "$build/ref" "$bin/pcre2test-ref"
fi
p3bin=$bin/pcre2test-cg-pcre2
refbin=$bin/pcre2test-ref

# The environment of each side: one word for env(1), or none.
refenv=${CG_PCRE2_DIFF_REF_LIBPATH:+LD_LIBRARY_PATH=$CG_PCRE2_DIFF_REF_LIBPATH}
p3env="LD_LIBRARY_PATH=$lib"

# --------------------------------------------------------- library check
# At each width run: the first line of `pcre2test -<bits> -C` is that
# width's pcre2_config(PCRE2_CONFIG_VERSION), which names cg-pcre2 (design
# 3.2) on the cg-pcre2 side only.
for bits in $widths; do
  p3version=$(env "$p3env" "$p3bin" -"$bits" -C 2>&1 | sed -n 1p) || true
  refversion=$(env ${refenv:+"$refenv"} "$refbin" -"$bits" -C 2>&1 | sed -n 1p) || true
  echo "cg-pcre2 side pcre2test -$bits -C: $p3version"
  echo "reference pcre2test -$bits -C: $refversion"
  case $p3version in
    *"(cg)"*) ;;
    *) echo "FAIL: the cg-pcre2 side's pcre2test did not load cg-pcre2's libpcre2-$bits.so.0"; exit 1 ;;
  esac
  case $refversion in
    *"(cg)"*)
      echo "FAIL: the reference pcre2test loaded cg-pcre2's library, not Wolfi's libpcre2-$bits (both sides would run cg-pcre2)"
      exit 1 ;;
    "") echo "FAIL: the reference pcre2test did not run at $bits bits"; exit 1 ;;
  esac
  if [ "$jit" = yes ]; then
    rc=0; env ${refenv:+"$refenv"} "$refbin" -"$bits" -C jit >/dev/null 2>&1 || rc=$?
    if [ "$rc" != 1 ]; then
      echo "FAIL: --jit: the reference libpcre2-$bits has no JIT"; exit 1
    fi
  fi
done

# --------------------------------------------------------------- self-test
# expect_fail WHAT PATTERN CMD...: CMD must exit non-zero and print PATTERN.
selftest_fail=no
expect_fail() {
  what=$1 pattern=$2
  shift 2
  rc=0
  "$@" >"$work/selftest.log" 2>&1 || rc=$?
  if [ "$rc" != 0 ] && grep -q -- "$pattern" "$work/selftest.log"; then
    echo "  selftest: $what: fails as it should"
  else
    echo "FAIL: selftest: $what: exit $rc, no '$pattern' in its output:"
    sed 's/^/    /' "$work/selftest.log" | tail -20
    selftest_fail=yes
  fi
}
selftest() {
  st=$work/selftest
  mkdir -p "$st"
  printf '%s\n' '/abc/' '    abc' '    xyz' '' '/(a)(b)?/I' '    ab' '' >"$st/testinput-selftest"
  : >"$st/empty.txt"
  # nested NAME [VAR=VALUE...] CMD...: CMD with the builds reused, its own
  # work directory and an empty ratchet.
  nested() {
    n=$1
    shift
    env CG_PCRE2_DIFF_NO_SELFTEST=1 CG_PCRE2_DIFF_BIN="$bin" CG_PCRE2_DIFF_WORK="$st/run-$n" \
      CG_PCRE2_DIFF_LIST="$st/empty.txt" "$@"
  }
  # The baseline agrees, so the failures below come from what they change.
  if nested a sh "$self" -8 -16 "$st/testinput-selftest" >"$work/selftest.log" 2>&1; then
    echo "  selftest: a small input agrees on both sides at 8 and 16 bits"
  else
    echo "FAIL: selftest: a small input does not agree on both sides:"
    sed 's/^/    /' "$work/selftest.log" | tail -20
    selftest_fail=yes
  fi
  printf '%s\n' '{ sub(/^ 0: abc$/, " 0: planted"); print }' >"$st/plant.awk"
  # At 8 bits and at one wide width; the wide key carries the width.
  for sb in 8 16; do
    sk=testinput-selftest
    [ "$sb" = 8 ] || sk=$sk-$sb
    expect_fail "both builds resolve cg-pcre2's library ($sb-bit)" "loaded cg-pcre2's library" \
      nested "b$sb" CG_PCRE2_DIFF_REF_LIBPATH="$lib" sh "$self" -"$sb" "$st/testinput-selftest"
    expect_fail "a planted change on the cg-pcre2 side ($sb-bit)" "$sk:1 differs" \
      nested "c$sb" CG_PCRE2_DIFF_FILTER="$st/plant.awk" sh "$self" -"$sb" "$st/testinput-selftest"
    if grep -q '^+ 0: planted$' "$st/run-c$sb/report.txt" 2>/dev/null; then
      echo "  selftest: the planted change is in report.txt ($sb-bit)"
    else
      echo "FAIL: selftest: the planted change is not in report.txt ($sb-bit)"
      selftest_fail=yes
    fi
  done
  echo 'testinput-selftest:1' >"$st/noreason.txt"
  expect_fail "a ratchet line without a reason" "no reason" \
    env CG_PCRE2_DIFF_LIST="$st/noreason.txt" sh "$self" lint
  echo 'testinput-selftest:1 looks harmless' >"$st/noref.txt"
  expect_fail "a ratchet line without ABI-nnn or #n" "does not start with ABI-nnn or #n" \
    env CG_PCRE2_DIFF_LIST="$st/noref.txt" sh "$self" lint
  echo 'testinput-selftest:1 ABI-999: no such entry' >"$st/noabi.txt"
  expect_fail "a ratchet line citing an inactive ABI entry" "not an active entry" \
    env CG_PCRE2_DIFF_LIST="$st/noabi.txt" sh "$self" lint
  # #33 is a closed MVP issue (the JIT emulation).
  echo 'testinput-selftest:1 #33: closed' >"$st/closed.txt"
  if gh_ok; then
    expect_fail "a ratchet line citing a closed issue" "#33 is closed" \
      env CG_PCRE2_DIFF_LIST="$st/closed.txt" sh "$self" lint
  else
    env CG_PCRE2_DIFF_LIST="$st/closed.txt" sh "$self" lint >"$work/selftest.log" 2>&1 || true
    if grep -q '^SKIP: gh is not available' "$work/selftest.log"; then
      echo "  selftest: a ratchet line citing a closed issue: SKIP (no gh; format checked only)"
    else
      echo "FAIL: selftest: no SKIP for the issue check without gh"
      selftest_fail=yes
    fi
  fi
  [ "$selftest_fail" = no ] || exit 1
  echo "PASS: selftest"
}

if [ "$mode" = selftest ]; then
  selftest
  exit 0
fi
if [ "${CG_PCRE2_DIFF_NO_SELFTEST:-}" != 1 ]; then
  selftest
fi

# ------------------------------------------------------------------- run
mkdir -p "$work/run-reference" "$work/run-cg-pcre2"
cp "$data/testbtables" "$work/run-reference/"
cp "$data/testbtables" "$work/run-cg-pcre2/"
: >"$work/results"
: >"$work/ran"
: >"$work/report.txt"
appendix=no
no_linear=no
# The width being run: bits (8, 16 or 32) and wsfx, the suffix its keys
# carry (empty at 8 bits, -16 or -32), as in ci/conformance.sh.
bits=8
wsfx=

# side SIDE OPT INPUT OUT: run one side's pcre2test at $bits bits on INPUT with options
# OPT, writing OUT.raw, OUT.stderr and the normalized OUT.norm.
side() {
  s=$1 o=$2 i=$3 so=$4
  if [ "$s" = cg-pcre2 ]; then
    b=$p3bin e=$p3env nl=
    [ "$no_linear" = yes ] && nl=CG_PCRE2_NO_LINEAR=1
  else
    b=$refbin e=$refenv nl=
  fi
  rc=0
  # shellcheck disable=SC2086 # $o is zero or more one-word options
  (cd "$work/run-$s" && timeout 600 env ${e:+"$e"} ${nl:+"$nl"} "$b" -q -"$bits" $o "$i" "$so.raw") \
    >/dev/null 2>"$so.stderr" || rc=$?
  touch "$so.raw"
  if [ "$rc" = 0 ] && [ "$appendix" = yes ]; then
    # RunTest appends the -error listing to test 2's output.
    (cd "$work/run-$s" && env ${e:+"$e"} "$b" -q -"$bits" -error -80,-62,-2,-1,0,100,101,191,300) \
      >>"$so.raw" 2>>"$so.stderr" || rc=$?
  fi
  [ "$rc" = 0 ] || echo "  note: the $s side's pcre2test exited $rc on $name"
  awk -v diff=1 -f "$up/normalize.awk" "$so.raw" >"$so.norm"
  if [ "$s" = cg-pcre2 ] && [ -n "$filter" ]; then
    awk -f "$filter" "$so.norm" >"$so.norm2"
    mv "$so.norm2" "$so.norm"
  fi
}

# compare FILE INPUT OPT SUFFIX: run INPUT on both sides with pcre2test
# options OPT and compare per block; the block keys are FILE:<line>SUFFIX,
# where FILE already carries the width (wsfx).
# Appends "PASS|FAIL key" lines to $work/results and the differing blocks
# to report.txt.
compare() {
  file=$1 input=$2 opt=$3 suffix=$4
  name=$file${opt:+ ($opt)}
  out=$work/out/$file${suffix:+-jit}
  side reference "$opt" "$input" "$out.ref"
  side cg-pcre2 "$opt" "$input" "$out.cg-pcre2"
  awk -v prefix="$file" -v suffix="$suffix" -f "$up/blocks.awk" \
    "$input" "$out.ref.norm" "$out.cg-pcre2.norm" >"$out.res"
  awk -v prefix="$file" -v suffix="$suffix" -v report=1 \
    -v wlabel="reference (Wolfi libpcre2-$bits)" -v alabel="cg-pcre2" -f "$up/blocks.awk" \
    "$input" "$out.ref.norm" "$out.cg-pcre2.norm" >>"$work/report.txt"
  cat "$out.res" >>"$work/results"
  echo "$file$suffix" >>"$work/ran"
  total=$(wc -l <"$out.res" | tr -d ' ')
  pass=$(grep -c '^PASS ' "$out.res" || true)
  echo "$name${suffix:+ [$suffix]}: $pass/$total blocks agree"
}

# run_test N [OPT [SUFFIX]]: testinputN as the testdata mode runs it.
run_test() {
  n=$1
  input=$data/testinput$n
  [ "$n" = 3 ] && input=$locale_input
  file=testinput$n$wsfx
  [ "${2:-}" = -dfa ] && file=testinput$n$wsfx-dfa
  [ "$n" = 2 ] && appendix=yes
  [ "$n" = 15 ] && no_linear=yes
  compare "$file" "$input" "${2:-}" "${3:-}"
  appendix=no no_linear=no
}

probe() { rc=0; env "$p3env" "$p3bin" -C "$1" >/dev/null 2>&1 || rc=$?; echo "$rc"; }
utf=$(probe unicode)
bsc=$(probe backslash-C)

# locale_for_width: test 3 needs a French locale, as in the testdata mode;
# sets locale_input (empty when none can be set at $bits bits).
locale_for_width() {
  locale_input=
  for loc in fr_FR french fr fr_CA; do
    if echo "/a/locale=$loc" | env "$p3env" "$p3bin" -q -"$bits" 2>/dev/null | grep -q "Failed to set locale"; then
      continue
    fi
    if [ "$loc" = fr_FR ]; then
      locale_input=$data/testinput3
    else
      sed "s/fr_FR/$loc/" "$data/testinput3" >"$work/testinput3"
      locale_input=$work/testinput3
    fi
    break
  done
}

# testdata_pass [-jit]: the testdata mode's inputs and flags at $bits bits
# (ci/conformance.sh run_width), plain or with -jit: 9, 10, 18 and 19 at 8
# bits only, 11, 12 and 13 at 16 and 32 bits only. The -jit pass leaves
# out testinput15 (RunTest keeps it off JIT) and the -dfa run, and adds
# testinput17, which turns JIT on itself (#pattern jitverify).
testdata_pass() {
  j=${1:-}
  sfx=${j:+:jit}
  run_test 1 "$j" "$sfx"
  run_test 2 "$j" "$sfx"
  if [ -n "$locale_input" ]; then run_test 3 "$j" "$sfx"; fi
  if [ "$utf" = 1 ]; then run_test 4 "$j" "$sfx"; run_test 5 "$j" "$sfx"; fi
  run_test 6 "$j" "$sfx"
  if [ "$utf" = 1 ]; then run_test 7 "$j" "$sfx"; fi
  if [ "$bits" = 8 ]; then
    run_test 9 "$j" "$sfx"
    if [ "$utf" = 1 ]; then run_test 10 "$j" "$sfx"; fi
  else
    run_test 11 "$j" "$sfx"
    if [ "$utf" = 1 ]; then run_test 12 "$j" "$sfx"; fi
    run_test 13 "$j" "$sfx"
  fi
  if [ "$utf" = 1 ]; then run_test 14 "$j" "$sfx"; fi
  if [ -z "$j" ]; then run_test 15; else run_test 17 "" :jit; fi
  if [ "$bits" = 8 ]; then
    run_test 18 "$j" "$sfx"
    if [ "$utf" = 1 ]; then run_test 19 "$j" "$sfx"; fi
  fi
  run_test 20 "$j" "$sfx"
  if [ "$bsc" = 1 ]; then
    run_test 21 "$j" "$sfx"
    if [ -z "$j" ]; then run_test 21 -dfa; fi
    if [ "$utf" = 1 ]; then run_test 22 "$j" "$sfx"; fi
  else
    run_test 23 "$j" "$sfx"
  fi
  run_test 24 "$j" "$sfx"
  if [ "$utf" = 1 ]; then
    run_test 25 "$j" "$sfx"; run_test 26 "$j" "$sfx"; run_test 27 "$j" "$sfx"
  fi
}

# corpora_pass [-jit]: every target/corpora/testinput-* file (#202).
corpora_pass() {
  j=${1:-}
  if [ ! -d "$corpora" ]; then
    echo "SKIP corpora: no $corpora (ci/corpora.sh writes it, #202)"
    return 0
  fi
  found=no
  for f in "$corpora"/testinput-*; do
    [ -f "$f" ] || continue
    found=yes
    compare "$(basename "$f")$wsfx" "$f" "$j" "${j:+:jit}"
  done
  [ "$found" = yes ] || echo "SKIP corpora: no testinput-* file in $corpora"
}

for f in "$@"; do
  case $f in /*) ;; *) f=$root/$f ;; esac
  if [ ! -f "$f" ]; then echo "FAIL: no such input: $f"; exit 1; fi
done
# The widths one after the other, each with its per-file summary and total.
for bits in $widths; do
  wsfx=-$bits
  [ "$bits" = 8 ] && wsfx=
  echo "---- $bits-bit library ----"
  mark=$(wc -l <"$work/results" | tr -d ' ')
  if [ $# -gt 0 ]; then
    for f in "$@"; do
      case $f in /*) ;; *) f=$root/$f ;; esac
      compare "$(basename "$f")$wsfx" "$f" "" ""
      if [ "$jit" = yes ]; then compare "$(basename "$f")$wsfx" "$f" -jit :jit; fi
    done
  else
    locale_for_width
    [ -n "$locale_input" ] || echo "SKIP testinput3$wsfx: no fr_FR, french, fr or fr_CA locale (as in the testdata mode)"
    testdata_pass
    corpora_pass
    if [ "$jit" = yes ]; then
      testdata_pass -jit
      corpora_pass -jit
    fi
  fi
  wtotal=$(($(wc -l <"$work/results" | tr -d ' ') - mark))
  wfail=$(tail -n +$((mark + 1)) "$work/results" | grep -c '^FAIL ' || true)
  echo "total ($bits-bit): $((wtotal - wfail))/$wtotal blocks agree"
  echo
done

# ---------------------------------------------------------------- ratchet
grep '^FAIL ' "$work/results" | sed 's/^FAIL //' >"$work/failures" || true
total=$(wc -l <"$work/results" | tr -d ' ')
nfail=$(wc -l <"$work/failures" | tr -d ' ')
case $widths in
  *" "*) echo "total ($(echo "$widths" | tr ' ' /)-bit): $((total - nfail))/$total blocks agree" ;;
esac

# A listed key is in scope when its file and pass ran: <file> or <file>:jit.
scope='function scope(k,    f) {
         f = k; sub(/:[0-9]+(:jit)?$/, "", f)
         return f ((k ~ /:jit$/)? ":jit" : "")
       }'

if [ "$update" = yes ]; then
  # Keep comments, blank lines, out-of-scope lines and listed blocks that
  # still differ.
  awk -v ranf="$work/ran" -v resf="$work/results" "$scope"'
       FILENAME == ranf { ran[$0] = 1; next }
       FILENAME == resf { if ($1 == "FAIL") failing[$2] = 1; next }
       /^#/ || /^$/ || ($1 in failing) || !(scope($1) in ran) { print }' \
    "$work/ran" "$work/results" "$list" >"$work/differential.new"
  cp "$work/differential.new" "$list"
  echo "updated $list"
fi

grep -v '^#' "$list" | sed '/^$/d' >"$work/listed" || true
awk -v ranf="$work/ran" -v listf="$work/listed" "$scope"'
     FILENAME == ranf { ran[$0] = 1; next }
     FILENAME == listf { if (scope($1) in ran) listed[$1] = 1; next }
     $1 == "FAIL" && !($2 in listed) { print $2 > new }
     $1 == "PASS" && ($2 in listed) { print $2 > fixed }
     { seen[$2] = 1 }
     END { for (k in listed) if (!(k in seen)) print k > stale }' \
  new="$work/new" fixed="$work/fixed" stale="$work/stale" \
  "$work/ran" "$work/listed" "$work/results"
touch "$work/new" "$work/fixed" "$work/stale"
lint_list "$list" "$work/unexplained"

bad=no
rel=${list#"$root"/}
jitflag=
[ "$widths" = "8 16 32" ] || jitflag=" -$(echo "$widths" | sed 's/ / -/g')"
[ "$jit" = no ] || jitflag="$jitflag --jit"
head -50 "$work/fixed" | sed "s|^|FAIL: listed in $rel but agrees: |"
head -50 "$work/stale" | sed "s|^|FAIL: listed in $rel but not a block of this run: |"
sed 's/^/FAIL: unexplained difference: /' "$work/unexplained"
nfixed=$(wc -l <"$work/fixed" | tr -d ' ')
nstale=$(wc -l <"$work/stale" | tr -d ' ')
if [ "$nfixed" != 0 ] || [ "$nstale" != 0 ]; then
  echo "FAIL: $nfixed listed blocks agree and $nstale are stale;" \
    "run ci/conformance.sh differential$jitflag --update to drop them from $rel"
  bad=yes
fi
[ -s "$work/unexplained" ] && bad=yes

if [ -s "$work/new" ]; then
  nnew=$(wc -l <"$work/new" | tr -d ' ')
  shown=0
  while read -r k; do
    shown=$((shown + 1))
    if [ "$shown" -gt 50 ]; then
      echo "FAIL: ... and $((nnew - 50)) more (target/conformance-diff/new)"
      break
    fi
    echo "FAIL: $k differs and is not in $rel"
    if [ "$shown" -le 5 ]; then
      awk -v k="$k" '$1 == "===" { on = ($2 == k) } on' "$work/report.txt" |
        sed 's/^/    /' | head -40
    fi
  done <"$work/new"
  echo "FAIL: $nnew differing blocks are not in $rel (target/conformance-diff/report.txt has each one)"
  bad=yes
fi
[ "$bad" = no ] || exit 1
echo "PASS: the differing blocks are exactly the $(awk -v ranf="$work/ran" "$scope"'
  FILENAME == ranf { ran[$0] = 1; next } scope($1) in ran' "$work/ran" "$work/listed" |
  wc -l | tr -d ' ') listed ones in scope, each with its reason (report: target/conformance-diff/report.txt)"
