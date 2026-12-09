#!/bin/sh
# tests/consumers/tig/run.sh: tig's test suite on cg-pcre2's POSIX wrapper
# (README.md). tig is the Wolfi consumer of libpcre2-posix.so.3 with a test
# suite: built with PCRE2 (configure finds pcre2posix.h), it compiles its
# searches (`/`, `?`, find-next, ignore-case) and its `color "..."` line
# rules with regcomp, and matches and highlights with regexec, through
# libpcre2-posix.so.3, which needs libpcre2-8.so.0.
#
# Builds the tig release Wolfi ships against Wolfi's pcre2-dev (configure
# as Wolfi's tig.yaml), proves the built tig loads both libraries from
# $CG_PCRE2_LIB, then runs tig's whole test suite (`make test`, under
# script(1): its harness needs a terminal) with LD_LIBRARY_PATH=$CG_PCRE2_LIB
# and appends each test with a failed assertion, or with no result, to
# $CG_PCRE2_FAILURES by its path under test/ (main/search-test, ...).
# count.c, preloaded, counts tig's calls into the POSIX wrapper, and the
# run fails if the suite made no regcomp or regexec call.
#
# CG_PCRE2_BASELINE=1 runs the same tests on the system libpcre2-posix and
# libpcre2-8 instead and exits 77 (SKIP) with the failures in the log: how
# expected-failures.txt shows a test fails with the real libpcre2 too.
set -eu

version=2.6.1
sha256=5adeabdcd93aa0423d618da8b878b53482bef6e0e9e1fe224acc0f18031fe91e
here=$CG_PCRE2_ROOT/tests/consumers/tig
jobs=$(nproc 2> /dev/null || echo 4)

if [ "${CG_PCRE2_BASELINE:-}" = 1 ]; then
  lib=
  echo "BASELINE: the system libpcre2-posix and libpcre2-8, not cg-pcre2's"
else
  lib=$CG_PCRE2_LIB
fi

tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://github.com/jonas/tig/releases/download/tig-$version/tig-$version.tar.gz" \
  "$sha256")
tar -xzf "$tarball"
cd "tig-$version"

# Wolfi's tig.yaml: autoconf/configure (--prefix=/usr and the usual
# directories), then make. No install: the tests run src/tig.
echo "configure tig $version"
./configure --prefix=/usr --sysconfdir=/etc > "$CG_PCRE2_WORK/configure.log" 2>&1 ||
  { tail -n 40 "$CG_PCRE2_WORK/configure.log"; echo "run.sh: configure failed" >&2; exit 1; }
grep -q '^#define HAVE_PCRE2 1' config.h ||
  { echo "run.sh: tig configured without PCRE2 support" >&2; exit 1; }
echo "build tig $version (-j$jobs)"
start=$(date +%s)
make -j"$jobs" all test/tools/test-graph > "$CG_PCRE2_WORK/build.log" 2>&1 ||
  { tail -n 40 "$CG_PCRE2_WORK/build.log"; echo "run.sh: build failed" >&2; exit 1; }
echo "built in $(($(date +%s) - start))s"
tig=$PWD/src/tig
for l in libpcre2-posix.so.3 libpcre2-8.so.0; do
  readelf -d "$tig" | grep -qF "Shared library: [$l]" ||
    { echo "run.sh: $tig is not linked against $l" >&2; exit 1; }
done
# pcre2posix.h renames regcomp and friends; tig must import those names.
readelf --dyn-syms -W "$tig" | awk '$7 == "UND" { sub(/@.*/, "", $8); print $8 }' > imports.txt
for f in pcre2_regcomp pcre2_regexec pcre2_regerror pcre2_regfree; do
  grep -qx "$f" imports.txt || { echo "run.sh: $tig does not import $f" >&2; exit 1; }
done
cc -shared -fPIC -O2 -o "$CG_PCRE2_WORK/count.so" "$here/count.c"

# The proof the harness requires: tig initializes both of cg-pcre2's
# libraries. tig --version names the PCRE2 it runs on, which says (cg-pcre2.
if [ -n "$lib" ]; then
  sh "$CG_PCRE2_HARNESS" loaded --lib libpcre2-posix.so.3 --lib libpcre2-8.so.0 \
    "$tig" --version
  LD_LIBRARY_PATH=$lib "$tig" --version > "$CG_PCRE2_WORK/version.txt"
  grep -F 'PCRE2' "$CG_PCRE2_WORK/version.txt"
  grep -q '(cg)' "$CG_PCRE2_WORK/version.txt" ||
    { echo "run.sh: tig --version does not name cg-pcre2" >&2; exit 1; }

  # Negative: with cg-pcre2's libpcre2-posix taken out of a copy of the swap
  # directory, the loader falls back to the system's, and `loaded` must
  # fail on it. A scratch CG_PCRE2_WORK keeps a wrong pass from counting as
  # the proof above.
  neg=$CG_PCRE2_WORK/no-posix
  mkdir -p "$neg/lib" "$neg/work"
  cp -P "$lib"/libpcre2-*.so* "$neg/lib/"
  rm -f "$neg/lib"/libpcre2-posix.so*
  if CG_PCRE2_LIB=$neg/lib CG_PCRE2_WORK=$neg/work \
    sh "$CG_PCRE2_HARNESS" loaded --lib libpcre2-posix.so.3 --lib libpcre2-8.so.0 \
    "$tig" --version > "$neg/log" 2>&1; then
    cat "$neg/log"
    echo "run.sh: loaded passed without cg-pcre2's libpcre2-posix.so.3" >&2
    exit 1
  fi
  grep -q "not cg-pcre2's libpcre2-posix.so.3" "$neg/log" ||
    { cat "$neg/log"; echo "run.sh: loaded failed for another reason" >&2; exit 1; }
  echo "negative: without cg-pcre2's libpcre2-posix, $(cat "$neg/log")"
fi

# tig's whole test suite. Its harness (test/tools/libtest.sh) reads the
# terminal's settings from /dev/tty, so it runs under script(1), which
# gives it a pseudo-terminal. Each test sets HOME, LANG and the rest
# itself; LD_LIBRARY_PATH and LD_PRELOAD reach tig through make.
echo "== tig tests (make test)"
counts=$CG_PCRE2_WORK/counts
: > "$counts"
start=$(date +%s)
rc=0
LD_LIBRARY_PATH=$lib LD_PRELOAD=$CG_PCRE2_WORK/count.so \
  script -qec "make -k test V=1" /dev/null > "$CG_PCRE2_WORK/test.log" 2>&1 < /dev/null 8>> "$counts" || rc=$?
echo "make test: exit $rc in $(($(date +%s) - start))s"
tr -d '\r' < "$CG_PCRE2_WORK/test.log" | grep -E '^(Passed|Failed) [0-9]+ (assertions|of)' | sed 's/^/  /' || true

# Every test's result: test/tmp/<path>/.test-result holds its [OK] and
# [FAIL] lines, .test-skipped its skip reasons.
results=$CG_PCRE2_WORK/results
: > "$results"
for t in $(find test -type f -name '*-test' | sed 's#^test/##' | sort); do
  d=test/tmp/$t
  if [ -f "$d/.test-skipped" ] && [ ! -f "$d/.test-result" ]; then
    echo "SKIP $t" >> "$results"
  elif [ ! -f "$d/.test-result" ]; then
    echo "NORESULT $t" >> "$results"
  elif grep -q '^ *\[FAIL\]' "$d/.test-result"; then
    echo "FAIL $t" >> "$results"
  else
    echo "PASS $t" >> "$results"
  fi
done
total=$(wc -l < "$results" | tr -d ' ')
pass=$(grep -c '^PASS ' "$results" || true)
echo "tests: $total, $pass passed, $(grep -c '^FAIL ' "$results" || true) failed," \
  "$(grep -c '^NORESULT ' "$results" || true) without a result, $(grep -c '^SKIP ' "$results" || true) skipped"
[ "$pass" -gt 100 ] ||
  { tr -d '\r' < "$CG_PCRE2_WORK/test.log" | tail -n 40; echo "run.sh: only $pass tests passed" >&2; exit 1; }
echo "skipped: $(awk '$1 == "SKIP" { print $2 }' "$results" | paste -sd ' ' -)"

# sum FILE: the four call counts in count.c's FILE, summed.
sum() {
  awk '{ c += $2; e += $4; r += $6; f += $8 } END { print c + 0, e + 0, r + 0, f + 0 }' "$1"
}

# The suite must reach the POSIX wrapper.
sum "$counts" > "$CG_PCRE2_WORK/counts.sum"
read -r ncomp nexec nerr nfree < "$CG_PCRE2_WORK/counts.sum"
echo "POSIX wrapper calls over $(wc -l < "$counts" | tr -d ' ') tig processes:" \
  "regcomp $ncomp, regexec $nexec, regerror $nerr, regfree $nfree"
[ "$ncomp" -gt 0 ] && [ "$nexec" -gt 0 ] ||
  { echo "run.sh: the test suite made no regcomp or regexec call" >&2; exit 1; }

awk '$1 == "FAIL" || $1 == "NORESULT"' "$results" | while read -r r t; do
  echo "not ok $t ($r)"
  if [ -f "test/tmp/$t/.test-result" ]; then
    grep '^ *\[FAIL\]' "test/tmp/$t/.test-result" | head -n 20 | sed 's/^/  /'
  fi
  echo "$t" >> "$CG_PCRE2_FAILURES"
done

if [ -z "$lib" ]; then
  echo "BASELINE failures: $(sort -u "$CG_PCRE2_FAILURES" | paste -sd ' ' -)"
  echo "SKIP baseline run on the system libpcre2-posix (failures above)"
  exit 77
fi

# The differential (regex-test, cases.txt): searches with valid and
# invalid patterns, ignore-case, and tigrc color rules, once on the system
# libraries and once on cg-pcre2's. tig's suite never calls regerror and
# compiles few patterns; this covers the rest. Failing ids: regex:<case>
# (a search selected another commit), regex:colors (log.view's line
# types, or the color rule warnings on stderr, differ), regex:regerror
# (regerror's messages differ).
echo "== differential: regex-test on the system libraries and on cg-pcre2"
mkdir -p test/cg-pcre2
cp "$here/regex-test" test/cg-pcre2/regex-test
# regex_test NAME LIB: run regex-test with LIB (empty: the system's), its
# outputs into $CG_PCRE2_WORK/regex-NAME/, its regerror messages into
# regerror-NAME.txt and its call counts into counts-NAME.
regex_test() {
  rm -rf test/tmp/cg-pcre2/regex-test "$CG_PCRE2_WORK/regex-$1"
  : > "$CG_PCRE2_WORK/regerror-$1.txt"
  : > "$CG_PCRE2_WORK/counts-$1"
  PATH=$PWD/test/tools:$PWD/src:$PATH LD_LIBRARY_PATH=$2 \
    LD_PRELOAD=$CG_PCRE2_WORK/count.so TIG_REGEX_CASES=$here/cases.txt \
    script -qec "sh test/cg-pcre2/regex-test" /dev/null > "$CG_PCRE2_WORK/regex-$1.log" 2>&1 < /dev/null \
    8>> "$CG_PCRE2_WORK/counts-$1" 9>> "$CG_PCRE2_WORK/regerror-$1.txt" || true
  cp -R test/tmp/cg-pcre2/regex-test "$CG_PCRE2_WORK/regex-$1"
  echo "  $1: POSIX wrapper calls (regcomp, regexec, regerror, regfree): $(sum "$CG_PCRE2_WORK/counts-$1")"
}
regex_test system ""
regex_test cg-pcre2 "$lib"
sys=$CG_PCRE2_WORK/regex-system
p3=$CG_PCRE2_WORK/regex-cg-pcre2

# The reference must be sound: every case left both views, the literal
# search moved off the first commit, and each invalid pattern got a
# message.
ids=$(awk -F '\t' '$1 != "" && $1 !~ /^#/ { print $1 }' "$here/cases.txt")
for id in $ids; do
  [ -s "$sys/$id.view" ] && [ -s "$sys/$id.next.view" ] ||
    { tr -d '\r' < "$CG_PCRE2_WORK/regex-system.log" | tail -n 20; echo "run.sh: regex-test left no $id.view on the system libraries" >&2; exit 1; }
done
if grep -q '^Position: .* lineno=0$' "$sys/literal.view"; then
  echo "run.sh: the literal search did not move on the system libraries" >&2
  exit 1
fi
[ -s "$sys/log.view" ] || { echo "run.sh: regex-test left no log.view" >&2; exit 1; }
ninvalid=$(sed -n '/^# Invalid patterns/,$p' "$here/cases.txt" | grep -vc '^#' || true)
nerrors=$(grep -c '^regerror ' "$CG_PCRE2_WORK/regerror-system.txt" || true)
# An invalid search fails twice (the search, then find-next compiles it
# again), and the two invalid color rules fail each time tig starts.
want=$((2 * ninvalid + 4))
[ "$nerrors" -eq "$want" ] ||
  { cat "$CG_PCRE2_WORK/regerror-system.txt"; echo "run.sh: $nerrors regerror messages on the system libraries, want $want" >&2; exit 1; }

ndiff=0
for id in $ids; do
  same=y
  for v in "$id.view" "$id.next.view"; do
    cmp -s "$sys/$v" "$p3/$v" || same=
  done
  pos=$(sed -n 's/^Position: .*lineno=//p' "$sys/$id.view" "$sys/$id.next.view" | paste -sd ' ' -)
  if [ -n "$same" ]; then
    echo "ok regex:$id (selected lines $pos)"
  else
    ndiff=$((ndiff + 1))
    echo "not ok regex:$id: system selected lines $pos, cg-pcre2" \
      "$(sed -n 's/^Position: .*lineno=//p' "$p3/$id.view" "$p3/$id.next.view" 2> /dev/null | paste -sd ' ' -)"
    echo "regex:$id" >> "$CG_PCRE2_FAILURES"
  fi
done
if cmp -s "$sys/log.view" "$p3/log.view" && cmp -s "$sys/colors.stderr" "$p3/colors.stderr"; then
  echo "ok regex:colors ($(grep -c 'type=' "$sys/log.view") log lines typed alike, warnings alike)"
else
  ndiff=$((ndiff + 1))
  echo "not ok regex:colors"
  diff "$sys/colors.stderr" "$p3/colors.stderr" | head -n 10 | sed 's/^/    /' || true
  diff "$sys/log.view" "$p3/log.view" | head -n 20 | sed 's/^/    /' || true
  echo "regex:colors" >> "$CG_PCRE2_FAILURES"
fi
if cmp -s "$CG_PCRE2_WORK/regerror-system.txt" "$CG_PCRE2_WORK/regerror-cg-pcre2.txt"; then
  echo "ok regex:regerror ($nerrors messages alike)"
else
  ndiff=$((ndiff + 1))
  echo "not ok regex:regerror"
  diff "$CG_PCRE2_WORK/regerror-system.txt" "$CG_PCRE2_WORK/regerror-cg-pcre2.txt" | sed 's/^/    /' || true
  echo "regex:regerror" >> "$CG_PCRE2_FAILURES"
fi
echo "differential: $(echo "$ids" | wc -l | tr -d ' ') searches, colors and regerror; $ndiff differ"
