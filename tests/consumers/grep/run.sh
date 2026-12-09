#!/bin/sh
# tests/consumers/grep/run.sh: GNU grep's test suite on cg-pcre2 (README.md).
# Builds the grep release Wolfi ships against Wolfi's pcre2-dev (configure
# as Wolfi's grep.yaml), proves the built grep loads cg-pcre2's
# libpcre2-8.so.0, then runs grep's whole tests/ suite with
# LD_LIBRARY_PATH=$CG_PCRE2_LIB and appends each test that FAILs, ERRORs or
# XPASSes to $CG_PCRE2_FAILURES by its name (pcre-utf8, ...), with the
# answer it wanted and the one it got when its log shows them (pair).
#
# CG_PCRE2_BASELINE=1 runs the same tests on the system libpcre2-8 instead and
# exits 77 (SKIP) with the failures in the log: how expected-failures.txt
# shows a test fails with the real libpcre2 too.
set -eu

version=3.12
# The .tar.gz (gzip is everywhere, xz is not). Its tar is byte-identical
# to grep-3.12.tar.xz, whose SHA-512 matches Alpine's APKBUILD.
sha256=badda546dfc4b9d97e992e2c35f3b5c7f20522ffcbe2f01ba1e9cdcbe7644cdc
jobs=$(nproc 2> /dev/null || echo 4)

if [ "${CG_PCRE2_BASELINE:-}" = 1 ]; then
  lib=
  echo "BASELINE: the system libpcre2-8, not cg-pcre2's"
else
  lib=$CG_PCRE2_LIB
fi

# euc-mb checks that grep -P refuses a multibyte locale that is not UTF-8
# (ja_JP.EUC-JP). localedef writes the system locale archive: root.
have_locale() { locale -a 2> /dev/null | grep -qix "$1"; }
have_locale ja_JP.eucjp || localedef -i ja_JP -f EUC-JP ja_JP.EUC-JP ||
  { echo "run.sh: no ja_JP.EUC-JP locale (localedef needs root)" >&2; exit 1; }

tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://ftp.gnu.org/gnu/grep/grep-$version.tar.gz" "$sha256")
tar -xzf "$tarball"
cd "grep-$version"

echo "configure grep $version"
./configure --prefix=/usr --datadir=/usr/share > "$CG_PCRE2_WORK/configure.log" 2>&1 ||
  { tail -n 40 "$CG_PCRE2_WORK/configure.log"; echo "run.sh: configure failed" >&2; exit 1; }
grep -q '^#define HAVE_LIBPCRE 1' config.h ||
  { echo "run.sh: grep configured without PCRE2 support" >&2; exit 1; }
echo "build grep $version (-j$jobs)"
start=$(date +%s)
make -j"$jobs" > "$CG_PCRE2_WORK/build.log" 2>&1 ||
  { tail -n 40 "$CG_PCRE2_WORK/build.log"; echo "run.sh: build failed" >&2; exit 1; }
echo "built in $(($(date +%s) - start))s"
grep=$PWD/src/grep
readelf -d "$grep" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  { echo "run.sh: $grep is not linked against libpcre2-8.so.0" >&2; exit 1; }

# The proof the harness requires: grep -P initializes cg-pcre2's library.
# grep --version names the PCRE2 it runs on, which says (cg).
if [ -n "$lib" ]; then
  sh "$CG_PCRE2_HARNESS" loaded "$grep" -P 'HAVE_LIBPCRE\s' config.h
  LD_LIBRARY_PATH=$lib "$grep" --version > "$CG_PCRE2_WORK/version.txt"
  grep -F 'PCRE2' "$CG_PCRE2_WORK/version.txt"
  grep -q '(cg)' "$CG_PCRE2_WORK/version.txt" ||
    { echo "run.sh: grep --version does not name cg-pcre2" >&2; exit 1; }
fi

# The whole tests/ suite (gnulib's own tests are left out: no PCRE).
# Parallel, as automake's harness allows; every test runs the grep under
# test with LD_LIBRARY_PATH reaching it through make's environment.
echo "== grep tests/ (make check -j$jobs)"
start=$(date +%s)
rc=0
LD_LIBRARY_PATH=$lib make -C tests -j"$jobs" check > "$CG_PCRE2_WORK/check.log" 2>&1 || rc=$?
echo "make check: exit $rc in $(($(date +%s) - start))s"
sed -n '/^# TOTAL/,/^# ERROR/p' "$CG_PCRE2_WORK/check.log" | sed 's/^/  /'

# Every test's result, from automake's .trs files.
results="$CG_PCRE2_WORK/results"
: > "$results"
for trs in tests/*.trs; do
  t=${trs#tests/}
  t=${t%.trs}
  r=$(sed -n 's/^:test-result: //p' "$trs" | head -n 1)
  echo "$r $t" >> "$results"
done
total=$(wc -l < "$results" | tr -d ' ')
[ "$total" -gt 100 ] ||
  { tail -n 40 "$CG_PCRE2_WORK/check.log"; echo "run.sh: only $total test results" >&2; exit 1; }

# The PCRE tests must run: a skip (no en_US.UTF-8, no timeout, ...) would
# hide them. They are the scripts that run grep -P (or -qP, ...), need
# PCRE (require_pcre_) or check HAVE_LIBPCRE: the pcre-* tests,
# version-pcre, euc-mb, fedora and filename-lineno.pl.
# The loop runs in the pipe's subshell, so it prints the names and the
# command substitution collects them. A line with no result has no $2.
pcre_tests=$(awk '$2 != "" { print $2 }' "$results" | while read -r t; do
  # automake names a .pl test's results after the script minus .pl.
  script=tests/$t
  [ -f "$script" ] || script=tests/$t.pl
  if grep -qE -e '-[a-zA-Z]*P\b|require_pcre_|HAVE_LIBPCRE' "$script"; then
    printf ' %s' "$t"
  fi
done)
echo "PCRE tests: ${pcre_tests# }"
skipped=
for t in $pcre_tests; do
  if grep -qx "SKIP $t" "$results"; then skipped="$skipped $t"; fi
done
if [ -n "$skipped" ]; then
  for t in $skipped; do
    echo "--- tests/$t.log"
    tail -n 5 "tests/$t.log"
  done
  echo "run.sh: PCRE tests skipped: ${skipped# }" >&2
  exit 1
fi
echo "skipped (not PCRE tests): $(awk '$1 == "SKIP" { print $2 }' "$results" | paste -sd ' ' -)"

# pair T: ":WANT>GOT" from test T's log, the answer the test wants (which
# is libpcre2's) and the one grep gave on cg-pcre2 (#1459), or nothing,
# leaving the bare name:
#   - a Perl test (Coreutils.pm) whose only failures are "exit status
#     mismatch:  expected X, got Y" lines: X>Y, comma-joined when several
#     subtests fail; any other failure leaves the bare name;
#   - a shell test whose log has `compare` diffs: the cksum CRC of the
#     expected lines (`-`) and of the lines grep printed (`+`), the diff
#     headers (file names, timestamps) left out and the work directory
#     written as WORK.
# euc-mb keeps the bare name: it fails with the real libpcre2 too, though
# not in every container (expected-failures.txt), so it has no pair.
pair() {
  log=tests/$1.log
  case $1 in euc-mb) return 0 ;; esac
  if grep -q ': test .*\(failed:\|mismatch, comparing\)' "$log"; then
    grep ': test .*\(failed:\|mismatch, comparing\)' "$log" |
      grep -qv 'failed: exit status mismatch:' && return 0
    x=$(sed -n 's/.*failed: exit status mismatch: *expected \([0-9]*\), got \([0-9]*\)$/\1 \2/p' "$log")
    echo ":$(echo "$x" | cut -d' ' -f1 | paste -sd , -)>$(echo "$x" | cut -d' ' -f2 | paste -sd , -)"
  elif grep -q '^+++ ' "$log"; then
    body=$(sed "s|$CG_PCRE2_WORK|WORK|g" "$log" | grep -v '^\(---\|+++\) ')
    echo ":$(echo "$body" | sed -n 's/^-//p' | cksum | cut -d' ' -f1)>$(echo "$body" | sed -n 's/^+//p' | cksum | cut -d' ' -f1)"
  fi
}

# The loop runs in the pipe's subshell: it keeps no state, and each
# failure goes straight to the $CG_PCRE2_FAILURES file.
awk '$1 == "FAIL" || $1 == "ERROR" || $1 == "XPASS" { print $2 }' "$results" |
  while read -r t; do
    # Only an ordinary FAIL gets a pair; an ERROR (a hard error, a
    # crash) or XPASS keeps the bare name, which no pinned line matches.
    r=$(awk -v t="$t" '$2 == t { print $1 }' "$results")
    p=
    [ "$r" != FAIL ] || p=$(pair "$t")
    echo "not ok $t$p ($r)"
    tail -n 40 "tests/$t.log" | sed 's/^/  /'
    echo "$t$p" >> "$CG_PCRE2_FAILURES"
  done

if [ -z "$lib" ]; then
  echo "BASELINE failures: $(sort -u "$CG_PCRE2_FAILURES" | paste -sd ' ' -)"
  echo "SKIP baseline run on the system libpcre2-8 (failures above)"
  exit 77
fi
