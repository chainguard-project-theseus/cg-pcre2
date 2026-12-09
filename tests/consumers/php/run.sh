#!/bin/sh
# tests/consumers/php/run.sh: PHP's ext/pcre tests on cg-pcre2 (README.md).
# Builds php-cli from the release Wolfi ships, against Wolfi's pcre2-dev
# with --with-external-pcre (and JIT support detected, as Wolfi's build
# does), then runs ext/pcre/tests twice with run-tests.php: once on the
# system libpcre2-8 (the baseline, for the log) and once on cg-pcre2's.
set -eu

version=8.5.12
# The .tar.gz: gzip is everywhere, xz is not (GNU tar needs the xz binary).
sha256=81a0f450349e84b08eb43faa85f8a4c835684f3cc1c50471775d1317a046c525
jobs=$(nproc 2> /dev/null || echo 4)

tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://www.php.net/distributions/php-$version.tar.gz" "$sha256")
tar -xzf "$tarball"
cd "php-$version"

# The smallest php-cli that runs every ext/pcre test: --disable-all drops
# the default extensions (libxml, sqlite, ...); filter, pcntl and
# zend_test are what some of the tests need (their --EXTENSIONS--).
echo "configure php $version"
./configure --disable-all --disable-cgi --disable-phpdbg --without-pear \
  --enable-cli --with-external-pcre \
  --enable-filter --enable-pcntl --enable-zend-test > ../configure.log 2>&1 ||
  { tail -n 40 ../configure.log; exit 1; }
grep -q '^#define HAVE_PCRE_JIT_SUPPORT 1' main/php_config.h ||
  { echo "php configured without PCRE JIT support"; exit 1; }
echo "build php $version (-j$jobs)"
make -j"$jobs" > ../build.log 2>&1 || { tail -n 40 ../build.log; exit 1; }
php=$PWD/sapi/cli/php
readelf -d "$php" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  { echo "$php is not linked against libpcre2-8.so.0"; exit 1; }

# The proof the harness requires: php initialized cg-pcre2's library.
sh "$CG_PCRE2_HARNESS" loaded "$php" -r 'preg_match("/a/", "a");'
LD_LIBRARY_PATH=$CG_PCRE2_LIB "$php" -r 'echo "PCRE_VERSION: ", PCRE_VERSION, "\n";'

# run-tests.php itself runs on the system libpcre2-8; only the php under
# test (-p) gets cg-pcre2's, through this wrapper (its environment reaches
# the php processes the tests start, via TEST_PHP_EXECUTABLE).
cat > ../php-cg-pcre2 << WRAP
#!/bin/sh
LD_LIBRARY_PATH='$CG_PCRE2_LIB' exec '$php' "\$@"
WRAP
chmod +x ../php-cg-pcre2

# suite NAME PHP: run ext/pcre/tests with PHP and write ../NAME.results,
# one "RESULT<TAB>ext/pcre/tests/ID.phpt" line per test.
suite() {
  echo "== ext/pcre/tests on $1"
  rc=0
  NO_INTERACTION=1 REPORT_EXIT_STATUS=0 SKIP_ONLINE_TESTS=1 \
    "$php" run-tests.php -q --no-color --no-progress -j"$jobs" \
    --set-timeout 120 -p "$2" -W "../$1.results" ext/pcre/tests \
    > "../$1.log" 2>&1 || rc=$?
  # Indented, so they do not read as the harness's own PASS/FAIL lines.
  grep -E '^(FAIL|BORK|LEAK|WARN|SKIP) ' "../$1.log" | sed 's/^/  /' || true
  sed -n '/^Number of tests/,/^Time taken/p' "../$1.log"
  n=$(wc -l < "../$1.results" | tr -d ' ')
  # A run that stopped early would hide failures.
  [ "$n" -ge 150 ] || {
    tail -n 40 "../$1.log"
    echo "run-tests.php exited $rc after $n results"
    exit 1
  }
}

# failing RESULTS: the ids (file names without .phpt) of the tests that
# did not pass. XFAIL is a test's own expected failure, not ours.
failing() {
  awk -F '\t' '$1 ~ /^(FAILED|BORKED|LEAKED|WARNED)$/ {
    n = split($2, p, "/"); sub(/\.phpt$/, "", p[n]); print p[n] }' "$1" |
    sort -u
}

suite system-libpcre2 "$php"
failing ../system-libpcre2.results > ../baseline-failures
echo "baseline failures (system libpcre2-8): $(paste -sd ' ' ../baseline-failures)"

suite cg-pcre2 "$PWD/../php-cg-pcre2"
failing ../cg-pcre2.results > ../cg-pcre2-failures
# A test that left its .exp and .out carries both answers in its id,
# ID:EXP>OUT (#1459): the cksum CRC of the EXPECT section run-tests.php
# compared against (libpcre2's answer, %s and the like unexpanded) and of
# what php printed on cg-pcre2, the work directory written as WORK. So an
# expected-failures.txt line pins the pair, not just the id. A test with
# no .exp or .out (BORKED) keeps the bare id.
#
# errors01 discards preg_split()'s result and prints only whether the
# error is "Recursion limit exhausted", so its .out reads the same for a
# real split and for any other error (PREG_INTERNAL_ERROR included). Its
# OUT is the CRC of the .out followed by what its own call answers on
# cg-pcre2 (the .phpt's ini, JIT on by default as there): var_export of
# the split, then preg_last_error() and preg_last_error_msg(). The other
# listed tests print their call's return value, which tells a result from
# an error (false).
crc() { sed "s|$CG_PCRE2_WORK|WORK|g" "$1" | cksum | cut -d' ' -f1; }
answer() {
  case $1 in
    errors01) cat "$2.out"
      ../php-cg-pcre2 -n -d pcre.recursion_limit=1 -r '
        echo "pcre.jit=", ini_get("pcre.jit"), "\n";
        var_export(preg_split("/(\\d*)/", "ab2c3u"));
        echo "\n", preg_last_error(), " ", preg_last_error_msg(), "\n";' 2>&1 ;;
    *) cat "$2.out" ;;
  esac
}
# Only an ordinary FAILED test gets a pair: a BORKED, LEAKED or WARNED
# one, or one whose .out shows a timeout or a signal (run-tests.php's
# "process timed out" and "Termsig="), keeps the bare id, which no pinned
# line matches.
while read -r id; do
  f=ext/pcre/tests/$id
  if [ -f "$f.exp" ] && [ -f "$f.out" ] &&
    awk -F '\t' -v id="/$id.phpt" '$1 == "FAILED" &&
      substr($2, length($2) - length(id) + 1) == id { f = 1 } END { exit !f }' ../cg-pcre2.results &&
    ! grep -q 'process timed out\|^Termsig=' "$f.out"; then
    answer "$id" "$f" > ../answer.tmp
    echo "$id:$(crc "$f.exp")>$(crc ../answer.tmp)"
  else
    echo "$id"
  fi
done < ../cg-pcre2-failures | tee -a "$CG_PCRE2_FAILURES" | sed 's/^/  failed: /'
# What each failure printed, for the log (run-tests.php keeps the .diff
# of a failing test; this run came last).
while read -r id; do
  echo "-- $id.diff (first 20 lines)"
  head -n 20 "ext/pcre/tests/$id.diff" 2> /dev/null || true
done < ../cg-pcre2-failures
echo "failures on cg-pcre2: $(wc -l < ../cg-pcre2-failures | tr -d ' ')"
