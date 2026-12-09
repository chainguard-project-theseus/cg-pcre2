#!/bin/sh
# tests/consumers/mod-auth-openidc/run.sh: mod_auth_openidc's unit tests on
# cg-pcre2 (README.md). Builds httpd from the release Wolfi ships (for apxs
# and the headers), then mod_auth_openidc from the release Wolfi ships,
# against Wolfi's pcre2-dev, and runs its libcheck suite (`make check`)
# twice: once on the system libpcre2-8 (the baseline, for the log) and once
# on cg-pcre2's. test_util covers the oidc_util_regexp_* helpers, which call
# pcre2_substitute (GLOBAL, OVERFLOW_LENGTH), pcre2_substring_get_bynumber
# and pcre2_substring_free. Test ids are PROGRAM:TEST for a failing
# libcheck test of a unit-test program, and PROGRAM:exit for a test that
# failed without one.
set -eu

# Wolfi apache2-2.4.71 and mod-auth-openidc-2.4.20.4.
httpd_version=2.4.71
httpd_sha256=6b0433674ded858d2ac01e95345935ce127d5d287471762f0a7f10f4969cbfe8
oidc_version=2.4.20.4
oidc_sha256=394070c0c284aa84504b9ec6f7db35875fdd122503bbcaaa52f697aaccaed19c
jobs=$(nproc 2> /dev/null || echo 4)

src=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://archive.apache.org/dist/httpd/httpd-$httpd_version.tar.gz" "$httpd_sha256")
oidc=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://github.com/OpenIDC/mod_auth_openidc/releases/download/v$oidc_version/mod_auth_openidc-$oidc_version.tar.gz" \
  "$oidc_sha256")
tar -xzf "$src"
tar -xzf "$oidc"

# httpd with a few modules is enough: the module builds with its apxs and
# headers, and the unit tests link it with Apache stubs, not httpd. The
# new dtags turn libtool's rpath of /usr/lib into a DT_RUNPATH, which
# LD_LIBRARY_PATH overrides (a DT_RPATH would win over it).
export LDFLAGS=-Wl,--enable-new-dtags
prefix=$CG_PCRE2_WORK/httpd
cd "httpd-$httpd_version"
echo "configure httpd $httpd_version"
./configure --prefix="$prefix" --with-pcre="$(command -v pcre2-config)" \
  --enable-mods-shared=few --with-mpm=prefork \
  > ../httpd-configure.log 2>&1 || { tail -n 40 ../httpd-configure.log; exit 1; }
echo "build httpd $httpd_version (-j$jobs)"
make -j"$jobs" > ../httpd-build.log 2>&1 || { tail -n 40 ../httpd-build.log; exit 1; }
make install > ../httpd-install.log 2>&1 || { tail -n 40 ../httpd-install.log; exit 1; }
cd ..

cd "mod_auth_openidc-$oidc_version"
echo "configure mod_auth_openidc $oidc_version"
./configure --with-apxs="$prefix/bin/apxs" > ../configure.log 2>&1 ||
  { tail -n 40 ../configure.log; exit 1; }
grep -q '^#define HAVE_LIBPCRE2 1' src/config.h 2> /dev/null ||
  grep -rq 'HAVE_LIBPCRE2' Makefile ||
  { echo "mod_auth_openidc configured without libpcre2"; exit 1; }
echo "build mod_auth_openidc $oidc_version (-j$jobs)"
make -j"$jobs" > ../build.log 2>&1 || { tail -n 40 ../build.log; exit 1; }
make -j"$jobs" -C test check TESTS= > ../build-tests.log 2>&1 ||
  { tail -n 40 ../build-tests.log; exit 1; }
for f in src/.libs/mod_auth_openidc.so test/test_util; do
  readelf -d "$f" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
    { echo "$f is not linked against libpcre2-8.so.0"; exit 1; }
done

# The proof the harness requires: the unit tests initialized cg-pcre2's
# library.
sh "$CG_PCRE2_HARNESS" loaded test/test_util

# The environment the suite's own AM_TESTS_ENVIRONMENT sets, plus (for
# cg-pcre2) LD_LIBRARY_PATH, which so reaches only the tests, not make.
# shellcheck disable=SC2016 # expanded by the shell make runs the tests in
env_base='CK_DEFAULT_TIMEOUT=${CK_DEFAULT_TIMEOUT:-60}; export CK_DEFAULT_TIMEOUT;'
env_base="$env_base CJOSE_VERSION=\${CJOSE_VERSION:-$(sed -n 's/^CJOSE_VERSION = //p' test/Makefile)}; export CJOSE_VERSION;"

# suite NAME [LIBDIR]: run `make check` in test/ and write ../NAME.failures.
suite() {
  name=$1
  envs=$env_base
  [ -z "${2:-}" ] || envs="$envs LD_LIBRARY_PATH='$2'; export LD_LIBRARY_PATH;"
  echo "== make check on $name"
  rc=0
  make -C test check AM_TESTS_ENVIRONMENT="$envs" > "../$name.log" 2>&1 || rc=$?
  sed -n '/^# TOTAL/,/^# ERROR/p' "../$name.log" | sed 's/^/  /'
  mkdir -p "../$name"
  cp test/*.log test/fuzz/*.log "../$name/" 2> /dev/null || true
  : > "../$name.failures"
  n=0
  for trs in test/*.trs test/fuzz/*.trs; do
    [ -f "$trs" ] || continue
    n=$((n + 1))
    res=$(sed -n 's/^:test-result: //p' "$trs" | head -n 1)
    t=${trs#test/}
    t=${t%.trs}
    case $res in
      PASS | SKIP | XFAIL) continue ;;
    esac
    # libcheck's verbose lines: FILE:LINE:F|E:SUITE:TEST:I: message.
    ids=$(awk -F: -v p="$t" '$3 == "F" || $3 == "E" { print p ":" $5 }' "${trs%.trs}.log" | sort -u)
    echo "not ok $t ($res): ${ids:-no failing test case}"
    grep -E '^[^:]+:[0-9]+:[FE]:' "${trs%.trs}.log" | head -n 10 | sed 's/^/  /' || true
    if [ -n "$ids" ]; then
      echo "$ids" >> "../$name.failures"
    else
      echo "$t:exit" >> "../$name.failures"
    fi
  done
  # A run that stopped early would hide failures.
  [ "$n" -ge 13 ] || {
    tail -n 40 "../$name.log"
    echo "make check exited $rc after $n results"
    exit 1
  }
}

suite system-libpcre2
echo "baseline failures (system libpcre2-8): $(paste -sd ' ' ../system-libpcre2.failures)"
suite cg-pcre2 "$CG_PCRE2_LIB"
# What the regex tests did on cg-pcre2 (libcheck prints one line per test).
grep -E '^[^:]+:[0-9]+:[PFE]:[^:]*:test_util_(expr|pcre)[a-z_]*:' \
  ../cg-pcre2/test_util.log | awk -F: '{ print "  " $5 ": " $3 }' || true
cat ../cg-pcre2.failures >> "$CG_PCRE2_FAILURES"
echo "failures on cg-pcre2: $(wc -l < ../cg-pcre2.failures | tr -d ' ')"
