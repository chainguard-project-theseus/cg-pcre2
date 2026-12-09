#!/bin/sh
# tests/consumers/apache2/run.sh: Apache httpd's ap_regex users on cg-pcre2
# (README.md). Builds httpd from the release Wolfi ships, against Wolfi's
# pcre2-dev (--with-pcre), with every module shared and loaded, then runs
# the regex-relevant files of the Apache perl test framework (httpd-tests,
# with its pinned Apache::Test) twice: once on the system libpcre2-8 (the
# baseline, for the log) and once on cg-pcre2's. Test ids are FILE:N for a
# failing subtest N, FILE:exit for a file that failed without one and
# FILE:skip for a file that skipped.
set -eu

# Wolfi apache2-2.4.71; httpd-tests at its last commit before the 2.4.71
# release (2026-11-09), with the Apache-Test submodule commit it pins.
httpd_version=2.4.71
httpd_sha256=6b0433674ded858d2ac01e95345935ce127d5d287471762f0a7f10f4969cbfe8
tests_commit=2879045700cffa0e1041f337083b873ddedaf240
tests_sha256=c5527bb3f90dc8310a814b557e8b455536b900e6c17278d5266bf81e823d75ed
at_commit=ed33bc9265f494ae2fd099a7653da5aa6e173b4d
at_sha256=3ab159ba3a3d802cfd7173c278fb6fe21527a5b75665b2f332d3ef1bad11689e
jobs=$(nproc 2> /dev/null || echo 4)

# The files whose configurations or requests go through ap_regcomp,
# ap_regexec and ap_regsub (README.md lists what each covers).
tests="
t/modules/rewrite.t t/modules/setenvif.t
t/apache/expr.t t/apache/expr_string.t
t/modules/alias.t t/modules/authz_core.t t/modules/directorymatch.t
t/modules/include.t t/modules/headers.t t/modules/substitute.t
"

src=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://archive.apache.org/dist/httpd/httpd-$httpd_version.tar.gz" "$httpd_sha256")
tst=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://codeload.github.com/apache/httpd-tests/tar.gz/$tests_commit" \
  "$tests_sha256" "httpd-tests-$tests_commit.tar.gz")
at=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://codeload.github.com/apache/perl-apache-test/tar.gz/$at_commit" \
  "$at_sha256" "perl-apache-test-$at_commit.tar.gz")
tar -xzf "$src"
tar -xzf "$tst"
tar -xzf "$at"
mv "httpd-tests-$tests_commit" httpd-tests
rmdir httpd-tests/Apache-Test
mv "perl-apache-test-$at_commit" httpd-tests/Apache-Test

# Build and install. --enable-load-all-modules uncomments every LoadModule
# line of the installed httpd.conf, which Apache::Test inherits (httpd's
# own CI does the same for this framework). mod_bucketeer is for
# t/modules/substitute.t; LDAP is left out, as Wolfi's libldap is static
# only and cannot link into a module, and mod_ssl (no regex tests here)
# would need the framework's TLS dependencies. mod_session_crypto cannot
# load Wolfi's apr-util openssl driver (built for an OpenSSL with ENGINE). libtool links httpd with an rpath
# of /usr/lib, which as DT_RPATH would win over LD_LIBRARY_PATH; the new
# dtags make it a DT_RUNPATH, which does not.
prefix=$CG_PCRE2_WORK/httpd
cd "httpd-$httpd_version"
echo "configure httpd $httpd_version"
LDFLAGS=-Wl,--enable-new-dtags ./configure --prefix="$prefix" --with-pcre="$(command -v pcre2-config)" \
  --enable-mods-shared=all --enable-load-all-modules --with-mpm=prefork \
  --enable-bucketeer --disable-ldap --disable-authnz-ldap --disable-ssl \
  --disable-session-crypto \
  > ../configure.log 2>&1 || { tail -n 40 ../configure.log; exit 1; }
echo "build httpd $httpd_version (-j$jobs)"
make -j"$jobs" > ../build.log 2>&1 || { tail -n 40 ../build.log; exit 1; }
make install > ../install.log 2>&1 || { tail -n 40 ../install.log; exit 1; }
cd ..
httpd=$prefix/bin/httpd
readelf -d "$httpd" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  { echo "$httpd is not linked against libpcre2-8.so.0"; exit 1; }
"$httpd" -v | sed -n 's/^Server version: /built /p'

# The proof the harness requires: httpd initialized cg-pcre2's library.
sh "$CG_PCRE2_HARNESS" loaded "$httpd" -v
LD_LIBRARY_PATH=$CG_PCRE2_LIB "$httpd" -V | grep -i pcre || true

# The framework refuses to run as root (httpd's children would run as
# root), so as root (the check, the dev container) every framework step
# runs as nobody, through perl, which every run has anyway.
cd httpd-tests
as_user() { "$@"; }
if [ "$(id -u)" = 0 ]; then
  uid=$(id -u nobody 2> /dev/null || echo 65534)
  gid=$(id -g nobody 2> /dev/null || echo 65534)
  chown -R "$uid:$gid" .
  as_user() {
    perl -e '($u, $g) = splice @ARGV, 0, 2; $) = "$g $g"; $( = $g;
      $< = $> = $u; die "cannot become $u\n" if $> != $u || $< != $u;
      exec { $ARGV[0] } @ARGV or die "exec $ARGV[0]: $!\n"' "$uid" "$gid" "$@"
  }
fi
export HOME="$CG_PCRE2_WORK"

as_user perl Makefile.PL -apxs "$prefix/bin/apxs" > ../framework.log 2>&1 ||
  { tail -n 40 ../framework.log; exit 1; }
as_user t/TEST -apxs "$prefix/bin/apxs" -configure >> ../framework.log 2>&1 ||
  { tail -n 40 ../framework.log; exit 1; }

# pass NAME [LIBDIR]: start httpd (with LD_LIBRARY_PATH=LIBDIR), run every
# test file, stop it, and write ../NAME.failures. A file passes when it
# planned tests and printed an `ok` for each; `1..0` is a skip.
pass() {
  name=$1
  mkdir -p "../$name"
  : > "../$name.failures"
  echo "== $name"
  if [ -n "${2:-}" ]; then
    as_user env LD_LIBRARY_PATH="$2" t/TEST -start-httpd > "../$name/start.log" 2>&1 ||
      { tail -n 40 "../$name/start.log"; exit 1; }
  else
    as_user t/TEST -start-httpd > "../$name/start.log" 2>&1 ||
      { tail -n 40 "../$name/start.log"; exit 1; }
  fi
  # The server under test maps the library this pass is for.
  pid=$(cat t/logs/httpd.pid)
  # (as its user: reading another user's maps needs CAP_SYS_PTRACE)
  maps=$(as_user cat "/proc/$pid/maps" | grep -o '/[^ ]*libpcre2-8\.so[^ ]*' | sort -u)
  echo "httpd $pid maps ${maps:-no libpcre2-8}"
  case $maps in
    "" | *"
"*) exit 1 ;;
    "$CG_PCRE2_LIB"/*) [ -n "${2:-}" ] || { echo "the baseline httpd runs on cg-pcre2"; exit 1; } ;;
    *) [ -z "${2:-}" ] || { echo "httpd does not run on $2"; exit 1; } ;;
  esac
  for t in $tests; do
    log=../$name/$(echo "$t" | tr / _).log
    rc=0
    as_user t/TEST -run-tests -verbose "$t" > "$log" 2>&1 || rc=$?
    plan=$(sed -n 's/^1\.\.\([0-9][0-9]*\).*/\1/p' "$log" | head -n 1)
    nok=$(grep -c '^ok [0-9]' "$log" || true)
    ids=$(awk -v t="$t" '/^not ok [0-9]+/ && !/# *TODO/ { print t ":" $3 }' "$log")
    if [ "$plan" = 0 ]; then
      echo "not ok $t: skipped: $(sed -n 's/^1\.\.0 *//p' "$log" | head -n 1)"
      echo "$t:skip" >> "../$name.failures"
    elif [ -n "$ids" ]; then
      echo "not ok $t: $(echo "$ids" | paste -sd ' ' -)"
      echo "$ids" >> "../$name.failures"
    elif [ "$rc" != 0 ] || [ -z "$plan" ] || [ "$nok" -lt "$plan" ]; then
      echo "not ok $t: exited $rc after $nok of ${plan:-no} planned tests"
      tail -n 5 "$log" | sed 's/^/  /'
      echo "$t:exit" >> "../$name.failures"
    else
      echo "ok $t ($nok)"
    fi
  done
  as_user t/TEST -stop-httpd > "../$name/stop.log" 2>&1 || true
  cp t/logs/error_log "../$name/error_log" 2> /dev/null || true
}

pass system-libpcre2
echo "baseline failures (system libpcre2-8): $(paste -sd ' ' ../system-libpcre2.failures)"
pass cg-pcre2 "$CG_PCRE2_LIB"
cat ../cg-pcre2.failures >> "$CG_PCRE2_FAILURES"
echo "failures on cg-pcre2: $(wc -l < ../cg-pcre2.failures | tr -d ' ')"
