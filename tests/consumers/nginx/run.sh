#!/bin/sh
# tests/consumers/nginx/run.sh: nginx built against Wolfi's pcre2-dev, with
# the regex-relevant tests of nginx-tests run on cg-pcre2's libpcre2-8
# (README.md). Every test file runs twice: as is (pcre2_match), and with
# `pcre_jit on;` (pcre2_jit_compile, then pcre2_match on the JIT-compiled
# code). Test ids are FILE:N for a failing subtest N, FILE:exit for a file
# that failed without one, FILE:skip for a file that skipped, each with a
# `jit/` prefix in the second pass, and jit/FILE:jit_compile when nginx
# logged a pcre2_jit_compile() failure (it logs that at info level and goes
# on without JIT, so no subtest would notice).
set -eu

# Wolfi nginx-mainline-1.31.8-r0; nginx-tests at its last commit before
# the release-1.31.8 tag (2026-10-21).
nginx_version=1.31.8
nginx_sha256=0652b760b3b772d2ec17b47c2fc15d9a95e6fe35cd5b877eadc1a62d9bc75af1
tests_commit=47e78403ba756629adc3a8421bab700f344b7e3b
tests_sha256=0f182b9ebeca8602265a76614c4cdc70b361601b376ffa180af6a40655563c23

# The files that compile regexes nginx matches on: location, server_name,
# map, rewrite, if, valid_referers, proxy_redirect, proxy_cookie_*, SSI
# `if expr`, and named captures in each of them.
tests="
rewrite.t rewrite_if.t rewrite_set.t rewrite_unescape.t
map.t map_complex.t map_volatile.t stream_map.t
http_server_name.t stream_server_name.t
http_location.t http_location_auto.t http_location_predicate.t
http_location_predicate_extra.t
referer.t proxy_redirect.t proxy_cookie.t ssi_if.t
http_error_page.t http_try_files.t upstream_sticky_route.t
"

src=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://nginx.org/download/nginx-$nginx_version.tar.gz" "$nginx_sha256")
tst=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://codeload.github.com/nginx/nginx-tests/tar.gz/$tests_commit" \
  "$tests_sha256" "nginx-tests-$tests_commit.tar.gz")
tar -xzf "$src"
tar -xzf "$tst"
mv "nginx-tests-$tests_commit" nginx-tests

# Build. The modules are the ones the tests above need; configure must
# pick the system PCRE2 (Wolfi's pcre2-dev headers and libpcre2-8.so).
cd "nginx-$nginx_version"
./configure --with-http_ssl_module --with-stream \
  --with-stream_ssl_module --with-stream_ssl_preread_module \
  > ../configure.log 2>&1 || { tail -n 30 ../configure.log; exit 1; }
grep -q 'using system PCRE2 library' ../configure.log ||
  { echo "configure did not pick the system PCRE2 library"; exit 1; }
make -j"$(nproc)" > ../make.log 2>&1 || { tail -n 30 ../make.log; exit 1; }
cd ..
nginx=$CG_PCRE2_WORK/nginx-$nginx_version/objs/nginx
"$nginx" -V 2>&1 | sed -n 's/^nginx version: /built nginx /p'

# The proof the harness requires: nginx initialized cg-pcre2's library.
sh "$CG_PCRE2_HARNESS" loaded "$nginx" -V

# As root, nginx's workers would run as nobody, which cannot enter the
# tests' 0700 temporary directories.
globals=
[ "$(id -u)" != 0 ] || globals='user root;'

# pass PREFIX [JIT]: run every test file and append the failing ids. TAP
# `# TODO` failures are upstream's known ones. With JIT, the globals turn
# pcre_jit on and add an info-level error log for the jit_compile check.
pass() {
  prefix=$1
  for t in $tests; do
    log=$CG_PCRE2_WORK/${prefix:-plain/}$t
    g=$globals
    [ -z "${2:-}" ] || g="$g pcre_jit on; error_log $log.error info;"
    rc=0
    out=$(TEST_NGINX_BINARY=$nginx TEST_NGINX_GLOBALS="$g" \
      LD_LIBRARY_PATH=$CG_PCRE2_LIB perl "$t" 2>&1) || rc=$?
    printf '%s\n' "$out" > "$log.log"
    if [ -n "${2:-}" ] && [ -f "$log.error" ] &&
      grep -q 'pcre2_jit_compile() failed' "$log.error"; then
      echo "not ok $prefix$t: $(grep -m 1 -o 'pcre2_jit_compile() failed.*' "$log.error")"
      echo "$prefix$t:jit_compile" >> "$CG_PCRE2_FAILURES"
    fi
    ids=$(printf '%s\n' "$out" |
      awk -v t="$prefix$t" '/^not ok [0-9]+/ && !/# *TODO/ { print t ":" $3 }')
    if printf '%s\n' "$out" | grep -q '^1\.\.0 # SKIP'; then
      echo "not ok $prefix$t: skipped: $(printf '%s\n' "$out" | sed -n 's/^1\.\.0 # SKIP *//p')"
      echo "$prefix$t:skip" >> "$CG_PCRE2_FAILURES"
    elif [ -n "$ids" ]; then
      echo "not ok $prefix$t: $(echo "$ids" | paste -sd ' ' -)"
      echo "$ids" >> "$CG_PCRE2_FAILURES"
    elif [ "$rc" != 0 ]; then
      echo "not ok $prefix$t: exited $rc"
      echo "$prefix$t:exit" >> "$CG_PCRE2_FAILURES"
    else
      echo "ok $prefix$t ($(printf '%s\n' "$out" | grep -c '^ok '))"
    fi
  done
}

mkdir -p plain jit
cd nginx-tests
pass ""
pass jit/ jit
