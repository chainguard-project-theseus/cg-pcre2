#!/bin/sh
# tests/consumers/lighttpd/run.sh: lighttpd's tests and a differential on
# cg-pcre2 (README.md). Builds the lighttpd release Wolfi ships with meson
# -Dwith_pcre2=true against Wolfi's pcre2-dev, then:
#
#   1. runs its meson test suite (src/t unit tests, among them
#      test_configfile and test_common's keyvalue tests of the mod_rewrite
#      and mod_redirect substitutions, and the tests/ suite: request.t,
#      core-condition.t, mod-fastcgi.t, mod-scgi.t), once on the system
#      libpcre2-8 (the baseline, for the log) and once with
#      LD_LIBRARY_PATH=$CG_PCRE2_LIB. Test ids are meson's test names
#      (test_configfile, request.t, ...).
#   2. runs the differential: lighttpd with differential.conf answers every
#      request in differential.txt, on the system libpcre2-8 and on cg-pcre2,
#      with server.pcre_jit enabled and disabled. Each request whose answer
#      differs is a failing id, diff/ID or nojit/diff/ID.
set -eu

# Wolfi lighttpd-1.4.85-r4 (tag lighttpd-1.4.85). The .tar.gz: gzip is
# everywhere, xz is not. Its SHA-256 is the one in upstream's
# lighttpd-1.4.85.sha256sum.
version=1.4.85
sha256=ffb2ab3e3b9e8b0dfadf9a8b2a5c86084afe5cc68ed3cf4d5776c8a7891c58e9
here=$(dirname "$0")
here=$(cd "$here" && pwd)

tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://download.lighttpd.net/lighttpd/releases-1.4.x/lighttpd-$version.tar.gz" \
  "$sha256")
tar -xzf "$tarball"
cd "lighttpd-$version"

# Build. Only PCRE2 is asked for; the rest of meson's defaults build the
# modules the tests/ suite loads (the dynamic ones under build/src).
echo "configure lighttpd $version (meson)"
meson setup -Dwith_pcre2=true build > ../configure.log 2>&1 ||
  { tail -n 40 ../configure.log; exit 1; }
grep -q 'Run-time dependency libpcre2-8 found: YES' ../configure.log ||
  { echo "meson did not find libpcre2-8"; exit 1; }
echo "build lighttpd $version"
meson compile -C build > ../build.log 2>&1 || { tail -n 40 ../build.log; exit 1; }
lighttpd=$PWD/build/src/lighttpd

# The proof the harness requires: lighttpd initialized cg-pcre2's library.
sh "$CG_PCRE2_HARNESS" loaded "$lighttpd" -v

# suite NAME LIB: meson test with LD_LIBRARY_PATH=LIB (the first one also
# builds the test programs, which meson compile leaves out); ../NAME.failures
# gets the tests that did not pass. meson prints one ` I/N project:NAME
# RESULT ...` line per test.
suite() {
  echo "== meson test on $1"
  rc=0
  LD_LIBRARY_PATH=$2 meson test -C build --print-errorlogs \
    > "../$1.log" 2>&1 || rc=$?
  awk '$1 ~ /^[0-9]+\/[0-9]+$/ { sub(/^[^:]*:/, "", $2); print $3, $2 }' \
    "../$1.log" > "../$1.results"
  n=$(wc -l < "../$1.results" | tr -d ' ')
  # The 9 tests of lighttpd 1.4.85; a run that stopped early would hide
  # failures.
  [ "$n" -ge 9 ] || {
    tail -n 40 "../$1.log"
    echo "meson test exited $rc after $n results"
    exit 1
  }
  sed 's/^/  /' "../$1.results"
  awk '$1 != "OK" { print $2 }' "../$1.results" | sort -u > "../$1.failures"
}

suite system-libpcre2 ""
echo "baseline failures (system libpcre2-8): $(paste -sd ' ' ../system-libpcre2.failures)"
suite cg-pcre2 "$CG_PCRE2_LIB"
cat ../cg-pcre2.failures >> "$CG_PCRE2_FAILURES"

# ------------------------------------------------------------ differential
# The docroot: a file per rewrite target, each saying its name.
d=$CG_PCRE2_WORK/diff
mkdir -p "$d/docroot"
for f in index a b n123; do echo "file $f" > "$d/docroot/$f.txt"; done
cp "$d/docroot/a.txt" "$d/docroot/f.txt"

# answers LIB JIT OUT: start lighttpd on LIB with server.pcre_jit=JIT, send
# every request, and write one `ID STATUS LOCATION HEADERS BODY` line per
# request to OUT.
port=38410
answers() {
  lib=$1 out=$3
  sed -e "s|@ROOT@|$d|g" -e "s|@PORT@|$port|g" -e "s|@JIT@|$2|g" \
    "$here/differential.conf" > "$d/lighttpd.conf"
  LD_LIBRARY_PATH=$lib "$lighttpd" -tt -f "$d/lighttpd.conf" > "$d/check.log" 2>&1 ||
    { cat "$d/check.log" "$d/error.log" 2> /dev/null; echo "lighttpd refused differential.conf"; exit 1; }
  LD_LIBRARY_PATH=$lib "$lighttpd" -D -f "$d/lighttpd.conf" > "$d/server.log" 2>&1 &
  pid=$!
  i=0
  until curl -s -o /dev/null "http://127.0.0.1:$port/"; do
    i=$((i + 1))
    [ "$i" -lt 100 ] || { kill "$pid" 2> /dev/null || true; cat "$d/server.log"; echo "lighttpd did not start"; exit 1; }
    sleep 0.1
  done
  : > "$out"
  grep -v -e '^#' -e '^[[:space:]]*$' "$here/differential.txt" |
    while read -r id host target agent; do
      [ "$host" != - ] || host=localhost
      # The curl arguments (answers' own are in lib and out).
      set -- -s --path-as-is -o "$d/body" -D "$d/headers" -H "Host: $host"
      [ -z "${agent:-}" ] || set -- "$@" -H "X-Agent: $agent"
      : > "$d/body"
      : > "$d/headers"
      status=$(curl "$@" -w '%{http_code}' "http://127.0.0.1:$port$target" < /dev/null) || status=error
      hdrs=$(tr -d '\r' < "$d/headers" |
        awk -F': ' 'tolower($1) ~ /^(location|x-[a-z]+)$/ { printf "%s=%s ", tolower($1), $2 }')
      echo "$id $status $hdrs$(head -c 200 "$d/body" | tr -d '\r' | tr '\n' ' ')" >> "$out"
    done
  kill "$pid"
  wait "$pid" 2> /dev/null || true
}

# compare PREFIX JIT: the differential with server.pcre_jit=JIT; failing
# ids PREFIXdiff/ID.
compare() {
  answers "" "$2" "$d/$1system.out"
  answers "$CG_PCRE2_LIB" "$2" "$d/${1}cg-pcre2.out"
  n=$(wc -l < "$d/$1system.out" | tr -d ' ')
  # The script must reach the regex paths at all: some redirects.
  grep -q ' 301 location=' "$d/$1system.out" ||
    { cat "$d/$1system.out"; echo "the differential made no redirects on the system libpcre2-8"; exit 1; }
  echo "== differential ${1:-jit/}: $n requests"
  paste -d '\n' "$d/$1system.out" "$d/${1}cg-pcre2.out" | while read -r s && read -r p; do
    [ "$s" = "$p" ] && continue
    id=${s%% *}
    echo "  not ok $1diff/$id"
    echo "    system: $s"
    echo "    cg-pcre2:  $p"
    echo "$1diff/$id" >> "$CG_PCRE2_FAILURES"
  done
}

mkdir -p "$d/nojit"
compare "" enable
compare nojit/ disable
echo "failures on cg-pcre2: $(sort -u "$CG_PCRE2_FAILURES" | sed '/^$/d' | wc -l | tr -d ' ')"
