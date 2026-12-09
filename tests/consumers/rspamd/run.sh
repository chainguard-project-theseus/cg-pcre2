#!/bin/sh
# tests/consumers/rspamd/run.sh: rspamd's regex paths on cg-pcre2 (README.md).
# Builds rspamd from the release Wolfi ships (cmake, ENABLE_PCRE2 with JIT,
# LuaJIT, as Wolfi's rspamd.yaml does) and runs, once on the system
# libpcre2-8 (the baseline, for the log) and once on cg-pcre2's:
#
#   cxx:NAME      rspamd's C++ unit tests (rspamd-test-cxx, all of them:
#                 the regexp, re_cache, multipattern and maps cases and
#                 the rest, which reach regexes through rspamd's own code)
#   lua:CTX/NAME  rspamd's Lua unit tests (rspamd-test -p /rspamd/lua, all
#                 of test/lua/unit: regxep.lua, rspamd_regexp in selectors,
#                 expressions, url and task, ...)
#   limits:ID     the limits differential (limits.lua through `rspamadm
#                 lua`): match, depth and heap limits as rspamd sets them;
#                 an ID fails when the two libraries answer differently
#   jit:jitsize   rspamd logged "cannot exec pcre2_pattern_info
#                 (PCRE2_INFO_JITSIZE)" on cg-pcre2, and so turned JIT off
#
# A cxx or lua test that fails on both libraries is printed with the
# baseline and reported as failing on cg-pcre2 too.
set -eu

# Wolfi rspamd-4.2.3 builds the 4.2.3 tag of github.com/rspamd/rspamd at
# this commit.
version=4.2.3
commit=50bde752aa6da5cd987fefb7291a1e94e0c77ba8
sha256=966e2abbbc3b810905dc9fb624d274d58c089430b6c3d32f02652194a62afe1a
here=$(cd "$(dirname "$0")" && pwd)
jobs=$(nproc 2>/dev/null || echo 4)

tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://codeload.github.com/rspamd/rspamd/tar.gz/$commit" "$sha256" \
  "rspamd-$commit.tar.gz")
tar -xzf "$tarball"
src=$CG_PCRE2_WORK/rspamd-$commit
build=$CG_PCRE2_WORK/build
inst=$CG_PCRE2_WORK/install

# Wolfi's options (rspamd.yaml), installed under $inst: the Lua tests and
# rspamadm load rspamd's Lua libraries from there.
echo "configure rspamd $version"
cmake -S "$src" -B "$build" -G Ninja -DCMAKE_BUILD_TYPE=Release \
  -DCMAKE_INSTALL_PREFIX="$inst" \
  -DENABLE_PCRE2=ON -DENABLE_LUAJIT=ON \
  -DINSTALL_WEBUI=OFF -DINSTALL_EXAMPLES=OFF \
  > configure.log 2>&1 || { tail -n 40 configure.log; exit 1; }
grep -q 'PCRE2 JIT is supported' configure.log ||
  { echo "rspamd configured without PCRE2 JIT"; exit 1; }
echo "build rspamd $version (-j$jobs)"
ninja -C "$build" -j"$jobs" install rspamd-test rspamd-test-cxx \
  > build.log 2>&1 || { tail -n 40 build.log; exit 1; }
rspamadm=$inst/bin/rspamadm
cxx=$build/test/rspamd-test-cxx
ctest=$build/test/rspamd-test

# The proof the harness requires: rspamd initialized cg-pcre2's library.
echo 'print(require("rspamd_regexp").create("/a(b)c/"):match("abc"))' > probe.lua
sh "$CG_PCRE2_HARNESS" loaded "$rspamadm" lua probe.lua
sh "$CG_PCRE2_HARNESS" loaded "$cxx" -tc='*regexp*'

# xrun LIB CMD...: CMD with LIB first on the library path (LIB empty: the
# system libpcre2-8).
xrun() {
  lib=$1
  shift
  LD_LIBRARY_PATH=$lib "$@"
}

# Test ids: anything but letters, digits and ._:/- becomes _.
ids() { sed -e 's/[^A-Za-z0-9._:/-]/_/g'; }

# cxx_suite LABEL LIB: rspamd-test-cxx's failing test cases, from its
# JUnit report, in LABEL.cxx.
cxx_suite() {
  rc=0
  xrun "$2" "$cxx" -r=junit > "$1.cxx.xml" 2> "$1.cxx.err" || rc=$?
  awk '/<testcase / { n = $0; sub(/.* name="/, "", n); sub(/".*/, "", n) }
       /<(failure|error)[ >]/ && n != "" { print "cxx:" n; n = "" }' \
    "$1.cxx.xml" | sed 's/ /_/g' | ids | sort -u > "$1.cxx"
  if ! grep -q '</testsuites>' "$1.cxx.xml"; then
    tail -n 20 "$1.cxx.err"
    echo "cxx:crash" >> "$1.cxx"
  elif [ "$rc" != 0 ] && [ ! -s "$1.cxx" ]; then
    echo "cxx:exit" >> "$1.cxx"
  fi
  echo "rspamd-test-cxx: $(grep -c '<testcase ' "$1.cxx.xml") test cases, exit $rc, failing: $(paste -sd ' ' "$1.cxx")"
}

# lua_suite LABEL LIB: the Lua unit tests' failures ([F] and [E] in
# telescope's report, as CONTEXT/NAME) in LABEL.lua.
lua_suite() {
  rc=0
  (cd "$build/test" && export RSPAMD_INSTALLROOT="$inst" &&
    xrun "$2" "$ctest" -p /rspamd/lua) \
    > "$1.lua.log" 2>&1 || rc=$?
  awk '/^[^ ].*: *$/ { ctx = $0; sub(/: *$/, "", ctx) }
       /\[[FE]\] *$/ { t = $0; sub(/ *\[[FE]\] *$/, "", t); sub(/^ +/, "", t)
                       gsub(/ +/, "_", ctx); gsub(/ +/, "_", t)
                       print "lua:" ctx "/" t }' "$1.lua.log" | ids | sort -u > "$1.lua"
  summary=$(grep -E '^[0-9]+ tests [0-9]+ passed' "$1.lua.log" || true)
  if [ -z "$summary" ]; then
    tail -n 20 "$1.lua.log"
    echo "lua:crash" >> "$1.lua"
  elif [ "$rc" != 0 ] && [ ! -s "$1.lua" ]; then
    echo "lua:exit" >> "$1.lua"
  fi
  echo "lua unit tests: ${summary:-no summary}, exit $rc, failing: $(paste -sd ' ' "$1.lua")"
}

# limits LABEL LIB: limits.lua's answers in LABEL.limits, rspamd's log in
# LABEL.limits.err.
limits() {
  xrun "$2" "$rspamadm" lua "$here/limits.lua" > "$1.limits" 2> "$1.limits.err"
  [ "$(wc -l < "$1.limits")" -ge 15 ] ||
    { cat "$1.limits" "$1.limits.err"; echo "limits.lua did not run"; exit 1; }
}

echo "== on the system libpcre2-8"
cxx_suite system ""
lua_suite system ""
limits system ""
cat system.cxx system.lua > baseline-failures
echo "baseline failures (system libpcre2-8): $(paste -sd ' ' baseline-failures)"

echo "== on cg-pcre2"
cxx_suite cg-pcre2 "$CG_PCRE2_LIB"
lua_suite cg-pcre2 "$CG_PCRE2_LIB"
limits cg-pcre2 "$CG_PCRE2_LIB"
cat cg-pcre2.cxx cg-pcre2.lua >> "$CG_PCRE2_FAILURES"
sed 's/^/not ok /' cg-pcre2.cxx cg-pcre2.lua

# The limits differential.
tab=$(printf '\t')
while IFS=$tab read -r id answer; do
  sys=$(awk -F '\t' -v id="$id" '$1 == id { print $2 }' system.limits)
  if [ "$sys" = "$answer" ]; then
    echo "ok limits:$id: $answer"
  else
    echo "not ok limits:$id: system libpcre2-8 $sys, cg-pcre2 $answer"
    # The id carries both answers (SYSTEM>CG-PCRE2, blanks as _), so an
    # expected-failures.txt line pins the pair, not just the id (#1416).
    echo "limits:$id:$(printf '%s>%s' "$sys" "$answer" | tr ' \t' '__')" >> "$CG_PCRE2_FAILURES"
  fi
done < cg-pcre2.limits

# rspamd checks PCRE2_INFO_JITSIZE after pcre2_jit_compile and turns JIT
# off for the pattern when it is 0 (#233).
if grep -q 'PCRE2_INFO_JITSIZE' cg-pcre2.limits.err; then
  echo "not ok jit:jitsize: $(grep -m 1 -o 'cannot exec pcre2_pattern_info.*' cg-pcre2.limits.err)"
  echo "jit:jitsize" >> "$CG_PCRE2_FAILURES"
fi
