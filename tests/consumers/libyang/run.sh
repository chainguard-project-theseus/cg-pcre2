#!/bin/sh
# tests/consumers/libyang/run.sh: libyang's unit tests on cg-pcre2
# (README.md). Builds libyang from the tag Wolfi's libyang.yaml builds
# (CMake, Release, shared) against Wolfi's pcre2-dev, with its cmocka unit
# tests on, then runs every utest_* twice with ctest: once on the system
# libpcre2-8 (the baseline, for the log) and once on cg-pcre2's. Every
# context libyang creates compiles the XML Schema patterns of its internal
# modules (ietf-yang-types, ietf-inet-types, ...), so all of them reach
# libpcre2-8; utest_pattern and utest_string test pattern restrictions
# directly. A test id is <utest>:<cmocka test>, or <utest>:exit when the
# binary failed without naming a cmocka test.
set -eu

version=6.4.13
# The tag Wolfi builds (expected-commit f7e0cc1bc99ec9280af1010a94ba8dd8ef448f6d).
sha256=bf78a437225027ce9e20d2c449b7853204d7fd450bb00fb01e83339145561a86
jobs=$(nproc 2> /dev/null || echo 4)

tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://codeload.github.com/CESNET/libyang/tar.gz/refs/tags/v$version" \
  "$sha256" "libyang-$version.tar.gz")
tar -xzf "$tarball"

echo "configure libyang $version"
cmake -S "libyang-$version" -B build -DCMAKE_BUILD_TYPE=Release \
  -DBUILD_SHARED_LIBS=True -DENABLE_TESTS=ON -DENABLE_VALGRIND_TESTS=OFF \
  > configure.log 2>&1 || { tail -n 40 configure.log; exit 1; }
grep -q 'Disabling tests' configure.log &&
  { grep 'Disabling tests' configure.log; exit 1; }
echo "build libyang $version (-j$jobs)"
cmake --build build -j"$jobs" > build.log 2>&1 || { tail -n 40 build.log; exit 1; }
for f in build/libyang.so build/tests/utest_pattern; do
  readelf -d "$f" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
    { echo "$f is not linked against libpcre2-8.so.0"; exit 1; }
done

# The proof the harness requires: the pattern tests initialized cg-pcre2's
# library.
sh "$CG_PCRE2_HARNESS" loaded build/tests/utest_pattern

# suite NAME LIB: every utest_* with LD_LIBRARY_PATH=LIB; the failing ids
# go to NAME.ids.
suite() {
  echo "== libyang utests on $1"
  rc=0
  (cd build && LD_LIBRARY_PATH=$2 ctest -R '^utest_' -j"$jobs" \
    --output-on-failure --timeout 600) > "$1.log" 2>&1 || rc=$?
  sed -n '/tests passed/p' "$1.log"
  total=$(sed -n 's/.*tests.* out of \([0-9]*\).*/\1/p' "$1.log")
  [ "${total:-0}" -ge 50 ] || { tail -n 40 "$1.log"; echo "ctest exited $rc after ${total:-no} tests"; exit 1; }
  : > "$1.ids"
  # A failed utest's cmocka output names its failed tests: rerun it alone
  # to read them.
  # shellcheck disable=SC2013 # utest names are single words
  for t in $(sed -n 's/^[[:space:]]*[0-9]* - \(utest_[A-Za-z0-9_]*\) .*/\1/p' "$1.log"); do
    out=$(cd build/tests && LD_LIBRARY_PATH=$2 "./$t" 2>&1) || true
    printf '%s\n' "$out" | tail -n 30 | sed "s/^/  $t: /"
    names=$(printf '%s\n' "$out" | sed -n 's/^\[  FAILED  \] \([A-Za-z0-9_]*\)$/\1/p' | sort -u)
    if [ -n "$names" ]; then
      printf '%s\n' "$names" | sed "s/^/$t:/" >> "$1.ids"
    else
      echo "$t:exit" >> "$1.ids"
    fi
  done
  sort -u -o "$1.ids" "$1.ids"
}

suite system-libpcre2 ""
echo "baseline failures (system libpcre2-8): $(paste -sd ' ' system-libpcre2.ids)"
suite cg-pcre2 "$CG_PCRE2_LIB"
tee -a "$CG_PCRE2_FAILURES" < cg-pcre2.ids > /dev/null
echo "failures on cg-pcre2: $(wc -l < cg-pcre2.ids | tr -d ' ') $(paste -sd ' ' cg-pcre2.ids)"
