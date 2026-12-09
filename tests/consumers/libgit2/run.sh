#!/bin/sh
# tests/consumers/libgit2/run.sh: libgit2's regex tests on cg-pcre2
# (README.md). Builds the clar test programs of the libgit2 release Wolfi
# ships, with -DREGEX_BACKEND=pcre2 against Wolfi's pcre2-dev, then runs
# the suites that reach git_regexp_*: regexp (tests/util),
# config::multivar, config::read, diff::userdiff, diff::drivers and
# refs::revparse (its :/<regex> commit search). They run twice: once on
# the system libpcre2-8 (the baseline, printed) and once on cg-pcre2's, whose
# failing tests (<suite>::<test>) go to $CG_PCRE2_FAILURES.
set -eu

version=1.9.7
sha256=1a4fbe7589e814777ae76b64734ad80f4ecad22cd33a22682a2aaea4ae5375e7
jobs=$(nproc 2> /dev/null || echo 4)
# The clar suites each test program runs (-s<suite> each).
util_suites="regexp"
libgit2_suites="config::multivar config::read diff::userdiff diff::drivers refs::revparse"

tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://github.com/libgit2/libgit2/archive/refs/tags/v$version.tar.gz" \
  "$sha256" "libgit2-$version.tar.gz")
tar -xzf "$tarball"
src=$CG_PCRE2_WORK/libgit2-$version

# Wolfi's libgit2.yaml configure line, except: the tests are on (Wolfi
# sets BUILD_TESTS=OFF), and HTTPS, SSH and the CLI are off, as no test
# here needs them. REGEX_BACKEND=pcre2 is what Wolfi sets.
echo "configure libgit2 $version"
cmake -S "$src" -B build -DCMAKE_BUILD_TYPE=None \
  -DREGEX_BACKEND=pcre2 -DUSE_BUNDLED_ZLIB=OFF \
  -DUSE_HTTPS=OFF -DUSE_SSH=OFF -DUSE_NTLMCLIENT=OFF \
  -DBUILD_CLI=OFF -DBUILD_TESTS=ON > configure.log 2>&1 ||
  { tail -n 40 configure.log; exit 1; }
grep -q '^#define GIT_REGEX_PCRE2$' build/gen_headers/git2_features.h ||
  { echo "run.sh: libgit2 configured without the pcre2 regex backend" >&2; exit 1; }
echo "build libgit2_tests and util_tests (-j$jobs)"
start=$(date +%s)
cmake --build build -j "$jobs" --target libgit2_tests util_tests > build.log 2>&1 ||
  { tail -n 40 build.log; exit 1; }
echo "built in $(($(date +%s) - start))s"
for p in libgit2_tests util_tests; do
  readelf -d "build/$p" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
    { echo "run.sh: $p is not linked against libpcre2-8.so.0" >&2; exit 1; }
done

# The proof the harness requires: the test program initialized cg-pcre2's
# library.
sh "$CG_PCRE2_HARNESS" loaded build/util_tests -sregexp

# suite NAME LIB: run the suites with LD_LIBRARY_PATH=LIB (empty: the
# system libpcre2-8), in TAP form, and write NAME.failing: the
# <suite>::<test> ids that did not pass. clar runs in the build directory,
# where it finds its resources; its sandbox goes to a fresh TMPDIR.
suite() {
  name=$1 lib=$2
  : > "$name.failing"
  for p in util_tests libgit2_tests; do
    if [ "$p" = util_tests ]; then s=$util_suites; else s=$libgit2_suites; fi
    args=
    for x in $s; do args="$args -s$x"; done
    log=$CG_PCRE2_WORK/$name.$p.log
    tmp=$CG_PCRE2_WORK/tmp.$name.$p
    rm -rf "$tmp"
    mkdir -p "$tmp"
    rc=0
    # shellcheck disable=SC2086 # one word per suite
    (cd build && TMPDIR=$tmp LD_LIBRARY_PATH=$lib "./$p" -t $args) > "$log" 2>&1 || rc=$?
    ok=$(grep -c '^ok ' "$log" || true)
    notok=$(grep -c '^not ok ' "$log" || true)
    skipped=$(grep -c '^ok [0-9]* - # SKIP ' "$log" || true)
    echo "  $name: $p$args: exit $rc, $ok ok ($skipped skipped), $notok not ok"
    sed -n 's/^not ok [0-9]* - \(.*\)$/\1/p' "$log" >> "$name.failing"
    # A program that stopped early (a crash) would hide failures.
    grep -q '^1\.\.[0-9]' "$log" || {
      tail -n 20 "$log"
      echo "$p" >> "$name.failing"
    }
    if [ "$rc" != 0 ] && [ "$notok" = 0 ]; then
      tail -n 20 "$log"
      echo "$p" >> "$name.failing"
    fi
    # Too few tests means the suites were not found.
    [ "$ok" -ge 5 ] || { tail -n 20 "$log"; echo "run.sh: $p ran $ok tests" >&2; exit 1; }
  done
}

echo "== baseline: the system libpcre2-8"
suite system ""
echo "baseline failures (system libpcre2-8): $(sort -u system.failing | paste -sd ' ' -)"

echo "== cg-pcre2"
suite cg-pcre2 "$CG_PCRE2_LIB"
sort -u cg-pcre2.failing | tee -a "$CG_PCRE2_FAILURES" > cg-pcre2.failing.sorted
while read -r id; do
  echo "not ok $id"
  grep -A 6 "^not ok [0-9]* - $id\$" cg-pcre2.*.log | sed 's/^/    /' || true
done < cg-pcre2.failing.sorted
echo "failures on cg-pcre2: $(wc -l < cg-pcre2.failing.sorted | tr -d ' ')"
