#!/bin/sh
# tests/consumers/fish/run.sh: fish's test suite on cg-pcre2's libpcre2-32
# (README.md). Builds fish from the tag Wolfi's fish.yaml builds, with
# cargo against Wolfi's pcre2-dev (pcre2-sys finds the system libraries
# with pkg-config; PCRE2_SYS_STATIC=0 rules out its bundled copy), checks
# with ldd and readelf that fish links the system libpcre2-32.so.0 and
# carries no PCRE2 of its own, then runs every tests/checks/*.fish twice:
# once on the system library (the baseline, printed) and once on cg-pcre2's,
# whose failing checks (checks/<name>.fish) go to $CG_PCRE2_FAILURES.
set -eu

version=4.9.3
# GitHub's tag archive; the tag is Wolfi's expected-commit
# 6cf31373e9468f1a261319aceb8730e5d1c47e58.
sha256=9aac04d7be06e9f7bb41c9162e8804857cadbfbfcb4012fb3d4f591fc19b25be
jobs=$(nproc 2> /dev/null || echo 4)
lib=$CG_PCRE2_LIB

tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://codeload.github.com/fish-shell/fish-shell/tar.gz/refs/tags/$version" \
  "$sha256" "fish-$version.tar.gz")
tar -xzf "$tarball"
cd "fish-shell-$version"

# Wolfi builds through CMake, which runs this cargo build with the default
# features; FISH_BUILD_DOCS=0 skips the man pages (sphinx), which no check
# here needs.
echo "build fish $version (cargo build --release, -j$jobs)"
start=$(date +%s)
PCRE2_SYS_STATIC=0 FISH_BUILD_DOCS=0 CARGO_TARGET_DIR=$PWD/target \
  cargo build --locked --release -j"$jobs" > ../build.log 2>&1 ||
  { tail -n 40 ../build.log; exit 1; }
echo "built in $(($(date +%s) - start))s"
bin=$PWD/target/release
fish=$bin/fish

# Built against the system library, not pcre2-sys's bundled PCRE2: the
# loader resolves libpcre2-32.so.0 for fish (ldd), it is a NEEDED entry,
# fish defines no pcre2_*_32 function itself, and pcre2-sys built no
# static library.
ldd "$fish" > ../ldd.txt 2>&1 || { cat ../ldd.txt; exit 1; }
sed 's/^/  /' ../ldd.txt
grep -q 'libpcre2-32\.so\.0 => /' ../ldd.txt ||
  { echo "ldd: $fish does not load libpcre2-32.so.0 (bundled PCRE2?)"; exit 1; }
readelf -d "$fish" > ../dynamic.txt
grep -q 'NEEDED.*\[libpcre2-32\.so\.0\]' ../dynamic.txt ||
  { echo "$fish has no NEEDED libpcre2-32.so.0"; exit 1; }
if readelf -Ws "$fish" | awk '$7 != "UND" && $8 ~ /^pcre2_.*_32$/' | grep -q .; then
  echo "$fish defines pcre2_*_32 functions: it carries a bundled PCRE2"; exit 1
fi
if find target/release/build -name 'libpcre2-*.a' | grep -q .; then
  echo "pcre2-sys built its bundled PCRE2: $(find target/release/build -name 'libpcre2-*.a')"
  exit 1
fi
# fish's regexes are all UTF-32 (the utf32 feature of fish's rust-pcre2
# fork); it needs libpcre2-8 too only if the linker kept it.
libs="--lib libpcre2-32.so.0"
if grep -q 'NEEDED.*\[libpcre2-8\.so\.0\]' ../dynamic.txt; then
  libs="$libs --lib libpcre2-8.so.0"
fi
echo "fish needs: $(sed -n 's/.*NEEDED.*\[\(libpcre2-[^]]*\)\]/\1/p' ../dynamic.txt | paste -sd ' ' -)"

# The proof the harness requires: fish's `string match -r` initialized
# cg-pcre2's libpcre2-32 (and libpcre2-8, if fish needs it).
probe='string match -r "a(b+)" xabbc'
# shellcheck disable=SC2086 # one word per argument
sh "$CG_PCRE2_HARNESS" loaded $libs "$fish" --no-config -c "$probe"
got=$(LD_LIBRARY_PATH=$lib "$fish" --no-config -c "$probe" | paste -sd ' ' -)
[ "$got" = "abb bb" ] || { echo "fish -c '$probe' on cg-pcre2 printed '$got'"; exit 1; }

# Negative: with cg-pcre2's libpcre2-32 taken out of a copy of the swap
# directory, the loader falls back to the system's, and `loaded` must fail
# on it. A scratch CG_PCRE2_WORK keeps a wrong pass from counting as the
# proof above.
neg=$CG_PCRE2_WORK/no-32
mkdir -p "$neg/lib" "$neg/work"
cp -P "$lib"/libpcre2-*.so* "$neg/lib/"
rm -f "$neg/lib"/libpcre2-32.so*
# shellcheck disable=SC2086 # one word per argument
if CG_PCRE2_LIB=$neg/lib CG_PCRE2_WORK=$neg/work \
  sh "$CG_PCRE2_HARNESS" loaded $libs "$fish" --no-config -c "$probe" > "$neg/log" 2>&1; then
  cat "$neg/log"
  echo "run.sh: loaded passed without cg-pcre2's libpcre2-32.so.0"
  exit 1
fi
grep -q "not cg-pcre2's libpcre2-32.so.0" "$neg/log" ||
  { cat "$neg/log"; echo "run.sh: loaded failed for another reason"; exit 1; }
echo "negative: without cg-pcre2's libpcre2-32, $(cat "$neg/log")"

# isolated COMMAND [ARG...]: run COMMAND in a session of its own, and as
# nobody when root.
#
# - fish's job control needs a process group it can see: in the check's
#   guest the step's group lies outside its PID namespace, getpgrp()
#   returns 0 there, and wait.fish panics while cmdsub-limit.fish hangs, on
#   either library. setsid() gives the test driver its own group.
# - The checks of permission errors (cd, path filter --perm, ulimit, the
#   unreadable config and cwd ones, fish_indent -w, the root prompt in
#   fish_config) cannot pass as root, so as root the suite runs as nobody
#   (65534, no supplementary groups, USER=nobody for fish_is_root_user).
#   The tree fish was built in stays read-only to it; test_driver.py works
#   in a temporary directory under /tmp.
isolated() {
  python3 -c 'import os, sys
try:
    os.setsid()
except OSError:
    pass
if os.getuid() == 0:
    os.environ.update(USER="nobody", LOGNAME="nobody", TMPDIR="/tmp")
    os.setgroups([])
    os.setgid(65534)
    os.setuid(65534)
os.execvp(sys.argv[1], sys.argv[1:])' "$@"
}

# suite NAME LIB: run tests/test_driver.py on every tests/checks/*.fish
# with LD_LIBRARY_PATH=LIB, and write the failing checks to ../NAME.ids.
# test_driver.py colours its results whatever the output is; the escapes
# are stripped before parsing.
suite() {
  echo "== tests/checks on $1 (uid $(isolated id -u))"
  rc=0
  # A whole run takes under a minute; timeout turns a hung check into a
  # harness error that names the checks that never finished.
  (cd tests && isolated env LD_LIBRARY_PATH="$2" timeout 600 python3 test_driver.py \
    --max-concurrency "$jobs" "$bin" checks/*.fish) > "../$1.raw" 2>&1 || rc=$?
  tr -d '\033' < "../$1.raw" | sed 's/\[[0-9;]*m//g' > "../$1.log"
  awk '$1 ~ /^checks\/.*\.fish$/ && $2 ~ /^(PASSED|FAILED|SKIPPED)$/ { print $1, $2 }' \
    "../$1.log" > "../$1.results"
  passed=$(grep -c ' PASSED$' "../$1.results" || true)
  failed=$(grep -c ' FAILED$' "../$1.results" || true)
  skipped=$(grep -c ' SKIPPED$' "../$1.results" || true)
  echo "test_driver.py: exit $rc, $passed passed, $failed failed, $skipped skipped"
  echo "skipped (a tool or platform they require is missing): $(awk '$2 == "SKIPPED" { print $1 }' "../$1.results" | paste -sd ' ' -)"
  # 0 and 1 are the driver's verdicts; anything else (a missing binary, a
  # crash) is a harness error, as is a run where the string and regex
  # checks did not run or most checks are missing.
  if { [ "$rc" != 0 ] && [ "$rc" != 1 ]; } || [ $((passed + failed)) -lt 150 ]; then
    tail -n 40 "../$1.log" | cut -c1-200
    echo "failed: $(awk '$2 == "FAILED" { print $1 }' "../$1.results" | paste -sd ' ' -)"
    cut -d' ' -f1 "../$1.results" | sort > "../$1.done"
    (cd tests && ls checks/*.fish) | sort | comm -23 - "../$1.done" > "../$1.unfinished"
    echo "unfinished: $(paste -sd ' ' "../$1.unfinished")"
    echo "tests/checks did not run"
    exit 1
  fi
  for c in string string-advanced regex-import; do
    grep -Eq "^checks/$c\.fish (PASSED|FAILED)$" "../$1.results" ||
      { echo "checks/$c.fish did not run"; exit 1; }
  done
  awk '$2 == "FAILED" { print $1 }' "../$1.results" | sort -u > "../$1.ids"
  if [ "$rc" = 1 ] && [ ! -s "../$1.ids" ]; then
    tail -n 40 "../$1.log"
    echo "test_driver.py failed without naming a check"
    exit 1
  fi
  # The failing checks' littlecheck reports.
  if [ -s "../$1.ids" ]; then
    awk '$1 ~ /^checks\/.*\.fish$/ && $2 ~ /^(PASSED|FAILED|SKIPPED)$/ { show = ($2 == "FAILED") }
      show { print "  " substr($0, 1, 200) }' "../$1.log"
  fi
}

suite system-libpcre2 ""
echo "baseline failures (system libpcre2-32): $(paste -sd ' ' ../system-libpcre2.ids)"
suite cg-pcre2 "$lib"
tee -a "$CG_PCRE2_FAILURES" < ../cg-pcre2.ids > /dev/null
echo "failures on cg-pcre2: $(wc -l < ../cg-pcre2.ids | tr -d ' ') $(paste -sd ' ' ../cg-pcre2.ids)"
