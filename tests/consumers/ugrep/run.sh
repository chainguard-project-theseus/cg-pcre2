#!/bin/sh
# tests/consumers/ugrep/run.sh: ugrep's tests/verify.sh on cg-pcre2
# (README.md). Builds ugrep from the tag Wolfi's ugrep.yaml builds, with
# configure finding Wolfi's pcre2-dev, then runs verify.sh as ugrep's
# `make test` does (single-threaded with -J1, then multi-threaded) twice:
# once on the system libpcre2-8 (the baseline, for the log) and once on
# cg-pcre2's. verify.sh stops at its first failure, so run.sh runs a copy
# whose ERR records the failure and goes on. A test id is
# <mode>:<check>, mode J1 or MT and check verify.sh's own description of
# the failed command made a word (its file list dropped); the -P checks
# are the ones that reach libpcre2-8.
set -eu

version=7.8.5
# The tag Wolfi builds (expected-commit f2cc252c011460f6c75b1fb591813b4b6b59c225).
sha256=f080ab6cd9d96a5357570cb60a99e09ebe5eef11cf322c35373dbe815378a1f2
jobs=$(nproc 2> /dev/null || echo 4)

tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://codeload.github.com/Genivia/ugrep/tar.gz/refs/tags/v$version" \
  "$sha256" "ugrep-$version.tar.gz")
tar -xzf "$tarball"
cd "ugrep-$version"

echo "configure ugrep $version"
./configure > ../configure.log 2>&1 || { tail -n 40 ../configure.log; exit 1; }
grep -q '^#define HAVE_PCRE2 1' config.h ||
  { echo "ugrep configured without PCRE2"; exit 1; }
echo "build ugrep $version (-j$jobs)"
make -j"$jobs" > ../build.log 2>&1 || { tail -n 40 ../build.log; exit 1; }
ugrep=$PWD/src/ugrep
readelf -d "$ugrep" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  { echo "$ugrep is not linked against libpcre2-8.so.0"; exit 1; }

# The proof the harness requires: ugrep -P initialized cg-pcre2's library.
sh "$CG_PCRE2_HARNESS" loaded "$ugrep" -P 'HAVE_PCRE2\s' config.h
LD_LIBRARY_PATH=$CG_PCRE2_LIB "$ugrep" --version | head -n 3

# verify.sh, with ERR recording the failure in $VERIFY_ERRORS instead of
# exiting. It must still print ALL TESTS PASSED at its end, so a run that
# stopped early is not mistaken for a clean one.
# shellcheck disable=SC2016 # $1 and $VERIFY_ERRORS are verify.sh's, not ours
sed '/^function ERR() {$/,/^}$/ s/^  exit 1$/  printf "%s\\n" "$1" >> "$VERIFY_ERRORS"; return 0/' tests/verify.sh > tests/verify-all.sh
grep -q 'VERIFY_ERRORS' tests/verify-all.sh || { echo "could not patch verify.sh's ERR"; exit 1; }
chmod +x tests/verify-all.sh
files=$(sed -n 's/^FILES="\(.*\)"$/\1/p' tests/verify.sh)
[ -n "$files" ] || { echo "no FILES in verify.sh"; exit 1; }

# suite NAME LIB: both verify.sh runs with LD_LIBRARY_PATH=LIB; the
# failing ids go to ../NAME.ids.
suite() {
  : > "../$1.ids"
  for mode in J1 MT; do
    opt=
    [ "$mode" = MT ] || opt=-J1
    echo "== tests/verify.sh $opt on $1"
    : > "../$1.$mode.errors"
    rc=0
    (cd tests && LD_LIBRARY_PATH=$2 VERIFY_ERRORS=$CG_PCRE2_WORK/$1.$mode.errors \
      UGREP_ABS_PATH=$ugrep CONFIGH_ABS_PATH=$PWD/../config.h \
      bash ./verify-all.sh $opt) > "../$1.$mode.log" 2>&1 || rc=$?
    grep -E '^Have ' "../$1.$mode.log" | grep -i pcre2 | sed 's/^/  /'
    if [ "$rc" != 0 ] || ! grep -q 'ALL TESTS PASSED' "../$1.$mode.log"; then
      tail -n 20 "../$1.$mode.log"
      echo "verify.sh exited $rc before its end"
      exit 1
    fi
    sed 's/^/  failed: /' "../$1.$mode.errors"
    # The check's description, without the file list, made a word.
    awk -v files=" $files" -v m="$mode" '{
      i = index($0, files); if (i) $0 = substr($0, 1, i - 1) substr($0, i + length(files))
      gsub(/[^A-Za-z0-9.+=-]+/, "_"); print m ":" $0 }' "../$1.$mode.errors" >> "../$1.ids"
  done
  sort -u -o "../$1.ids" "../$1.ids"
}

suite system-libpcre2 ""
echo "baseline failures (system libpcre2-8): $(paste -sd ' ' ../system-libpcre2.ids)"
suite cg-pcre2 "$CG_PCRE2_LIB"
tee -a "$CG_PCRE2_FAILURES" < ../cg-pcre2.ids > /dev/null
echo "failures on cg-pcre2: $(wc -l < ../cg-pcre2.ids | tr -d ' ') $(paste -sd ' ' ../cg-pcre2.ids)"
