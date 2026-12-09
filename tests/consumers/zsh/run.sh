#!/bin/sh
# tests/consumers/zsh/run.sh: zsh's zsh/pcre module tests on cg-pcre2
# (README.md). Builds zsh from the git tag Wolfi's zsh.yaml builds, with
# Wolfi's configure options (--enable-pcre, --enable-multibyte, ...)
# against Wolfi's pcre2-dev, then runs Test/V07pcre.ztst twice: once on the
# system libpcre2-8 (the baseline, for the log) and once on cg-pcre2's. Test
# ids are V07pcre:<case>, the case's description made a word; V07pcre:file
# when the file failed without naming a case.
set -eu

version=5.9.2
# github.com/zsh-users/zsh is the mirror of git.code.sf.net/p/zsh/code;
# the tag is Wolfi's expected-commit ddee3e7a751a4f03d5a1041fd44bb7af7bc0cebb.
sha256=e10993e2cc3d43b770c6ceeb56919c18f428697b5f4c6833ede8977df10ac8ae
jobs=$(nproc 2> /dev/null || echo 4)

tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://codeload.github.com/zsh-users/zsh/tar.gz/refs/tags/zsh-$version" \
  "$sha256" "zsh-$version.tar.gz")
tar -xzf "$tarball"
cd "zsh-zsh-$version"

echo "configure zsh $version"
autoreconf -fi > ../autoreconf.log 2>&1 || { tail -n 40 ../autoreconf.log; exit 1; }
./configure --prefix=/usr --enable-etcdir=/etc/zsh --enable-pcre \
  --enable-multibyte --enable-function-subdirs --enable-zsh-secure-free \
  --sysconfdir=/etc --with-tcsetpgrp > ../configure.log 2>&1 ||
  { tail -n 40 ../configure.log; exit 1; }
grep -q '^name=zsh/pcre .*link=dynamic' config.modules ||
  { grep 'zsh/pcre' config.modules; echo "zsh/pcre is not built as a module"; exit 1; }
# Only the shell and its modules: the docs need yodl (Wolfi patches the
# doc build out instead).
echo "build zsh $version (-j$jobs)"
make -C Src -j"$jobs" > ../build.log 2>&1 || { tail -n 40 ../build.log; exit 1; }
zsh=$PWD/Src/zsh
pcre_so=$PWD/Src/Modules/pcre.so
readelf -d "$pcre_so" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  { echo "$pcre_so is not linked against libpcre2-8.so.0"; exit 1; }
# Test/Makefile's check installs the modules into Test/Modules; do it once
# here, so both runs below use the same tree.
make MODDIR="$PWD/Test/Modules" install.modules > ../modules.log 2>&1 ||
  { tail -n 40 ../modules.log; exit 1; }

# The proof the harness requires: zsh's pcre module initialized cg-pcre2's
# library.
sh "$CG_PCRE2_HARNESS" loaded "$zsh" -f -c \
  "module_path=($PWD/Test/Modules); zmodload zsh/pcre; pcre_compile a; pcre_match a"

# suite NAME LIB: run Test/V07pcre.ztst (ZTST_continue: on past a failing
# case) with LD_LIBRARY_PATH=LIB, and write the failing ids to ../NAME.ids.
suite() {
  echo "== Test/V07pcre.ztst on $1"
  rc=0
  (cd Test && LD_LIBRARY_PATH=$2 ZTST_continue=1 ZTST_verbose=1 \
    ZTST_testlist=V07pcre.ztst ZTST_srcdir=. ZTST_exe="$zsh" \
    "$zsh" +Z -f ./runtests.zsh) > "../$1.log" 2>&1 || rc=$?
  ran=$(grep -c '^Running test: ' "../$1.log" || true)
  echo "runtests.zsh: exit $rc, $ran test cases"
  # The module must have loaded: ztst skips the whole file otherwise.
  if grep -q ', 1 skipped$' "../$1.log" || [ "$ran" -lt 10 ]; then
    tail -n 40 "../$1.log"
    echo "V07pcre.ztst did not run"
    exit 1
  fi
  sed -n 's/^Was testing: //p' "../$1.log" |
    awk '{ s = tolower($0); gsub(/[^a-z0-9]+/, "-", s); gsub(/^-|-$/, "", s); print "V07pcre:" s }' |
    sort -u > "../$1.ids"
  if [ "$rc" != 0 ] && [ ! -s "../$1.ids" ]; then echo V07pcre:file > "../$1.ids"; fi
  if [ -s "../$1.ids" ]; then
    grep -B 2 -A 12 '^Test .* failed' "../$1.log" | sed 's/^/  /' || true
  fi
}

suite system-libpcre2 ""
echo "baseline failures (system libpcre2-8): $(paste -sd ' ' ../system-libpcre2.ids)"
suite cg-pcre2 "$CG_PCRE2_LIB"
tee -a "$CG_PCRE2_FAILURES" < ../cg-pcre2.ids > /dev/null
echo "failures on cg-pcre2: $(wc -l < ../cg-pcre2.ids | tr -d ' ') $(paste -sd ' ' ../cg-pcre2.ids)"
