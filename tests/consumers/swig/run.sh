#!/bin/sh
# tests/consumers/swig/run.sh: swig's regex renaming on cg-pcre2 (README.md).
# Builds swig from the tag Wolfi's swig.yaml builds, against Wolfi's
# pcre2-dev, with Python 3 as its one target language, then runs the
# Examples/test-suite cases whose interface files use %rename("%(regex:
# ...)s") or regexmatch / notregexmatch (rename_pcre_encoder,
# rename_pcre_enum, ...) twice: once on the system libpcre2-8 (the
# baseline, for the log) and once on cg-pcre2's. swig runs the regexes
# itself, when it generates the wrapper, so each case's generated
# <case>_wrap.cxx and <case>.py are also compared between the two runs. A
# test id is <case> for a failed test case and <case>:wrapper for
# generated code that differs from the baseline's.
set -eu

version=4.5.1
# The tag Wolfi builds (expected-commit 88649f559942c29a228fa783dd01581e217bcb20).
sha256=dd219a0c8947afe63b818892304390427c2ee7f6edfa1a37853d4efd891982be
jobs=$(nproc 2> /dev/null || echo 4)

tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://codeload.github.com/swig/swig/tar.gz/refs/tags/v$version" \
  "$sha256" "swig-$version.tar.gz")
tar -xzf "$tarball"
cd "swig-$version"

echo "configure swig $version"
sh ./autogen.sh > ../autogen.log 2>&1 || { tail -n 40 ../autogen.log; exit 1; }
./configure --without-alllang --with-python3=python3.13 > ../configure.log 2>&1 ||
  { tail -n 40 ../configure.log; exit 1; }
grep -q '^#define HAVE_PCRE 1' Source/Include/swigconfig.h ||
  { echo "swig configured without PCRE2"; exit 1; }
echo "build swig $version (-j$jobs)"
make -j"$jobs" swig > ../build.log 2>&1 || { tail -n 40 ../build.log; exit 1; }
swig=$PWD/swig
readelf -d "$swig" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  { echo "$swig is not linked against libpcre2-8.so.0"; exit 1; }

# The proof the harness requires: swig -pcreversion initialized cg-pcre2's
# library and names it.
sh "$CG_PCRE2_HARNESS" loaded "$swig" -pcreversion
LD_LIBRARY_PATH=$CG_PCRE2_LIB "$swig" -pcreversion
LD_LIBRARY_PATH=$CG_PCRE2_LIB "$swig" -pcreversion | grep -q '(cg)' ||
  { echo "swig -pcreversion does not name cg-pcre2"; exit 1; }

# The cases: every test-suite interface file that uses a regex rename.
cases=$(grep -l -E 'regex:|regexmatch' Examples/test-suite/*.i |
  sed 's,.*/,,; s,\.i$,,' | sort)
echo "cases: $(echo "$cases" | paste -sd ' ' -)"
[ "$(echo "$cases" | wc -l)" -ge 2 ] || { echo "no regex test cases"; exit 1; }
tdir=Examples/test-suite/python

# suite NAME LIB: each case with LD_LIBRARY_PATH=LIB (swig and the python
# runme get it); failing ids go to ../NAME.ids, generated code to
# ../NAME.gen/.
suite() {
  echo "== swig python test-suite on $1"
  : > "../$1.ids"
  rm -rf "../$1.gen"
  mkdir "../$1.gen"
  for c in $cases; do
    kind=cpptest
    grep -q -E "^[[:space:]]+$c( |\\\\|$)" Examples/test-suite/common.mk ||
      { echo "$c is not in common.mk"; exit 1; }
    # C_TEST_CASES are .ctest; every other case is C++.
    awk -v c="$c" '/^C_TEST_CASES/ { s = 1 } s && $1 == c { f = 1 } s && !/\\$/ { s = 0 } END { exit !f }' \
      Examples/test-suite/common.mk && kind=ctest
    rm -f "$tdir/${c}_wrap.c" "$tdir/${c}_wrap.cxx" "$tdir/$c.py"
    rc=0
    LD_LIBRARY_PATH=$2 make -C "$tdir" "$c.$kind" > "../$1.$c.log" 2>&1 || rc=$?
    for f in "$tdir/${c}_wrap.c" "$tdir/${c}_wrap.cxx" "$tdir/$c.py"; do
      [ ! -f "$f" ] || cp "$f" "../$1.gen/"
    done
    if [ "$rc" = 0 ]; then
      if [ -f "Examples/test-suite/python/${c}_runme.py" ]; then
        echo "ok $c (generated, compiled, ${c}_runme.py ran)"
      else
        echo "ok $c (generated and compiled; no runme)"
      fi
    else
      echo "not ok $c"
      tail -n 20 "../$1.$c.log" | sed 's/^/  /'
      echo "$c" >> "../$1.ids"
    fi
  done
}

suite system-libpcre2 ""
echo "baseline failures (system libpcre2-8): $(paste -sd ' ' ../system-libpcre2.ids)"
suite cg-pcre2 "$CG_PCRE2_LIB"
for c in $cases; do
  # A case that passed must have generated its wrapper.
  grep -qx "$c" ../cg-pcre2.ids || [ -f "../cg-pcre2.gen/${c}_wrap.cxx" ] || [ -f "../cg-pcre2.gen/${c}_wrap.c" ] ||
    { echo "swig generated no wrapper for $c"; exit 1; }
  for f in "${c}_wrap.c" "${c}_wrap.cxx" "$c.py"; do
    if [ -f "../system-libpcre2.gen/$f" ] || [ -f "../cg-pcre2.gen/$f" ]; then
      if ! cmp -s "../system-libpcre2.gen/$f" "../cg-pcre2.gen/$f"; then
        echo "not ok $c:wrapper: $f differs from the baseline's"
        diff -u "../system-libpcre2.gen/$f" "../cg-pcre2.gen/$f" | head -n 20 | sed 's/^/  /' || true
        echo "$c:wrapper" >> ../cg-pcre2.ids
      fi
    fi
  done
done
sort -u ../cg-pcre2.ids | tee -a "$CG_PCRE2_FAILURES" > ../cg-pcre2.sorted
echo "failures on cg-pcre2: $(wc -l < ../cg-pcre2.sorted | tr -d ' ') $(paste -sd ' ' ../cg-pcre2.sorted)"
