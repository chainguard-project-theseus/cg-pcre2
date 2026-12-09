#!/bin/sh
# tests/consumers/glib/run.sh: GLib's GRegex tests on cg-pcre2 (README.md).
# Builds the GLib release Wolfi ships with meson against Wolfi's pcre2-dev
# (the system libpcre2-8, no subproject fallback), then runs every GTest
# case of glib/tests/regex, plus the GRegex cases of glib/tests/autoptr
# and gobject/tests/boxed, one process per case: once on the system
# libpcre2-8 (the baseline, for the log) and once on cg-pcre2's. A case that
# fails on cg-pcre2 is appended to $CG_PCRE2_FAILURES as its GTest path,
# with the error code it wanted and the answer it got when it failed a
# g_assert_error (pair).
set -eu

version=2.90.1
sha256=93c941aa17d5eb1d53fe838365f29a8b4e539c222a256d974ec8f30fc413e396
jobs=$(nproc 2> /dev/null || echo 4)

tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://download.gnome.org/sources/glib/${version%.*}/glib-$version.tar.xz" "$sha256")
xz -dc "$tarball" | tar -xf -
cd "glib-$version"

# Only what the three test programs need. --wrap-mode=nofallback: meson
# must use the system libpcre2-8 (pcre2-dev), never the bundled pcre2 wrap.
echo "configure glib $version"
meson setup _build --buildtype=debugoptimized --wrap-mode=nofallback \
  -Dtests=true -Dintrospection=disabled -Ddocumentation=false \
  -Dman-pages=disabled -Dlibmount=disabled -Dselinux=disabled \
  -Dsysprof=disabled -Dlibelf=disabled -Dnls=disabled -Dxattr=false \
  > ../configure.log 2>&1 || { tail -n 40 ../configure.log; exit 1; }
grep -E 'libpcre2-8 found: YES' ../configure.log ||
  { echo "glib configured without the system libpcre2-8"; exit 1; }
targets="glib/tests/regex glib/tests/autoptr gobject/tests/boxed"
echo "build $targets (-j$jobs)"
start=$(date +%s)
# shellcheck disable=SC2086
ninja -C _build -j"$jobs" $targets > ../build.log 2>&1 ||
  { tail -n 40 ../build.log; exit 1; }
echo "built in $(($(date +%s) - start))s"
b=$PWD/_build
readelf -d "$b/glib/libglib-2.0.so.0" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  { echo "libglib-2.0 is not linked against libpcre2-8.so.0"; exit 1; }

# The proof the harness requires: the regex tests initialized cg-pcre2's
# library (through the built libglib-2.0, which the test finds by RUNPATH).
sh "$CG_PCRE2_HARNESS" loaded "$b/glib/tests/regex" -p /regex/new/1

# cases PROGRAM [PATH-PREFIX...]: PROGRAM's GTest paths, all of them or
# those under the prefixes. -l prints TAP: "# /path" per case.
cases() {
  prog=$1
  shift
  "$prog" -l | sed -n 's|^# \(/.*\)$|\1|p' > ../list.tmp
  if [ $# = 0 ]; then
    cat ../list.tmp
  else
    for p in "$@"; do grep -x -e "$p" -e "$p/.*" ../list.tmp; done
  fi
}
cases "$b/glib/tests/regex" | sed "s|^|glib/tests/regex |" > ../cases
cases "$b/glib/tests/autoptr" /autoptr/g_regex /autoptr/g_match_info |
  sed "s|^|glib/tests/autoptr |" >> ../cases
cases "$b/gobject/tests/boxed" /boxed/regex /boxed/matchinfo |
  sed "s|^|gobject/tests/boxed |" >> ../cases
n=$(wc -l < ../cases | tr -d ' ')
# A short list would hide failures (glib/tests/regex alone has 857).
[ "$n" -ge 850 ] || { echo "only $n test cases listed"; exit 1; }

# pair OUT: ":WANT>CODE:CRC" when a case's first failed assertion is a
# g_assert_error ("assertion failed (error == (QUARK, 136)): MESSAGE
# (QUARK, 4)"): the error code the case wants, which is libpcre2's
# answer, then the code GLib reported on cg-pcre2 and the cksum CRC of its
# message (cg-pcre2's error text and offset), so expected-failures.txt
# pins both answers (#1459). Nothing for any other failure: the id is
# then the bare path, which no listed pair matches.
pair() {
  e=$(grep -m 1 '^ERROR:.*: assertion failed ([^ ]* == (.*, -*[0-9]*)): .* (.*, -*[0-9]*)$' "$1") || return 0
  want=$(echo "$e" | sed 's/^[^(]*assertion failed ([^ ]* == ([^,]*, \(-*[0-9]*\))): .*/\1/')
  rest=${e#*)): }
  got=$(echo "$rest" | sed 's/.* ([^,]*, \(-*[0-9]*\))$/\1/')
  echo ":$want>$got:$(printf '%s' "${rest% (*}" | cksum | cut -d' ' -f1)"
}

# suite NAME LIBDIR: run every case in its own process (a failed GTest
# assertion aborts the whole program) with LD_LIBRARY_PATH=LIBDIR, and
# write the failing paths to ../NAME.failures. Output goes to ../NAME.log.
suite() {
  echo "== $n GRegex test cases on $1"
  : > "../$1.failures"
  : > "../$1.log"
  pass=0 skip=0
  start=$(date +%s)
  while read -r prog path; do
    rc=0
    LD_LIBRARY_PATH=$2 timeout 120 "$b/$prog" --tap -p "$path" \
      > ../case.out 2>&1 || rc=$?
    if [ "$rc" = 0 ] && grep -q '^ok ' ../case.out; then
      if grep -q '^ok .*# SKIP' ../case.out; then
        skip=$((skip + 1))
        echo "SKIPPED $path: $(grep '^ok .*# SKIP' ../case.out)" >> "../$1.log"
      else
        pass=$((pass + 1))
      fi
    else
      # Only an ordinary assertion failure (GTest aborts: exit 134) gets
      # a pair; a timeout (124) or another crash keeps the bare path.
      p=
      [ "$rc" != 134 ] || p=$(pair ../case.out)
      echo "$path$p" >> "../$1.failures"
      { echo "FAILED $path (exit $rc)"; tail -n 20 ../case.out; } >> "../$1.log"
    fi
  done < ../cases
  echo "$pass passed, $skip skipped, $(wc -l < "../$1.failures" | tr -d ' ') failed" \
    "in $(($(date +%s) - start))s"
}

suite system-libpcre2 ""
echo "baseline failures (system libpcre2-8): $(paste -sd ' ' ../system-libpcre2.failures)"
grep '^SKIPPED' ../system-libpcre2.log | sed 's/^/  /' || true

suite cg-pcre2 "$CG_PCRE2_LIB"
sort -u ../cg-pcre2.failures | tee -a "$CG_PCRE2_FAILURES" > /dev/null
# Indented, so they do not read as the harness's own PASS/FAIL lines.
sed 's/^/  /' ../cg-pcre2.log
echo "failures on cg-pcre2: $(wc -l < ../cg-pcre2.failures | tr -d ' ')"
