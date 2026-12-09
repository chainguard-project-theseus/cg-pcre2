#!/bin/sh
# tests/consumers/openscap/run.sh: OpenSCAP's textfilecontent54 probe
# tests on cg-pcre2 (README.md). Builds OpenSCAP from the release Wolfi's
# openscap.yaml builds (CMake, -DWITH_PCRE2=True, gcrypt), with its tests
# on and the optional dependencies the tests do not need off, then runs
# tests/probes/textfilecontent54 with ctest twice: once on the system
# libpcre2-8 (the baseline, for the log) and once on cg-pcre2's. The
# textfilecontent54 probe matches each OVAL <pattern> with libpcre2-8
# (src/common/oscap_pcre.c). A test id is the test script's name without
# .sh (test_probes_textfilecontent54, ...), with :skip when it skipped,
# and NAME:WANT>GOT when the script asserts its definitions' results and
# fails on cg-pcre2 (the results it wants, libpcre2's answer, and the
# ones oscap printed on cg-pcre2; #1459).
set -eu

version=1.4.6
# The release tarball of the tag Wolfi builds (expected-commit
# af8cd99abf97f9f2c3b44378e144e88df634f56d).
sha256=7c6064ea52bc0002a21ba8d49e33bb25f55c388a06ba60b3c5ba02783b8acf8e
# XML::XPath for the tests' `xpath` (below).
xpath_version=1.48
xpath_sha256=7bc75be36b239e5b2e700a9570d2b53b43093d467f2abe6a743f9ff9093790cd
jobs=$(nproc 2> /dev/null || echo 4)

tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://github.com/OpenSCAP/openscap/releases/download/$version/openscap-$version.tar.gz" \
  "$sha256")
tar -xzf "$tarball"

echo "configure openscap $version"
cmake -S "openscap-$version" -B build -DCMAKE_BUILD_TYPE=Release \
  -DENABLE_TESTS=ON -DENABLE_PERL=OFF -DENABLE_PYTHON3=OFF -DENABLE_DOCS=OFF \
  -DENABLE_OSCAP_UTIL_DOCKER=OFF \
  -DWITH_PCRE2=True -DWITH_CRYPTO=gcrypt > configure.log 2>&1 ||
  { tail -n 40 configure.log; exit 1; }
grep -q -- '-- Using PCRE2' configure.log ||
  { echo "openscap configured without PCRE2"; exit 1; }
echo "build openscap $version (-j$jobs)"
cmake --build build -j"$jobs" > build.log 2>&1 || { tail -n 40 build.log; exit 1; }
oscap=build/utils/oscap
readelf -d build/src/libopenscap.so | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  { echo "libopenscap.so is not linked against libpcre2-8.so.0"; exit 1; }

# The proof the harness requires: oscap initialized cg-pcre2's library (the
# build tree's run wrapper adds build/src to LD_LIBRARY_PATH and keeps
# what is there).
sh "$CG_PCRE2_HARNESS" loaded build/run "$oscap" --version
LD_LIBRARY_PATH=$CG_PCRE2_LIB bash build/run "$oscap" --version | head -n 1

# The tests read their results with XML::XPath's `xpath` (test_common.sh
# requires it). Wolfi has no perl-xml-xpath, so run.sh takes the CPAN
# release, which is pure Perl over Wolfi's perl-xml-parser.
xpath_tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://cpan.metacpan.org/authors/id/M/MA/MANWAR/XML-XPath-$xpath_version.tar.gz" \
  "$xpath_sha256")
tar -xzf "$xpath_tarball"
mkdir -p bin
cat > bin/xpath << WRAP
#!/bin/sh
exec perl '$CG_PCRE2_WORK/XML-XPath-$xpath_version/examples/xpath' "\$@"
WRAP
chmod +x bin/xpath
# test_common.sh resets PATH to the system directories: append bin/.
sed -i "s|^PATH=/sbin:/bin:/usr/sbin:/usr/bin:/usr/local/sbin:/usr/local/bin\$|&:$CG_PCRE2_WORK/bin|" \
  build/tests/test_common.sh
grep -q "^PATH=.*:$CG_PCRE2_WORK/bin\$" build/tests/test_common.sh ||
  { echo "could not add bin/ to test_common.sh's PATH"; exit 1; }
PERL5LIB=$CG_PCRE2_WORK/XML-XPath-$xpath_version/lib
export PERL5LIB
perl -MXML::XPath -e 'print "XML::XPath $XML::XPath::VERSION\n"'

# testxml FILE: copy the last `ctest -T Test` run's Test.xml to FILE (empty
# when there is none).
testxml() {
  cp "build/Testing/$(head -n 1 build/Testing/TAG 2> /dev/null)/Test.xml" "$1" 2> /dev/null ||
    : > "$1"
}

# suite NAME LIB: tests/probes/textfilecontent54 with LD_LIBRARY_PATH=LIB;
# the failing ids go to NAME.ids. -T Test makes ctest record each script's
# exit value (Test.xml, kept as NAME.xml), which its log does not show.
suite() {
  echo "== tests/probes/textfilecontent54 on $1"
  rc=0
  (cd build && LD_LIBRARY_PATH=$2 ctest -T Test -R '^probes/textfilecontent54/' \
    -j"$jobs" --output-on-failure --timeout 600) > "$1.log" 2>&1 || rc=$?
  testxml "$1.xml"
  grep -E '^ *[0-9]+/[0-9]+ Test' "$1.log" | sed 's/^ */  /'
  sed -n '/tests passed/p' "$1.log"
  total=$(sed -n 's/.*tests.* out of \([0-9]*\).*/\1/p' "$1.log")
  [ "${total:-0}" -ge 5 ] || { tail -n 40 "$1.log"; echo "ctest exited $rc after ${total:-no} tests"; exit 1; }
  awk '/^ *[0-9]+\/[0-9]+ Test/ {
      n = $4; sub(/.*\//, "", n); sub(/\.sh$/, "", n)
      if ($0 ~ /\*\*\*Skipped|Not Run/) print n ":skip"
      else if ($0 !~ / Passed /) print n }' "$1.log" | sort -u > "$1.ids"
  if [ -s "$1.ids" ]; then
    sed -n '/^ *[0-9]*\/[0-9]* Test.*\(Failed\|Skipped\|Not Run\|Timeout\)/,/^ *[0-9]*\/[0-9]* Test/p' "$1.log" |
      head -n 200 | sed 's/^/  /'
  fi
}

suite system-libpcre2 ""
echo "baseline failures (system libpcre2-8): $(paste -sd ' ' system-libpcre2.ids)"
suite cg-pcre2 "$CG_PCRE2_LIB"

# pair NAME: ":WANT>GOT" for a test that failed on cg-pcre2, when its
# script asserts definition results (`@definition_id="..." and
# @result="R"`): WANT is those results, GOT the "Definition ID: R" lines
# oscap printed when the test runs again on cg-pcre2 with its own TMPDIR,
# where its mktemp files stay when it fails (each list sorted, joined by
# commas, blanks as _). Nothing otherwise, or when the rerun is not an
# ordinary failure (failed): the id stays the bare name.
pair() {
  want=$(sed -n 's/.*@definition_id="[^"]*" and @result="\([a-z ]*\)".*/\1/p' \
    "openscap-$version/tests/probes/textfilecontent54/$1.sh" | sort | paste -sd , - | tr ' ' _)
  [ -n "$want" ] || return 0
  d=$CG_PCRE2_WORK/rerun/$1
  rm -rf "$d"
  mkdir -p "$d"
  (cd build && TMPDIR=$d LD_LIBRARY_PATH=$CG_PCRE2_LIB \
    ctest -T Test -R "^probes/textfilecontent54/$1\\.sh\$" --timeout 600) > "$d.log" 2>&1 || true
  testxml "$d.xml"
  failed "$d.log" "$d.xml" "$1" || return 0
  got=$(cat "$d"/* 2> /dev/null | sed -n 's/^Definition [^ ]*: \([a-z ]*\)$/\1/p' |
    sort | paste -sd , - | tr ' ' _)
  [ -z "$got" ] || echo ":$want>$got"
}
# failed LOG XML NAME: an ordinary assertion failure of NAME's script:
# ctest reported ***Failed in LOG (not a timeout, an exception or no
# result) and recorded an exit value from 1 to 127 in XML. A bash script
# whose oscap died of a signal exits 128 and up, which ctest also calls
# ***Failed, so that is not ordinary.
failed() {
  grep -q "Test *#[0-9]*: probes/textfilecontent54/$3\\.sh *\\.*\\*\\*\\*Failed" "$1" 2> /dev/null ||
    return 1
  v=$(awk -v n="probes/textfilecontent54/$3.sh" '
    /<Name>/ { cur = $0; gsub(/.*<Name>|<\/Name>.*/, "", cur) }
    /name="Exit Value"/ { take = (cur == n); next }
    take && /<Value>/ { v = $0; gsub(/.*<Value>|<\/Value>.*/, "", v); print v; exit }' "$2" 2> /dev/null)
  case $v in
    '' | *[!0-9]*) return 1 ;;
  esac
  [ "$v" -ge 1 ] && [ "$v" -le 127 ]
}
# Only an ordinary failure, in the suite's run and in the rerun (pair),
# gets a pair; anything else keeps the bare name, which no pinned line
# matches.
while read -r t; do
  case $t in
    *:*) echo "$t" ;;
    *) if failed cg-pcre2.log cg-pcre2.xml "$t"; then
         p=$(pair "$t")
         echo "$t$p"
       else
         echo "$t"
       fi ;;
  esac
done < cg-pcre2.ids > cg-pcre2.pairs
sed 's/^/  failed: /' cg-pcre2.pairs
tee -a "$CG_PCRE2_FAILURES" < cg-pcre2.pairs > /dev/null
echo "failures on cg-pcre2: $(wc -l < cg-pcre2.ids | tr -d ' ') $(paste -sd ' ' cg-pcre2.ids)"
