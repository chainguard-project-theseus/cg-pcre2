#!/bin/sh
# tests/consumers/suricata/run.sh: Suricata's built-in unit tests on cg-pcre2
# (README.md). Builds the Suricata release Wolfi ships with
# --enable-unittests against Wolfi's pcre2-dev, then runs `suricata -u`
# twice: once on the system libpcre2-8 (the baseline, for the log) and once
# on cg-pcre2's. Suricata parses the options of almost every rule keyword with
# a PCRE2 regex and runs `pcre:` and `pcrexform` through pcre2_match, so
# the whole suite is the regex-relevant subset; it runs in seconds.
# SURICATA_UNITTESTS=REGEX narrows it to the tests REGEX matches (`-U`).
# Test ids are the unit test names (their first word); NAME:crash is a run
# that died in or after test NAME.
set -eu

# Wolfi suricata-8.0.4-r2 (prebuilt in Wolfi, no YAML on wolfi-dev/os main).
version=8.0.4
sha256=81cee7bae69848a9751b2ce0867620eefa52b192e79c20b5eac897600b28b191
jobs=$(nproc 2> /dev/null || echo 4)
filter=${SURICATA_UNITTESTS:-}

tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://www.openinfosecfoundation.org/download/suricata-$version.tar.gz" "$sha256")
tar -xzf "$tarball"
cd "suricata-$version"

# --disable-af-xdp: no libxdp in Wolfi's dev packages; --disable-shared:
# only the suricata binary is needed.
echo "configure suricata $version"
./configure --enable-unittests --disable-gccmarch-native \
  --disable-suricata-update --disable-af-xdp --disable-shared \
  > ../configure.log 2>&1 || { tail -n 40 ../configure.log; exit 1; }
grep -E '^ *(PCRE jit|Unit tests enabled|Rust compiler version):' ../configure.log
grep -Eq '^ *Unit tests enabled: *yes' ../configure.log ||
  { echo "suricata configured without unit tests"; exit 1; }
echo "build suricata $version (-j$jobs)"
start=$(date +%s)
make -j"$jobs" > ../build.log 2>&1 || { tail -n 40 ../build.log; exit 1; }
echo "built in $(($(date +%s) - start))s"
suricata=$PWD/src/suricata
readelf -d "$suricata" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  { echo "$suricata is not linked against libpcre2-8.so.0"; exit 1; }

# The proof the harness requires: suricata initialized cg-pcre2's library.
sh "$CG_PCRE2_HARNESS" loaded "$suricata" -u -U '^DetectPcreParseTest01$'
LD_LIBRARY_PATH=$CG_PCRE2_LIB "$suricata" --build-info | grep -i pcre || true

# Suricata limits every pcre: keyword with pcre2_set_match_limit and the
# old name of the depth limit, pcre2_set_recursion_limit (detect-pcre.c).
# The binary is linked with BIND_NOW, so the loader binds both at start:
# check they bind to cg-pcre2's library.
ld=$CG_PCRE2_WORK/bindings
mkdir -p "$ld"
LD_DEBUG=bindings LD_DEBUG_OUTPUT=$ld/ld LD_LIBRARY_PATH=$CG_PCRE2_LIB \
  "$suricata" -u -U '^DetectPcreParseTest01$' > /dev/null 2>&1 || true
for sym in pcre2_set_match_limit_8 pcre2_set_recursion_limit_8; do
  if cat "$ld"/ld.* | grep "symbol \`$sym'" | grep -q "to $CG_PCRE2_LIB/libpcre2-8\.so\.0"; then
    echo "ok bind/$sym: $CG_PCRE2_LIB/libpcre2-8.so.0"
  else
    echo "not ok bind/$sym: not bound to cg-pcre2's library"
    echo "bind/$sym" >> "$CG_PCRE2_FAILURES"
  fi
done

# suite NAME LIBDIR: run the unit tests with LD_LIBRARY_PATH=LIBDIR and
# write the failing ids to ../NAME.failures. A test prints
# "Test NAME... : pass|FAILED" on stdout, though other output may come
# between the name and the result; log messages go to stderr.
suite() {
  echo "== suricata -u${filter:+ -U \"$filter\"} on $1"
  rc=0
  start=$(date +%s)
  if [ -n "$filter" ]; then
    LD_LIBRARY_PATH=$2 timeout 1800 "$suricata" -u -U "$filter" \
      > "../$1.out" 2> "../$1.err" || rc=$?
  else
    LD_LIBRARY_PATH=$2 timeout 1800 "$suricata" -u \
      > "../$1.out" 2> "../$1.err" || rc=$?
  fi
  awk '/^Test / { cur = $2 } /(^|: )FAILED$/ { print cur }' "../$1.out" \
    > "../$1.failures"
  # Some tests print PASSED/FAILED lines of their own: the summary is the
  # last block.
  passed=$(sed -n '/^==== TEST RESULTS ====$/,$ s/^PASSED: //p' "../$1.out" | tail -n 1)
  failed=$(sed -n '/^==== TEST RESULTS ====$/,$ s/^FAILED: //p' "../$1.out" | tail -n 1)
  if [ -z "$passed" ] || [ -z "$failed" ]; then
    # No summary: the run died. Blame the last test it started.
    last=$(awk '/^Test / { cur = $2 } END { print cur }' "../$1.out")
    echo "suricata -u exited $rc without a summary after ${last:-no test}"
    tail -n 20 "../$1.err"
    echo "${last:-start}:crash" >> "../$1.failures"
  else
    echo "$passed passed, $failed failed (exit $rc) in $(($(date +%s) - start))s"
    n=$(wc -l < "../$1.failures" | tr -d ' ')
    [ "$n" = "$failed" ] || {
      echo "found $n failing tests in the output, the summary says $failed"
      exit 1
    }
    # A short run would hide failures: the pcre tests must be among them.
    npcre=$(grep -c '^Test DetectPcre' "../$1.out" || true)
    if [ -z "$filter" ] && { [ $((passed + failed)) -lt 2500 ] || [ "$npcre" -lt 30 ]; }; then
      echo "only $((passed + failed)) tests ran, $npcre of them DetectPcre tests"
      exit 1
    fi
  fi
}

suite system-libpcre2 ""
echo "baseline failures (system libpcre2-8): $(paste -sd ' ' ../system-libpcre2.failures)"

suite cg-pcre2 "$CG_PCRE2_LIB"
sort -u ../cg-pcre2.failures | tee -a "$CG_PCRE2_FAILURES" | sed 's/^/  failed: /'
echo "failures on cg-pcre2: $(wc -l < ../cg-pcre2.failures | tr -d ' ')"
