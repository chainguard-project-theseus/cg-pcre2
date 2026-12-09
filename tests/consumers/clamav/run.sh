#!/bin/sh
# tests/consumers/clamav/run.sh: ClamAV's PCRE tests on cg-pcre2 (README.md).
# Builds the ClamAV 1.5 release Wolfi ships with -DENABLE_TESTS=ON against
# Wolfi's pcre2-dev, then runs, once on the system libpcre2-8 (the
# baseline, for the log) and once on cg-pcre2's:
#
#   - check_clamav's `matchers` suite (the PCRE logical-signature cases,
#     test_pcre_scanbuff*) and its `regex` suite: ids check_clamav/TEST:I;
#   - ctest's `clamscan` test (pytest over unit_tests/clamscan, among them
#     regex_test.py with its LDB PCRE and YARA regex rules): ids
#     clamscan/FILE::TEST;
#   - a differential: clamscan --allmatch with this directory's pcre.ldb
#     over the files fixtures.txt describes. The system run must match
#     fixtures.txt; diff/NAME is a file whose result differs on cg-pcre2.
set -eu

# Wolfi clamav-1.5 1.5.2-r7 (prebuilt in Wolfi, no YAML on wolfi-dev/os
# main). curl: only its public headers (README.md).
version=1.5.2
sha256=f34018cf22f05bdd9d1a1574ca07193e3e030ca52050c3e5c220e23a32314965
curl_version=8.23.0
curl_sha256=e3de77cfa6367083c776a26647fc9f633b538c06c3baa73d931a252ac8f72b49
jobs=$(nproc 2> /dev/null || echo 4)
here=$CG_PCRE2_ROOT/tests/consumers/clamav

tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://github.com/Cisco-Talos/clamav/releases/download/clamav-$version/clamav-$version.tar.gz" \
  "$sha256")
curl_tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://github.com/curl/curl/releases/download/curl-$(echo "$curl_version" | tr . _)/curl-$curl_version.tar.gz" \
  "$curl_sha256")
tar -xzf "$tarball"
tar -xzf "$curl_tarball" "curl-$curl_version/include"

# ctest bakes the configure-time LD_LIBRARY_PATH into each test's
# environment, after the build's own library directories. It names
# $lib, which holds nothing for the baseline run and cg-pcre2's
# libpcre2-8.so.0 for the second.
lib=$CG_PCRE2_WORK/pcre2lib
mkdir -p "$lib"

# The applications need libcurl's headers, but Wolfi's curl-dev pulls in
# openssl-4.0-dev, which conflicts with the OpenSSL 3 headers ClamAV's
# vendored openssl-sys needs (it refuses OpenSSL 4). So: curl's headers
# from its release tarball, the system's libcurl.so.4.
cd "clamav-$version"
echo "configure clamav $version"
LD_LIBRARY_PATH=$lib cmake -S . -B build -DCMAKE_BUILD_TYPE=RelWithDebInfo \
  -DENABLE_TESTS=ON -DENABLE_MILTER=OFF -DENABLE_CLAMONACC=OFF \
  -DENABLE_MAN_PAGES=OFF -DENABLE_DOXYGEN=OFF \
  -DCURL_INCLUDE_DIR="$CG_PCRE2_WORK/curl-$curl_version/include" \
  -DCURL_LIBRARY=/usr/lib/libcurl.so.4 > ../configure.log 2>&1 ||
  { tail -n 40 ../configure.log; exit 1; }
sed 's/\x1b\[[0-9;]*m//g' ../configure.log | grep -A1 -E '^ *(libpcre2|openssl|libcheck|test command) '
echo "build clamav $version (-j$jobs)"
start=$(date +%s)
cmake --build build -j"$jobs" > ../build.log 2>&1 || { tail -n 40 ../build.log; exit 1; }
echo "built in $(($(date +%s) - start))s"
b=$PWD/build
# clamscan wants a directory of CVD signing certificates even for a plain
# .ldb; the tests use the source tree's (ctest sets CVD_CERTS_DIR too).
certs=$PWD/unit_tests/input/signing/verify
readelf -d "$b/libclamav/libclamav.so.12" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  { echo "libclamav is not linked against libpcre2-8.so.0"; exit 1; }
grep -q "LD_LIBRARY_PATH=[^;]*$lib" "$b/unit_tests/CTestTestfile.cmake" ||
  { echo "ctest's LD_LIBRARY_PATH does not name $lib"; exit 1; }

# The proof the harness requires: clamscan initialized cg-pcre2's library
# (libclamav from the build, which clamscan finds by RPATH).
sh "$CG_PCRE2_HARNESS" loaded "$b/clamscan/clamscan" --version

# The differential's files.
mkdir -p ../fixtures ../expected
grep -v '^#' "$here/fixtures.txt" | while IFS="$(printf '\t')" read -r name sigs content; do
  printf '%b' "$content" > "../fixtures/$name"
  if [ "$sigs" = - ]; then
    echo "$name: OK"
  else
    for s in $sigs; do echo "$name: CgPcre2.$s.UNOFFICIAL FOUND"; done | sort
  fi > "../expected/$name"
done
nfix=$(find ../fixtures -type f | wc -l | tr -d ' ')
[ "$nfix" -ge 30 ] || { echo "only $nfix fixtures"; exit 1; }

# suite NAME LIBDIR: point $lib at LIBDIR's libpcre2-8.so.0 (none: the
# system one), check that is what clamscan loads, run everything and write
# the failing ids to ../NAME.failures.
suite() {
  echo "== clamav tests on $1"
  rm -f "$lib"/*
  [ -z "$2" ] || ln -s "$2"/libpcre2-8.so* "$lib"/
  ld=../$1.ld
  mkdir -p "$ld"
  LD_DEBUG=libs LD_DEBUG_OUTPUT=$ld/ld LD_LIBRARY_PATH=$lib \
    "$b/clamscan/clamscan" --version > /dev/null 2>&1 || true
  init=$(cat "$ld"/ld.* | sed -n 's/.*calling init: \(.*libpcre2-8\.so.*\)$/\1/p' | sort -u)
  case $2:$init in
    :/usr/lib/*) ;;
    ?*:"$lib"/*) ;;
    *) echo "clamscan loaded '$init' with LD_LIBRARY_PATH=$lib"; exit 1 ;;
  esac
  echo "clamscan loads $init"
  : > "../$1.failures"

  for s in matchers regex; do
    rc=0
    LD_LIBRARY_PATH=$lib CK_RUN_SUITE=$s CK_FORK=no CK_DEFAULT_TIMEOUT=300 \
      timeout 600 "$b/unit_tests/check_clamav" > "../$1.check-$s.out" 2>&1 || rc=$?
    cp "$b/unit_tests/test.log" "../$1.check-$s.log"
    # FILE:LINE:P|F|E:TCASE:TEST:ITER: MESSAGE; TCASE may hold spaces.
    awk -F: -v s="$s" '$3 ~ /^[PFE]$/ {
        n++; if ($3 != "P") { print "check_clamav/" $5 ":" $6; bad++ } }
      END { printf "%d %d\n", n, bad > "/dev/stderr" }' \
      "../$1.check-$s.log" >> "../$1.failures" 2> ../counts
    read -r n bad < ../counts
    echo "check_clamav $s: $n checks, $bad failed (exit $rc)"
    [ "$n" -ge 8 ] || { cat "../$1.check-$s.out"; echo "check_clamav ran $n checks"; exit 1; }
  done

  rc=0
  start=$(date +%s)
  ctest --test-dir "$b" -R '^clamscan$' -V > "../$1.clamscan.log" 2>&1 || rc=$?
  # pytest -v: "N: clamscan/FILE.py::TC::TEST RESULT [ P%]".
  sed -n 's|^[0-9]*: clamscan/\([^ ]*\)::TC::\([^ ]*\) \([A-Z]*\) .*|\1 \2 \3|p' \
    "../$1.clamscan.log" > "../$1.clamscan.results"
  n=$(wc -l < "../$1.clamscan.results" | tr -d ' ')
  awk '$3 != "PASSED" && $3 != "SKIPPED" { print "clamscan/" $1 "::" $2 }' \
    "../$1.clamscan.results" >> "../$1.failures"
  echo "ctest clamscan: $n pytest cases, $(awk '$3 != "PASSED"' "../$1.clamscan.results" | wc -l | tr -d ' ') not passed (exit $rc) in $(($(date +%s) - start))s"
  # A short run would hide failures (unit_tests/clamscan has 105 cases).
  [ "$n" -ge 100 ] || { tail -n 30 "../$1.clamscan.log"; exit 1; }

  rc=0
  out=../$1.diff
  mkdir -p "$out"
  (cd ../fixtures && LD_LIBRARY_PATH=$lib "$b/clamscan/clamscan" --no-summary \
    --allmatch --cvdcertsdir="$certs" -d "$here/pcre.ldb" -- *) > "../$1.clamscan-diff.log" 2>&1 || rc=$?
  for f in ../fixtures/*; do
    name=${f##*/}
    # clamscan prints the real path of each file.
    sed 's|^[^:]*/||' "../$1.clamscan-diff.log" |
      awk -v n="$name: " 'index($0, n) == 1' | sort > "$out/$name"
  done
  echo "clamscan differential: $nfix files (exit $rc)"
}

suite system-libpcre2 ""
echo "baseline failures (system libpcre2-8): $(paste -sd ' ' ../system-libpcre2.failures)"
# The differential's own check: on the system library each file gives
# what fixtures.txt says, or the script is wrong.
bad=0
for f in ../expected/*; do
  name=${f##*/}
  # Each detection may print twice (the raw and the normalized buffer).
  sort -u "../system-libpcre2.diff/$name" | cmp -s "$f" - || {
    echo "fixture $name: want $(paste -sd '|' "$f"), got $(sort -u "../system-libpcre2.diff/$name" | paste -sd '|' -)"
    bad=1
  }
done
[ "$bad" = 0 ] || { cat ../system-libpcre2.clamscan-diff.log; exit 1; }

suite cg-pcre2 "$CG_PCRE2_LIB"
for f in ../fixtures/*; do
  name=${f##*/}
  cmp -s "../system-libpcre2.diff/$name" "../cg-pcre2.diff/$name" || {
    echo "not ok diff/$name: libpcre2 $(paste -sd '|' "../system-libpcre2.diff/$name"), cg-pcre2 $(paste -sd '|' "../cg-pcre2.diff/$name")"
    echo "diff/$name" >> ../cg-pcre2.failures
  }
done
sort -u ../cg-pcre2.failures | tee -a "$CG_PCRE2_FAILURES" | sed 's/^/  failed: /'
echo "failures on cg-pcre2: $(sort -u ../cg-pcre2.failures | wc -l | tr -d ' ')"
