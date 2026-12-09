#!/bin/sh
# tests/consumers/gdal/run.sh: GDAL's SQLite REGEXP on cg-pcre2 (README.md).
# Builds the GDAL release Wolfi ships against Wolfi's pcre2-dev with only
# the SQLite vector driver (plus the core ones) and the Python bindings,
# then, once on the system libpcre2-8 and once on cg-pcre2's:
#
#   - runs autotest's REGEXP test (ogr/ogr_sqlite.py::test_ogr_sqlite_34)
#     with pytest; the id is the pytest node id;
#   - runs the differential: regexp-diff.py puts every case of
#     regexp-cases.txt through REGEXP in an SQLite database and in the
#     SQLITE dialect; a case whose result differs from the system run's
#     fails, as regexp-diff:<sqlite|dialect>:<line>.
set -eu

version=3.13.3
sha256=5e0c388d83da2d686cc00a40272882432cdb54edff43d4af173e532844a0a0ea
autotest_sha256=96a779315297ed18bce15d0d9231ada3d235394c0558c5d87c50e31c1af3663d
tests="ogr/ogr_sqlite.py::test_ogr_sqlite_34"
python=python3.13
jobs=$(nproc 2> /dev/null || echo 4)
here=$(cd "$(dirname "$0")" && pwd)

url=https://github.com/OSGeo/gdal/releases/download/v$version
tarball=$(sh "$CG_PCRE2_HARNESS" fetch "$url/gdal-$version.tar.gz" "$sha256")
autotest=$(sh "$CG_PCRE2_HARNESS" fetch "$url/gdalautotest-$version.zip" "$autotest_sha256")
tar -xzf "$tarball"
unzip -q "$autotest"

# Wolfi's cmake build (gdal.yaml) cut down to the SQLite driver: no
# optional drivers and no external libraries but SQLite3, PCRE2 and PROJ
# (required). zstd's cmake config names a static library Wolfi does not
# ship; Wolfi's build deletes that config, this one ignores it.
echo "configure gdal $version"
cmake -S "gdal-$version" -B build -G Ninja -DCMAKE_BUILD_TYPE=Release \
  -DGDAL_BUILD_OPTIONAL_DRIVERS=OFF -DOGR_BUILD_OPTIONAL_DRIVERS=OFF \
  -DOGR_ENABLE_DRIVER_SQLITE=ON -DGDAL_USE_EXTERNAL_LIBS=OFF \
  -DGDAL_USE_SQLITE3=ON -DGDAL_USE_PCRE2=ON -DCMAKE_DISABLE_FIND_PACKAGE_ZSTD=ON \
  -DBUILD_TESTING=OFF -DBUILD_PYTHON_BINDINGS=ON -DBUILD_JAVA_BINDINGS=OFF \
  -DBUILD_CSHARP_BINDINGS=OFF -DPython_EXECUTABLE="$(command -v $python)" \
  > configure.log 2>&1 || { tail -n 40 configure.log; exit 1; }
if ! grep -q '^GDAL_USE_PCRE2:BOOL=ON' build/CMakeCache.txt ||
  ! grep -q '^-- Found PCRE2: ' configure.log; then
  grep -i pcre configure.log
  echo "gdal configured without PCRE2"
  exit 1
fi
echo "build gdal $version (-j$jobs)"
start=$(date +%s)
ninja -C build -j"$jobs" > build.log 2>&1 || { tail -n 40 build.log; exit 1; }
echo "built in $(($(date +%s) - start))s"
b=$PWD/build
readelf -d "$b/libgdal.so" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  { echo "libgdal.so is not linked against libpcre2-8.so.0"; exit 1; }

# The proof the harness requires: ogrinfo (libgdal by RUNPATH) initialized
# cg-pcre2's library.
sh "$CG_PCRE2_HARNESS" loaded "$b/apps/ogrinfo" --version

# The build tree's Python bindings, and the environment autotest's
# pytest.ini sets through pytest-env (which Wolfi does not package).
export PYTHONPATH="$b/swig/python" GDAL_DATA="$b/data" PROJ_NETWORK=OFF
cd "gdalautotest-$version"

failed() {
  echo "not ok $1: $2"
  echo "$1" >> "$CG_PCRE2_FAILURES"
}

for run in system cg-pcre2; do
  lib=$b
  [ "$run" = system ] || lib=$b:$CG_PCRE2_LIB
  echo "== autotest on $run: $tests"
  rc=0
  # pytest.ini's addopts has pytest-xdist's --dist, which Wolfi's pytest
  # alone rejects: keep only its --strict-markers.
  # shellcheck disable=SC2086 # one word per test
  LD_LIBRARY_PATH=$lib $python -m pytest -p no:cacheprovider -o addopts=--strict-markers -rA $tests \
    > "../$run.pytest.log" 2>&1 || rc=$?
  grep -E '^(PASSED|FAILED|ERROR|SKIPPED|XFAIL|XPASS) ' "../$run.pytest.log" |
    sed 's/^/  /' || true
  for t in $tests; do
    if grep -q "^PASSED $t\$" "../$run.pytest.log"; then
      :
    elif grep -q '^SKIPPED ' "../$run.pytest.log"; then
      tail -n 20 "../$run.pytest.log"
      echo "$t skipped on $run: REGEXP is missing"
      exit 1
    elif [ "$run" = system ]; then
      echo "baseline failure (system libpcre2-8): $t"
    else
      tail -n 40 "../$run.pytest.log" | sed 's/^/  /'
      failed "$t" "pytest exited $rc"
    fi
  done

  echo "== regexp-diff on $run"
  LD_LIBRARY_PATH=$lib $python "$here/regexp-diff.py" "$here/regexp-cases.txt" \
    > "../$run.diff.out" 2> "../$run.diff.err" ||
    { cat "../$run.diff.err"; echo "regexp-diff.py failed on $run"; exit 1; }
  sed -n 's/^# //p' "../$run.diff.out"
done

# Each run mapped the library it was meant to.
grep -q "^# libpcre2-8: $CG_PCRE2_LIB/libpcre2-8\.so[.0-9]*\$" ../cg-pcre2.diff.out ||
  { echo "regexp-diff.py did not run on cg-pcre2's library"; exit 1; }
if grep -q "^# libpcre2-8: $CG_PCRE2_LIB/" ../system.diff.out; then
  echo "regexp-diff.py ran on cg-pcre2's library for the system run"
  exit 1
fi
n=$(grep -c '^[a-z]*:[0-9]*	' ../system.diff.out || true)
# 130 cases in two places; a short run would hide failures.
[ "$n" -ge 200 ] || { echo "regexp-diff.py ran only $n cases"; exit 1; }
echo "regexp-diff: $n results"
awk -F '\t' 'NR == FNR { want[$1] = $0; next }
  !/^#/ && want[$1] != $0 { print $1 }' ../system.diff.out ../cg-pcre2.diff.out |
  while read -r id; do
    echo "  system: $(grep "^$id	" ../system.diff.out)"
    echo "  cg-pcre2:  $(grep "^$id	" ../cg-pcre2.diff.out)"
    failed "regexp-diff:$id" "REGEXP gives another result on cg-pcre2"
  done
echo "failures on cg-pcre2: $(sort -u "$CG_PCRE2_FAILURES" | sed '/^$/d' | wc -l | tr -d ' ')"
