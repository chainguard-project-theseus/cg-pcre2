#!/bin/sh
# tests/consumers/mariadb/run.sh: MariaDB's server REGEXP on cg-pcre2
# (README.md). Builds the MariaDB server release Wolfi ships, against
# Wolfi's pcre2-dev (-DWITH_PCRE=system) with every loadable plugin off,
# then runs mysql-test-run on the REGEXP tests twice: once with the system
# libpcre2-8 (the baseline, for the log) and once with only the server
# (mariadbd) on cg-pcre2's. A test that does not pass on cg-pcre2 is appended to
# $CG_PCRE2_FAILURES as its MTR name.
#
# TODO(#57): mariadb-test (mysqltest) and mariadb-import use
# libpcre2-posix; they stay on the system library here.
set -eu

version=13.1.1
sha256=6d6b69bddcf6d33935064f23ed3d47948f6d19438711b2a81087eb28d9d255c7
# main.func_regexp_pcre_debug needs a debug server (have_debug.inc), which
# would double the build: left out (README.md).
tests="main.func_regexp_pcre main.func_regexp"
jobs=$(nproc 2> /dev/null || echo 4)

tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://archive.mariadb.org/mariadb-$version/source/mariadb-$version.tar.gz" "$sha256")
tar -xzf "$tarball"
cd "mariadb-$version"

# Wolfi's cmake options (mariadb-13.1.yaml) that matter here: the system
# PCRE2, OpenSSL and zlib, MinSizeRel. The plugin list is only known
# after a first configure: every plugin it would build as a loadable
# module is then turned off, as are perfschema, feedback, Galera, the
# embedded server, mariabackup and the unit tests.
opts="-G Ninja -DCMAKE_BUILD_TYPE=MinSizeRel -DWITH_PCRE=system \
  -DWITH_SSL=system -DWITH_ZLIB=system -DWITH_SYSTEMD=no -DWITH_WSREP=OFF \
  -DWITH_EMBEDDED_SERVER=OFF -DWITH_MARIABACKUP=OFF -DWITH_UNIT_TESTS=OFF \
  -DPLUGIN_COLUMNSTORE=NO -DPLUGIN_ROCKSDB=NO -DPLUGIN_MROONGA=NO \
  -DPLUGIN_PERFSCHEMA=NO -DPLUGIN_FEEDBACK=NO"
echo "configure mariadb $version"
mkdir -p _build
cd _build
# shellcheck disable=SC2086 # one word per option
cmake .. $opts > ../../configure.log 2>&1 || { tail -n 40 ../../configure.log; exit 1; }
no=$(sed -n 's/^\(PLUGIN_[A-Z0-9_]*\):STRING=DYNAMIC$/-D\1=NO/p' CMakeCache.txt)
# shellcheck disable=SC2086 # one word per option
cmake .. $opts $no >> ../../configure.log 2>&1 || { tail -n 40 ../../configure.log; exit 1; }
grep -q '^WITH_PCRE:STRING=system' CMakeCache.txt ||
  { echo "mariadb configured without the system PCRE2"; exit 1; }
echo "build mariadb $version (-j$jobs)"
start=$(date +%s)
ninja -j"$jobs" > ../../build.log 2>&1 || { tail -n 40 ../../build.log; exit 1; }
echo "built in $(($(date +%s) - start))s"
readelf -d sql/mariadbd | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  { echo "mariadbd is not linked against libpcre2-8.so.0"; exit 1; }

# The proof the harness requires: the server initialized cg-pcre2's library.
sh "$CG_PCRE2_HARNESS" loaded "$PWD/sql/mariadbd" --version

# mtr NAME [OPTION...]: mysql-test-run on $tests, its log in ../../NAME.log
# and its var directory in ../../var-NAME.
mtr() {
  name=$1
  shift
  echo "== mysql-test-run on $name: $tests"
  rc=0
  # shellcheck disable=SC2086 # one word per test
  (cd mysql-test && perl ./mariadb-test-run.pl --force --max-test-fail=0 \
    --parallel=1 --testcase-timeout=10 \
    --vardir="$CG_PCRE2_WORK/var-$name" "$@" $tests) \
    > "$CG_PCRE2_WORK/$name.log" 2>&1 || rc=$?
  # Indented, so they do not read as the harness's own PASS/FAIL lines.
  grep -E '^main\.' "$CG_PCRE2_WORK/$name.log" | sed 's/^/  /' || true
  : > "$CG_PCRE2_WORK/$name.failures"
  for t in $tests; do
    # A retry that passed still counts as a failure.
    if grep -Eq "^$t +\[ (fail|retry-fail|skipped|disabled) \]" "$CG_PCRE2_WORK/$name.log"; then
      echo "$t" >> "$CG_PCRE2_WORK/$name.failures"
    elif grep -Eq "^$t +\[ pass \]" "$CG_PCRE2_WORK/$name.log"; then
      :
    else
      tail -n 40 "$CG_PCRE2_WORK/$name.log"
      echo "mysql-test-run exited $rc without a result for $t"
      exit 1
    fi
  done
}

mtr system-libpcre2
echo "baseline failures (system libpcre2-8): $(paste -sd ' ' "$CG_PCRE2_WORK/system-libpcre2.failures")"

# Only the servers get cg-pcre2's library (--mysqld-env); LD_DEBUG shows
# which libpcre2-8 each one initialized.
ld=$CG_PCRE2_WORK/ld
mkdir -p "$ld"
mtr cg-pcre2 --mysqld-env=LD_LIBRARY_PATH="$CG_PCRE2_LIB" \
  --mysqld-env=LD_DEBUG=libs --mysqld-env=LD_DEBUG_OUTPUT="$ld/ld"
inits=$(cat "$ld"/ld.* 2> /dev/null |
  sed -n 's/.*calling init: \(.*libpcre2-8\.so.*\)$/\1/p' | sort -u)
echo "mysql-test-run's servers initialized: $inits"
[ -n "$inits" ] || { echo "no server loaded libpcre2-8"; exit 1; }
for i in $inits; do
  case $i in
    "$CG_PCRE2_LIB"/*) ;;
    *) echo "a server loaded $i, not cg-pcre2's library"; exit 1 ;;
  esac
done

while read -r t; do
  echo "-- $t: mysqltest's report"
  sed -n "/^$t /,/^main\./p" "$CG_PCRE2_WORK/cg-pcre2.log" | head -n 40 | sed 's/^/  /'
  echo "$t" >> "$CG_PCRE2_FAILURES"
done < "$CG_PCRE2_WORK/cg-pcre2.failures"
echo "failures on cg-pcre2: $(wc -l < "$CG_PCRE2_WORK/cg-pcre2.failures" | tr -d ' ')"
