#!/bin/sh
# tests/consumers/modsecurity/run.sh: libmodsecurity's regex tests and the
# OWASP CRS regression tests on cg-pcre2 (README.md). Builds libmodsecurity
# v3 from the release Wolfi ships, against Wolfi's pcre2-dev (PCRE2 is its
# default), then runs, once on the system libpcre2-8 (the baseline) and
# once on cg-pcre2's:
#
#   - unit_tests on every operator file of the SecLang tests (@rx,
#     @rxGlobal, @verifyCC, @verifyCPF, @verifySSN, @verifySVNR among
#     them): ids unit/OPERATOR:N, the Nth case of the file;
#   - regression_tests on every test of test/test-cases/regression (@rx is
#     SecLang's default operator, so nearly every file runs regexes): ids
#     regression/FILE:N, the Nth test title in regression_tests' order,
#     as regression/FILE:N:WANT>GOT when regression_tests reports why
#     (CRCs of its reason and of cg-pcre2's logs, pair);
#   - the CRS regression tests through crs.py (libmodsecurity's C API),
#     with CRS on ModSecurity's recommended configuration (which sets
#     SecPcreMatchLimit 1000) and again without its SecPcreMatchLimit
#     lines: ids crs/RULE:SYSTEM>CG-PCRE2:CRC and crs-nolimit/RULE:...,
#     a CRS rule whose detections differ from the system library's in
#     any test stage, with the number of stages that logged it only on
#     the system library, then only on cg-pcre2, and a CRC of those
#     stages (crs.py compare).
set -eu

# Wolfi modsecurity-3.0.17-r1; CRS 4.30.0, Wolfi's owasp-modsecurity-crs-4.
version=3.0.17
sha256=f283b33d5c21130fd3a15c84a93a1abe12bd1949edaf44288b12af571b671a50
crs_version=4.30.0
crs_sha256=a4bb3688ef6205b64471a9ccbf0d7b024eb8edf39b97c6f6c0006e7a948f8550
jobs=$(nproc 2> /dev/null || echo 4)
here=$CG_PCRE2_ROOT/tests/consumers/modsecurity

# A python3 with PyYAML, for crs.py (py3-pyyaml installs it for Wolfi's
# default python stream, which need not provide a `python3` command).
python=
for p in python3 $(find /usr/bin -maxdepth 1 -name 'python3.*' | sed -n 's|^/usr/bin/\(python3\.[0-9]*\)$|\1|p' | sort -t. -k2,2nr); do
  if command -v "$p" > /dev/null 2>&1 && "$p" -c 'import yaml' 2> /dev/null; then
    python=$p
    break
  fi
done
[ -n "$python" ] || { echo "no python3 with PyYAML (py3-pyyaml)"; exit 1; }

tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://github.com/owasp-modsecurity/ModSecurity/releases/download/v$version/modsecurity-v$version.tar.gz" \
  "$sha256")
crs_tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://codeload.github.com/coreruleset/coreruleset/tar.gz/refs/tags/v$crs_version" \
  "$crs_sha256" "coreruleset-$crs_version.tar.gz")
tar -xzf "$tarball"
tar -xzf "$crs_tarball"
crs=$CG_PCRE2_WORK/coreruleset-$crs_version

# Wolfi's configure line minus the optional libraries (Lua, GeoIP, curl,
# LMDB, ssdeep), whose tests skip without them. YAJL is what the test
# programs read their JSON with.
cd "modsecurity-v$version"
echo "configure modsecurity $version"
./configure --disable-doxygen-doc --disable-examples --disable-static \
  --with-yajl --without-lmdb --without-lua --without-geoip \
  --without-maxmind --without-curl --without-ssdeep \
  > ../configure.log 2>&1 || { tail -n 40 ../configure.log; exit 1; }
grep -E '^ *\+ (PCRE2|YAJL) ' ../configure.log
grep -Eq '^ *\+ PCRE2 .*found' ../configure.log ||
  { echo "modsecurity configured without PCRE2"; exit 1; }
echo "build modsecurity $version (-j$jobs)"
start=$(date +%s)
make -j"$jobs" > ../build.log 2>&1 || { tail -n 40 ../build.log; exit 1; }
echo "built in $(($(date +%s) - start))s"
m=$PWD
libmsc=$m/src/.libs/libmodsecurity.so.3
readelf -d "$libmsc" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  { echo "libmodsecurity is not linked against libpcre2-8.so.0"; exit 1; }

# The CRS configurations: ModSecurity's recommended one as Wolfi's
# modsecurity-config ships it (audit log off: nothing to write), and the
# same without SecPcreMatchLimit*, then the CRS with the test settings
# from its tests/regression/README.md, then its rules.
sed '/^SecPcreMatchLimit/d' modsecurity.conf-recommended > modsecurity.conf-nolimit
mkdir -p ../empty
for mode in recommended nolimit; do
  cat > "../crs-$mode.conf" << CONF
Include $m/modsecurity.conf-$mode
SecAuditEngine Off
Include $crs/crs-setup.conf.example
SecAction "id:900005,phase:1,nolog,pass,ctl:ruleEngine=DetectionOnly,ctl:ruleRemoveById=910000,setvar:tx.blocking_paranoia_level=4,setvar:tx.crs_validate_utf8_encoding=1,setvar:tx.arg_name_length=100,setvar:tx.arg_length=400,setvar:tx.total_arg_length=64000,setvar:tx.max_num_args=255,setvar:tx.max_file_size=64100,setvar:tx.combined_file_sizes=65535"
Include $crs/rules/*.conf
CONF
done
grep -n '^SecPcreMatchLimit' modsecurity.conf-recommended

# The proof the harness requires: the test programs (libtool wrappers that
# put src/.libs first on LD_LIBRARY_PATH) and crs.py's process
# initialized cg-pcre2's library.
cd test
sh "$CG_PCRE2_HARNESS" loaded ./unit_tests automake \
  test-cases/secrules-language-tests/operators/rx.json
sh "$CG_PCRE2_HARNESS" loaded "$python" "$here/crs.py" run "$libmsc" \
  ../../crs-recommended.conf ../../empty /dev/null

# pair TEST LIBDIR: ":WANT>GOT" for a failed regression test, from
# regression_tests' report (run again without automake, which prints
# it): the cksum CRC of its "Reason:" (the check that failed and what the
# test expects, which libpcre2 meets) and of the debug and error logs
# cg-pcre2's run wrote, with colours removed and the transaction's
# timestamp ids (179536204326.331818) written as T (#1459). Nothing when
# the report has no reason: the id is then the bare test.
esc=$(printf '\033')
pair() {
  LD_LIBRARY_PATH=$2 timeout 300 ./regression_tests "$1" 2>&1 |
    sed "s/$esc\[[0-9;]*m//g; s/[0-9]\{9,\}\.[0-9]\{6\}/T/g" > "$f.why" || true
  grep -q '^Reason: *$' "$f.why" || return 0
  echo ":$(sed -n '/^Reason: *$/,/^Debug log:$/p' "$f.why" | cksum | cut -d' ' -f1)>$(sed -n '/^Debug log:$/,/^Audit log:$/p' "$f.why" | cksum | cut -d' ' -f1)"
}

# suite NAME LIBDIR: everything with LD_LIBRARY_PATH=LIBDIR; failing ids
# go to ../../NAME.failures (the CRS ones come from comparing the runs).
suite() {
  echo "== modsecurity tests on $1"
  f=../../$1
  : > "$f.failures"
  : > "$f.unit"
  for t in test-cases/secrules-language-tests/operators/*.json; do
    op=$(basename "$t" .json)
    rc=0
    LD_LIBRARY_PATH=$2 timeout 300 ./unit_tests automake "$t" > "$f.out" 2>&1 || rc=$?
    awk -v op="$op" '/^:test-result: / { n++; print op, n, $3 }' "$f.out" >> "$f.unit"
    # unit_tests exits with the number of failed cases; a signal is a crash.
    [ "$rc" -lt 128 ] || { echo "unit/$op:crash" >> "$f.failures"; tail -n 5 "$f.out"; }
  done
  awk '$3 == "FAIL" { print "unit/" $1 ":" $2 }' "$f.unit" >> "$f.failures"
  n=$(wc -l < "$f.unit" | tr -d ' ')
  echo "unit_tests: $n operator cases, $(awk '$3 == "FAIL"' "$f.unit" | wc -l | tr -d ' ') failed"
  [ "$n" -ge 1000 ] || { echo "only $n unit test cases ran"; exit 1; }

  : > "$f.regression"
  for t in test-cases/regression/*.json; do
    name=$(basename "$t" .json)
    count=$(LD_LIBRARY_PATH=$2 ./regression_tests countall "$t" 2> /dev/null) || {
      echo "regression/$name:countall" >> "$f.failures"
      continue
    }
    i=1
    while [ "$i" -le "$count" ]; do
      rc=0
      LD_LIBRARY_PATH=$2 timeout 300 ./regression_tests automake "$t:$i" > "$f.out" 2>&1 || rc=$?
      # Every case of the title group prints a result line, and
      # regression_tests exits with the number of failed cases: FAIL if
      # any line is FAIL; a timeout (124) or a signal (128 and up) is
      # CRASH, no result line NONE, another result its name, and a
      # non-zero exit with no FAIL line EXITrc; else PASS, or SKIP when
      # every case skipped.
      res=$(sed -n 's/^:test-result: \([A-Z]*\).*/\1/p' "$f.out")
      other=$(printf '%s\n' "$res" | grep -vx 'PASS\|SKIP\|FAIL\|' | head -n 1) || true
      if [ "$rc" -ge 124 ]; then r=CRASH
      elif printf '%s\n' "$res" | grep -qx FAIL; then r=FAIL
      elif [ -z "$res" ]; then r=NONE
      elif [ -n "$other" ]; then r=$other
      elif [ "$rc" != 0 ]; then r=EXIT$rc
      elif printf '%s\n' "$res" | grep -qx PASS; then r=PASS
      else r=SKIP
      fi
      echo "$name $i $r" >> "$f.regression"
      case $r in
        PASS | SKIP) ;;
        # Only an ordinary failure gets a pair; a crash, a timeout, no
        # result or an unexplained exit keeps its marker (:CRASH, :NONE,
        # :EXITrc), which no pinned line matches, whatever a rerun says.
        FAIL) echo "regression/$name:$i$(pair "$t:$i" "$2")" >> "$f.failures"; sed 's/^/    /' "$f.out" | tail -n 15 ;;
        *) echo "regression/$name:$i:$r" >> "$f.failures"; sed 's/^/    /' "$f.out" | tail -n 15 ;;
      esac
      i=$((i + 1))
    done
  done
  n=$(wc -l < "$f.regression" | tr -d ' ')
  echo "regression_tests: $n cases, $(awk '$3 != "PASS" && $3 != "SKIP"' "$f.regression" | wc -l | tr -d ' ') failed, $(awk '$3 == "SKIP"' "$f.regression" | wc -l | tr -d ' ') skipped"
  [ "$n" -ge 700 ] || { echo "only $n regression cases ran"; exit 1; }

  for mode in recommended nolimit; do
    LD_LIBRARY_PATH=$2 "$python" "$here/crs.py" run "$libmsc" \
      "../../crs-$mode.conf" "$crs/tests/regression/tests" "$f.crs-$mode" \
      > "$f.crs-$mode.log" 2>&1 || { cat "$f.crs-$mode.log"; exit 1; }
    sed "s/^crs.py:/crs ($mode):/" "$f.crs-$mode.log"
    # The requests must be realistic enough to trigger the rules they
    # test: on the system library nearly every stage meets its test's
    # expectations, or crs.py is wrong.
    [ -n "$2" ] || sed -n 's/.*; \([0-9]*\) of the \([0-9]*\) with log.*/\1 \2/p' \
      "$f.crs-$mode.log" | { read -r met checked
        [ $((met * 100)) -ge $((checked * 95)) ] && [ "$checked" -ge 5000 ] ||
          { echo "only $met of $checked CRS stages meet their expectations"; exit 1; }; }
  done
}

suite system-libpcre2 ""
echo "baseline failures (system libpcre2-8): $(paste -sd ' ' ../../system-libpcre2.failures)"
suite cg-pcre2 "$CG_PCRE2_LIB"
"$python" "$here/crs.py" compare ../../system-libpcre2.crs-recommended \
  ../../cg-pcre2.crs-recommended crs/ >> ../../cg-pcre2.failures
"$python" "$here/crs.py" compare ../../system-libpcre2.crs-nolimit \
  ../../cg-pcre2.crs-nolimit crs-nolimit/ >> ../../cg-pcre2.failures
sort -u ../../cg-pcre2.failures | tee -a "$CG_PCRE2_FAILURES" | sed 's/^/  failed: /'
echo "failures on cg-pcre2: $(sort -u ../../cg-pcre2.failures | wc -l | tr -d ' ')"
