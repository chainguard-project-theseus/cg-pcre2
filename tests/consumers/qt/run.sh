#!/bin/sh
# tests/consumers/qt/run.sh: Qt's QRegularExpression test on cg-pcre2's
# libpcre2-16.so.0 (README.md). Builds the qtbase release Wolfi's
# qt6-qtbase ships with CMake against Wolfi's pcre2-dev (Qt's
# system-PCRE2 feature, so libQt6Core needs libpcre2-16.so.0), only the
# tst_qregularexpression target and what it links (QtCore, QtTest), then
# runs each of the test's functions in its own process: on the system
# libpcre2-16 (the baseline, for the log) and on cg-pcre2's, each with
# Qt's JIT on (the test's default, QT_ENABLE_REGEXP_JIT=1) and off.
#
# Failing ids, appended to $CG_PCRE2_FAILURES: <function>(<data tag>) for a
# failed row with the JIT on, nojit:<function>(<data tag>) with it off,
# and <function> (or nojit:<function>) for a function whose process
# ended without its totals (a crash or a timeout) or exited non-zero with
# no failed row. count.c, preloaded,
# counts libQt6Core's pcre2_jit_compile_16 and pcre2_match_16 calls; the
# run fails unless, on cg-pcre2 with the JIT on, Qt JIT-compiled patterns
# and cg-pcre2 accepted every one (it returns 0, and PCRE2_INFO_JITSIZE is
# then above 0, design 4.7), and with the JIT off Qt made no such call.
set -eu

version=6.12.0
sha256=dff6570582c272cbe744d2e460700318262af505460f4215276459970ae31b46
here=$CG_PCRE2_ROOT/tests/consumers/qt
jobs=$(nproc 2> /dev/null || echo 4)
lib=$CG_PCRE2_LIB
t0=$(date +%s)

tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://github.com/qt/qtbase/archive/refs/tags/v$version.tar.gz" \
  "$sha256" "qtbase-$version.tar.gz")
tar -xzf "$tarball"
cd "qtbase-$version"

# Wolfi's qt6-qtbase.yaml configures with CMake (no LTO here, and journald
# and reduce_relocations off as there). FEATURE_system_pcre2 makes Qt use
# Wolfi's libpcre2-16 (pcre2-dev, found by FindWrapSystemPCRE2), never its
# bundled 3rdparty/pcre2. The modules and features no QRegularExpression
# test reaches are off, so that only QtCore and QtTest build.
echo "configure qtbase $version"
start=$(date +%s)
cmake -S . -B _build -G Ninja -DCMAKE_BUILD_TYPE=Release \
  -DQT_BUILD_TESTS=ON -DQT_BUILD_EXAMPLES=OFF \
  -DFEATURE_system_pcre2=ON \
  -DFEATURE_gui=OFF -DFEATURE_widgets=OFF -DFEATURE_network=OFF \
  -DFEATURE_sql=OFF -DFEATURE_xml=OFF -DFEATURE_dbus=OFF \
  -DFEATURE_printsupport=OFF -DFEATURE_concurrent=OFF \
  -DFEATURE_glib=OFF -DFEATURE_icu=OFF -DFEATURE_zstd=OFF \
  -DFEATURE_journald=OFF -DFEATURE_reduce_relocations=OFF \
  > "$CG_PCRE2_WORK/configure.log" 2>&1 ||
  { tail -n 60 "$CG_PCRE2_WORK/configure.log"; echo "run.sh: configure failed" >&2; exit 1; }
echo "configured in $(($(date +%s) - start))s"
grep -q '^QT_FEATURE_system_pcre2:INTERNAL=ON' _build/CMakeCache.txt ||
  { grep -i pcre "$CG_PCRE2_WORK/configure.log" || true; echo "run.sh: qtbase configured without the system PCRE2" >&2; exit 1; }
echo "build tst_qregularexpression (-j$jobs)"
start=$(date +%s)
ninja -C _build -j"$jobs" tst_qregularexpression > "$CG_PCRE2_WORK/build.log" 2>&1 ||
  { tail -n 60 "$CG_PCRE2_WORK/build.log"; echo "run.sh: build failed" >&2; exit 1; }
echo "built in $(($(date +%s) - start))s"
b=$PWD/_build
tst=$b/tests/auto/corelib/text/qregularexpression/tst_qregularexpression
core=$(find "$b/lib" -name 'libQt6Core.so.6' | head -n 1)
[ -n "$core" ] || { echo "run.sh: no libQt6Core.so.6 in $b/lib" >&2; exit 1; }
readelf -d "$core" | grep -qF 'Shared library: [libpcre2-16.so.0]' ||
  { echo "run.sh: $core is not linked against libpcre2-16.so.0" >&2; exit 1; }
# The calls count.c counts must be imports of libQt6Core.
readelf --dyn-syms -W "$core" | awk '$7 == "UND" { sub(/@.*/, "", $8); print $8 }' > imports.txt
for f in pcre2_compile_16 pcre2_match_16 pcre2_jit_compile_16 pcre2_jit_stack_assign_16 \
  pcre2_pattern_info_16; do
  grep -qx "$f" imports.txt || { echo "run.sh: $core does not import $f" >&2; exit 1; }
done
echo "libQt6Core imports $(grep -c '^pcre2_' imports.txt) libpcre2-16 functions"
cc -shared -fPIC -O2 -o "$CG_PCRE2_WORK/count.so" "$here/count.c"

# The proof the harness requires: the test program (which finds the built
# libQt6Core by RUNPATH) initialized cg-pcre2's libpcre2-16.so.0.
sh "$CG_PCRE2_HARNESS" loaded --lib libpcre2-16.so.0 "$tst" regularExpressionMatch

# Negative: with cg-pcre2's libpcre2-16 taken out of a copy of the swap
# directory, the loader falls back to the system's, and `loaded` must
# fail on it. A scratch CG_PCRE2_WORK keeps a wrong pass from counting as
# the proof above.
neg=$CG_PCRE2_WORK/no-16
mkdir -p "$neg/lib" "$neg/work"
cp -P "$lib"/libpcre2-*.so* "$neg/lib/"
rm -f "$neg/lib"/libpcre2-16.so*
if CG_PCRE2_LIB=$neg/lib CG_PCRE2_WORK=$neg/work \
  sh "$CG_PCRE2_HARNESS" loaded --lib libpcre2-16.so.0 "$tst" regularExpressionMatch \
  > "$neg/log" 2>&1; then
  cat "$neg/log"
  echo "run.sh: loaded passed without cg-pcre2's libpcre2-16.so.0" >&2
  exit 1
fi
grep -q "not cg-pcre2's libpcre2-16.so.0" "$neg/log" ||
  { cat "$neg/log"; echo "run.sh: loaded failed for another reason" >&2; exit 1; }
echo "negative: without cg-pcre2's libpcre2-16, $(cat "$neg/log")"

# The test's functions, one per line (-functions prints "name()").
"$tst" -functions | sed -n 's/^\([A-Za-z_][A-Za-z0-9_]*\)()$/\1/p' > "$CG_PCRE2_WORK/functions"
nfunc=$(wc -l < "$CG_PCRE2_WORK/functions" | tr -d ' ')
# Qt 6.12's test has 25; a short list would hide failures.
[ "$nfunc" -ge 25 ] || { "$tst" -functions; echo "run.sh: only $nfunc test functions listed" >&2; exit 1; }

# suite NAME LIBDIR JIT [PROGRAM FUNCTIONS]: every function in its own
# process (a crash ends only its own) with LD_LIBRARY_PATH=LIBDIR,
# QT_ENABLE_REGEXP_JIT=JIT and count.so preloaded. PROGRAM and the file
# FUNCTIONS default to the test and its functions. Writes the failing ids
# to $CG_PCRE2_WORK/NAME.failures (prefixed nojit: when JIT=0), the output of
# the processes that failed to NAME.log, and count.c's lines to
# NAME.counts.
suite() {
  name=$1 dir=$2 jit=$3 prog=${4:-$tst} funcs=${5:-$CG_PCRE2_WORK/functions}
  pre=
  [ "$jit" = 1 ] || pre=nojit:
  out=$CG_PCRE2_WORK/$name
  : > "$out.failures"
  : > "$out.log"
  : > "$out.counts"
  : > "$out.skips"
  pass=0 fail=0 skip=0
  start=$(date +%s)
  while read -r f; do
    rc=0
    LD_LIBRARY_PATH=$dir LD_PRELOAD=$CG_PCRE2_WORK/count.so QT_ENABLE_REGEXP_JIT=$jit \
      timeout 600 "$prog" "$f" > "$out.case" 2>&1 8>> "$out.counts" < /dev/null || rc=$?
    totals=$(sed -n 's/^Totals: \([0-9]*\) passed, \([0-9]*\) failed, \([0-9]*\) skipped.*/\1 \2 \3/p' "$out.case")
    if [ -z "$totals" ]; then
      echo "$pre$f" >> "$out.failures"
      { echo "FAILED $f (exit $rc, no totals)"; tail -n 20 "$out.case"; } >> "$out.log"
      continue
    fi
    # shellcheck disable=SC2086 # three numbers
    set -- $totals
    pass=$((pass + $1)) fail=$((fail + $2)) skip=$((skip + $3))
    # "FAIL!  : tst_QRegularExpression::function(tag) message" (or XPASS,
    # which QTest counts as a failure too): the id is function(tag),
    # blanks made _ so that it is one word.
    sed -n 's/^\(FAIL!\|XPASS\) *: tst_QRegularExpression::\(.*\)$/\2/p' "$out.case" |
      awk '{ i = index($0, ") "); id = i ? substr($0, 1, i) : $0; gsub(/[ \t]/, "_", id); print id }' |
      sed "s/^/$pre/" >> "$out.failures"
    if [ "$rc" != 0 ] || grep -qE '^(FAIL!|XPASS)' "$out.case"; then
      { echo "FAILED $f (exit $rc)"; grep -A 3 -E '^(FAIL!|XPASS)' "$out.case" | head -n 40; } >> "$out.log"
      # A non-zero exit with no failed row (a crash after the totals, in
      # an exit-time destructor, say) fails the function itself.
      grep -qE '^(FAIL!|XPASS)' "$out.case" || echo "$pre$f" >> "$out.failures"
    fi
    grep '^SKIP' "$out.case" | sed "s/^/  $name: /" >> "$out.skips" || true
  done < "$funcs"
  rm -f "$out.case"
  echo "$pass" > "$out.pass"
  echo "  $pass passed, $fail failed, $skip skipped;" \
    "$(wc -l < "$out.failures" | tr -d ' ') failing ids in $(($(date +%s) - start))s"
  awk '{ c += $2; o += $4; s += $6; m += $8; if ($10 != 1) nj++
         v = $0; sub(/.*version /, "", v); vs[v] = 1 }
    END { printf "jit_compile %d ok %d jitsize %d match %d config_jit_not_1 %d version", c, o, s, m, nj
          for (x in vs) printf " [%s]", x; print "" }' "$out.counts" > "$out.sum"
  echo "  libpcre2-16 calls: $(cat "$out.sum")"
}

# field NAME KEY: a number from suite NAME's summed counts.
field() { awk -v k="$2" '{ for (i = 1; i < NF; i++) if ($i == k) { print $(i + 1); exit } }' "$CG_PCRE2_WORK/$1.sum"; }

# Self-check of suite's reading of QTest's output, on a stand-in for the
# test: a failed row and an XPASS row are failing ids, and so is a
# function whose process printed no totals, or printed them and then
# exited non-zero (a crash at exit); a clean function is not.
cat > "$CG_PCRE2_WORK/fake-tst" <<'FAKE'
#!/bin/sh
case $1 in
  clean) echo 'PASS   : tst_QRegularExpression::clean()' ;;
  failrow) echo 'FAIL!  : tst_QRegularExpression::failrow(a tag) Compared values are not the same'
    echo 'Totals: 3 passed, 1 failed, 0 skipped, 0 blacklisted, 1ms'; exit 1 ;;
  xpass) echo 'XPASS  : tst_QRegularExpression::xpass(row1) expected to fail'
    echo 'Totals: 3 passed, 1 failed, 0 skipped, 0 blacklisted, 1ms'; exit 1 ;;
  crashatexit) echo 'Totals: 3 passed, 0 failed, 0 skipped, 0 blacklisted, 1ms'; exit 139 ;;
  nototals) exit 134 ;;
esac
echo 'Totals: 3 passed, 0 failed, 0 skipped, 0 blacklisted, 1ms'
FAKE
chmod +x "$CG_PCRE2_WORK/fake-tst"
printf '%s\n' clean failrow xpass crashatexit nototals > "$CG_PCRE2_WORK/fake-functions"
echo "== self-check of the QTest output reader"
suite self "" 0 "$CG_PCRE2_WORK/fake-tst" "$CG_PCRE2_WORK/fake-functions" > /dev/null
want='nojit:crashatexit nojit:failrow(a_tag) nojit:nototals nojit:xpass(row1)'
got=$(sort "$CG_PCRE2_WORK/self.failures" | paste -sd ' ' -)
[ "$got" = "$want" ] || { echo "run.sh: self-check: failing ids [$got], want [$want]" >&2; exit 1; }
echo "  ok: $got"

echo "== $nfunc functions of tst_qregularexpression on the system libpcre2-16, JIT on"
suite system-jit "" 1
echo "== on the system libpcre2-16, JIT off"
suite system-nojit "" 0
echo "baseline failures (system libpcre2-16): $(cat "$CG_PCRE2_WORK/system-jit.failures" "$CG_PCRE2_WORK/system-nojit.failures" | paste -sd ' ' -)"
# The baseline must be sound: the suite ran its rows (Qt 6.12's: 335
# passes, initTestCase and cleanupTestCase counted per process), and Qt
# JIT-compiled on the real JIT.
[ "$(cat "$CG_PCRE2_WORK/system-jit.pass")" -ge 300 ] ||
  { cat "$CG_PCRE2_WORK/system-jit.log"; echo "run.sh: only $(cat "$CG_PCRE2_WORK/system-jit.pass") rows passed on the system libpcre2-16" >&2; exit 1; }
[ "$(field system-jit jit_compile)" -gt 0 ] && [ "$(field system-jit jitsize)" -gt 0 ] ||
  { echo "run.sh: Qt made no JIT compile on the system libpcre2-16" >&2; exit 1; }

echo "== on cg-pcre2, JIT on"
suite cg-pcre2-jit "$lib" 1
echo "== on cg-pcre2, JIT off"
suite cg-pcre2-nojit "$lib" 0

# Qt's JIT path on cg-pcre2: libQt6Core called pcre2_jit_compile_16, cg-pcre2
# accepted every call and reports each pattern JIT-compiled, and says
# PCRE2_CONFIG_JIT is 1 and that it is cg-pcre2. With the JIT off, Qt made
# no such call.
n=$(field cg-pcre2-jit jit_compile)
[ "$n" -gt 0 ] || { echo "run.sh: Qt made no pcre2_jit_compile_16 call on cg-pcre2" >&2; exit 1; }
[ "$(field cg-pcre2-jit ok)" = "$n" ] && [ "$(field cg-pcre2-jit jitsize)" = "$n" ] ||
  { echo "run.sh: cg-pcre2 did not accept every pcre2_jit_compile_16 call" >&2; exit 1; }
[ "$(field cg-pcre2-jit config_jit_not_1)" = 0 ] ||
  { echo "run.sh: cg-pcre2's PCRE2_CONFIG_JIT is not 1" >&2; exit 1; }
grep -q '(cg)' "$CG_PCRE2_WORK/cg-pcre2-jit.sum" ||
  { echo "run.sh: the libpcre2-16 the tests loaded is not cg-pcre2" >&2; exit 1; }
if grep -v '(cg)' "$CG_PCRE2_WORK/cg-pcre2-jit.counts" | grep -q .; then
  echo "run.sh: a test process loaded another libpcre2-16" >&2
  exit 1
fi
[ "$(field cg-pcre2-nojit jit_compile)" = 0 ] && [ "$(field cg-pcre2-nojit match)" -gt 0 ] ||
  { echo "run.sh: QT_ENABLE_REGEXP_JIT=0 did not keep Qt off the JIT" >&2; exit 1; }
echo "JIT on cg-pcre2: $n pcre2_jit_compile_16 calls, all accepted (JITSIZE > 0)"

cat "$CG_PCRE2_WORK/cg-pcre2-jit.failures" "$CG_PCRE2_WORK/cg-pcre2-nojit.failures" |
  sort -u | tee -a "$CG_PCRE2_FAILURES" | sed 's/^/not ok /'
# Indented, so they do not read as the harness's own PASS/FAIL lines.
cat "$CG_PCRE2_WORK/cg-pcre2-jit.log" "$CG_PCRE2_WORK/cg-pcre2-nojit.log" | sed 's/^/  /'
cat "$CG_PCRE2_WORK/cg-pcre2-jit.skips"
echo "failures on cg-pcre2: $(cat "$CG_PCRE2_WORK/cg-pcre2-jit.failures" "$CG_PCRE2_WORK/cg-pcre2-nojit.failures" | wc -l | tr -d ' ')" \
  "(run.sh took $(($(date +%s) - t0))s)"
