#!/bin/sh
# tests/consumers/rizin/run.sh: Wolfi's prebuilt rizin on cg-pcre2's
# libpcre2-8, -16 and -32 (README.md). librz_util links all three widths.
# Phase 1 runs rz-test (from the rizin package) over the regex db files of
# the pinned rizin source, whose version must be the installed rizin's,
# with rizin-testbins in test/bins. Phase 2 builds the source's unit tests
# test_regex and test_str_search against the installed rizin-dev headers
# and libraries. Each runs once on the system libraries (the baseline,
# printed) and once on cg-pcre2's, whose failures go to $CG_PCRE2_FAILURES:
# db/<db>:<test name> (the name with every character outside
# [A-Za-z0-9._-] as `_`) and unit/<binary>:<function>. count.c, preloaded
# into every run, counts the calls of each width's compile and match: a
# width cg-pcre2 never served fails the run, as does a run that reports fewer
# tests than the pinned totals.
set -eu

version=0.9.1
# Wolfi's rizin.yaml: tag v0.9.1, expected-commit c3a90e92...
commit=c3a90e9226d977f58f4e9c75f78fa6b07afe13c7
# GitHub's tag archive of rizinorg/rizin.
src_sha256=1ba8b298685b12212e38433ce570de47c6d6362afec7b91523188318bb1f791b
# rizin-testbins: the last commit before the v0.9.1 tag (2026-06-28),
# what rizin's CI checked out for it (master).
bins_commit=7f54b4970d413fe163f4f09dcfd9a328376133f0
bins_sha256=82bc369e88af90844a6e4833cd304e8d6d673f0edc4deb28f6e99f17adc87d43
# Each db file and unit test with its number of tests at v0.9.1: a run
# that reports another number (an empty or cut-short results file, a sed
# that finds no mu_run_test) fails rather than passing on fewer tests.
dbs="cmd/regexp:6 cmd/cmd_search_z:84 cmd/cmd_search:57 cmd/feat_grep:29"
units="regex:11 str_search:16"
jobs=$(nproc 2> /dev/null || echo 4)
lib=$CG_PCRE2_LIB
here=$CG_PCRE2_ROOT/tests/consumers/rizin

# The db files must be the installed rizin's.
rizin -v > rizin-v.txt
cat rizin-v.txt
head -n 1 rizin-v.txt | grep -q "^rizin $version " ||
  { echo "Wolfi's rizin is not $version: update the pins in run.sh"; exit 1; }
grep -q "^commit: $commit" rizin-v.txt ||
  { echo "Wolfi's rizin is not commit $commit"; exit 1; }

util=$(readlink -f /usr/lib/librz_util.so.0.9)
readelf -d "$util" > dynamic.txt
for w in 8 16 32; do
  grep -q "NEEDED.*\[libpcre2-$w\.so\.0\]" dynamic.txt ||
    { echo "$util has no NEEDED libpcre2-$w.so.0"; exit 1; }
done
# librz_util/regex.c calls each width explicitly; the wide ones serve /z
# over UTF-16 and UTF-32 text.
readelf -W --dyn-syms "$util" > imports.txt
for f in pcre2_compile_8 pcre2_match_8 pcre2_code_copy_with_tables_8 \
  pcre2_set_newline_8 pcre2_compile_16 pcre2_match_16 pcre2_compile_32 \
  pcre2_match_32; do
  grep -Eq " UND $f(@| |\$)" imports.txt || { echo "$util does not import $f"; exit 1; }
done
cc -shared -fPIC -O2 -o "$CG_PCRE2_WORK/count.so" "$here/count.c"
count=$CG_PCRE2_WORK/count.so

# sum FILE...: count.c's lines added up, as `compile8 N match8 N ...`.
sum() {
  cat "$@" | awk '{ for (i = 1; i < NF; i += 2) s[$i] += $(i + 1) }
    END { printf "compile8 %d match8 %d compile16 %d match16 %d compile32 %d match32 %d\n",
      s["compile8"], s["match8"], s["compile16"], s["match16"], s["compile32"], s["match32"] }'
}
# need WHAT SUMS KEY...: fail unless each KEY is above 0 in SUMS.
need() {
  what=$1 sums=$2
  shift 2
  for k in "$@"; do
    v=$(echo "$sums" | awk -v k="$k" '{ for (i = 1; i < NF; i += 2) if ($i == k) print $(i + 1) }')
    [ "${v:-0}" -gt 0 ] || { echo "$what: no $k calls on cg-pcre2 ($sums)"; exit 1; }
  done
}

# The proof the harness requires: a regex search initialized all three of
# cg-pcre2's libraries.
probe='w abcd; /z "b.*d" r'
sh "$CG_PCRE2_HARNESS" loaded --lib libpcre2-8.so.0 --lib libpcre2-16.so.0 \
  --lib libpcre2-32.so.0 rizin -N -qc "$probe" malloc://64
got=$(LD_LIBRARY_PATH=$lib rizin -N -qc "$probe" malloc://64 2> /dev/null)
echo "rizin -qc '$probe' on cg-pcre2: $got"
case $got in
  "0x00000001 3 hit.string.ascii.0 "*) ;;
  *) echo "unexpected /z output on cg-pcre2"; exit 1 ;;
esac
# The same search over "abcd" in UTF-16 LE and UTF-32 LE (the hit "bcd" at
# its second code unit), which rizin matches with pcre2_match_16 and _32:
# the hit must be there, and the wide functions must have been called.
for w in 16 32; do
  if [ "$w" = 16 ]; then
    hex=6100620063006400 enc=utf16le len=6
  else
    hex=61000000620000006300000064000000 enc=utf32le len=12
  fi
  wprobe="wx $hex; /z \"b.*d\" r $enc"
  rm -f "probe$w.counts"
  got=$(RZ_PCRE2_COUNTS=$CG_PCRE2_WORK/probe$w.counts LD_PRELOAD=$count LD_LIBRARY_PATH=$lib \
    rizin -N -qc "$wprobe" malloc://64 2> /dev/null)
  sums=$(sum "probe$w.counts")
  echo "rizin -qc '$wprobe' on cg-pcre2: $got ($sums)"
  case $got in
    "0x0000000$((w / 8)) $len hit.string.$enc.0 "*) ;;
    *) echo "unexpected /z $enc output on cg-pcre2"; exit 1 ;;
  esac
  need "/z $enc" "$sums" "compile$w" "match$w"
done

tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://codeload.github.com/rizinorg/rizin/tar.gz/refs/tags/v$version" \
  "$src_sha256" "rizin-$version.tar.gz")
tar -xzf "$tarball"
binsball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://codeload.github.com/rizinorg/rizin-testbins/tar.gz/$bins_commit" \
  "$bins_sha256" "rizin-testbins-$bins_commit.tar.gz")
test=$CG_PCRE2_WORK/rizin-$version/test
tar -xzf "$binsball"
mv "rizin-testbins-$bins_commit" "$test/bins"
# And rz-test's rizin processes (the loader logs each process) loaded only
# cg-pcre2's three libraries over a whole db file.
sh "$CG_PCRE2_HARNESS" loaded --lib libpcre2-8.so.0 --lib libpcre2-16.so.0 \
  --lib libpcre2-32.so.0 rz-test -L -j 1 "$test/db/cmd/regexp"

failed() {
  echo "not ok $1"
  echo "$1" >> "$CG_PCRE2_FAILURES"
}

# --------------------------------------------------------------- phase 1
# One rz-test run per db file and library; -o writes each test's result
# (ok, failed, broken: a BROKEN=1 test that failed, fixed: one that
# passed).
rztest() { # which db total
  out=$CG_PCRE2_WORK/rz-$1-$(echo "$2" | tr / _)
  rc=0
  dir=
  [ "$1" = cg-pcre2 ] && dir=$lib
  (cd "$test" && RZ_PCRE2_COUNTS=$out.counts LD_PRELOAD=$count LD_LIBRARY_PATH=$dir \
    rz-test -L -j "$jobs" -o "$out.json" "db/$2") > "$out.log" 2>&1 || rc=$?
  [ -s "$out.json" ] || { tail -n 30 "$out.log"; echo "rz-test wrote no results for db/$2 (exit $rc)"; exit 1; }
  touch "$out.counts"
  n() { jq "[.[] | select(.result == \"$1\")] | length" "$out.json"; }
  echo "$1 db/$2: $(n ok) ok, $(n failed) failed, $(n broken) broken, $(n fixed) fixed (rz-test exit $rc)"
  echo "  $(sum "$out.counts")"
  total=$(jq length "$out.json")
  [ "$total" = "$3" ] ||
    { tail -n 30 "$out.log"; echo "$1 db/$2: rz-test reported $total tests, not $3"; exit 1; }
}
start=$(date +%s)
for spec in $dbs; do
  db=${spec%:*}
  # rztest exits on a short run, so it cannot read as all passing.
  rztest system "$db" "${spec#*:}"
  rztest cg-pcre2 "$db" "${spec#*:}"
  sys=$CG_PCRE2_WORK/rz-system-$(echo "$db" | tr / _).json
  p3=$CG_PCRE2_WORK/rz-cg-pcre2-$(echo "$db" | tr / _).json
  for which in system cg-pcre2; do
    f=$sys
    [ "$which" = cg-pcre2 ] && f=$p3
    jq -r '.[] | select(.result == "failed") | .name' "$f" |
      sed 's/[^A-Za-z0-9._-]/_/g; s|^|db/'"${db#cmd/}"':|' | sort -u > "$f.failed"
  done
  sed 's/^/  failed on the system libraries: /' "$sys.failed"
  while IFS= read -r t; do
    failed "$t"
  done < "$p3.failed"
done
echo "phase 1 in $(($(date +%s) - start))s"
sums=$(sum "$CG_PCRE2_WORK"/rz-cg-pcre2-*.counts)
echo "phase 1 calls on cg-pcre2: $sums"
echo "phase 1 calls on the system libraries: $(sum "$CG_PCRE2_WORK"/rz-system-*.counts)"
need "phase 1" "$sums" compile8 match8 compile16 match16 compile32 match32

# --------------------------------------------------------------- phase 2
# test/unit/meson.build links each test with every rizin library; here
# pkg-config's rz_core (which requires the rest) does the same against
# Wolfi's rizin-dev. minunit prints `<function> OK` (or IGN) per passing
# test; a function without that line failed, or the binary died before it.
cd "$test"
esc=$(printf '\033')
for spec in $units; do
  u=${spec%:*}
  exe=$CG_PCRE2_WORK/test_$u
  # shellcheck disable=SC2046 # pkg-config prints one word per flag
  cc -std=gnu11 -I unit -o "$exe" "unit/test_$u.c" \
    $(pkg-config --cflags --libs rz_core rz_search rz_util) > "$exe.build.log" 2>&1 ||
    { cat "$exe.build.log"; echo "test_$u did not build"; exit 1; }
  sh "$CG_PCRE2_HARNESS" loaded --lib libpcre2-8.so.0 --lib libpcre2-16.so.0 \
    --lib libpcre2-32.so.0 "$exe"
  fns=$(sed -n 's/^[[:space:]]*mu_run_test(\([A-Za-z0-9_]*\).*/\1/p' "unit/test_$u.c")
  nfns=$(echo "$fns" | wc -w | tr -d ' ')
  [ "$nfns" = "${spec#*:}" ] ||
    { echo "test_$u.c: found $nfns mu_run_test lines, not ${spec#*:}"; exit 1; }
  for which in system cg-pcre2; do
    rc=0
    dir=
    [ "$which" = cg-pcre2 ] && dir=$lib
    rm -f "$exe.$which.counts"
    RZ_PCRE2_COUNTS=$exe.$which.counts LD_PRELOAD=$count LD_LIBRARY_PATH=$dir \
      "$exe" > "$exe.$which.out" 2>&1 || rc=$?
    touch "$exe.$which.counts"
    # Without the colour codes.
    sed "s/$esc\\[[0-9;]*m//g" "$exe.$which.out" > "$exe.$which.txt"
    ok=0 bad=
    for fn in $fns; do
      if grep -Eq "^$fn (OK|IGN)\$" "$exe.$which.txt"; then
        ok=$((ok + 1))
      else
        bad="$bad $fn"
      fi
    done
    echo "$which unit/test_$u: $ok of $nfns ok (exit $rc)"
    echo "  $(sum "$exe.$which.counts")"
    if [ -n "$bad" ]; then
      grep -A3 'Fail at line' "$exe.$which.txt" | sed 's/^/  /' || true
      for fn in $bad; do
        if [ "$which" = cg-pcre2 ]; then
          failed "unit/test_$u:$fn"
        else
          echo "  failed on the system libraries: unit/test_$u:$fn"
        fi
      done
    fi
  done
done
