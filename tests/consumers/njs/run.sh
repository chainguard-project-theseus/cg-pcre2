#!/bin/sh
# tests/consumers/njs/run.sh: njs, nginx's JavaScript engine, built
# standalone against Wolfi's pcre2-dev, with its RegExp tests run on
# cg-pcre2's libpcre2-8 (README.md). njs implements JavaScript RegExp on
# PCRE2: it translates the JS syntax and compiles with PCRE2_ALT_BSUX,
# PCRE2_MATCH_UNSET_BACKREF and pcre2_set_compile_extra_options.
#
# Two suites, each run first on the system libpcre2-8 (the baseline, for
# the log) and then on cg-pcre2's:
#
#   - njs_unit_test, all of it (its -f filter selects whole suites, and
#     the RegExp and String.prototype cases sit in the main "script" suite
#     with everything else). A failing case's id is unit:HASH, the first
#     12 hex digits of the SHA-256 of the script it printed;
#     unit:mismatch if the parsed failures do not add up to its count,
#     unit:exit if it stopped without its TOTAL line.
#   - njs's own test262 runner (njs_test262, test/njs_test262.conf) on the
#     RegExp and String.prototype.{match,matchAll,replace,replaceAll,
#     search,split} directories of test262 at the commit njs pins. njs's
#     test/njs_test262.failures lists the cases njs fails upstream; those
#     are its own and ignored, like TAP TODOs. Any other failing case's id
#     is test262:PATH; test262:exit if the runner did not finish.
set -eu

# Wolfi njs-1.0.2 (git tag 1.0.2, commit 72e6a980b9bf); test262 at the
# commit in njs's test/njs_test262.version.
njs_commit=72e6a980b9bf2a28ae2d568bbc3b6830a5d7c39e
njs_sha256=93043e263131feadfd664356b989d86aa009a0e453e33c246ee08e39d96ca45c
t262_commit=045bf6f9966ce3291b8fbc1e0403cd97b9201b00
t262_sha256=ecf5b42386445e0b8021826ecabde20c12eec2d34cf2146cbe6be3e6d593e574
jobs=$(nproc 2> /dev/null || echo 4)

# The test262 directories that exercise RegExp, relative to test/.
t262_paths="
built-ins/RegExp annexB/built-ins/RegExp
built-ins/String/prototype/match built-ins/String/prototype/matchAll
built-ins/String/prototype/replace built-ins/String/prototype/replaceAll
built-ins/String/prototype/search built-ins/String/prototype/split
"

src=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://codeload.github.com/nginx/njs/tar.gz/$njs_commit" \
  "$njs_sha256" "njs-$njs_commit.tar.gz")
t262=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://codeload.github.com/tc39/test262/tar.gz/$t262_commit" \
  "$t262_sha256" "test262-$t262_commit.tar.gz")
tar -xzf "$src"
tar -xzf "$t262"
mv "njs-$njs_commit" njs
mv "test262-$t262_commit" test262
[ "$(cat njs/test/njs_test262.version)" = "$t262_commit" ] ||
  { echo "njs pins test262 $(cat njs/test/njs_test262.version), not $t262_commit"; exit 1; }

# Build. The optional modules (crypto, xml, zlib) and the QuickJS engine
# are off: they do not touch RegExp. configure must find PCRE2.
cd njs
./configure --no-openssl --no-libxml2 --no-zlib --no-quickjs \
  > ../configure.log 2>&1 || { tail -n 30 ../configure.log; exit 1; }
grep -q 'checking for PCRE2 library .* found' ../configure.log ||
  { tail -n 30 ../configure.log; echo "configure did not find PCRE2"; exit 1; }
make -j"$jobs" njs build/njs_unit_test build/njs_test262 \
  > ../make.log 2>&1 || { tail -n 30 ../make.log; exit 1; }
njs=$PWD/build/njs
"$njs" -v | sed 's/^/built njs /'

# The proof the harness requires: njs and its test binaries initialized
# cg-pcre2's library.
sh "$CG_PCRE2_HARNESS" loaded "$njs" -v
sh "$CG_PCRE2_HARNESS" loaded build/njs_unit_test -h
sh "$CG_PCRE2_HARNESS" loaded build/njs_test262 -h

# unit LABEL [LIBDIR]: run njs_unit_test, with LD_LIBRARY_PATH=LIBDIR if
# given, and write ../LABEL.unit-failures, one unit:... id per line.
# Failures print `njs("SCRIPT")` (SCRIPT may span lines) and then
# `expected: ...`, on stderr or stdout depending on the suite; stdout is
# block-buffered, so the two streams are parsed separately.
unit() {
  out=../$1.unit
  rc=0
  if [ -n "${2:-}" ]; then
    LD_LIBRARY_PATH=$2 build/njs_unit_test > "$out.out" 2> "$out.err" || rc=$?
  else
    build/njs_unit_test > "$out.out" 2> "$out.err" || rc=$?
  fi
  rm -rf "$out.d"
  mkdir "$out.d"
  for s in out err; do
    awk -v dir="$out.d" -v s="$s" '
      /^njs[_a-z]*\(/ { buf = ""; inblock = 1 }
      /^expected: / {
        f = dir "/" s "." (++n)
        printf "%s", buf > f
        close(f)
        buf = ""; inblock = 0
        next
      }
      inblock { buf = buf $0 "\n" }
    ' "$out.$s"
  done
  : > "../$1.unit-failures"
  for f in "$out.d"/*; do
    [ -f "$f" ] || continue
    echo "unit:$(sha256sum < "$f" | cut -c1-12)" >> "../$1.unit-failures"
  done
  sed -n 's/^\(.* tests: FAILED.*\)$/  \1/p; s/^\(TOTAL: .*\)$/  \1/p' "$out.out"
  total=$(sed -n 's/^TOTAL: [A-Z]* \[\([0-9]*\)\/\([0-9]*\)\]$/\1 \2/p' "$out.out")
  if [ -z "$total" ]; then
    tail -n 20 "$out.err"
    echo "  njs_unit_test exited $rc without its TOTAL line"
    echo unit:exit >> "../$1.unit-failures"
    return 0
  fi
  failed=$((${total#* } - ${total% *}))
  parsed=$(wc -l < "../$1.unit-failures" | tr -d ' ')
  if [ "$parsed" != "$failed" ]; then
    echo "  njs_unit_test reported $failed failures, parsed $parsed"
    echo unit:mismatch >> "../$1.unit-failures"
  fi
}

# t262 LABEL [LIBDIR]: run njs_test262 on the RegExp directories and
# write ../LABEL.t262-failures, one test262:PATH id per failing case that
# test/njs_test262.failures does not list.
t262() {
  out=../$1.t262
  rc=0
  # shellcheck disable=SC2086 # one word per path
  if [ -n "${2:-}" ]; then
    LD_LIBRARY_PATH=$2 build/njs_test262 -c test/njs_test262.conf \
      -s ../test262 --isolation=process --timeout=10 $t262_paths \
      > "$out.out" 2> "$out.err" || rc=$?
  else
    build/njs_test262 -c test/njs_test262.conf \
      -s ../test262 --isolation=process --timeout=10 $t262_paths \
      > "$out.out" 2> "$out.err" || rc=$?
  fi
  sed 's/^/  /' "$out.err" | tail -n 12
  # Exit 0 or 1 (failures) is a finished run; 2 is the runner's own error.
  if [ "$rc" -gt 1 ]; then
    echo "  njs_test262 exited $rc"
    echo test262:exit > "../$1.t262-failures"
    return 0
  fi
  awk -F '\t' 'NR == FNR { known[$1 "\t" $2] = 1; next }
    $1 ~ /^(FAIL|CRASH|INFRA)$/ && !(($2 "\t" $3) in known) { print "test262:" $2 }' \
    test/njs_test262.failures "$out.out" | sort -u > "../$1.t262-failures"
}

for label in system-libpcre2 cg-pcre2; do
  lib=
  [ "$label" = system-libpcre2 ] || lib=$CG_PCRE2_LIB
  echo "== njs_unit_test on $label"
  unit "$label" "$lib"
  echo "== njs_test262 (RegExp) on $label"
  t262 "$label" "$lib"
  cat "../$label.unit-failures" "../$label.t262-failures" | sort -u > "../$label.failures"
  echo "failures on $label: $(wc -l < "../$label.failures" | tr -d ' ')$(
    [ -s "../$label.failures" ] && printf ': %s' "$(paste -sd ' ' "../$label.failures")")"
done

cat ../cg-pcre2.failures >> "$CG_PCRE2_FAILURES"
# What each failing unit case printed, for the log.
for f in ../cg-pcre2.unit.d/*; do
  [ -f "$f" ] || continue
  echo "-- unit:$(sha256sum < "$f" | cut -c1-12): $(head -c 300 "$f")"
done
# And each new test262 failure's record.
sed -n 's/^test262://p' ../cg-pcre2.t262-failures | while read -r path; do
  awk -F '\t' -v p="$path" '$2 == p' ../cg-pcre2.t262.out
done
