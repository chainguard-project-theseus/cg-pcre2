#!/bin/sh
# tests/consumers/postgis/run.sh: PostGIS's address_standardizer regex
# path on cg-pcre2, without PostgreSQL (README.md). address_standardizer
# calls libpcre2-8 only in parseaddress-api.c's parseaddress(), the whole
# of parse_address() and the step of the one-line standardize_address()
# that splits an address into its micro and macro parts. run.sh builds
# that file and hash.c from the PostGIS release Wolfi's postgis-18 builds
# (PCRE_VERSION=2, as configure picks with pcre2-dev), with a stub
# postgres.h (shim/) and the parse_address.c driver, then:
#
#   - parse:N runs upstream's test-parseaddress inputs (row N of its COPY
#     block) and compares the record with upstream's expected one, on the
#     system libpcre2-8 (the baseline, for the log) and on cg-pcre2;
#   - std:N is a differential over the standardize_address inputs of
#     test-standardize_address_1 and _2 (micro and macro joined by ", "):
#     each output on cg-pcre2 must equal the system libpcre2-8's.
set -eu

version=3.6.4
# The release tarball of the tag Wolfi builds (expected-commit
# 94d984bd083635c1d253db0f87cf80b32548e406).
sha256=ed8dc6679f1e06f7b113592b04cde2a7e00f1b1e681294c8ca2204058990cec6
here=$(cd "$(dirname "$0")" && pwd)

tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://download.osgeo.org/postgis/source/postgis-$version.tar.gz" "$sha256")
as=postgis-$version/extensions/address_standardizer
tar -xzf "$tarball" "$as"
grep -q 'pcre2_compile' "$as/parseaddress-api.c" ||
  { echo "$as/parseaddress-api.c does not call pcre2_compile"; exit 1; }

echo "build parse_address (parseaddress-api.c, hash.c) against Wolfi's pcre2-dev"
cc -O2 -std=gnu99 -DPCRE_VERSION=2 -I"$here/shim" -I"$as" -o parse_address \
  "$here/parse_address.c" "$as/parseaddress-api.c" "$as/hash.c" -lpcre2-8
readelf -d parse_address | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  { echo "parse_address is not linked against libpcre2-8.so.0"; exit 1; }

# The proof the harness requires: parseaddress() ran on cg-pcre2's library.
sh "$CG_PCRE2_HARNESS" loaded sh -c "echo '123 Main Street, Kansas City, MO 45678' | ./parse_address"

# Upstream's parse_address cases: instring<TAB>outstring rows, the @@ rows
# being section comments.
sed -n '/^copy test_parse_address/,/^\\\./p' "$as/test-parseaddress.sql.in" |
  sed '1d;$d' > parse.rows
awk -F '\t' '{ print $1 }' parse.rows > parse.in
awk -F '\t' '{ print $2 }' parse.rows > parse.want
# The standardize_address inputs: the address literals of _1 (without the
# lex/gaz/rules table names and ticket labels), then _2's micro/macro rows.
grep -E 'standardize_address *\(|parse_address *\(' "$as/test-standardize_address_1.sql.in" |
  awk '{ n = 0; s = $0; out = ""
    while (match(s, /\047[^\047]*\047/)) {
      v = substr(s, RSTART + 1, RLENGTH - 2); s = substr(s, RSTART + RLENGTH)
      if (v ~ /^(us_lex|us_gaz|us_rules|#.*)$/) continue
      out = out (n++ ? ", " : "") v }
    if (n) print out }' > std.in
sed -n '/^copy addresses/,/^\\\./p' "$as/test-standardize_address_2.sql.in" |
  sed '1d;$d' | awk -F '\t' '{ print $1 ", " $2 }' >> std.in
np=$(grep -vc '^@@' parse.in || true)
ns=$(wc -l < std.in | tr -d ' ')
echo "inputs: $np parse_address cases, $ns standardize_address inputs"
[ "$np" -ge 40 ] && [ "$ns" -ge 100 ] || { echo "too few inputs"; exit 1; }

# outputs NAME LIB: both input sets through parse_address with
# LD_LIBRARY_PATH=LIB, one output line per input line.
outputs() {
  for set in parse std; do
    LD_LIBRARY_PATH=$2 ./parse_address < $set.in > "$1.$set.out" ||
      { echo "parse_address exited $? on $1"; exit 1; }
    [ "$(wc -l < "$1.$set.out")" = "$(wc -l < $set.in)" ] ||
      { echo "parse_address on $1 did not answer every $set input"; exit 1; }
  done
}

# expected NAME: the parse:N ids whose record differs from upstream's.
expected() {
  paste parse.in parse.want "$1.parse.out" | awk -F '\t' -v name="$1" '
    $1 !~ /^@@/ && $2 != $3 {
      print "parse:" NR
      printf "  not ok parse:%d on %s: %s: want %s, got %s\n", NR, name, $1, $2, $3 > "/dev/stderr" }'
}

outputs system-libpcre2 ""
expected system-libpcre2 > baseline.ids
echo "baseline failures (system libpcre2-8): $(paste -sd ' ' baseline.ids)"
outputs cg-pcre2 "$CG_PCRE2_LIB"
expected cg-pcre2 > cg-pcre2.ids
paste std.in system-libpcre2.std.out cg-pcre2.std.out | awk -F '\t' '
  $2 != $3 {
    print "std:" NR
    printf "  not ok std:%d: %s: want %s, got %s\n", NR, $1, $2, $3 > "/dev/stderr" }' >> cg-pcre2.ids
tee -a "$CG_PCRE2_FAILURES" < cg-pcre2.ids > /dev/null
echo "failures on cg-pcre2: $(wc -l < cg-pcre2.ids | tr -d ' ') $(paste -sd ' ' cg-pcre2.ids)"
