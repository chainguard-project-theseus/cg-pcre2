#!/bin/sh
# tests/consumers/varnish/run.sh: varnish's regex varnishtest cases on
# cg-pcre2 (README.md). Builds the varnish release Wolfi ships against Wolfi's
# pcre2-dev with PCRE2 JIT on (configure's default, as in Wolfi's build),
# then runs the chosen bin/vinyltest/tests/*.vtc twice with the in-tree
# varnishtest: once on the system libpcre2-8 (the baseline, for the log)
# and once with LD_LIBRARY_PATH=$CG_PCRE2_LIB, which reaches varnishd, its
# VCL compiler and varnishtest's own expectations. Test ids are the test
# names (c00006), NAME:skip for one that skipped, and NAME:WANT>GOT for
# one that failed an `expect` (the test's value, which is libpcre2's
# answer, and the one it got; #1459).
set -eu

# Wolfi varnish-9.1.0-r3: the release tarball of tag varnish-9.1.0
# (2026-09-21), with configure and the vtest2 submodule included.
version=9.1.0
sha256=fe615fa024c801d12928e7eea0e822ba93ab625a585841143c36ae02d5bcc37a
jobs=$(nproc 2> /dev/null || echo 4)

# The tests whose VCL or CLI compiles a regex: `~` and `!~` in VCL and ban
# expressions, regsub, regsuball, ban(), std.ban(), VSL queries, and the
# vre limit tests (r01576, r01644). Picked by the grep in README.md.
tests="
b00015 b00028 b00033 b00050 b00068 b00093 c00001 c00005 c00006 c00018
c00019 c00021 c00042 c00047 c00067 c00069 c00070 c00071 c00084 c00087
c00093 c00103 c00105 c00107 c00141 c00143 c00145 e00003 e00026 e00028
e00033 e00035 e00036 f00001 g00005 g00007 i00002 l00000 l00001 m00023
m00053 o00001 o00002 o02001 r00251 r00409 r00466 r00502 r00769 r00896
r00913 r00917 r00921 r00984 r01030 r01109 r01312 r01504 r01557 r01566
r01576 r01644 r02923 r03079 r03706 r03865 r03962 r04245 r04336 r04369
s00003 s00012 t02016 t02022 t02027 u00002 u00006 u00014 v00004 v00009
v00011 v00016 v00017 v00018 v00020 v00021 v00039 v00051 v00060 v00065
v00068
"

tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://github.com/varnish/varnish/releases/download/varnish-$version/varnish-$version.tar.gz" \
  "$sha256")
tar -xzf "$tarball"
cd "varnish-$version"

# Wolfi's 0001-tls-constify.patch (upstream 1e1c99347ff): OpenSSL 4.0
# returns const X509_NAME pointers, which -Werror refuses otherwise.
sed -i -e 's/^\t\tX509_NAME \*x509_name;/\t\tconst X509_NAME *x509_name;/' \
  -e 's/^\t\tX509_NAME_ENTRY \*x509_entry;/\t\tconst X509_NAME_ENTRY *x509_entry;/' \
  bin/vinyld/tls/cache_client_ssl.c
[ "$(grep -c 'const X509_NAME' bin/vinyld/tls/cache_client_ssl.c)" = 4 ] ||
  { echo "the tls-constify change did not apply"; exit 1; }

# sphinx-build only builds the HTML documentation (`make html`), which
# `make` never runs, so a stand-in saves installing Sphinx. rst2man and
# rst2html (py3.13-docutils-bin) build the man pages, as in Wolfi.
echo "configure varnish $version"
./configure --with-sphinx-build=true > ../configure.log 2>&1 ||
  { tail -n 40 ../configure.log; exit 1; }
grep -q '^#define USE_PCRE2_JIT 1' config.h ||
  { echo "varnish configured without PCRE2 JIT"; exit 1; }
echo "build varnish $version (-j$jobs)"
make -j"$jobs" > ../build.log 2>&1 || { tail -n 40 ../build.log; exit 1; }
varnishd=$PWD/bin/vinyld/varnishd

# The proof the harness requires: varnishd initialized cg-pcre2's library.
# -C compiles a VCL with a regex and prints the C it made (-j none: no
# jail, so no varnish user is needed as root).
cat > ../re.vcl << 'VCL'
vcl 4.1;
backend b { .host = "127.0.0.1"; .port = "9"; }
sub vcl_recv { if (req.url ~ "^/a(b|c)+$") { return (pass); } }
VCL
sh "$CG_PCRE2_HARNESS" loaded "$varnishd" -j none -C -f "$PWD/../re.vcl" \
  -n "$CG_PCRE2_WORK/vc"

# tok VALUE: VALUE itself when it is a short plain word, else its cksum
# CRC, so a value with blanks, `>` or `:` cannot break the id.
tok() {
  case $1 in
    '' | *[!A-Za-z0-9._-]*) printf '%s' "$1" | cksum | cut -d' ' -f1 ;;
    *) if [ ${#1} -le 24 ]; then echo "$1"; else printf '%s' "$1" | cksum | cut -d' ' -f1; fi ;;
  esac
}
# pair LOG: ":WANT>GOT:HDRS" from the first `expect` that failed in a
# varnishtest log ("---- c1    EXPECT resp.status (200) == "500" failed":
# the test wants 500, libpcre2's answer, and got 200), HDRS being the
# cksum CRC of the headers of the response that `expect` read (that
# client's last http[N] lines before it, Date left out), so a header
# such as r01576's `found` is pinned with the status. Nothing when the
# test failed some other way, or timed out or saw varnishd die or panic
# (the id is then the bare name, which no listed pair matches).
pair() {
  ! grep -q 'TIMED OUT\|died signal\|Panic' "$1" || return 0
  l=$(sed -n 's/^---- [^ ]* *EXPECT [^ ]* (\(.*\)) [^ ]* "\(.*\)" failed$/\2\n\1/p' "$1" | head -n 2)
  [ -n "$l" ] || return 0
  c=$(sed -n 's/^---- \([^ ]*\) *EXPECT .* failed$/\1/p' "$1" | head -n 1)
  h=$(awk -v c="$c" '
    $1 == "----" && $2 == c && /EXPECT .* failed$/ { exit }
    $1 == "****" && $2 == c && $3 == "http[" && $4 == "0]" { buf = "" }
    $1 == "****" && $2 == c && /^\*\*\*\* [^ ]+ +http\[ *[0-9]+\] \|/ && !/\|Date: / {
      sub(/^\*\*\*\* [^ ]+ +/, ""); buf = buf $0 "\n" }
    END { printf "%s", buf }' "$1" | cksum | cut -d' ' -f1)
  echo ":$(tok "$(echo "$l" | head -n 1)")>$(tok "$(echo "$l" | sed -n 2p)"):$h"
}

# suite NAME LIB: run each test in its own varnishtest -i (the binaries of
# this build tree), $jobs at a time, with LD_LIBRARY_PATH=LIB, and write
# ../NAME.failures. One varnishtest per test: a varnishtest that aborts
# (its cleaner cannot remove the directory of a varnishd that died) takes
# only its own test with it. varnishtest exits 0 when the test passed and
# 77 when it skipped (id NAME:skip).
suite() {
  name=$1
  out=$CG_PCRE2_WORK/$name
  mkdir -p "$out/tmp"
  n=0
  for t in $tests; do n=$((n + 1)); done
  echo "== $n varnishtest cases on $name ($jobs at a time)"
  # shellcheck disable=SC2016 # expanded by the per-test shell
  for t in $tests; do echo "$t"; done | (cd bin/vinyltest &&
    OUT=$out TMPDIR=$out/tmp LD_LIBRARY_PATH=$2 xargs -P "$jobs" -n 1 sh -c '
      rc=0
      ./varnishtest -i -t 120 "tests/$1.vtc" > "$OUT/$1.log" 2>&1 || rc=$?
      case $rc in
        0) echo ok ;;
        77) echo "$1:skip" ;;
        *) echo "$1" ;;
      esac > "$OUT/$1.result"' sh)
  : > "../$name.failures"
  for t in $tests; do
    [ -f "$out/$t.result" ] || { echo "no result for $t"; exit 1; }
    r=$(cat "$out/$t.result")
    [ "$r" != "$t" ] || r=$t$(pair "$out/$t.log")
    [ "$r" = ok ] || echo "$r" >> "../$name.failures"
  done
  echo "  $((n - $(wc -l < "../$name.failures"))) of $n passed"
  sed 's/^/  not ok /' "../$name.failures"
}

suite system-libpcre2 ""
echo "baseline failures (system libpcre2-8): $(paste -sd ' ' ../system-libpcre2.failures)"

suite cg-pcre2 "$CG_PCRE2_LIB"
cat ../cg-pcre2.failures >> "$CG_PCRE2_FAILURES"
echo "failures on cg-pcre2: $(wc -l < ../cg-pcre2.failures | tr -d ' ')"
