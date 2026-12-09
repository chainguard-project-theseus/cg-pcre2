#!/bin/sh
# bench/consumers/suricata.sh: Suricata, built from its pinned 8.0.4
# release against Wolfi's pcre2-dev (Wolfi does not package it), with the
# ET-style rules of suricata/http.rules, each a content plus a pcre. Two
# cases: `pcap`, offline processing of a generated capture of HTTP
# sessions (`suricata -r`), whose sorted fast.log is compared; and
# `rules-load`, `suricata -T` over many distinct copies of the rules,
# where every keyword's options and every pcre are compiled. Run by run.sh
# (README.md); lib.sh does the measuring.
set -eu
# shellcheck source=bench/consumers/lib.sh
. "$(dirname "$0")/lib.sh"

# tests/consumers/suricata's version: Wolfi's suricata-8.0.4-r2.
version=8.0.4
sha256=81cee7bae69848a9751b2ce0867620eefa52b192e79c20b5eac897600b28b191
sessions=40000
copies=100
load_copies=1000

src=$CB_WORK/suricata-$version
suricata=$src/src/suricata
if [ ! -x "$suricata" ]; then
  tarball=$(fetch "https://www.openinfosecfoundation.org/download/suricata-$version.tar.gz" "$sha256")
  rm -rf "$src"
  tar -xzf "$tarball" -C "$CB_WORK"
  echo "suricata: building $version"
  (cd "$src" &&
    ./configure --disable-gccmarch-native --disable-suricata-update \
      --disable-af-xdp --disable-shared > build.log 2>&1 &&
    make -j"$(nproc)" >> build.log 2>&1) ||
    { tail -n 30 "$src/build.log"; die "suricata: build failed"; }
fi
readelf -d "$suricata" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  die "suricata: $suricata is not linked against libpcre2-8.so.0"
prove "$suricata" -V
echo "suricata: $("$suricata" -V), $("$suricata" --build-info | grep -i 'pcre' | tr -s ' ' | paste -sd ',' -)"

# The inputs, generated once and kept in $CB_WORK.
pcap=$CB_WORK/suricata-http-$sessions.pcap
if [ ! -f "$pcap" ]; then
  python3 -I "$CB_DIR/suricata/gen.py" pcap "$sessions" "$pcap.part"
  mv "$pcap.part" "$pcap"
fi
base=$CB_DIR/suricata/http.rules
rules=$CB_WORK/suricata-http-x$copies.rules
many=$CB_WORK/suricata-http-x$load_copies.rules
python3 -I "$CB_DIR/suricata/gen.py" rules "$copies" "$base" "$rules"
python3 -I "$CB_DIR/suricata/gen.py" rules "$load_copies" "$base" "$many"
echo "suricata: $pcap, $(wc -c < "$pcap" | tr -d ' ') bytes; $(wc -l < "$rules" | tr -d ' ') and $(wc -l < "$many" | tr -d ' ') rules"

# The config files suricata.yaml names come from the source tree.
set -- -c "$CB_DIR/suricata/suricata.yaml" \
  --set "classification-file=$src/etc/classification.config" \
  --set "reference-config-file=$src/etc/reference.config" \
  --set "threshold-file=$src/threshold.config"
d=$CB_WORK/out/suricata
mkdir -p "$d"
# The alerts, sorted: autofp's worker threads write them in any order.
# shellcheck disable=SC2016 # expanded by sh -c
measure suricata pcap sh -c '
  rm -rf "$1" && mkdir -p "$1" && l=$1 && shift
  "$@" -l "$l" > "$l/console" 2>&1 || { cat "$l/console"; exit 1; }
  sort "$l/fast.log"' sh "$d/pcap.log" "$suricata" "$@" -S "$rules" -r "$pcap"
# Every alerting rule fired (the output is the same on both libraries).
nrules=$(grep -c '^alert ' "$base")
fired=$(sed -n 's/.*\[1:\([0-9]*\):[0-9]*\].*/\1/p' "$d/pcap.pcre2" | sort -u | wc -l | tr -d ' ')
[ "$fired" = "$nrules" ] ||
  die "suricata: $fired of the $nrules rules fired ($d/pcap.pcre2)"

# shellcheck disable=SC2016 # expanded by sh -c
measure suricata rules-load sh -c '
  rm -rf "$1" && mkdir -p "$1" && l=$1 && shift
  "$@" -l "$l" > "$l/console" 2>&1 || { cat "$l/console"; exit 1; }
  sed -n "s/^[^:]*: [^:]*: \(.*successfully loaded.*\)/\1/p" "$l/console"' \
  sh "$d/load.log" "$suricata" -T -v "$@" -S "$many"
grep -q "$((nrules * (load_copies + 1))) rules successfully loaded, 0 rules failed" "$d/rules-load.pcre2" ||
  die "suricata: not every rule loaded ($d/rules-load.pcre2)"
