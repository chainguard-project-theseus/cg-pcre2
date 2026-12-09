#!/bin/sh
# bench/consumers/grep.sh: Wolfi's GNU grep -P over a generated log of
# $CB_SIZE MiB (grep/genlog.awk, the same bytes on every machine), one case
# per line of grep/patterns.txt: `LC_ALL=C grep -P -c PATTERN log`. Run by
# run.sh (README.md); lib.sh does the measuring.
set -eu
# shellcheck source=bench/consumers/lib.sh
. "$(dirname "$0")/lib.sh"
: "${CB_SIZE:?}"

grep=/usr/bin/grep
readelf -d "$grep" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  die "grep: $grep is not linked against libpcre2-8.so.0"
prove "$grep" -P x /dev/null

# The log, generated once per size and kept in $CB_WORK.
log=$CB_WORK/grep-log-${CB_SIZE}M.txt
if [ ! -f "$log" ]; then
  echo "grep: generating a ${CB_SIZE} MiB log"
  awk -v mb="$CB_SIZE" -f "$CB_DIR/grep/genlog.awk" > "$log.part"
  mv "$log.part" "$log"
fi
echo "grep: $log, $(wc -c < "$log" | tr -d ' ') bytes, $(wc -l < "$log" | tr -d ' ') lines"

tab=$(printf '\t')
sed -e '/^#/d' -e '/^$/d' "$CB_DIR/grep/patterns.txt" |
  while IFS=$tab read -r name pattern; do
    measure grep "$name" env LC_ALL=C "$grep" -P -c -- "$pattern" "$log"
  done
