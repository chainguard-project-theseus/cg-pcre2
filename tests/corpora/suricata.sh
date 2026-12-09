#!/bin/sh
# tests/corpora/suricata.sh WORK TARBALL...: the Suricata ET Open extractor
# (README.md). Unpacks each rules tarball into WORK and prints one record per
# pcre: keyword in its *.rules files, in file name order (suricata.awk).
set -eu
here=$(dirname "$0")
work=$1
shift
for f in "$@"; do
  tar -xzf "$f" -C "$work"
done
find "$work" -type f -name '*.rules' | LC_ALL=C sort > "$work/.files"
while IFS= read -r f; do
  awk -f "$here/suricata.awk" "$f"
done < "$work/.files"
