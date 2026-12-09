#!/bin/sh
# tests/corpora/crs.sh WORK TARBALL...: the OWASP CRS extractor (README.md).
# Unpacks each release tarball into WORK and prints one record per SecRule
# @rx operator in its rules/*.conf* and crs-setup.conf.example files, in
# file name order (crs.awk).
set -eu
here=$(dirname "$0")
work=$1
shift
for f in "$@"; do
  tar -xzf "$f" -C "$work"
done
find "$work" -type f \( -name '*.conf' -o -name '*.conf.example' \) | LC_ALL=C sort > "$work/.files"
while IFS= read -r f; do
  awk -f "$here/crs.awk" "$f"
done < "$work/.files"
