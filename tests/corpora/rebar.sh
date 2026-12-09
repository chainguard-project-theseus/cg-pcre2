#!/bin/sh
# tests/corpora/rebar.sh WORK TARBALL...: the rebar extractor (README.md).
# Unpacks benchmarks/definitions and benchmarks/regexes from each rebar
# tarball into WORK and prints the records of every definitions TOML file,
# in file name order (rebar.awk).
set -eu
here=$(dirname "$0")
work=$1
shift
for f in "$@"; do
  tar -tzf "$f" > "$work/.list"
  top=$(sed -n '1s|/.*||p' "$work/.list")
  [ -n "$top" ] || { echo "rebar.sh: $f is empty" >&2; exit 1; }
  tar -xzf "$f" -C "$work" "$top/benchmarks/definitions" "$top/benchmarks/regexes"
done
find "$work" -type f -path '*/benchmarks/definitions/*' -name '*.toml' | LC_ALL=C sort > "$work/.files"
while IFS= read -r f; do
  awk -f "$here/rebar.awk" "$f"
done < "$work/.files"
