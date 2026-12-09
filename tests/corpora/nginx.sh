#!/bin/sh
# tests/corpora/nginx.sh WORK FILE...: the nginx extractor (README.md). A
# FILE ending in .tar.gz (nginx-tests) is unpacked into WORK and its *.t
# files are read in file name order; any other FILE (ingress-nginx Go
# sources) is read as it is, in argument order. Prints one record per
# location regex (nginx.awk).
set -eu
here=$(dirname "$0")
work=$1
shift
: > "$work/.files"
for f in "$@"; do
  case $f in
    *.tar.gz)
      d=$work/$(basename "$f" .tar.gz)
      mkdir -p "$d"
      tar -xzf "$f" -C "$d"
      find "$d" -type f -name '*.t' | LC_ALL=C sort >> "$work/.files"
      ;;
    *) echo "$f" >> "$work/.files" ;;
  esac
done
while IFS= read -r f; do
  awk -f "$here/nginx.awk" "$f"
done < "$work/.files"
