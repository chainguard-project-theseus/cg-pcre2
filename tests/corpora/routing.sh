#!/bin/sh
# tests/corpora/routing.sh WORK FILE...: the PHP routing extractor
# (README.md). Reads each Symfony and Laravel PHP source FILE in argument
# order and prints one record per route regex (routing.awk). WORK is unused.
set -eu
here=$(dirname "$0")
shift
for f in "$@"; do
  awk -f "$here/routing.awk" "$f"
done
