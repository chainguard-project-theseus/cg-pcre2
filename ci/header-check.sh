#!/bin/sh
# ci/header-check.sh [UPSTREAM]: every PCRE2_* macro definition in
# include/pcre2.h and include/pcre2posix.h is identical to upstream's
# (default: Wolfi pcre2-dev's /usr/include). cg-pcre2's own block (CG_PCRE2_*)
# is ignored. Whitespace is normalized; values, suffixes and parentheses
# must match exactly. Catches a header edit that changes an ABI constant.
set -eu
up=${1:-/usr/include}
fail=0
defs() {
  grep -E '^[[:space:]]*#[[:space:]]*define[[:space:]]+(PCRE2_|REG_)' "$1" |
    sed -e 's,/\*.*\*/,,' -e 's/[[:space:]]\{1,\}/ /g' -e 's/ $//' | sort
}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for h in pcre2.h pcre2posix.h; do
  if [ ! -f "$up/$h" ]; then
    echo "FAIL: $up/$h not found (install pcre2-dev)"; exit 1
  fi
  defs "include/$h" > "$tmp/ours"
  defs "$up/$h" > "$tmp/upstream"
  if diff -u "$tmp/upstream" "$tmp/ours"; then
    echo "ok   $h: $(wc -l < "$tmp/ours" | tr -d ' ') definitions match $up/$h"
  else
    echo "FAIL $h differs from $up/$h"; fail=1
  fi
done
exit $fail
