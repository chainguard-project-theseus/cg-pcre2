#!/bin/sh
# ci/consumers-compare.sh NAME FAILURES EXPECTED: ci/consumers.sh's verdict
# for one consumer, from the test ids its run.sh appended to FAILURES and
# its expected-failures.txt EXPECTED (which may be absent). Kept apart so
# ci/on-request-test.sh can hold it with fixtures, without a build.
#
# Prints a NOTICE line for each listed id that passed, except a pinned one,
# then one verdict line, `PASS N expected failures` or `FAIL REASON`, and
# exits 0 or 1:
#   - a failing id not listed fails;
#   - a listed id that pins an answer pair (one with a `>`,
#     ID:SYSTEM>CG-PCRE2, #1416) and did not appear fails: the pinned
#     answers changed (the new pair is then also unexpected) or the
#     documented difference went away;
#   - any other listed id that passed is a NOTICE (remove its line).
set -eu
name=$1 failures=$2 expected=$3
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
sort -u "$failures" | sed '/^$/d' > "$tmp/failures"
: > "$tmp/expected"
[ ! -f "$expected" ] ||
  sed -e 's/#.*//' "$expected" | awk 'NF { print $1 }' | sort -u > "$tmp/expected"
unexpected=$(comm -23 "$tmp/failures" "$tmp/expected")
fixed=$(comm -13 "$tmp/failures" "$tmp/expected")
missing=
for t in $fixed; do
  case $t in
    *'>'*) missing="$missing $t" ;;
    *) echo "NOTICE $name: $t is in expected-failures.txt but passed; remove its line" ;;
  esac
done
nfail=$(wc -l < "$tmp/failures" | tr -d ' ')
if [ -n "$missing" ]; then
  echo "FAIL pinned answers not seen:$missing${unexpected:+ (unexpected failures: $(echo "$unexpected" | paste -sd ' ' -))}"
  exit 1
elif [ -n "$unexpected" ]; then
  echo "FAIL unexpected failures: $(echo "$unexpected" | paste -sd ' ' -)"
  exit 1
fi
echo "PASS $nfail expected failures"
