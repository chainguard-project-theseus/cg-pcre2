#!/bin/sh
# tests/consumers/semgrep/run.sh: a differential of Wolfi's prebuilt
# semgrep on cg-pcre2 (README.md). Wolfi has no semgrep.yaml on wolfi-dev/os
# main to build from, so `packages` installs the semgrep APK, whose
# osemgrep links libpcre2-8.so.0 (through pcre2-ocaml). The fixed rule set
# in rules.yaml (pattern-regex and metavariable-regex rules) runs over
# fixtures/ once on the system libpcre2-8 and once on cg-pcre2's, and the
# JSON outputs are compared rule by rule. A test id is a rule id whose
# results or errors differ, or `errors` for a difference in errors that
# name no rule.
set -eu

here=$(cd "$(dirname "$0")" && pwd)
semgrep=/usr/bin/semgrep
osemgrep=$(readlink -f /usr/bin/semgrep-core)
python=/opt/chainguard/semgrep/bin/python3
readelf -d "$osemgrep" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  { echo "$osemgrep is not linked against libpcre2-8.so.0"; exit 1; }
echo "semgrep $(HOME=$CG_PCRE2_WORK "$semgrep" --version --disable-version-check 2> /dev/null | tail -n 1) ($osemgrep)"

cp -R "$here/fixtures" fixtures
cp "$here/rules.yaml" rules.yaml
mkdir -p home
# Offline: no version check, no metrics, nothing but the local rules.
export HOME="$CG_PCRE2_WORK/home" SEMGREP_ENABLE_VERSION_CHECK=0 SEMGREP_SEND_METRICS=off
scan() {
  "$semgrep" scan --disable-version-check --metrics=off --no-git-ignore \
    --config rules.yaml --json --quiet --jobs 1 fixtures
}

# The proof the harness requires: the scan initialized cg-pcre2's library.
sh "$CG_PCRE2_HARNESS" loaded "$semgrep" scan --disable-version-check \
  --metrics=off --no-git-ignore --config rules.yaml --json --quiet fixtures

# run NAME LIB: scan with LD_LIBRARY_PATH=LIB into NAME.json and the
# normalized NAME.txt.
run() {
  echo "== semgrep on $1"
  rc=0
  LD_LIBRARY_PATH=$2 scan > "$1.json" 2> "$1.err" || rc=$?
  # semgrep exits 0 or 1 (findings) when the scan ran.
  if [ "$rc" -gt 1 ]; then
    tail -n 20 "$1.err"
    echo "semgrep exited $rc"
    exit 1
  fi
  "$python" -I "$here/normalize.py" < "$1.json" > "$1.txt"
  for f in app.py page.js notes.txt; do
    grep -q "^scanned	.*fixtures/$f" "$1.txt" || { echo "semgrep did not scan $f"; exit 1; }
  done
  echo "$(grep -c '	result	' "$1.txt" || true) results, $(grep -c '	error	' "$1.txt" || true) errors"
}

run system-libpcre2 ""
run cg-pcre2 "$CG_PCRE2_LIB"

# The rules must work on the real library: every rule has a result there
# and no rule errors. pr-pcre2-only-nonatomic-lookahead uses syntax only
# PCRE2 accepts, so its result shows the regexes reach libpcre2-8.
rules=$(sed -n 's/^  - id: //p' rules.yaml)
for r in $rules; do
  grep -q "^$r	result	" system-libpcre2.txt ||
    { echo "rule $r has no result on the system libpcre2-8"; exit 1; }
done
if grep -q '	error	' system-libpcre2.txt; then
  grep '	error	' system-libpcre2.txt
  echo "errors on the system libpcre2-8"
  exit 1
fi

# The differential, rule by rule.
for r in $rules -; do
  id=$r
  [ "$r" != - ] || id=errors
  grep "^$r	" system-libpcre2.txt > "want.$id" || true
  grep "^$r	" cg-pcre2.txt > "got.$id" || true
  if cmp -s "want.$id" "got.$id"; then
    [ "$r" = - ] || echo "ok $id ($(wc -l < "want.$id" | tr -d ' '))"
  else
    echo "not ok $id"
    diff "want.$id" "got.$id" | sed 's/^/  /' || true
    echo "$id" >> "$CG_PCRE2_FAILURES"
  fi
done
