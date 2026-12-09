#!/bin/sh
# tests/consumers/exim/run.sh: exim's regex paths on cg-pcre2, as a
# differential (README.md). exim's own test suite needs root, a fixed host
# setup and a checkout that is not in the release, so instead a fixed
# script of inputs goes through the regex paths of an exim built from the
# release Wolfi ships, once on the system libpcre2-8 and once on cg-pcre2's,
# and every case whose output differs is a failing id:
#
#   expand:ID   expand.txt through `exim -be` (${if match}, ${sg}, named
#               domain/address/local-part lists with ^ patterns,
#               nwildlsearch regex keys, regex errors)
#   smtp        session.smtp through `exim -bh` (regexes in ACL lists, the
#               `regex` and `mime_regex` ACL conditions)
#   sieve:ID    sieve.txt through `exim -bf` on message.eml, and
#   sieve-big:ID  on a generated message with large parts (the Sieve
#               `body` test: pcre2_dfa_match)
#   filter:ID   filter.txt through `exim -bf` (Exim filter `matches`)
set -eu

version=4.100.1
# The .tar.gz: its tar is byte-identical to the .tar.xz Wolfi's exim.yaml
# pins (e9fb41f6...), and gzip is everywhere.
sha256=bc5f28d55b355939ecbf1e3ff0c7db81ed61e1fc61a1b8887b5fc922aa974075
here=$(cd "$(dirname "$0")" && pwd)
jobs=$(nproc 2>/dev/null || echo 4)
tab=$(printf '\t')

# exim4/old/ keeps every release; exim4/ only the newest.
tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://downloads.exim.org/exim4/old/exim-$version.tar.gz" "$sha256")
tar -xzf "$tarball"

# Build. Local/Makefile is the regex-relevant part of Wolfi's
# exim.Makefile (Local.Makefile.in); exim's make finds PCRE2 with
# pcre2-config, that is Wolfi's pcre2-dev.
run=$CG_PCRE2_WORK/run
mkdir -p "$run/spool" "$run/log" "$run/out"
cd "exim-$version"
sed "s|@WORK@|$run|g" "$here/Local.Makefile.in" > Local/Makefile
echo "build exim $version"
make -j"$jobs" > ../build.log 2>&1 || { tail -n 40 ../build.log; exit 1; }
exim=$(ls -d "$PWD"/build-Linux-*)/exim
[ -x "$exim" ] || { echo "no exim binary after make"; exit 1; }
cd ..

# The run-time configuration and fixtures. As root, exim switches to its
# user (65534, Local.Makefile.in) for the -bh message spool.
conf=$run/configure
sed "s|@WORK@|$run|g" "$here/exim.conf.in" > "$conf"
cp "$here/wild.lsearch" "$run/wild.lsearch"
[ "$(id -u)" != 0 ] || chown -R 65534:65534 "$run/spool" "$run/log"

# The proof the harness requires: exim initialized cg-pcre2's library.
sh "$CG_PCRE2_HARNESS" loaded "$exim" -C "$conf" -be '${if match{a}{a}{y}{n}}'
LD_LIBRARY_PATH=$CG_PCRE2_LIB "$exim" -C "$conf" -bV < /dev/null |
  sed -n 's/^\(Exim version .*\)/built \1/p; /PCRE/p'

# The SMTP session: message.eml as DATA (no line of it starts with a dot),
# CRLF line ends.
awk -v msg="$here/message.eml" '
  $0 == "@MESSAGE@" { while ((getline l < msg) > 0) print l; next }
  { print }' "$here/session.smtp" | sed 's/$/\r/' > "$run/session"

# A message with parts larger than the 4 KiB pieces exim's Sieve `body`
# test scans, so matches and MIME boundaries span pieces.
{
  printf 'From: alice@example.org\nTo: bob@test.example\nSubject: big\n'
  printf 'MIME-Version: 1.0\nContent-Type: multipart/mixed; boundary="=_part_XYZ"\n\n'
  printf '%s\n' '--=_part_XYZ' 'Content-Type: text/plain' ''
  i=0
  while [ $i -lt 300 ]; do
    printf 'line %03d: Hello Bob, filler text --=_part_XY no boundary yet\n' $i
    [ $i != 250 ] || printf 'the secret word is xyzzy.\n'
    i=$((i + 1))
  done
  printf '%s\n' '--=_part_XYZ' 'Content-Type: text/html' ''
  i=0
  while [ $i -lt 200 ]; do
    printf '<p>row %03d of the price list</p>\n' $i
    i=$((i + 1))
  done
  printf '<p>Buy now: <b>watches</b></p>\nOrder #99 for mallory\n'
  printf '%s\n' '--=_part_XYZ--'
} > "$run/big.eml"

# xrun LIB CMD...: CMD with LIB first on the library path (LIB empty: the
# system libpcre2-8).
xrun() {
  lib=$1
  shift
  LD_LIBRARY_PATH=$lib "$@"
}

# The lines of a case file, without comments and blank lines.
cases() { grep -v -e '^#' -e '^$' "$1"; }

# Normalize what changes from run to run: log time stamps, message ids,
# the date in the SMTP banner, process ids, and the order in which exim
# removes its MIME scan files (directory order).
normalize() {
  sed -E -e 's/^[0-9]{4}-[0-9]{2}-[0-9]{2} [0-9]{2}:[0-9]{2}:[0-9]{2} //' \
    -e 's/[0-9A-Za-z]{6}-[0-9A-Za-z]{11,12}-[0-9A-Za-z]{4}/MSGID/g' \
    -e 's/^(220 [^ ]+ ESMTP Exim [^ ]+) .*/\1/' \
    -e 's/pid=[0-9]+/pid=N/g' -e '/unspool_mbox\(\): unlinking/d'
}

# capture FILE LIB CMD...: CMD's output, normalized, and its exit status
# in FILE.
capture() {
  f=$1
  shift
  rc=0
  xrun "$@" > "$f.raw" 2>&1 || rc=$?
  normalize < "$f.raw" > "$f"
  rm -f "$f.raw"
  echo "exit $rc" >> "$f"
}

# sieve_run LIB SIEVE MESSAGE: the Sieve filter's decisions and errors,
# from its filter debug output (in test mode Sieve prints its actions only
# there).
sieve_run() {
  xrun "$1" "$exim" -C "$conf" -d-all+filter -bf "$2" < "$3" 2>&1 |
    sed -n -e 's/^[^a-zA-Z]*//' \
      -e '/^if \(true\|false\)/p' -e '/^redirect /p' -e '/[Ee]rror/p' \
      -e '/^regex /p' -e '/^key /p'
}

# suite LABEL LIB: every case on LIB, one output file per id under
# $run/out/LABEL.
suite() {
  out=$run/out/$1
  rm -rf "$out"
  mkdir -p "$out/expand" "$out/sieve" "$out/sieve-big" "$out/filter"
  cases "$here/expand.txt" | sed "s|@WORK@|$run|g" > "$run/expand.cases"
  while IFS=$tab read -r id expr <&3; do
    capture "$out/expand/$id" "$2" "$exim" -C "$conf" -be "$expr" < /dev/null
  done 3< "$run/expand.cases"

  capture "$out/smtp" "$2" "$exim" -C "$conf" -bh 192.0.2.1 < "$run/session"

  cases "$here/sieve.txt" > "$run/sieve.cases"
  while IFS=$tab read -r id test <&3; do
    printf '# Sieve filter\nrequire ["body"];\nif %s { redirect "yes@result.example"; } else { redirect "no@result.example"; }\n' \
      "$test" > "$run/sieve.$id"
    sieve_run "$2" "$run/sieve.$id" "$here/message.eml" > "$out/sieve/$id"
    sieve_run "$2" "$run/sieve.$id" "$run/big.eml" > "$out/sieve-big/$id"
  done 3< "$run/sieve.cases"

  cases "$here/filter.txt" > "$run/filter.cases"
  while IFS=$tab read -r id filter <&3; do
    printf '# Exim filter\n%s\n' "$filter" > "$run/filter.$id"
    capture "$out/filter/$id" "$2" "$exim" -C "$conf" -bf "$run/filter.$id" \
      < "$here/message.eml"
  done 3< "$run/filter.cases"
}

echo "== the script on the system libpcre2-8"
suite system ""
# A few known answers, so that a script that stopped exercising exim (a
# configuration error, say) cannot pass by printing the same error twice.
sys=$run/out/system
check() {
  grep -qF -- "$2" "$sys/$1" ||
    { echo "system run: $1 lacks '$2':"; cat "$sys/$1"; exit 1; }
}
check expand/match-basic '[abc][b]'
check expand/sg-captures '23.10.2026'
check expand/match-domain-list 'yes'
check expand/lookup-wild-capture '[mailhost]'
check smtp 'regex subject: SPAM / Cheap / watches'
check smtp 'mime_regex in text/plain: 4711'
check sieve/body-contains 'if true'
check sieve/body-contains-none 'if false'
check sieve-big/body-contains 'if true'
check filter/filter-subject-captures 'Save message to: /tmp/SPAM-Cheap-watches-12345'

echo "== the script on cg-pcre2"
suite cg-pcre2 "$CG_PCRE2_LIB"

# Every output that differs is a failing id.
n=0 nd=0
for f in $(cd "$sys" && find . -type f | sed 's|^\./||' | sort); do
  n=$((n + 1))
  if ! cmp -s "$sys/$f" "$run/out/cg-pcre2/$f"; then
    nd=$((nd + 1))
    id=$(echo "$f" | sed 's|/|:|')
    echo "not ok $id"
    diff -u "$sys/$f" "$run/out/cg-pcre2/$f" | sed -n '3,40s/^/  /p' || true
    echo "$id" >> "$CG_PCRE2_FAILURES"
  fi
done
[ "$n" -ge 100 ] || { echo "only $n cases ran"; exit 1; }
echo "exim: $n cases, $nd differ between the system libpcre2-8 and cg-pcre2"
