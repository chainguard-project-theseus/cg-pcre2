#!/bin/sh
# ci/corpora.sh [--with-suricata] [--check]: the pattern corpora for
# differential testing (design 8, tests/corpora/README.md, architecture.md
# 4.2).
#
# For each source in tests/corpora/sources.txt, fetch its files into
# $CG_PCRE2_CORPORA/cache (ci/consumers.sh fetch: a cached file is used only
# while its SHA-256 matches the pin; a mismatch fails and keeps no file),
# run its extractor (tests/corpora/<extractor> WORK FILE...), and write, in
# pcre2test input format:
#
#   $CG_PCRE2_CORPORA/testinput-<source>          the patterns libpcre2
#                                              compiles, each followed by
#                                              generated subject lines
#   $CG_PCRE2_CORPORA/testinput-<source>-errors   the patterns it refuses
#
# CG_PCRE2_CORPORA defaults to target/corpora. The output depends only on the
# pinned sources: two runs write the same bytes, and a warm cache needs no
# network. Suricata ET Open is written only with --with-suricata, until its
# licence question (architecture.md 6, Q12) is answered.
#
# Which patterns libpcre2 refuses is what upstream's pcre2test says: the
# 10.49 release's pcre2test.c, built unpatched (with
# tests/upstream/config.h) against Wolfi's pcre2-dev and
# /usr/lib/libpcre2-8.so.0.
#
# --check first runs the negative self-tests (a source whose SHA-256 does
# not match fails and keeps no file; an extractor that emits a line
# pcre2test refuses fails; the check fails on such a line), then writes the
# files and runs that pcre2test over each: a refused line ("** "), a
# testinput pattern that does not compile, an -errors pattern that does,
# or a run that stops early fails.
#
# Test hooks: CG_PCRE2_CORPORA_SOURCES replaces tests/corpora/sources.txt (an
# extractor named with a "/" is a path), CG_PCRE2_CORPORA_PCRE2TEST names an
# already built pcre2test.
#
# Linux only; runs by hand (`make run CMD='sh ci/corpora.sh'`).
# Needs cc, Wolfi's pcre2-dev, a POSIX awk, tar and, for a cold cache, curl.
set -eu

die() { echo "corpora: $*" >&2; exit 1; }
usage() { echo "usage: $0 [--with-suricata] [--check]" >&2; exit 2; }

with_suricata=no
check=no
for a in "$@"; do
  case $a in
    --with-suricata) with_suricata=yes ;;
    --check) check=yes ;;
    -h | --help) sed -n '2,/^set -eu/p' "$0" | sed '$d; s/^# \{0,1\}//'; exit 0 ;;
    *) usage ;;
  esac
done

root=$(pwd)
corpora=$root/tests/corpora
[ -f "$corpora/sources.txt" ] || die "run from the repository root"
out=${CG_PCRE2_CORPORA:-$root/target/corpora}
case $out in /*) ;; *) out=$root/$out ;; esac
sources=${CG_PCRE2_CORPORA_SOURCES:-$corpora/sources.txt}
cache=$out/cache
export LC_ALL=C
unset LD_LIBRARY_PATH
start=$(date +%s)

mkdir -p "$cache"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

sha256_of() { sha256sum "$1" | cut -d' ' -f1; }

# curl downloads a file that is not cached yet. The dev image has none, so
# install it then if we can.
need_curl() {
  if ! command -v curl > /dev/null 2>&1 && command -v apk > /dev/null 2>&1 &&
    [ "$(id -u)" = 0 ]; then
    apk add --no-cache curl > /dev/null 2>&1 || echo "corpora: could not install curl" >&2
  fi
}

# fetch URL SHA256 FILE: the verified cache path (ci/consumers.sh fetch).
fetch() {
  if [ ! -f "$cache/$3" ] || [ "$(sha256_of "$cache/$3")" != "$2" ]; then
    need_curl
  fi
  CG_PCRE2_CACHE=$cache sh "$root/ci/consumers.sh" fetch "$1" "$2" "$3"
}

# --------------------------------------------------------------- pcre2test
# The 10.49 release tarball (tests/upstream/README.md "Provenance").
pcre2_url=https://github.com/PCRE2Project/pcre2/releases/download/pcre2-10.49/pcre2-10.49.tar.bz2
pcre2_sha=53c156e1ba416a20da8e65395daa132da0d80e76910424caca3fcdae7831d384

if [ -n "${CG_PCRE2_CORPORA_PCRE2TEST:-}" ]; then
  pcre2test=$CG_PCRE2_CORPORA_PCRE2TEST
else
  tarball=$(fetch "$pcre2_url" "$pcre2_sha" pcre2-10.49.tar.bz2)
  tar -xjf "$tarball" -C "$tmp" pcre2-10.49/src
  psrc=$tmp/pcre2-10.49/src
  # pcre2.h is the system's (Wolfi pcre2-dev 10.49): the tarball has only
  # pcre2.h.generic.
  cc -std=gnu99 -O1 -DHAVE_CONFIG_H -I"$root/tests/upstream" -I"$psrc" \
    -o "$tmp/pcre2test" "$psrc/pcre2test.c" -L/usr/lib -lpcre2-8 -lpcre2-posix
  pcre2test=$tmp/pcre2test
fi
version=$("$pcre2test" -C 2>&1 | sed -n 1p) || true
case $version in
  *"(cg)"*) die "pcre2test loaded cg-pcre2's library, not Wolfi's: $version" ;;
  *"version 10.49 "*) echo "pcre2test -C: $version" ;;
  *) die "pcre2test does not report libpcre2 10.49: $version" ;;
esac

# run_pcre2test IN OUT: pcre2test -q over IN into OUT; returns non-zero,
# with pcre2test's stderr shown, if pcre2test fails.
run_pcre2test() {
  rc=0
  timeout 3600 "$pcre2test" -q "$1" "$2" 2> "$2.stderr" || rc=$?
  [ "$rc" = 0 ] && return 0
  sed 's/^/  /' "$2.stderr" | head -20 >&2
  echo "corpora: pcre2test exited $rc on $1" >&2
  return 1
}

# check_file FILE KIND: pcre2test over FILE refuses no line, stops nowhere,
# and compiles every pattern (KIND main) or none (KIND errors).
check_file() {
  f=$1 kind=$2
  co=$tmp/check.out
  run_pcre2test "$f" "$co" || { echo "FAIL ${f##*/}: pcre2test failed"; return 1; }
  awk -f "$corpora/classify.awk" "$f" "$co" > "$co.class"
  # shellcheck disable=SC2046 # four numbers
  set -- $(sed -n 's/^total //p' "$co.class")
  np=$1 seen=$2 nref=$3 nbad=$4
  ok=yes
  grep '^bad ' "$co.class" | head -20 | sed "s|^|FAIL ${f##*/}: |"
  [ "$nbad" = 0 ] || ok=no
  if [ "$seen" != "$np" ]; then
    echo "FAIL ${f##*/}: pcre2test echoed $seen of $np patterns"
    ok=no
  fi
  if [ "$kind" = main ] && [ "$nref" != 0 ]; then
    echo "FAIL ${f##*/}: $nref patterns do not compile (first: pattern $(sed -n 's/^refused //p' "$co.class" | head -1))"
    ok=no
  fi
  if [ "$kind" = errors ] && [ "$nref" != "$np" ]; then
    echo "FAIL ${f##*/}: $((np - nref)) of $np patterns compile"
    ok=no
  fi
  if [ "$ok" = yes ]; then
    echo "PASS ${f##*/}: $np patterns, $([ "$kind" = main ] && echo "all compile" || echo "all refused"), $(wc -l < "$co" | tr -d ' ') output lines"
    return 0
  fi
  return 1
}

# ------------------------------------------------------------- self-tests
selftest() {
  st=$tmp/selftest
  mkdir -p "$st/src"
  echo "cg-pcre2 corpora self-test" > "$st/src/blob.txt"
  good=$(sha256_of "$st/src/blob.txt")
  bad=$(echo "not the blob" | sha256sum | cut -d' ' -f1)
  printf '#!/bin/sh\nprintf "bogus_modifier\\t-\\tabc\\n"\n' > "$st/bad.sh"
  fails=0

  # A SHA-256 mismatch fails the run and keeps no file.
  need_curl
  if command -v curl > /dev/null 2>&1; then
    echo "selftest file://$st/src/blob.txt $bad MIT $st/bad.sh" > "$st/sources"
    rc=0
    CG_PCRE2_CORPORA=$st/out1 CG_PCRE2_CORPORA_SOURCES=$st/sources CG_PCRE2_CORPORA_PCRE2TEST=$pcre2test \
      sh "$0" > "$st/log1" 2>&1 || rc=$?
    kept=$(find "$st/out1" -type f | wc -l | tr -d ' ')
    if [ "$rc" != 0 ] && grep -q 'SHA-256 mismatch' "$st/log1" && [ "$kept" = 0 ]; then
      echo "PASS selftest-sha256: a mismatching source fails and keeps no file"
    else
      echo "FAIL selftest-sha256: exit $rc, $kept files kept"
      sed 's/^/  /' "$st/log1"
      fails=$((fails + 1))
    fi
  else
    echo "SKIP selftest-sha256: no curl to fetch the file:// source"
  fi

  # An extractor that emits a line pcre2test refuses fails the run (so
  # --check too, which writes the files first), and leaves no testinput for
  # its source.
  echo "selftest file://$st/src/blob.txt $good MIT $st/bad.sh" > "$st/sources"
  rc=0
  CG_PCRE2_CORPORA=$st/out2 CG_PCRE2_CORPORA_SOURCES=$st/sources CG_PCRE2_CORPORA_PCRE2TEST=$pcre2test \
    sh "$0" > "$st/log2" 2>&1 || rc=$?
  if [ "$rc" != 0 ] && grep -q "Unrecognized modifier .* \"bogus_modifier\"" "$st/log2" &&
    [ ! -e "$st/out2/testinput-selftest" ]; then
    echo "PASS selftest-extractor: a refused record fails the run"
  elif ! command -v curl > /dev/null 2>&1 && grep -q 'download of file:' "$st/log2"; then
    echo "SKIP selftest-extractor: no curl to fetch the file:// source"
  else
    echo "FAIL selftest-extractor: exit $rc"
    sed 's/^/  /' "$st/log2"
    fails=$((fails + 1))
  fi

  # The check fails on a file with a line pcre2test refuses.
  printf '/abc/bogus_modifier\n    abc\n\n/def/\n    def\n' > "$st/crafted"
  if (check_file "$st/crafted" main) > "$st/log3" 2>&1; then
    echo "FAIL selftest-check: a refused pattern line passed the check"
    sed 's/^/  /' "$st/log3"
    fails=$((fails + 1))
  else
    echo "PASS selftest-check: a refused pattern line fails the check"
  fi
  [ "$fails" = 0 ] || die "$fails self-tests failed"
}

[ "$check" = no ] || selftest

# ---------------------------------------------------------------- sources
# build_source NAME: fetch, extract and write testinput-NAME(-errors).
build_source() {
  name=$1
  t0=$(date +%s)
  rm -f "$out/testinput-$name" "$out/testinput-$name-errors"
  awk -v n="$name" '!/^#/ && NF && $1 == n' "$sources" > "$tmp/$name.lines"
  ext='' lic='' files=''
  set --
  while read -r n url sha l e extra; do
    [ -n "$e" ] && [ -z "$extra" ] || die "$sources: a $name line does not have 5 columns"
    [ -z "$ext" ] || [ "$e" = "$ext" ] || die "$sources: $name names two extractors"
    ext=$e
    case " $lic " in *" $l "*) ;; *) lic=${lic:+$lic }$l ;; esac
    file=$name--${url##*/}
    case " $files " in *" $file "*) die "$sources: $name has two files named ${url##*/}" ;; esac
    files="$files $file"
    path=$(fetch "$url" "$sha" "$file")
    set -- "$@" "$path"
  done < "$tmp/$name.lines"
  case $ext in */*) script=$ext ;; *) script=$corpora/$ext ;; esac
  [ -f "$script" ] || die "$name: no extractor $script"

  work=$tmp/$name.work
  rm -rf "$work"
  mkdir -p "$work"
  sh "$script" "$work" "$@" > "$tmp/$name.records" || die "$name: extractor $ext failed"
  rm -rf "$work"

  # Which patterns libpcre2 refuses: pcre2test over the patterns alone.
  awk -v mode=probe -f "$corpora/generate.awk" "$tmp/$name.records" \
    > "$tmp/$name.probe" 2> "$tmp/$name.probe.log" ||
    { cat "$tmp/$name.probe.log" >&2; die "$name: bad extractor output"; }
  run_pcre2test "$tmp/$name.probe" "$tmp/$name.probe.out" || die "$name: pcre2test failed"
  awk -f "$corpora/classify.awk" "$tmp/$name.probe" "$tmp/$name.probe.out" > "$tmp/$name.class"
  if grep -q '^bad ' "$tmp/$name.class"; then
    grep '^bad ' "$tmp/$name.class" | head -20 | sed "s/^/  $name: /" >&2
    die "$name: pcre2test refused lines of the extractor's output"
  fi
  # shellcheck disable=SC2046 # four numbers
  set -- $(sed -n 's/^total //p' "$tmp/$name.class")
  [ "$1" = "$2" ] || die "$name: pcre2test echoed $2 of $1 patterns"
  sed -n 's/^refused //p' "$tmp/$name.class" > "$tmp/$name.refused"

  awk -v mode=full -v name="$name" -v licence="$lic" \
    -v refused="$tmp/$name.refused" -v http="$corpora/subjects-http.txt" \
    -v main="$tmp/testinput-$name" -v errors="$tmp/testinput-$name-errors" \
    -f "$corpora/generate.awk" "$tmp/$name.records" 2> "$tmp/$name.log" ||
    { cat "$tmp/$name.log" >&2; die "$name: generate.awk failed"; }
  mv "$tmp/testinput-$name" "$tmp/testinput-$name-errors" "$out/"
  echo "corpora: $name: $(sed 's/^generate.awk: //' "$tmp/$name.log") ($(($(date +%s) - t0)) s)"
  written="$written $name"
}

names=$(awk '!/^#/ && NF && !($1 in s) { s[$1] = 1; print $1 }' "$sources")
written=
for name in $names; do
  case $name in *[!a-z0-9-]*) die "$sources: bad source name '$name'" ;; esac
  if [ "$name" = suricata ] && [ "$with_suricata" = no ]; then
    rm -f "$out/testinput-suricata" "$out/testinput-suricata-errors"
    echo "SKIP suricata: ET Open stays local until its licence question is answered (--with-suricata; tests/corpora/README.md)"
    continue
  fi
  build_source "$name"
done
echo "corpora: wrote$(for n in $written; do printf ' testinput-%s(-errors)' "$n"; done) in $out"

# ------------------------------------------------------------------ check
if [ "$check" = yes ]; then
  bad=0
  for name in $written; do
    check_file "$out/testinput-$name" main || bad=$((bad + 1))
    check_file "$out/testinput-$name-errors" errors || bad=$((bad + 1))
  done
  [ "$bad" = 0 ] || die "$bad files failed the check"
fi
echo "corpora: done in $(($(date +%s) - start)) s"
