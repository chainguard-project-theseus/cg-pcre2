#!/bin/sh
# tests/consumers/selftest/run.sh: the harness's own test (README.md).
# Wolfi's prebuilt GNU grep, linked against the real libpcre2-8, runs `-P`
# patterns on cg-pcre2's library; then the harness helpers are checked,
# including that they refuse what they must.
set -eu
grep=/usr/bin/grep
readelf -d "$grep" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  { echo "SKIP $grep is not linked against libpcre2-8"; exit 77; }

failed() {
  echo "not ok $1: $2"
  echo "$1" >> "$CG_PCRE2_FAILURES"
}

# t ID LOCALE INPUT WANT_STATUS WANT_OUTPUT GREP_ARG...: run grep on INPUT
# (printf %b escapes) and compare its exit status and output (stdout and
# stderr).
t() {
  id=$1 loc=$2 input=$3 want_rc=$4 want=$5
  shift 5
  rc=0
  out=$(printf '%b' "$input" |
    LC_ALL=$loc LD_LIBRARY_PATH=$CG_PCRE2_LIB "$grep" "$@" 2>&1) || rc=$?
  if [ "$rc" = "$want_rc" ] && [ "$out" = "$want" ]; then
    echo "ok $id"
  else
    failed "$id" "grep $* exited $rc with '$out', want $want_rc with '$want'"
  fi
}

# The proof the harness requires: grep initialized cg-pcre2's library.
sh "$CG_PCRE2_HARNESS" loaded "$grep" -P x /dev/null

t dot C 'abc\nxyz\n' 0 xyz -P 'x.z'
t no-match C 'abc\n' 1 '' -P 'x.z'
t digits-anchors C '555-1234\n55-1234\n' 0 555-1234 -P '^\d{3}-\d{4}$'
t word-boundary C 'a foo b\nfoobar\n' 0 'a foo b' -P '\bfoo\b'
t inline-caseless C 'hello\nworld\n' 0 hello -P '(?i)HELLO'
t posix-class-only-matching C 'a12b34\n' 0 '12
34' -o -P '[[:digit:]]+'
t alternation-count C 'cat\ndog\nbird\n' 0 2 -c -P 'cat|dog'
t match-line C 'aaa\naab\n' 0 aaa -x -P 'a+'
t invert C 'a1\nb\n' 0 b -v -P '\d'
t utf8-property C.UTF-8 'αβγ abc\n' 0 'αβγ' -o -P '\p{Greek}+'
t utf8-caseless C.UTF-8 'CAFÉ\n' 0 'CAFÉ' -i -P 'café'
t compile-error C 'a\n' 2 "$grep: missing closing parenthesis" -P '('
# grep -w wraps the pattern in lookarounds.
t match-word C 'foo bar\nfoobar\n' 0 'foo bar' -w -P 'foo'
t lookahead C 'ab\nac\n' 0 a -o -P 'a(?=b)'
t backref C 'aab\nabc\n' 0 aab -P '(\w)\1'

# The helpers, against a scratch cache so the real one is untouched.
neg=$CG_PCRE2_WORK/neg
mkdir -p "$neg/cache"
printf 'cg-pcre2 selftest\n' > "$neg/blob"
sum=$(sha256sum "$neg/blob" | cut -d' ' -f1)
bad=0000000000000000000000000000000000000000000000000000000000000000
got=$(CG_PCRE2_CACHE=$neg/cache sh "$CG_PCRE2_HARNESS" fetch "file://$neg/blob" "$sum" ok)
if [ "$got" = "$neg/cache/ok" ] && cmp -s "$neg/blob" "$got"; then
  echo "ok fetch"
else
  failed fetch "fetch printed '$got'"
fi
if CG_PCRE2_CACHE=$neg/cache sh "$CG_PCRE2_HARNESS" fetch "file://$neg/blob" "$bad" wrong; then
  failed fetch-bad-sha "fetch accepted a wrong SHA-256"
elif [ -e "$neg/cache/wrong" ] || [ -e "$neg/cache/wrong.part" ]; then
  failed fetch-bad-sha "fetch kept a file with a wrong SHA-256"
else
  echo "ok fetch-bad-sha"
fi
# A cached file whose content changed is fetched again, not trusted.
printf 'tampered\n' > "$neg/cache/ok"
if CG_PCRE2_CACHE=$neg/cache sh "$CG_PCRE2_HARNESS" fetch "file://$neg/blob" "$sum" ok > /dev/null &&
  cmp -s "$neg/blob" "$neg/cache/ok"; then
  echo "ok fetch-recheck-cache"
else
  failed fetch-recheck-cache "fetch trusted a tampered cached file"
fi
# `loaded` refuses a program without libpcre2-8, and one that got the
# system libpcre2-8 instead of cg-pcre2's. The program is built here:
# /bin/true is coreutils once another consumer's packages installed it,
# and that links libselinux, which loads libpcre2-8.
printf 'int main(void) { return 0; }\n' > "$neg/nopcre.c"
cc -o "$neg/nopcre" "$neg/nopcre.c"
if CG_PCRE2_WORK=$neg sh "$CG_PCRE2_HARNESS" loaded "$neg/nopcre"; then
  failed loaded-none "loaded accepted a program without libpcre2-8"
else
  echo "ok loaded-none"
fi
mkdir -p "$neg/empty"
if [ -e /usr/lib/libpcre2-8.so.0 ]; then
  if CG_PCRE2_WORK=$neg CG_PCRE2_LIB=$neg/empty sh "$CG_PCRE2_HARNESS" loaded "$grep" -P x /dev/null; then
    failed loaded-system "loaded accepted the system libpcre2-8"
  else
    echo "ok loaded-system"
  fi
else
  echo "SKIP loaded-system: no /usr/lib/libpcre2-8.so.0"
fi
