#!/bin/sh
# ci/consumers.sh [name...]: the consumer harness (design 8,
# tests/consumers/README.md). Builds cg-pcre2's libraries (libpcre2-8.so.0,
# libpcre2-posix.so.3, ...), checks that libpcre2-8 reports cg-pcre2's
# version, then runs tests/consumers/<name>/run.sh for
# each name and prints `PASS|FAIL|SKIP <name>` lines and a summary. With no
# names it runs $CONSUMER (the consumers check sets it per instance), or
# else every tests/consumers/*/run.sh. Exit 1 if any consumer failed.
#
# Per consumer, the harness installs the Wolfi packages its `packages` file
# lists (apk, when missing), runs run.sh in a fresh work directory, and
# then requires:
#
#   - exit 0 (77 is SKIP, with run.sh's last `SKIP ...` line as reason);
#   - proof that cg-pcre2 was loaded: run.sh called `$CG_PCRE2_HARNESS loaded`;
#   - every test id run.sh appended to $CG_PCRE2_FAILURES is listed in the
#     consumer's expected-failures.txt. A listed id that passed prints a
#     NOTICE (remove its line), except a pinned one: an id with a `>`
#     (ID:SYSTEM>CG-PCRE2, the two libraries' answers, #1416) that does
#     not appear fails the consumer.
#
# run.sh gets, in its environment:
#
#   CG_PCRE2_LIB       directory holding only cg-pcre2's libpcre2-*.so*
#   CG_PCRE2_ROOT      the repository root
#   CG_PCRE2_WORK      the consumer's empty scratch directory (also the cwd)
#   CG_PCRE2_FAILURES  the file to append failing test ids to, one per line
#   CG_PCRE2_CACHE     the download cache, kept across runs
#   CG_PCRE2_HARNESS   this script, for its helper subcommands:
#
#   ci/consumers.sh fetch URL SHA256 [FILE]
#       Download URL into $CG_PCRE2_CACHE/FILE (default: the URL's last path
#       segment) unless a file with that SHA-256 is already there, verify
#       the SHA-256, print the path. A mismatch fails and keeps no file.
#   ci/consumers.sh loaded [--lib SONAME]... PROGRAM [ARG...]
#       Run PROGRAM with LD_DEBUG=libs and LD_LIBRARY_PATH=$CG_PCRE2_LIB
#       (its exit status is ignored) and pass only if the dynamic loader
#       initialized each SONAME (default libpcre2-8.so.0; the POSIX
#       wrapper is libpcre2-posix.so.3) from $CG_PCRE2_LIB and from nowhere
#       else.
#
# Linux (glibc) only; runs by hand (`make consumers NAME=<name>`) and in
# the on-request consumers check. Needs cargo, cc,
# curl and, to install missing packages, apk as root.
set -eu

die() { echo "consumers: $*" >&2; exit 1; }

sha256_of() { sha256sum "$1" | cut -d' ' -f1; }

# ---------------------------------------------------------------- helpers
fetch() {
  [ $# -ge 2 ] && [ $# -le 3 ] || die "usage: $0 fetch URL SHA256 [FILE]"
  url=$1 want=$2
  file=${3:-${url##*/}}
  : "${CG_PCRE2_CACHE:?fetch runs under ci/consumers.sh}"
  case $want in
    *[!0-9a-f]*) die "fetch: '$want' is not a lowercase hex SHA-256" ;;
  esac
  [ ${#want} = 64 ] || die "fetch: '$want' is not a SHA-256"
  case $file in
    "" | . | .. | */*) die "fetch: bad file name '$file'" ;;
  esac
  mkdir -p "$CG_PCRE2_CACHE"
  dest=$CG_PCRE2_CACHE/$file
  if [ -f "$dest" ] && [ "$(sha256_of "$dest")" = "$want" ]; then
    echo "fetch: $file (cached, SHA-256 ok)" >&2
    echo "$dest"
    return 0
  fi
  rm -f "$dest" "$dest.part"
  echo "fetch: $url" >&2
  curl -sSfL --retry 3 -o "$dest.part" "$url" || {
    rm -f "$dest.part"
    die "fetch: download of $url failed"
  }
  got=$(sha256_of "$dest.part")
  if [ "$got" != "$want" ]; then
    rm -f "$dest.part"
    die "fetch: SHA-256 mismatch for $url: got $got, want $want"
  fi
  mv "$dest.part" "$dest"
  echo "$dest"
}

loaded() {
  libs=
  while [ $# -gt 0 ]; do
    case $1 in
      --lib) [ $# -ge 2 ] || die "usage: $0 loaded [--lib SONAME]... PROGRAM [ARG...]"
        libs="$libs $2"; shift 2 ;;
      --lib=*) libs="$libs ${1#--lib=}"; shift ;;
      *) break ;;
    esac
  done
  [ $# -ge 1 ] || die "usage: $0 loaded [--lib SONAME]... PROGRAM [ARG...]"
  : "${CG_PCRE2_LIB:?loaded runs under ci/consumers.sh}"
  : "${CG_PCRE2_WORK:?loaded runs under ci/consumers.sh}"
  libs=${libs:-libpcre2-8.so.0}
  for l in $libs; do
    case $l in
      *[!a-z0-9.-]* | *..*) die "loaded: bad library name '$l'" ;;
      libpcre2-*.so.[0-9]*) ;;
      *) die "loaded: '$l' is not a libpcre2-*.so.N soname" ;;
    esac
  done
  ld=$(mktemp -d)
  # LD_DEBUG_OUTPUT writes one file per process, so child processes count
  # too and the program's own stderr stays clean.
  LD_DEBUG=libs LD_DEBUG_OUTPUT=$ld/ld LD_LIBRARY_PATH=$CG_PCRE2_LIB \
    "$@" > /dev/null 2>&1 < /dev/null || true
  all=$(cat "$ld"/ld.* 2>/dev/null | sed -n 's/.*calling init: //p' | sort -u)
  rm -rf "$ld"
  proof=
  for l in $libs; do
    # Any file of the library counts (libpcre2-8.so.0, a dlopen of
    # libpcre2-8.so or of the real file name), wherever it came from.
    stem=${l%%.so.*}.so
    inits=
    for i in $all; do
      case ${i##*/} in
        "$stem" | "$stem".*) inits="$inits $i" ;;
      esac
    done
    [ -n "$inits" ] || die "loaded: $1 did not load $l"
    for i in $inits; do
      case $i in
        "$CG_PCRE2_LIB"/*) ;;
        *) die "loaded: $1 loaded $i, not cg-pcre2's $l from $CG_PCRE2_LIB" ;;
      esac
    done
    proof="$proof$inits"
  done
  echo "cg-pcre2 loaded: $1:$proof" | tee -a "$CG_PCRE2_WORK/.cg-pcre2-loaded"
}

case ${1:-} in
  fetch) shift; fetch "$@"; exit 0 ;;
  loaded) shift; loaded "$@"; exit 0 ;;
  -h | --help) sed -n '2,/^set -eu/p' "$0" | sed '$d; s/^# \{0,1\}//'; exit 0 ;;
esac

# ------------------------------------------------------------------ setup
root=$(pwd)
[ -d "$root/tests/consumers" ] || die "run from the repository root"
consumers=$root/tests/consumers
work=$root/target/consumers
harness=$root/ci/consumers.sh

# The five MVP consumers land with their own issues; until then their
# instance of the consumers check prints SKIP.
planned() {
  case $1 in
    grep) echo 43 ;;
    git) echo 44 ;;
    glib) echo 45 ;;
    nginx) echo 46 ;;
    php) echo 47 ;;
    *) return 1 ;;
  esac
}

if [ $# = 0 ]; then
  if [ -n "${CONSUMER:-}" ]; then
    set -- "$CONSUMER"
  else
    for r in "$consumers"/*/run.sh; do
      [ -f "$r" ] || continue
      d=${r%/run.sh}
      set -- "$@" "${d##*/}"
    done
  fi
fi
[ $# -gt 0 ] || die "no consumers to run"
for n in "$@"; do
  case $n in
    fetch | loaded | "" | *[!a-z0-9-]*) die "bad consumer name '$n'" ;;
  esac
done

# Install Wolfi packages that are not installed yet. In CI the check's
# environment carries the common ones; a consumer's `packages` file names
# the rest.
need_packages() {
  missing=
  for p in "$@"; do
    apk info -e "$p" > /dev/null 2>&1 || missing="$missing $p"
  done
  [ -n "$missing" ] || return 0
  if ! command -v apk > /dev/null 2>&1 || [ "$(id -u)" != 0 ]; then
    die "missing packages:$missing (and no apk as root to install them)"
  fi
  echo "apk add$missing"
  # shellcheck disable=SC2086 # one word per package
  apk add --no-cache $missing > /dev/null && return 0
  # A check's guest is built from a package list, and its repositories
  # file may name a host it cannot reach. Wolfi's own repository is the
  # one wolfi-keys trusts.
  wolfi=https://packages.wolfi.dev/os
  echo "apk add failed with repositories [$(paste -sd ' ' /etc/apk/repositories 2>/dev/null || true)]; retrying from $wolfi only"
  # shellcheck disable=SC2086 # one word per package
  apk add --no-cache --repositories-file /dev/null --repository "$wolfi" $missing > /dev/null
}

# The words of a list file, without `#` comments.
list_words() { awk '{ sub(/#.*/, ""); for (i = 1; i <= NF; i++) print $i }' "$1"; }

if ! command -v curl > /dev/null 2>&1; then
  need_packages curl
fi

# ------------------------------------------------------------------ build
# CG_PCRE2_CARGO_FEATURES (e.g. cg-pcre2-capi/hardened, design 7) builds the
# library with those Cargo features.
cargo build --locked --release -p cg-pcre2-capi ${CG_PCRE2_CARGO_FEATURES:+--features "$CG_PCRE2_CARGO_FEATURES"}
sh scripts/link-so.sh release
rm -rf "${work:?}/lib" "$work/version"
mkdir -p "$work/lib" "$work/cache"
# Every library cg-pcre2 builds (libpcre2-8, libpcre2-posix, and later the
# 16- and 32-bit ones), so a consumer of any of them needs no change here.
cp -P "$(sh scripts/target-dir.sh)"/release/libpcre2-*.so* "$work/lib/"
swapped=
for f in "$work"/lib/*; do swapped="$swapped ${f##*/}"; done
echo "swap directory:$swapped"
lib=$work/lib

# pcre2_config(PCRE2_CONFIG_VERSION) names cg-pcre2 (design 3.2).
cat > "$work/version.c" <<'EOF'
#define PCRE2_CODE_UNIT_WIDTH 8
#include <stdio.h>
#include <pcre2.h>
int main(void) {
  char v[256];
  int n = pcre2_config(PCRE2_CONFIG_VERSION, NULL);
  if (n <= 0 || n > (int)sizeof v) return 1;
  if (pcre2_config(PCRE2_CONFIG_VERSION, v) != n) return 1;
  puts(v);
  return 0;
}
EOF
cc -std=c99 -I"$root/include" -o "$work/version" "$work/version.c" -L"$lib" -lpcre2-8
version=$(LD_LIBRARY_PATH=$lib "$work/version")
echo "libpcre2-8.so.0 version: $version"
case $version in
  *"(cg)"*) ;;
  *) die "$lib/libpcre2-8.so.0 does not report cg-pcre2's version" ;;
esac

# ------------------------------------------------------------------- run
pass=0 fail=0 skip=0
results=
result() {
  echo "$1 $2${3:+: $3}"
  results="$results$1 $2${3:+: $3}
"
  case $1 in
    PASS) pass=$((pass + 1)) ;;
    FAIL) fail=$((fail + 1)) ;;
    SKIP) skip=$((skip + 1)) ;;
  esac
}

for name in "$@"; do
  dir=$consumers/$name
  echo "== consumer $name"
  if [ ! -f "$dir/run.sh" ]; then
    if issue=$(planned "$name"); then
      result SKIP "$name" "tests/consumers/$name/run.sh lands with #$issue"
    else
      result FAIL "$name" "no tests/consumers/$name/run.sh"
    fi
    continue
  fi
  out=$work/$name
  rm -rf "$out"
  mkdir -p "$out"
  if [ -f "$dir/packages" ]; then
    # shellcheck disable=SC2046 # one word per package
    need_packages $(list_words "$dir/packages") ||
      { result FAIL "$name" "could not install its packages"; continue; }
  fi
  : > "$out/failures"
  # The subshell records run.sh's exit status, which the pipe into tee
  # would lose.
  (
    cd "$out" || exit 1
    rc=0
    CG_PCRE2_LIB=$lib CG_PCRE2_ROOT=$root CG_PCRE2_WORK=$out \
      CG_PCRE2_FAILURES=$out/failures CG_PCRE2_CACHE=$work/cache \
      CG_PCRE2_HARNESS=$harness sh "$dir/run.sh" < /dev/null 2>&1 || rc=$?
    echo "$rc" > "$out/.status"
  ) | tee "$out/log"
  rc=$(cat "$out/.status" 2>/dev/null || echo 1)
  if [ "$rc" = 77 ]; then
    reason=$(sed -n 's/^SKIP //p' "$out/log" | tail -n 1)
    result SKIP "$name" "${reason:-run.sh exited 77}"
    continue
  fi
  if [ "$rc" != 0 ]; then
    result FAIL "$name" "run.sh exited $rc (log: target/consumers/$name/log)"
    continue
  fi
  if [ ! -s "$out/.cg-pcre2-loaded" ]; then
    result FAIL "$name" "run.sh did not prove cg-pcre2 was loaded ($harness loaded)"
    continue
  fi
  # The compare against expected-failures.txt (ci/consumers-compare.sh):
  # its NOTICE lines, then its PASS or FAIL verdict line.
  verdict=$(sh "$root/ci/consumers-compare.sh" "$name" "$out/failures" "$dir/expected-failures.txt") || true
  printf '%s\n' "$verdict" | sed '$d' | sed '/^$/d'
  last=$(printf '%s\n' "$verdict" | tail -n 1)
  case $last in
    "PASS "*) result PASS "$name" "${last#PASS }" ;;
    "FAIL "*) result FAIL "$name" "${last#FAIL }" ;;
    *) result FAIL "$name" "ci/consumers-compare.sh gave no verdict" ;;
  esac
done

echo "== summary"
printf '%s' "$results"
echo "consumers: $pass passed, $fail failed, $skip skipped"
[ "$fail" = 0 ]
