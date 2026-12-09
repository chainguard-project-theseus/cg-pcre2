#!/bin/sh
# tests/consumers/libselinux/run.sh: libselinux's file_contexts regexes and
# their serialization on cg-pcre2 (README.md). libselinux is the only Wolfi
# consumer of pcre2_serialize_*: sefcontext_compile writes each regex
# precompiled into file_contexts.bin with the pcre2_config version string,
# and selabel_open decodes them only when that string matches the library
# it runs on, recompiling from the text otherwise (design 3.2, ABI-002).
#
# Builds libselinux and its utils (sefcontext_compile, selabel_lookup)
# from the release Wolfi ships with USE_PCRE2=y, makes a file_contexts
# from the reference policy's .fc files (file-contexts.awk), and looks up
# every path in paths.txt in the reference case and four more:
#
#   reference           the text file on the system libpcre2-8
#   text                1. the text file on cg-pcre2
#   system-bin-on-cg-pcre2 2. a .bin written on the system libpcre2-8, read
#                          on cg-pcre2: must recompile, not decode
#   cg-pcre2-bin-on-cg-pcre2  3. a .bin written on cg-pcre2, read on cg-pcre2: decodes
#   cg-pcre2-bin-on-system 4. a .bin written on cg-pcre2, read on the system
#                          libpcre2-8: must recompile, not decode
#
# plus a control, system-bin-on-system, which must decode (so a count of
# zero decodes above means something). count.c, preloaded, counts
# libselinux's pcre2_compile and pcre2_serialize_decode calls. Failing ids:
# <case>.contexts (a context differs from the reference, or a lookup
# failed or crashed), <case>.path (the wrong decode/recompile path),
# <case>.compile (sefcontext_compile failed).
set -eu

version=3.11
sha256=73d419c6e20e874adaa4019372cbd097eecf4d276e13f27ec5e67d35c0bd203c
refpolicy=2.20260922
refpolicy_sha256=9dc3a67226219299cd036b3fe3a5148d08af0fc8af784c7f3e490957264b26b6
here=$CG_PCRE2_ROOT/tests/consumers/libselinux
jobs=$(nproc 2> /dev/null || echo 4)

failed() {
  echo "not ok $1: $2"
  echo "$1" >> "$CG_PCRE2_FAILURES"
}

tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://github.com/SELinuxProject/selinux/releases/download/$version/libselinux-$version.tar.gz" \
  "$sha256")
tar -xzf "$tarball"
src=$CG_PCRE2_WORK/libselinux-$version

# Wolfi builds with the top-level `make` (autoconf/make), which sets the
# PCRE2 flags (USE_PCRE2=y is upstream's default), and its own CFLAGS,
# which replace upstream's -Werror ones. Only src and utils are needed.
echo "build libselinux $version and its utils (-j$jobs)"
start=$(date +%s)
make -C "$src" -j"$jobs" SUBDIRS='src utils' USE_PCRE2=y CFLAGS='-O2 -g' \
  > build.log 2>&1 || { tail -n 40 build.log; exit 1; }
echo "built in $(($(date +%s) - start))s"
sel=$src/src
# The utils reach libpcre2-8 through libselinux.so.1.
readelf -d "$sel/libselinux.so.1" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  { echo "run.sh: libselinux.so.1 is not linked against libpcre2-8.so.0" >&2; exit 1; }
cc -shared -fPIC -O2 -o count.so "$here/count.c"

# The file_contexts: every spec of the reference policy's .fc files that
# needs no m4 beyond gen_context().
policy=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://github.com/SELinuxProject/refpolicy/releases/download/RELEASE_2_${refpolicy#2.}/refpolicy-$refpolicy.tar.bz2" \
  "$refpolicy_sha256")
tar -xjf "$policy" refpolicy/policy/modules
awk -f "$here/file-contexts.awk" refpolicy/policy/modules/*/*.fc > file_contexts
nspec=$(wc -l < file_contexts | tr -d ' ')
nregex=$(cut -f 1 file_contexts | grep -c '[].*+?(){}|^$\\[]' || true)
echo "file_contexts: $nspec specs from refpolicy $refpolicy, $nregex of them regexes"
[ "$nregex" -ge 200 ] || { echo "run.sh: only $nregex regex specs" >&2; exit 1; }

# lib NAME: the LD_LIBRARY_PATH for a library (system or cg-pcre2), always
# with the libselinux just built first.
lib() {
  case $1 in
    system) echo "$sel" ;;
    cg-pcre2) echo "$CG_PCRE2_LIB:$sel" ;;
  esac
}

# The proof the harness requires: selabel_lookup initialized cg-pcre2's
# library (with the libselinux just built).
sh "$CG_PCRE2_HARNESS" loaded env "LD_LIBRARY_PATH=$(lib cg-pcre2)" \
  "$src/utils/selabel_lookup" -r -b file -f "$CG_PCRE2_WORK/file_contexts" -k /bin/bash

# compile LIB DIR: sefcontext_compile file_contexts on LIB into
# DIR/file_contexts.bin, alone in DIR so that selabel_open reads it.
compile() {
  mkdir -p "$2"
  LD_LIBRARY_PATH=$(lib "$1") "$src/utils/sefcontext_compile" \
    -o "$2/file_contexts.bin" file_contexts
}

# lookup CASE LIB SPECS: selabel_lookup every path on LIB, with SPECS (a
# file_contexts, or a directory's file_contexts.bin), into CASE.out; the
# shim's counts go to CASE.count.
lookup() {
  name=$1 l=$(lib "$2") specs=$3
  : > "$name.out"
  : > "$name.count"
  grep -v '^#' "$here/paths.txt" | while IFS="$(printf '\t')" read -r path type; do
    case $type in
      f) mode=32768 ;; d) mode=16384 ;; l) mode=40960 ;; c) mode=8192 ;;
      b) mode=24576 ;; s) mode=49152 ;; p) mode=4096 ;; *) mode=0 ;;
    esac
    rc=0
    out=$(LD_PRELOAD=$CG_PCRE2_WORK/count.so LD_LIBRARY_PATH=$l \
      "$src/utils/selabel_lookup" -r -b file -f "$specs" \
      -k "$path" -t "$mode" 2>&1 9>> "$CG_PCRE2_WORK/$name.count") || rc=$?
    printf '%s %s: %s (exit %s)\n' "$path" "$type" "$out" "$rc" >> "$name.out"
  done
  # Sums over every lookup process.
  awk '{ c += $2; d += $4 } END { print c + 0, d + 0 }' "$name.count" > "$name.sum"
  echo "  $name: $(wc -l < "$name.out" | tr -d ' ') lookups, pcre2_compile calls and" \
    "pcre2_serialize_decode calls: $(cat "$name.sum")"
}

# check CASE WANT: CASE's contexts equal the reference's, and its
# compile/decode counts show the path WANT (decode: the precompiled
# regexes were decoded and none compiled; recompile: none decoded).
check() {
  name=$1 want=$2
  if cmp -s reference.out "$name.out"; then
    echo "ok $name.contexts"
  else
    failed "$name.contexts" "contexts differ from the reference"
    diff reference.out "$name.out" | head -n 20 | sed 's/^/    /' || true
  fi
  read -r c d < "$name.sum"
  case $want in
    decode) ok=$([ "$d" -gt 0 ] && [ "$c" = 0 ] && echo y || true) ;;
    *) ok=$([ "$d" = 0 ] && [ "$c" -gt 0 ] && echo y || true) ;;
  esac
  if [ "$ok" = y ]; then
    echo "ok $name.path ($want: $c compiles, $d decodes)"
  else
    failed "$name.path" "want $want, got $c compiles and $d decodes"
  fi
}

echo "== the .bin files"
compile system bin-system || { echo "run.sh: sefcontext_compile failed on the system libpcre2-8" >&2; exit 1; }
if ! compile cg-pcre2 bin-cg-pcre2; then
  failed cg-pcre2-bin.compile "sefcontext_compile failed on cg-pcre2"
fi
for d in bin-system bin-cg-pcre2; do
  [ -f "$d/file_contexts.bin" ] || continue
  # The regex version string sefcontext_compile stored in the header:
  # its big-endian length at offset 8, the string at 12.
  n=$(od -An -tu1 -j8 -N4 "$d/file_contexts.bin" | awk '{ print (($1 * 256 + $2) * 256 + $3) * 256 + $4 }')
  v=$(dd if="$d/file_contexts.bin" bs=1 skip=12 count="$n" 2> /dev/null)
  echo "  $d/file_contexts.bin: $(wc -c < "$d/file_contexts.bin" | tr -d ' ') bytes, regex version '$v'"
done

echo "== lookups"
lookup reference system "$CG_PCRE2_WORK/file_contexts"
grep -c 'Default context' reference.out > /dev/null ||
  { head reference.out; echo "run.sh: no lookup succeeded on the system libpcre2-8" >&2; exit 1; }
echo "  reference: $(grep -c 'Default context' reference.out) paths with a context"
lookup text cg-pcre2 "$CG_PCRE2_WORK/file_contexts"
check text text
lookup system-bin-on-system system "$CG_PCRE2_WORK/bin-system/file_contexts"
check system-bin-on-system decode
lookup system-bin-on-cg-pcre2 cg-pcre2 "$CG_PCRE2_WORK/bin-system/file_contexts"
check system-bin-on-cg-pcre2 recompile
if [ -f bin-cg-pcre2/file_contexts.bin ]; then
  lookup cg-pcre2-bin-on-cg-pcre2 cg-pcre2 "$CG_PCRE2_WORK/bin-cg-pcre2/file_contexts"
  check cg-pcre2-bin-on-cg-pcre2 decode
  lookup cg-pcre2-bin-on-system system "$CG_PCRE2_WORK/bin-cg-pcre2/file_contexts"
  check cg-pcre2-bin-on-system recompile
fi
