#!/bin/sh
# bench/consumers/libselinux.sh: Wolfi's libselinux utilities (the
# libselinux package) labeling paths with the reference policy's
# file_contexts (tests/consumers/libselinux's file-contexts.awk). Three
# cases:
#
#   lookup-text  one selabel_open, then a selabel_lookup with its file
#                type for every path of a generated tree, as setfiles
#                and restorecon -R do (libselinux/lookup.c, linked
#                against Wolfi's libselinux), from the text
#                file_contexts: each regex compiled on first use, then
#                matched per path
#   lookup-bin   the same from a file_contexts.bin that
#                sefcontext_compile wrote on the same library, which
#                libselinux decodes (its version string matches)
#   open-bin     one matchpathcon process per path, as restorecon in a
#                package script runs: each open decodes every regex
#
# setfiles itself is in policycoreutils, which Wolfi's public package
# index does not carry, so lookup.c makes the calls setfiles makes.
#
# Run by run.sh (README.md); lib.sh does the measuring.
set -eu
# shellcheck source=bench/consumers/lib.sh
. "$(dirname "$0")/lib.sh"

refpolicy=2.20260922
refpolicy_sha256=9dc3a67226219299cd036b3fe3a5148d08af0fc8af784c7f3e490957264b26b6
tree_paths=150000
open_paths=100

matchpathcon=/usr/bin/matchpathcon
compile=/usr/bin/sefcontext_compile
readelf -d /usr/lib/libselinux.so.1 | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  die "libselinux: libselinux.so.1 is not linked against libpcre2-8.so.0"

# Not w: lib.sh's measure sets w.
sel=$CB_WORK/libselinux
mkdir -p "$sel"
cd "$sel"

# The file_contexts, as the correctness harness makes it.
if [ ! -f text/file_contexts ]; then
  policy=$(fetch "https://github.com/SELinuxProject/refpolicy/releases/download/RELEASE_2_${refpolicy#2.}/refpolicy-$refpolicy.tar.bz2" \
    "$refpolicy_sha256")
  rm -rf refpolicy text
  tar -xjf "$policy" refpolicy/policy/modules
  mkdir text
  awk -f "$CG_PCRE2_ROOT/tests/consumers/libselinux/file-contexts.awk" \
    refpolicy/policy/modules/*/*.fc > text/file_contexts
fi
fc=$sel/text/file_contexts
echo "libselinux: file_contexts from refpolicy $refpolicy, $(wc -l < "$fc" | tr -d ' ') specs"
prove "$matchpathcon" -f "$fc" /etc/shadow

# The tree's paths, generated once, each with its type ("d PATH",
# "f PATH"): what lookup.c reads.
if [ ! -f tree.txt ]; then
  echo "libselinux: generating a tree of about $tree_paths paths"
  awk -v n="$tree_paths" -f "$CB_DIR/libselinux/genpaths.awk" "$fc" > tree.txt
fi
sort -u tree.txt > list.txt
echo "libselinux: $(wc -l < list.txt | tr -d ' ') paths"
cc -O2 -o lookup "$CB_DIR/libselinux/lookup.c" -lselinux
# open_paths of them, spread evenly over the sorted tree.
sed -n 's/^[df] //p' list.txt | sort -u > all.txt
awk -v n="$open_paths" -v t="$(wc -l < all.txt)" 'NR % int(t / n) == 1 && c++ < n' all.txt > open.txt

# A .bin from each library, read on the same one, as each would meet it.
for l in pcre2 cg-pcre2; do
  rm -rf "bin-$l"
  mkdir "bin-$l"
  cp "$fc" "bin-$l/file_contexts"
  on "$l" "$compile" -o "bin-$l/file_contexts.bin" "bin-$l/file_contexts" ||
    die "libselinux: sefcontext_compile failed on $l"
  touch "bin-$l/file_contexts.bin"
done

# Proof of the path each case takes: the shim counts pcre2_compile and
# pcre2_serialize_decode calls (want: text compiles, bin decodes only).
cc -shared -fPIC -O2 -o count.so "$CG_PCRE2_ROOT/tests/consumers/libselinux/count.c"
for l in pcre2 cg-pcre2; do
  for d in text "bin-$l"; do
    on "$l" env LD_PRELOAD="$sel/count.so" "$matchpathcon" -f "$d/file_contexts" /etc/shadow \
      > /dev/null 9> count.txt
    read -r _ c _ n < count.txt
    case $d in
      text) [ "$c" -gt 0 ] && [ "$n" = 0 ] ;;
      *) [ "$n" -gt 0 ] && [ "$c" = 0 ] ;;
    esac || die "libselinux: $d on $l: $c compiles, $n decodes"
    echo "libselinux: $d on $l: $c compiles, $n decodes"
  done
done

# own CMD...: CMD with @ replaced by the library's own .bin directory.
# shellcheck disable=SC2016 # the inner sh expands it
own='d=bin-pcre2; [ -z "${LD_LIBRARY_PATH:-}" ] || d=bin-cg-pcre2
for a; do shift; [ "$a" = @ ] && a=$d/file_contexts; set -- "$@" "$a"; done; exec "$@"'

# ok CASE: CASE exited 0 (a failure on both libraries would still match).
ok() {
  o=$CB_WORK/out/libselinux/$1
  [ "$(tail -n 1 "$o.pcre2")" = "exit 0" ] || { head -n 20 "$o.pcre2.err" >&2; die "libselinux: $1 failed"; }
}

# shellcheck disable=SC2016 # the inner sh expands it
measure libselinux lookup-text sh -c 'exec "$1" "$2" < list.txt' sh "$sel/lookup" "$fc"
ok lookup-text
measure libselinux lookup-bin sh -c "$own < list.txt" sh "$sel/lookup" @
ok lookup-bin
measure libselinux open-bin sh -c "$own < open.txt" sh xargs -n 1 "$matchpathcon" -m file -f @
ok open-bin
