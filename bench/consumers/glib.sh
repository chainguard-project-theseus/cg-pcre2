#!/bin/sh
# bench/consumers/glib.sh: Wolfi's GLib (glib, libglib-2.0 linked against
# libpcre2-8) running GRegex the way GLib programs do, through
# glib/bench.c, a small driver built here against Wolfi's glib-dev (Wolfi
# has no command-line program whose time GRegex dominates), on each line
# of a generated log. Cases: match
# (g_regex_match and g_match_info_next, G_REGEX_OPTIMIZE: the JIT),
# replace (g_regex_replace with back-references, GLib's default flags:
# no JIT) and split-simple (g_regex_split_simple per line, which compiles
# on every call). Run by run.sh (README.md); lib.sh does the measuring.
set -eu
# shellcheck source=bench/consumers/lib.sh
. "$(dirname "$0")/lib.sh"

libglib=/usr/lib/libglib-2.0.so.0
readelf -d "$libglib" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  die "glib: $libglib is not linked against libpcre2-8.so.0"

drv=$CB_WORK/glib/bench
mkdir -p "$CB_WORK/glib"
# shellcheck disable=SC2046 # pkg-config prints one flag per word
cc -O2 -o "$drv" "$CB_DIR/glib/bench.c" $(pkg-config --cflags --libs glib-2.0) ||
  die "glib: building the driver failed"
readelf -d "$drv" | grep -q 'NEEDED.*libpcre2-8' &&
  die "glib: the driver links libpcre2-8 itself; it must come through libglib"
prove "$drv" check
echo "glib: libglib $(pkg-config --modversion glib-2.0)"

for c in match replace split-simple; do
  measure glib "$c" "$drv" "$c"
done
