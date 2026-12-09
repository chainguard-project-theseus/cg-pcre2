#!/bin/sh
# scripts/install.sh: install the linked libpcre2-8, libpcre2-16,
# libpcre2-32 and libpcre2-posix with their headers, pkg-config files and
# pcre2-config at Wolfi's pcre2-dev, libpcre2-8-0, libpcre2-16-0,
# libpcre2-32-0 and libpcre2-posix-3 paths (design 5.4). `make install`
# builds, links (scripts/link-so.sh) and then runs this. With
# L = $DESTDIR$LIBDIR, I = $DESTDIR$INCLUDEDIR and B = $DESTDIR$BINDIR it
# writes, for each width W of 8, 16 and 32,
#
#   L/libpcre2-W.so.0.16.1        the library (libtool 16:1:16, as upstream)
#   L/libpcre2-W.so.0             -> libpcre2-W.so.0.16.1 (the SONAME)
#   L/libpcre2-W.so               -> libpcre2-W.so.0.16.1 (the link name)
#   L/pkgconfig/libpcre2-W.pc     from pkgconfig/libpcre2-W.pc.in
#
# and
#
#   L/libpcre2-posix.so.3.0.9     the POSIX wrapper (libtool 3:9:0)
#   L/libpcre2-posix.so.3         -> libpcre2-posix.so.3.0.9 (the SONAME)
#   L/libpcre2-posix.so           -> libpcre2-posix.so.3.0.9 (the link name)
#   L/pkgconfig/libpcre2-posix.pc from pkgconfig/libpcre2-posix.pc.in
#   I/pcre2.h, I/pcre2posix.h     from include/
#   B/pcre2-config                from scripts/pcre2-config.in
#
# Environment:
#   PREFIX      the prefix written into the .pc file and pcre2-config;
#               default /usr/local (Wolfi: /usr)
#   LIBDIR      default $PREFIX/lib
#   INCLUDEDIR  default $PREFIX/include
#   BINDIR      default $PREFIX/bin
#   DESTDIR     staging root put in front of every path written, never into
#               the files; default empty
#   PROFILE     the cargo profile directory (scripts/target-dir.sh) holding the
#               linked library; default release
#
# The version in the .pc files and pcre2-config is the tracked PCRE2 release,
# read from PCRE2_MAJOR and PCRE2_MINOR in include/pcre2.h (design 3.2).
set -eu

die() { echo "install.sh: $*" >&2; exit 1; }

prefix=${PREFIX:-/usr/local}
libdir=${LIBDIR:-$prefix/lib}
includedir=${INCLUDEDIR:-$prefix/include}
bindir=${BINDIR:-$prefix/bin}
destdir=${DESTDIR:-}
profile=${PROFILE:-release}
built=$(sh scripts/target-dir.sh)/$profile

# The paths are substituted into a sed replacement, a shell script and
# the .pc files: allow absolute paths of plain characters only.
for p in "$prefix" "$libdir" "$includedir" "$bindir"; do
  case $p in
    /*) ;;
    *) die "'$p' is not an absolute path" ;;
  esac
  case $p in
    *[!A-Za-z0-9/._+-]*) die "'$p' has characters other than A-Za-z0-9/._+-" ;;
  esac
done
case $destdir in
  *[!A-Za-z0-9/._+-]*) die "DESTDIR '$destdir' has characters other than A-Za-z0-9/._+-" ;;
esac

posix=libpcre2-posix.so.3.0.9
for f in libpcre2-8.so.0.16.1 libpcre2-16.so.0.16.1 libpcre2-32.so.0.16.1 "$posix"; do
  [ -f "$built/$f" ] ||
    die "$built/$f not found: build and link it first (make build)"
done

major=$(sed -n 's/^#define PCRE2_MAJOR  *\([0-9][0-9]*\)$/\1/p' include/pcre2.h)
minor=$(sed -n 's/^#define PCRE2_MINOR  *\([0-9][0-9]*\)$/\1/p' include/pcre2.h)
[ -n "$major" ] && [ -n "$minor" ] || die "no PCRE2_MAJOR/PCRE2_MINOR in include/pcre2.h"
version=$major.$minor

# Upstream's .pc files write includedir relative to the prefix when it is the
# default, as Wolfi's does; keep that.
pc_includedir=$includedir
# shellcheck disable=SC2016 # a literal ${prefix}, expanded by pkg-config
[ "$includedir" = "$prefix/include" ] && pc_includedir='${prefix}/include'

L=$destdir$libdir
I=$destdir$includedir
B=$destdir$bindir

# Both links go straight to the real file, as Wolfi's do (link-so.sh
# chains them instead).
for w in 8 16 32; do
  real=libpcre2-$w.so.0.16.1
  install -D -m 0755 "$built/$real" "$L/$real"
  ln -sf "$real" "$L/libpcre2-$w.so.0"
  ln -sf "$real" "$L/libpcre2-$w.so"
done
install -D -m 0755 "$built/$posix" "$L/$posix"
ln -sf "$posix" "$L/libpcre2-posix.so.3"
ln -sf "$posix" "$L/libpcre2-posix.so"

install -D -m 0644 include/pcre2.h "$I/pcre2.h"
install -D -m 0644 include/pcre2posix.h "$I/pcre2posix.h"

mkdir -p "$L/pkgconfig" "$B"
for pc in libpcre2-8 libpcre2-16 libpcre2-32 libpcre2-posix; do
  sed -e "s|@prefix@|$prefix|g" -e "s|@libdir@|$libdir|g" \
    -e "s|@includedir@|$pc_includedir|g" -e "s|@version@|$version|g" \
    "pkgconfig/$pc.pc.in" > "$L/pkgconfig/$pc.pc"
  chmod 0644 "$L/pkgconfig/$pc.pc"
done
sed -e "s|@prefix@|$prefix|g" -e "s|@libdir@|$libdir|g" \
  -e "s|@version@|$version|g" \
  scripts/pcre2-config.in > "$B/pcre2-config"
chmod 0755 "$B/pcre2-config"

# A placeholder left behind means a template and this script disagree.
if grep -n '@[a-z_]*@' "$L"/pkgconfig/libpcre2-*.pc "$B/pcre2-config"; then
  die "unsubstituted placeholder"
fi

echo "installed cg-pcre2 as libpcre2-8, -16, -32 and libpcre2-posix $version (prefix $prefix) under '${destdir:-/}':"
ls -l "$L"/libpcre2-* "$L"/pkgconfig/libpcre2-*.pc \
  "$I/pcre2.h" "$I/pcre2posix.h" "$B/pcre2-config"
