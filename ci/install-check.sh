#!/bin/sh
# ci/install-check.sh [PROFILE]: the installed file set (design 5.4). Runs
# scripts/install.sh with PREFIX=/usr into a scratch DESTDIR, from the
# libraries ci/abi.sh links into target/PROFILE, then checks
#
#   1. the files and links are exactly Wolfi's libpcre2-8-0,
#      libpcre2-16-0, libpcre2-32-0, libpcre2-posix-3 and pcre2-dev paths
#      (no static archives), each link pointing straight to the real file;
#   2. pcre2-config prints what pcre2-dev's prints for --libs8, --libs16,
#      --libs32, --libs-posix, --cflags, --cflags-posix, --prefix,
#      --version and their combinations (pinned below, and compared with
#      /usr/bin/pcre2-config when pcre2-dev is installed);
#   3. negative: no option or an unknown one prints only the usage, on
#      stderr, which lists every --libs option;
#   4. pkg-config --libs --cflags, --static and --modversion for
#      libpcre2-8, -16, -32 and libpcre2-posix print what pcre2-dev's .pc
#      files give (pinned, and compared with /usr/lib/pkgconfig when
#      installed).
#
# ci/abi.sh runs it last, so `make test`, `make smoke` and the test check
# all do.
set -eu
profile=${1:-release}
fail=0
bad() { echo "FAIL: install: $*"; fail=1; }

dest=$(mktemp -d)
trap 'rm -rf "$dest"' EXIT
DESTDIR=$dest PREFIX=/usr PROFILE=$profile sh scripts/install.sh > /dev/null
version=$(sed -n 's/^#define PCRE2_MAJOR  *\([0-9]*\)$/\1/p' include/pcre2.h).$(
  sed -n 's/^#define PCRE2_MINOR  *\([0-9]*\)$/\1/p' include/pcre2.h)

# 1. The file set: type, path and link target.
got=$(cd "$dest" && find . ! -type d | sort | while read -r f; do
  if [ -L "$f" ]; then echo "l ${f#.} -> $(readlink "$f")"; else echo "f ${f#.}"; fi
done)
want='f /usr/bin/pcre2-config
f /usr/include/pcre2.h
f /usr/include/pcre2posix.h
l /usr/lib/libpcre2-16.so -> libpcre2-16.so.0.16.1
l /usr/lib/libpcre2-16.so.0 -> libpcre2-16.so.0.16.1
f /usr/lib/libpcre2-16.so.0.16.1
l /usr/lib/libpcre2-32.so -> libpcre2-32.so.0.16.1
l /usr/lib/libpcre2-32.so.0 -> libpcre2-32.so.0.16.1
f /usr/lib/libpcre2-32.so.0.16.1
l /usr/lib/libpcre2-8.so -> libpcre2-8.so.0.16.1
l /usr/lib/libpcre2-8.so.0 -> libpcre2-8.so.0.16.1
f /usr/lib/libpcre2-8.so.0.16.1
l /usr/lib/libpcre2-posix.so -> libpcre2-posix.so.3.0.9
l /usr/lib/libpcre2-posix.so.3 -> libpcre2-posix.so.3.0.9
f /usr/lib/libpcre2-posix.so.3.0.9
f /usr/lib/pkgconfig/libpcre2-16.pc
f /usr/lib/pkgconfig/libpcre2-32.pc
f /usr/lib/pkgconfig/libpcre2-8.pc
f /usr/lib/pkgconfig/libpcre2-posix.pc'
if [ "$got" = "$want" ]; then
  echo "ok   install: $(echo "$got" | wc -l | tr -d ' ') files and links at Wolfi's paths"
else
  bad "file set differs (< want, > got):"
  echo "$want" > "$dest/want"; echo "$got" > "$dest/got"
  diff "$dest/want" "$dest/got" || true
fi

# run SCRIPT ARGS...: stdout, then a line "exit N" (stderr is dropped).
run() {
  rc=0
  s=$1; shift
  out=$(sh "$s" "$@" < /dev/null 2> /dev/null) || rc=$?
  printf '%s\nexit %s\n' "$out" "$rc"
}

# 2. pcre2-config: ARGS|stdout lines joined by ';'|exit status.
cfg=$dest/usr/bin/pcre2-config
upcfg=
[ -f /usr/bin/pcre2-config ] && upcfg=/usr/bin/pcre2-config
while IFS='|' read -r args want rc; do
  # shellcheck disable=SC2086 # ARGS is a word list
  got=$(run "$cfg" $args)
  exp=$(printf '%s\nexit %s\n' "$(echo "$want" | tr ';' '\n')" "$rc")
  [ "$got" = "$exp" ] || bad "pcre2-config $args printed '$got', want '$exp'"
  if [ -n "$upcfg" ]; then
    # shellcheck disable=SC2086
    up=$(run "$upcfg" $args)
    [ "$got" = "$up" ] || bad "pcre2-config $args printed '$got', pcre2-dev's '$up'"
  fi
done <<EOF
--libs8|-lpcre2-8|0
--libs16|-lpcre2-16|0
--libs32|-lpcre2-32|0
--libs8 --libs16 --libs32|-lpcre2-8;-lpcre2-16;-lpcre2-32|0
--prefix=/opt --libs32|-lpcre2-32|0
--libs-posix|-lpcre2-posix -lpcre2-8|0
--cflags||0
--cflags-posix|-DPCRE2POSIX_SHARED|0
--cflags --cflags-posix|;-DPCRE2POSIX_SHARED|0
--libs-posix --cflags-posix|-lpcre2-posix -lpcre2-8;-DPCRE2POSIX_SHARED|0
--prefix|/usr|0
--exec-prefix|/usr|0
--version|$version|0
--libs8 --libs-posix --version|-lpcre2-8;-lpcre2-posix -lpcre2-8;$version|0
--prefix=/opt --cflags-posix --libs-posix|-I/opt/include -DPCRE2POSIX_SHARED;-lpcre2-posix -lpcre2-8|0
--exec-prefix=/x --cflags-posix|-DPCRE2POSIX_SHARED|0
--nope||1
EOF
echo "ok   install: pcre2-config output${upcfg:+, the same as pcre2-dev}"

# 3. Negative: no option, or an unknown one, prints the usage on stderr,
# nothing on stdout, and exits 1; the usage lists every library.
for o in '' --libs64; do
  rc=0
  # shellcheck disable=SC2086 # no option at all for ''
  out=$(sh "$cfg" $o 2> "$dest/err") || rc=$?
  if [ -n "$out" ] || [ "$rc" != 1 ] || ! grep -q '^Usage: pcre2-config' "$dest/err"; then
    bad "pcre2-config $o printed '$out' (exit $rc), want only the usage"
  fi
  for l in --libs8 --libs16 --libs32 --libs-posix; do
    grep -q -- "\[$l\]" "$dest/err" || bad "pcre2-config's usage does not list $l"
  done
done
echo "ok   install: no option or an unknown one prints the usage"

# 4. pkg-config, with the installed files at system paths (as an installed
# cg-pcre2-dev sees them).
if ! command -v pkg-config > /dev/null; then
  echo "SKIP install: pkg-config is not installed"
else
  # pc DIR ARGS...: pkg-config ARGS with only DIR searched.
  pc() {
    d=$1; shift
    PKG_CONFIG_LIBDIR=$d PKG_CONFIG_PATH='' pkg-config "$@" < /dev/null 2>&1 || echo "exit $?"
  }
  while IFS='|' read -r args want; do
    # shellcheck disable=SC2086
    got=$(pc "$dest/usr/lib/pkgconfig" $args)
    [ "$got" = "$want" ] || bad "pkg-config $args printed '$got', want '$want'"
    if [ -f /usr/lib/pkgconfig/libpcre2-posix.pc ]; then
      # shellcheck disable=SC2086
      up=$(pc /usr/lib/pkgconfig $args)
      [ "$got" = "$up" ] || bad "pkg-config $args printed '$got', pcre2-dev's '$up'"
    fi
  done <<EOF
--libs --cflags libpcre2-8|-lpcre2-8
--static --libs --cflags libpcre2-8|-lpcre2-8 -pthread -lpthread
--modversion libpcre2-8|$version
--libs --cflags libpcre2-16|-lpcre2-16
--static --libs --cflags libpcre2-16|-lpcre2-16 -pthread -lpthread
--modversion libpcre2-16|$version
--libs --cflags libpcre2-32|-lpcre2-32
--static --libs --cflags libpcre2-32|-lpcre2-32 -pthread -lpthread
--modversion libpcre2-32|$version
--libs --cflags libpcre2-posix|-DPCRE2POSIX_SHARED -lpcre2-posix
--static --libs --cflags libpcre2-posix|-DPCRE2POSIX_SHARED -lpcre2-posix -lpcre2-8 -pthread -lpthread
--modversion libpcre2-posix|$version
--print-requires-private libpcre2-posix|libpcre2-8
EOF
  echo "ok   install: pkg-config output"
fi

if [ "$fail" != 0 ]; then
  echo "FAIL: install check"
  exit 1
fi
echo "PASS: install check"
