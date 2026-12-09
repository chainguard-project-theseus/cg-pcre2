#!/bin/sh
# tests/robustness/static-tls.sh LIBDIR [UPSTREAM_LIBDIR]: the libraries
# need no static TLS (gate 12; tests/robustness/README.md). Run by run.sh.
#
# A library that needs static thread-local storage draws on glibc's small
# shared pool when it is dlopened (glibc.rtld.optional_static_tls, 512
# bytes by default) and fails to load once the pool is used up. It needs
# it when its dynamic section has the STATIC_TLS flag, or when it has
# initial-exec TLS relocations (R_X86_64_TPOFF64, R_X86_64_TPOFF32,
# R_AARCH64_TLS_TPREL64, R_AARCH64_TLS_TPREL). Rust's thread-locals in a
# cdylib are general-dynamic (R_X86_64_DTPMOD64, R_AARCH64_TLSDESC), which
# need none; a bundled C object built with -ftls-model=initial-exec
# would. ci/abi.sh bounds the TLS segment's size separately (#1280).
set -eu
command -v readelf > /dev/null 2>&1 || { echo "FAIL: readelf not found"; exit 1; }
dir=$1
updir=${2:-}
fail=0
for lib in libpcre2-8.so.0 libpcre2-16.so.0 libpcre2-32.so.0 libpcre2-posix.so.3; do
  for d in "$dir" "$updir"; do
    [ -n "$d" ] && [ -e "$d/$lib" ] || continue
    who=cg-pcre2
    readelf -h "$d/$lib" > /dev/null || { echo "FAIL: readelf cannot read $d/$lib"; fail=1; continue; }
    [ "$d" = "$dir" ] || who=libpcre2
    flags=$(readelf -dW "$d/$lib" | grep -E '\((FLAGS|FLAGS_1)\)' || true)
    ie=$(readelf -rW "$d/$lib" | awk '{ print $3 }' |
      grep -c -E '^R_(X86_64_TPOFF(64|32)|AARCH64_TLS_TPREL(64)?)$' || true)
    case $flags in *STATIC_TLS*) st=yes ;; *) st=no ;; esac
    echo "$lib ($who): STATIC_TLS flag $st, initial-exec TLS relocations $ie"
    if [ "$who" = cg-pcre2 ] && { [ "$st" = yes ] || [ "$ie" != 0 ]; }; then
      echo "FAIL: $d/$lib needs static TLS"
      fail=1
    fi
  done
done
[ -e "$dir/libpcre2-8.so.0" ] || { echo "FAIL: no libpcre2-8.so.0 in $dir"; fail=1; }
exit $fail
