#!/bin/sh
# scripts/link-so.sh [PROFILE]: link libpcre2-8.so.0, libpcre2-16.so.0,
# libpcre2-32.so.0 and libpcre2-posix.so.3 from the cg-pcre2-capi staticlib
# (design 5.1, 5.2, 4.8). PROFILE is a cargo profile directory under
# the directory cargo builds into (scripts/target-dir.sh: target/, or
# CARGO_TARGET_DIR or CARGO_BUILD_TARGET_DIR when set) (default release); run `cargo build -p cg-pcre2-capi` for it first
# (`make build` does both).
#
# Why not a cdylib: rustc passes the linker its own anonymous version
# script, and GNU ld refuses to combine that with PCRE2's named version
# nodes ("anonymous version tag cannot be combined with other version
# tags"). Linking the .so here lets maps/libpcre2-8.map be the only version
# script. --whole-archive keeps every exported function; the map makes
# everything but the listed symbols local and --gc-sections drops what
# nothing exported reaches. The -l list is what rustc links a std cdylib
# with (`cargo rustc -- --print native-static-libs`), except the unwinder:
# -static-libgcc links it from libgcc_eh.a, hidden by the map, instead of
# NEEDing libgcc_s.so.1, which Wolfi's libpcre2 does not load. On aarch64,
# libgcc_s.so.1's __init_cpu_features constructor leaves errno at ENOENT,
# so loading it would change errno before the program's main (#1179).
#
# The three widths are one archive linked three times with the same flags
# (design 5.1): each library's map lists only its width's names, so
# `local: *` hides the other widths' wrappers and --gc-sections drops the
# code only they reach.
#
# The POSIX wrapper links the same archive with maps/libpcre2-posix.map and
# -lpcre2-8. The -u flags pull in its four functions (no --whole-archive);
# their imports name pcre2_*_8@PCRE2_10.47 (src/posix.rs), so they bind to
# libpcre2-8.so.0 (DT_NEEDED, versioned imports, as upstream's) and
# --gc-sections drops the archive's own engine copy.
#
# Output, in that PROFILE directory: libpcre2-8.so.0.16.1, libpcre2-16.so.0.16.1 and
# libpcre2-32.so.0.16.1 (upstream's file names for libtool version 16:1:16)
# and libpcre2-posix.so.3.0.9 (3:9:0), each with its .so.N and .so
# symlinks.
set -eu
profile=${1:-release}
out=$(sh scripts/target-dir.sh)/$profile
cc=${CC:-cc}
for w in 8 16 32; do
  real=libpcre2-$w.so.0.16.1
  "$cc" -shared -o "$out/$real" \
    -Wl,-soname,libpcre2-$w.so.0 \
    -Wl,--version-script=crates/cg-pcre2-capi/maps/libpcre2-$w.map \
    -Wl,--whole-archive "$out/libcg_pcre2_capi.a" -Wl,--no-whole-archive \
    -Wl,--no-undefined -Wl,--gc-sections -Wl,--eh-frame-hdr \
    -Wl,-z,relro,-z,now -Wl,-z,noexecstack -Wl,-O1 -static-libgcc \
    -lutil -lrt -lpthread -lm -ldl -lc
  ln -sf "$real" "$out/libpcre2-$w.so.0"
  ln -sf "libpcre2-$w.so.0" "$out/libpcre2-$w.so"
  echo "linked $out/$real"
done

posix=libpcre2-posix.so.3.0.9
"$cc" -shared -o "$out/$posix" \
  -Wl,-soname,libpcre2-posix.so.3 \
  -Wl,--version-script=crates/cg-pcre2-capi/maps/libpcre2-posix.map \
  -Wl,-u,pcre2_regcomp -Wl,-u,pcre2_regexec \
  -Wl,-u,pcre2_regerror -Wl,-u,pcre2_regfree \
  "$out/libcg_pcre2_capi.a" -L"$out" -lpcre2-8 \
  -Wl,--no-undefined -Wl,--gc-sections -Wl,--eh-frame-hdr \
  -Wl,-z,relro,-z,now -Wl,-z,noexecstack -Wl,-O1 -static-libgcc \
  -lutil -lrt -lpthread -lm -ldl -lc
ln -sf "$posix" "$out/libpcre2-posix.so.3"
ln -sf libpcre2-posix.so.3 "$out/libpcre2-posix.so"
echo "linked $out/$posix"
