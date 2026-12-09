#!/bin/sh
# ci/abi.sh [PROFILE]: the C ABI smoke test (design 8). Builds the
# cg-pcre2-capi staticlib, links libpcre2-8.so.0, libpcre2-16.so.0,
# libpcre2-32.so.0 and libpcre2-posix.so.3 (scripts/link-so.sh), then:
#
#   1. for each width W of 8, 16 and 32: the SONAME is libpcre2-W.so.0,
#      and DT_NEEDED names only libc and the loader (no libgcc_s.so.1: its
#      constructor changes errno on aarch64). Wolfi's libpcre2 needs the
#      loader on aarch64 only, for __stack_chk_guard; ours also on x86_64,
#      for __tls_get_addr (the Rust standard library's thread-locals), and
#      every dynamic process has it (#1184);
#      and its thread-locals (PT_TLS's MemSiz, a hex value readelf
#      prints) are at most 512 bytes, the default of glibc's optional
#      static TLS (tunable glibc.rtld.optional_static_tls), the one pool
#      every dlopened library's thread-locals share (#1280);
#   2. its version definitions are exactly PCRE2_10.47, PCRE2_10.48 (parent
#      10.47), PCRE2_10.49 (parent 10.48) and cg-pcre2's CG_PCRE2_0;
#   3. its exported functions are exactly the ones maps/libpcre2-W.map
#      lists, every pcre2_* export carries PCRE2_10.47, none has another
#      width's suffix, and nothing else leaks (Rust std symbols, mangled
#      names);
#   4. every tests/abi/*.c, compiled against include/pcre2.h, links,
#      records a PCRE2_10.47 version need, and passes (exit status 0;
#      smoke.c checks errno is 0 at main, as the library left it);
#      every tests/abi/wide/*.c does too, built once per width with
#      -DPCRE2_CODE_UNIT_WIDTH=16 and =32 against that width's library,
#      except the ones that define PCRE2_CODE_UNIT_WIDTH 0 themselves,
#      built once and linked with all three (design 5.1);
#   5. if Wolfi's grep (built against the real libpcre2-8, needing
#      PCRE2_10.47) is installed, it loads and binds our library with
#      LD_BIND_NOW=1, and `grep -P 'x.z'` prints the matching line `xyz`
#      of `abc\nxyz\n` (and exits 1 when no line matches), never a loader
#      error; likewise, if Wolfi's pcre2-dev is installed,
#      tests/abi/wide/upstream/bind.c built against its header and its
#      libpcre2-16.so.0 or libpcre2-32.so.0 loads cg-pcre2's under
#      LD_BIND_NOW=1 and matches, and Qt's libQt6Core.so.6 (when present)
#      binds every libpcre2-16 import to cg-pcre2's;
#   6. libpcre2-posix.so.3 (design 4.8): its SONAME and version definitions
#      (PCRE2_10.47..49, chained), exports equal to maps/libpcre2-posix.map
#      at PCRE2_10.47, DT_NEEDED libpcre2-8.so.0, every pcre2_* import
#      versioned PCRE2_10.47, and every tests/abi/posix/*.c, linked with
#      -lpcre2-posix -lpcre2-8, passes;
#   7. the installed file set, pcre2-config and pkg-config output
#      (ci/install-check.sh, design 5.4).
#
# Linux only; runs by hand (`make smoke`) and in CI.
set -eu
profile=${1:-release}
out=$(sh scripts/target-dir.sh)/$profile
flag=
[ "$profile" = release ] && flag=--release
# CG_PCRE2_CARGO_FEATURES (e.g. cg-pcre2-capi/hardened, design 7) builds the
# library with those Cargo features.
cargo build --locked $flag -p cg-pcre2-capi ${CG_PCRE2_CARGO_FEATURES:+--features "$CG_PCRE2_CARGO_FEATURES"}
sh scripts/link-so.sh "$profile"
fail=0
bad() { echo "FAIL: $*"; fail=1; }

# 1-3, for each width.
for w in 8 16 32; do
  so=$out/libpcre2-$w.so.0
  echo "== libpcre2-$w.so.0"
  soname=$(readelf -d "$so" | sed -n 's/.*Library soname: \[\(.*\)\]/\1/p')
  [ "$soname" = "libpcre2-$w.so.0" ] || bad "$so: SONAME is '$soname'"
  echo "SONAME: $soname"

  # DT_NEEDED: libc and the loader alone. The unwinder is linked statically
  # (scripts/link-so.sh), since loading libgcc_s.so.1 changes errno on
  # aarch64 (#1179).
  needed=$(readelf -d "$so" | sed -n 's/.*(NEEDED).*Shared library: \[\(.*\)\]/\1/p' | tr '\n' ' ')
  echo "NEEDED: $needed"
  for n in $needed; do
    case $n in
      libc.so.6 | ld-linux-x86-64.so.2 | ld-linux-aarch64.so.1) ;;
      *) bad "$so needs $n, beyond libc and the loader" ;;
    esac
  done

  # Thread-locals: at most 512 bytes, the default size of glibc's
  # optional static TLS (glibc.rtld.optional_static_tls), which every
  # dlopened library's thread-locals share. A library larger than the
  # whole pool never gets static TLS when dlopened, and each access on
  # aarch64 takes _dl_tlsdesc_dynamic (journalctl, #1280). The check
  # bounds this library's size only: other dlopened libraries may already
  # hold part of the pool.
  tls=$(readelf -lW "$so" | awk '$1 == "TLS" { print $6 }')
  echo "TLS: ${tls:-none}"
  case $tls in
    '') ;;
    0x | 0x*[!0-9a-fA-F]*) bad "$so: thread-locals size '$tls' is not a hex number" ;;
    0x*)
      if [ $((tls)) -gt 512 ]; then
        bad "$so: thread-locals are $((tls)) bytes, past glibc's default 512 of optional static TLS (#1280)"
      fi ;;
    *) bad "$so: thread-locals size '$tls' is not a hex number" ;;
  esac

  # Version definitions: name and parent, one line each.
  defs=$(readelf -V -W "$so" | sed -n '/\.gnu\.version_d/,/^$/p' |
    awk -v self="libpcre2-$w.so.0" '
         /Name:/ { n = $NF; if (n != self) printf "\n%s", n }
         /Parent 1:/ { printf " <- %s", $NF } END { print "" }' | sed '/^$/d')
  want='PCRE2_10.47
PCRE2_10.48 <- PCRE2_10.47
PCRE2_10.49 <- PCRE2_10.48
CG_PCRE2_0'
  echo "version definitions:"; echo "$defs" | sed 's/^/  /'
  [ "$defs" = "$want" ] || bad "$so: version definitions differ from the expected set"

  # Exported (defined, global) dynamic symbols with their versions.
  exports=$(readelf --dyn-syms -W "$so" |
    awk '$5 == "GLOBAL" && $7 != "UND" && $7 != "ABS" { print $8 }' | sort)
  map=crates/cg-pcre2-capi/maps/libpcre2-$w.map
  for e in $exports; do
    name=${e%%@*}
    ver=${e#*@}; ver=${ver#@}
    grep -q "^ *$name;" "$map" || bad "$name is exported but not in $map"
    case $name in
      cg_pcre2_version) ;;
      *_"$w") ;;
      *) bad "$so exports $name, not a $w-bit name" ;;
    esac
    case $name in
      pcre2_*) [ "$ver" = PCRE2_10.47 ] || bad "$so: $name has version '$ver'" ;;
      cg_pcre2_*) [ "$ver" = CG_PCRE2_0 ] || bad "$so: $name has version '$ver'" ;;
      *) bad "$so: unexpected export $e" ;;
    esac
  done
  listed=$(sed -n 's/^ *\(\(cg_\)\{0,1\}pcre2_[a-z_0-9]*\);$/\1/p' "$map" | sort)
  names=$(echo "$exports" | sed 's/@.*//')
  [ "$names" = "$listed" ] || {
    bad "exports differ from $map (< map, > exported):"
    echo "$listed" > "$out/abi-listed"; echo "$names" > "$out/abi-names"
    diff "$out/abi-listed" "$out/abi-names" || true
  }
  echo "exports: $(echo "$names" | wc -l | tr -d ' '), map: $(echo "$listed" | wc -l | tr -d ' ')"
  echo "size: $(wc -c < "$out/libpcre2-$w.so.0.16.1" | tr -d ' ') bytes"
done

ran=0
for t in tests/abi/*.c; do
  name=$(basename "$t" .c)
  bin=$out/abi-$name
  echo "== $t"
  # --no-as-needed: the program NEEDs the library whatever it calls, so
  # smoke.c's errno check sees the library's load (Wolfi's cc passes
  # --as-needed by default).
  if ! cc -std=c99 -Wall -Wextra -Werror -Iinclude -o "$bin" "$t" -L"$out" \
      -Wl,--no-as-needed -lpcre2-8 -Wl,--as-needed; then
    bad "$t does not compile"
    continue
  fi
  readelf -V -W "$bin" | grep -q 'Name: PCRE2_10.47' ||
    bad "$t: binary has no PCRE2_10.47 version need"
  LD_LIBRARY_PATH=$out "$bin" || bad "$t"
  ran=$((ran + 1))
done
[ "$ran" -gt 0 ] || bad "no C tests ran from tests/abi/"

# The 16- and 32-bit libraries (design 5.1): each test per width, against
# that width's library only, or once against all three for a program that
# chooses width 0 itself.
wran=0
for t in tests/abi/wide/*.c; do
  name=$(basename "$t" .c)
  # One line per build: WIDTH LIBS...
  if grep -q '^#define PCRE2_CODE_UNIT_WIDTH 0$' "$t"; then
    builds='0 -lpcre2-8 -lpcre2-16 -lpcre2-32'
  else
    builds='16 -lpcre2-16
32 -lpcre2-32'
  fi
  while read -r width libs; do
    bin=$out/abi-wide-$name-$width
    echo "== $t (width $width)"
    def=
    [ "$width" != 0 ] && def=-DPCRE2_CODE_UNIT_WIDTH=$width
    # shellcheck disable=SC2086 # LIBS and DEF are word lists
    if ! cc -std=c99 -Wall -Wextra -Werror -Iinclude $def -o "$bin" "$t" \
        -L"$out" $libs; then
      bad "$t (width $width) does not compile"
      continue
    fi
    for l in $libs; do
      lib=lib${l#-l}.so.0
      readelf -d "$bin" | grep -q "Shared library: \[$lib\]" ||
        bad "$t (width $width): binary does not need $lib"
    done
    readelf -V -W "$bin" | grep -q 'Name: PCRE2_10.47' ||
      bad "$t (width $width): binary has no PCRE2_10.47 version need"
    LD_BIND_NOW=1 LD_LIBRARY_PATH=$out "$bin" || bad "$t (width $width)"
    wran=$((wran + 1))
  done <<EOF
$builds
EOF
done
[ "$wran" -gt 0 ] || bad "no C tests ran from tests/abi/wide/"

if [ -x /usr/bin/grep ] && readelf -d /usr/bin/grep 2>/dev/null | grep -q 'libpcre2-8.so.0'; then
  rc=0
  msg=$(printf 'abc\nxyz\n' |
    LD_BIND_NOW=1 LD_LIBRARY_PATH=$out /usr/bin/grep -P 'x.z' 2>&1) || rc=$?
  echo "Wolfi grep -P with cg-pcre2 (exit $rc): $msg"
  case $msg in
    *"symbol lookup error"* | *"not found"* | *"error while loading"*)
      bad "Wolfi grep failed to load or bind libpcre2-8.so.0 from cg-pcre2" ;;
  esac
  [ "$rc" = 0 ] || bad "Wolfi grep -P exited $rc, expected 0 (a match)"
  [ "$msg" = xyz ] || bad "Wolfi grep -P printed '$msg', expected 'xyz'"
  rc=0
  msg=$(printf 'abc\n' |
    LD_BIND_NOW=1 LD_LIBRARY_PATH=$out /usr/bin/grep -P 'x.z' 2>&1) || rc=$?
  if [ "$rc" != 1 ] || [ -n "$msg" ]; then
    bad "Wolfi grep -P without a match exited $rc ('$msg'), expected 1"
  fi
else
  echo "SKIP wolfi-grep: /usr/bin/grep is not linked against libpcre2-8"
fi

# A binary linked against Wolfi's libpcre2-16 or -32 (pcre2-dev's header
# and link names) binds cg-pcre2's under LD_BIND_NOW=1: run under the real
# library first (it must not name cg-pcre2), then under ours (it must).
for w in 16 32; do
  if [ ! -f /usr/include/pcre2.h ] || [ ! -e "/usr/lib/libpcre2-$w.so" ]; then
    echo "SKIP wolfi-$w: pcre2-dev (Wolfi's libpcre2-$w) is not installed"
    continue
  fi
  bin=$out/abi-wolfi-bind-$w
  if ! cc -std=c99 -Wall -Wextra -Werror -DPCRE2_CODE_UNIT_WIDTH=$w \
      -o "$bin" tests/abi/wide/upstream/bind.c -L/usr/lib -lpcre2-$w; then
    bad "tests/abi/wide/upstream/bind.c does not build against pcre2-dev ($w)"
    continue
  fi
  readelf -V -W "$bin" | grep -q 'Name: PCRE2_10.47' ||
    bad "wolfi-$w: binary has no PCRE2_10.47 version need"
  rc=0
  msg=$(LD_BIND_NOW=1 "$bin" 2>&1) || rc=$?
  echo "wolfi-$w under Wolfi's libpcre2-$w (exit $rc): $msg"
  case $msg in *"(cg)"*) bad "wolfi-$w: Wolfi's run loaded cg-pcre2" ;; esac
  rc=0
  msg=$(LD_BIND_NOW=1 LD_LIBRARY_PATH=$out "$bin" 2>&1) || rc=$?
  echo "wolfi-$w under cg-pcre2's libpcre2-$w (exit $rc): $msg"
  [ "$rc" = 0 ] || bad "wolfi-$w: a binary built against Wolfi's libpcre2-$w exited $rc under cg-pcre2's"
  case $msg in *"(cg)"*) ;; *) bad "wolfi-$w: cg-pcre2's libpcre2-$w was not loaded" ;; esac
done

# Qt's QRegularExpression links libpcre2-16 (design 10); when Qt is in the
# image, the loader must bind every one of libQt6Core's imports from
# cg-pcre2's library (ldd -r: LD_BIND_NOW and missing-symbol warnings).
qt=/usr/lib/libQt6Core.so.6
if [ -e "$qt" ] && command -v ldd > /dev/null; then
  msg=$(LD_LIBRARY_PATH=$out ldd -r "$qt" 2>&1) || bad "ldd -r $qt failed"
  echo "$msg" | grep 'libpcre2-16' | sed 's/^/  /'
  echo "$msg" | grep -q "libpcre2-16.so.0 => $out/libpcre2-16.so.0" ||
    bad "$qt does not load cg-pcre2's libpcre2-16.so.0"
  if echo "$msg" | grep -E 'undefined symbol|not found'; then
    bad "$qt does not bind to cg-pcre2's libpcre2-16.so.0"
  fi
else
  echo "SKIP qt6: $qt is not installed"
fi

# 6. libpcre2-posix.so.3 (design 4.8).
px=$out/libpcre2-posix.so.3
pmap=crates/cg-pcre2-capi/maps/libpcre2-posix.map
soname=$(readelf -d "$px" | sed -n 's/.*Library soname: \[\(.*\)\]/\1/p')
[ "$soname" = libpcre2-posix.so.3 ] || bad "posix SONAME is '$soname'"
echo "posix SONAME: $soname"
needed=$(readelf -d "$px" | sed -n 's/.*(NEEDED).*Shared library: \[\(.*\)\]/\1/p' | tr '\n' ' ')
echo "posix NEEDED: $needed"
case " $needed" in *" libpcre2-8.so.0 "*) ;; *) bad "posix has no DT_NEEDED libpcre2-8.so.0" ;; esac
for n in $needed; do
  case $n in
    libpcre2-8.so.0 | libc.so.6 | ld-linux-x86-64.so.2 | ld-linux-aarch64.so.1) ;;
    *) bad "posix needs $n, beyond libpcre2-8.so.0, libc and the loader" ;;
  esac
done
defs=$(readelf -V -W "$px" | sed -n '/\.gnu\.version_d/,/^$/p' |
  awk '/Name:/ { n = $NF; if (n != "libpcre2-posix.so.3") printf "\n%s", n }
       /Parent 1:/ { printf " <- %s", $NF } END { print "" }' | sed '/^$/d')
want='PCRE2_10.47
PCRE2_10.48 <- PCRE2_10.47
PCRE2_10.49 <- PCRE2_10.48'
[ "$defs" = "$want" ] || { bad "posix version definitions:"; echo "$defs"; }
# readelf -V puts the needs after the definitions: File, then its Names.
readelf -V -W "$px" | sed -n '/\.gnu\.version_r/,$p' |
  grep -q 'Name: PCRE2_10.47' || bad "posix records no PCRE2_10.47 version need"
pexports=$(readelf --dyn-syms -W "$px" |
  awk '$5 == "GLOBAL" && $7 != "UND" && $7 != "ABS" { print $8 }' | sort)
for e in $pexports; do
  case $e in
    pcre2_reg*@@PCRE2_10.47 | pcre2_reg*@PCRE2_10.47) ;;
    *) bad "posix exports $e" ;;
  esac
done
plisted=$(sed -n 's/^ *\(pcre2_[a-z_0-9]*\);$/\1/p' "$pmap" | sort)
pnames=$(echo "$pexports" | sed 's/@.*//')
[ "$pnames" = "$plisted" ] || bad "posix exports ($pnames) differ from $pmap"
imports=$(readelf --dyn-syms -W "$px" | awk '$7 == "UND" && $8 ~ /^pcre2_/ { print $8 }' | sort)
echo "posix imports:"; echo "$imports" | sed 's/^/  /'
[ -n "$imports" ] || bad "posix imports nothing from libpcre2-8 (an engine copy?)"
for i in $imports; do
  case $i in
    pcre2_*_8@PCRE2_10.47*) ;;
    *) bad "posix import $i is not pcre2_*_8@PCRE2_10.47" ;;
  esac
done
echo "posix size: $(wc -c < "$out/libpcre2-posix.so.3.0.9" | tr -d ' ') bytes"

pran=0
for t in tests/abi/posix/*.c; do
  name=$(basename "$t" .c)
  bin=$out/abi-posix-$name
  echo "== $t"
  if ! cc -std=c99 -Wall -Wextra -Werror -Iinclude -o "$bin" "$t" \
      -L"$out" -lpcre2-posix -lpcre2-8; then
    bad "$t does not compile"
    continue
  fi
  readelf -d "$bin" | grep -q 'libpcre2-posix.so.3' ||
    bad "$t: binary does not need libpcre2-posix.so.3"
  readelf -V -W "$bin" | grep -q 'Name: PCRE2_10.47' ||
    bad "$t: binary has no PCRE2_10.47 version need"
  LD_BIND_NOW=1 LD_LIBRARY_PATH=$out "$bin" || bad "$t"
  pran=$((pran + 1))
done
[ "$pran" -gt 0 ] || bad "no C tests ran from tests/abi/posix/"

# 7. The installed file set (design 5.4).
sh ci/install-check.sh "$profile" || bad "install check"

if [ "$fail" != 0 ]; then
  echo "FAIL: C ABI smoke"
  exit 1
fi
echo "PASS: C ABI smoke"
