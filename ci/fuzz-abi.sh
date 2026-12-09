#!/bin/sh
# ci/fuzz-abi.sh [SECONDS] | --replay FILE... | --selftest
#
# The ABI fuzz harness (fuzz/abi/, design 8): upstream's OSS-Fuzz driver
# src/pcre2_fuzzsupport.c from PCRE2 10.49, patched to use only the public
# API (fuzz/abi/patches/) and to run fuzz/abi/cg-pcre2-abi.h's checks, built
# with clang-21 -fsanitize=fuzzer,address,undefined and linked with
# -lpcre2-W against cg-pcre2's libpcre2-W.so.0, once for each code-unit
# width W of 8, 16 and 32 bits (#2221). It catches misuse at the C
# boundary: writes past a caller's buffer or the DFA workspace, frees
# through the general context of blocks it did not hand out, double frees,
# blocks not freed, callout blocks and marks pointing outside their
# objects, and PCRE2_ERROR_INTERNAL (a panic guard() caught) from any call.
# fuzz/abi/README.md documents the input and the checks.
#
# Steps: install clang-21, compiler-rt-21 and pcre2-dev with apk when
# missing; build cg-pcre2-capi with ci/fuzz.sh's SanitizerCoverage flags (and
# debug assertions) and link it as target/fuzz-abi/lib/libpcre2-8.so.0,
# libpcre2-16.so.0 and libpcre2-32.so.0; apply the patches to a copy of the
# vendored harness and build it at each width (target/fuzz-abi/harness,
# harness-16, harness-32); check that each harness, run with
# LD_LIBRARY_PATH=target/fuzz-abi/lib, loaded cg-pcre2 ("(cg)" in
# PCRE2_CONFIG_VERSION; exit 1 before fuzzing if not); write the seeds at
# each width (the testinput patterns, plus every testinput-* file under
# $CG_PCRE2_CORPORA, default target/corpora, when that directory exists,
# and every file of fuzz/seeds, all converted by fuzz/abi/seeds.c, whose
# wide outputs hold the patterns as 16- or 32-bit units); fuzz for SECONDS
# (default $FUZZ_SECONDS, else 600) with FUZZ_JOBS workers (default 1,
# `auto` is one per CPU). The working corpora target/fuzz-abi/corpus,
# corpus-16 and corpus-32 are kept between runs; findings land in
# target/fuzz-abi/artifacts, the 16- and 32-bit ones prefixed w16- and
# w32-, which --replay sends to that width's binary. A finding (a crash-*
# artifact: a sanitizer report or an abort; or a leak-* one: a leak
# LeakSanitizer reported) fails the run, whatever libFuzzer's exit status,
# after its reproducer is printed as base64 and replayed. Timeouts and
# OOMs are listed as NOTEs and do not fail the run (the engine fuzzer,
# ci/fuzz.sh, owns those). FUZZ_KEEP_GOING=1 keeps fuzzing past a finding
# to collect more.
#
# The serialize target (fuzz/abi/serialize.c, #1545) runs after the
# harness, at the same widths, with the same libraries, sanitizers and
# checks: arbitrary bytes as a serialized stream to
# pcre2_serialize_get_number_of_codes, pcre2_serialize_decode and
# cg_pcre2_serialize_decode_n_W, then each decoded code to
# pcre2_pattern_info, a match and pcre2_code_free, and the codes encoded
# again. The harness gets half of SECONDS and the serialize target a
# quarter, each split evenly across the three widths; the serialize
# target has its own corpora target/fuzz-abi/corpus-serialize (-16, -32),
# seeds it writes itself at each width (fuzz/abi/serialize-seeds.c:
# streams over the harness's seed patterns and
# fuzz/abi/serialize-patterns.txt), and its artifacts are named
# serialize-* (w16-serialize-*, w32-serialize-*), which --replay sends to
# it.
#
# The POSIX target (fuzz/abi/posix.c, #1568) runs last, with the same
# sanitizers, at 8 bits only (libpcre2-posix exists only at 8 bits): each
# input through cg-pcre2's libpcre2-posix.so.3 (linked here from the same
# archive, against target/fuzz-abi/lib/libpcre2-8.so.0) and through
# Wolfi's /usr/lib/libpcre2-posix.so.3 over the same engine, comparing
# regcomp, regexec and regerror. It gets a quarter of SECONDS, its own
# corpus target/fuzz-abi/corpus-posix, seeds from the harness's 8-bit
# seeds and fuzz/abi/posix-patterns.txt, and its artifacts are named
# posix-*.
#
# --replay FILE|DIR... runs the given inputs (a directory: its files) once
# and fails on a finding.
# --selftest checks the harness and the serialize target at 8, 16 and 32
# bits (mark-long and mark-tail at 16 and 32), and fails a row that
# passes only at some of its widths: the preflight
# must refuse the binary run without LD_LIBRARY_PATH (it then loads
# Wolfi's libpcre2-W); a harness built with -DCG_PCRE2_ABI_SELFTEST must
# run a matching input clean through the substring, substitute, callout
# and DFA workspace checks, and each fault it plants must be reported:
# ASan a one-byte write past a caller buffer, the guard bytes the
# library's own write past a buffer it was told is one unit longer, the
# wrappers a PCRE2_ERROR_INTERNAL from pcre2_match, the tracking allocator
# a block not freed, a foreign block and a wrong memory_data, the guard
# words a write past the DFA workspace, the callout checks a bad callout
# block, the copy check a code copy that answers unlike its original, and
# LeakSanitizer a leaked malloc, as a leak-* artifact that fails the
# run's verdict even when libFuzzer's exit status is an ignored timeout's.
# The POSIX target's rows run at 8 bits.
#
# Linux (glibc) only; runs by hand (`make run CMD='sh ci/fuzz-abi.sh'`,
# or `make run CMD='FUZZ_SECONDS=7200 FUZZ_JOBS=auto sh ci/fuzz-abi.sh'` on
# a larger machine) and in the on-request fuzz-abi check. Needs cargo, cc, git (to apply the patches)
# and, to install missing packages, apk as root.
set -eu

die() { echo "fuzz-abi: $*" >&2; exit 1; }

mode=fuzz
case ${1:-} in
  --replay) mode=replay; shift; [ $# -gt 0 ] || die "usage: $0 --replay FILE|DIR..." ;;
  --selftest) mode=selftest; shift ;;
esac

root=$PWD
base="${CARGO_TARGET_DIR:-$PWD/target}"
case $base in /*) ;; *) base=$PWD/$base ;; esac
work=$base/fuzz-abi

# The code-unit widths. Per-width names: the 8-bit ones are unchanged, the
# wide ones end in -W (files) or start with wW- (artifacts).
widths="8 16 32"
sfx() { [ "$1" = 8 ] || printf '%s' "-$1"; }
apfx() { [ "$1" = 8 ] || printf 'w%s-' "$1"; }

# ------------------------------------------------------------- packages
# The apk pattern of ci/consumers.sh. pcre2-dev brings Wolfi's
# libpcre2-8.so.0, libpcre2-16.so.0 and libpcre2-32.so.0, which the
# selftest's negative preflight must meet.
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
  wolfi=https://packages.wolfi.dev/os
  echo "apk add failed; retrying from $wolfi only"
  # shellcheck disable=SC2086 # one word per package
  apk add --no-cache --repositories-file /dev/null --repository "$wolfi" $missing > /dev/null
}

if command -v apk > /dev/null 2>&1; then
  need_packages clang-21 compiler-rt-21 pcre2-dev
fi
command -v clang-21 > /dev/null 2>&1 || die "clang-21 not found"

# ------------------------------------------------------------- build
host=$(rustc -vV | sed -n 's/^host: //p')
lib=$work/lib
build_lib() {
  # As ci/fuzz-diff.sh builds it: cg-pcre2-capi instrumented as cargo-fuzz
  # instruments a target (ci/fuzz.sh), with debug assertions on, so a
  # failed assertion panics and the C layer returns PCRE2_ERROR_INTERNAL,
  # which the harness aborts on. No Rust sanitizer: the engine is safe
  # code, and Rust's ASan needs nightly. --target keeps the flags off
  # build scripts.
  RUSTFLAGS="-Cpasses=sancov-module \
    -Cllvm-args=-sanitizer-coverage-level=4 \
    -Cllvm-args=-sanitizer-coverage-inline-8bit-counters \
    -Cllvm-args=-sanitizer-coverage-pc-table \
    -Cllvm-args=-sanitizer-coverage-trace-compares \
    -Cllvm-args=-sanitizer-coverage-stack-depth \
    --cfg fuzzing -Cdebug-assertions -Coverflow-checks" \
  CARGO_TARGET_DIR=$work/cargo \
  CARGO_PROFILE_RELEASE_LTO=false \
  CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 \
    cargo build --locked --release -p cg-pcre2-capi --target "$host"
  # Linked as ci/fuzz-diff.sh links it (see there): without --no-undefined,
  # so the coverage callbacks bind to the harness's libFuzzer runtime, and
  # with the POSIX wrapper's versioned imports renamed to bind inside. The
  # three widths are the one archive linked three times, each with its
  # width's map, as scripts/link-so.sh links them.
  mkdir -p "$lib"
  archive=$lib/libcg_pcre2_capi.a
  cp "$work/cargo/$host/release/libcg_pcre2_capi.a" "$archive"
  nm -u "$archive" 2> /dev/null | sed -n 's/^ *U \(.*\)@\(PCRE2_.*\)$/\1@\2 \1/p' \
    | sort -u > "$lib/redefine.txt"
  objcopy --redefine-syms="$lib/redefine.txt" "$archive"
  for w in $widths; do
    cc -shared -o "$lib/libpcre2-$w.so.0.16.1" \
      -Wl,-soname,"libpcre2-$w.so.0" \
      -Wl,--version-script="crates/cg-pcre2-capi/maps/libpcre2-$w.map" \
      -Wl,--whole-archive "$archive" -Wl,--no-whole-archive \
      -Wl,--gc-sections -Wl,--eh-frame-hdr \
      -Wl,-z,relro,-z,now -Wl,-z,noexecstack -Wl,-O1 -static-libgcc \
      -lutil -lrt -lpthread -lm -ldl -lc
    ln -sf "libpcre2-$w.so.0.16.1" "$lib/libpcre2-$w.so.0"
    ln -sf "libpcre2-$w.so.0.16.1" "$lib/libpcre2-$w.so"
  done
  # The POSIX wrapper as scripts/link-so.sh links it, from the archive
  # before the renaming: its versioned imports bind to the library above.
  cc -shared -o "$lib/libpcre2-posix.so.3.0.9" \
    -Wl,-soname,libpcre2-posix.so.3 \
    -Wl,--version-script=crates/cg-pcre2-capi/maps/libpcre2-posix.map \
    -Wl,-u,pcre2_regcomp -Wl,-u,pcre2_regexec \
    -Wl,-u,pcre2_regerror -Wl,-u,pcre2_regfree \
    "$work/cargo/$host/release/libcg_pcre2_capi.a" -L"$lib" -lpcre2-8 \
    -Wl,--gc-sections -Wl,--eh-frame-hdr \
    -Wl,-z,relro,-z,now -Wl,-z,noexecstack -Wl,-O1 -static-libgcc \
    -lutil -lrt -lpthread -lm -ldl -lc
  ln -sf libpcre2-posix.so.3.0.9 "$lib/libpcre2-posix.so.3"
  ln -sf libpcre2-posix.so.3.0.9 "$lib/libpcre2-posix.so"
}

src=$work/src
patch_harness() {
  rm -rf "$src"
  mkdir -p "$src"
  cp fuzz/abi/pcre2_fuzzsupport.c "$src/"
  # git apply runs outside any repository here, so it acts as plain patch.
  for p in fuzz/abi/patches/*.patch; do
    (cd "$src" && git apply -p1 "$root/$p") || die "cannot apply $p"
  done
}

build_harness() { # OUTPUT WIDTH [CFLAGS...]
  out=$1; bw=$2; shift 2
  # No rpath: the library comes from LD_LIBRARY_PATH, so the preflight
  # proves which one the loader picked. -rdynamic exports libFuzzer's
  # coverage callbacks to cg-pcre2's library.
  clang-21 -std=gnu11 -O1 -g -fsanitize=fuzzer,address,undefined \
    -fno-sanitize-recover=undefined -Wall -Wextra -D_GNU_SOURCE \
    -DPCRE2_CODE_UNIT_WIDTH="$bw" \
    -Iinclude -Ifuzz/abi "$@" "$src/pcre2_fuzzsupport.c" \
    -L"$lib" -lpcre2-"$bw" -rdynamic -ldl -o "$out"
}

build_lib
patch_harness
harness=$work/harness
serialize=$work/serialize
build_serialize() { # OUTPUT WIDTH [CFLAGS...]: the serialize target
  out=$1; bw=$2; shift 2
  clang-21 -std=gnu11 -O1 -g -fsanitize=fuzzer,address,undefined \
    -fno-sanitize-recover=undefined -Wall -Wextra -D_GNU_SOURCE \
    -DPCRE2_CODE_UNIT_WIDTH="$bw" \
    -Iinclude -Ifuzz/abi "$@" fuzz/abi/serialize.c \
    -L"$lib" -lpcre2-"$bw" -rdynamic -ldl -o "$out"
}
for w in $widths; do
  build_harness "$harness$(sfx "$w")" "$w"
  build_serialize "$serialize$(sfx "$w")" "$w"
done
posix=$work/posix
build_posix() { # OUTPUT [CFLAGS...]: the POSIX target
  out=$1; shift
  clang-21 -std=gnu11 -O1 -g -fsanitize=fuzzer,address,undefined \
    -fno-sanitize-recover=undefined -Wall -Wextra -D_GNU_SOURCE \
    -Iinclude -Ifuzz/abi "$@" fuzz/abi/posix.c \
    -L"$lib" -lpcre2-posix -lpcre2-8 -rdynamic -ldl -o "$out"
}
build_posix "$posix"
echo "fuzz-abi: built $lib/libpcre2-{8,16,32}.so.0, $lib/libpcre2-posix.so.3, $harness{,-16,-32}, $serialize{,-16,-32} and $posix"

# Only the harness gets cg-pcre2's library on LD_LIBRARY_PATH: grep and the
# other tools here load Wolfi's libpcre2-8.so.0. So does env itself, which
# can link libpcre2-8 through libselinux, and the instrumented library
# fails to load in a process without libFuzzer (#1549): env sets the
# variable for COMMAND only.
with_lib() { # [VAR=VALUE...] COMMAND...
  env "LD_LIBRARY_PATH=$lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}" "$@"
}
# allocator_may_return_null: a huge request fails as malloc does, so
# cg-pcre2's try_reserve paths run instead of ASan stopping the process.
export ASAN_OPTIONS="allocator_may_return_null=1${ASAN_OPTIONS:+:$ASAN_OPTIONS}"
export UBSAN_OPTIONS="print_stacktrace=1${UBSAN_OPTIONS:+:$UBSAN_OPTIONS}"

preflight() { # HARNESS: prints the loaded library, exit 1 unless cg-pcre2
  with_lib CG_PCRE2_ABI_PREFLIGHT=1 "$1"
}
for w in $widths; do
  preflight "$harness$(sfx "$w")" || die "preflight failed ($w bits): not fuzzing"
  preflight "$serialize$(sfx "$w")" || die "preflight failed (serialize target, $w bits): not fuzzing"
done
preflight "$posix" || die "preflight failed (POSIX target): not fuzzing"

# ------------------------------------------------------------- seeds
write_seeds() { # DIR: the 8-bit seeds; the wide ones go to DIR-16, DIR-32
  CARGO_TARGET_DIR=$base/fuzz \
    cargo build --locked --release --manifest-path fuzz/Cargo.toml --bin seed
  # The seed writer also reads every testinput-* file under CG_PCRE2_CORPORA
  # (fuzz/src/seed.rs), as ci/fuzz.sh sets it.
  corpora=${CG_PCRE2_CORPORA:-$base/corpora}
  rm -rf "$work/seeds-engine"
  if [ -d "$corpora" ]; then
    CG_PCRE2_CORPORA=$corpora "$base/fuzz/release/seed" "$work/seeds-engine"
  else
    env -u CG_PCRE2_CORPORA "$base/fuzz/release/seed" "$work/seeds-engine"
  fi
  cc -std=gnu11 -O1 -Wall -Wextra -Werror fuzz/abi/seeds.c -o "$work/seeds"
  # Every file of fuzz/seeds must be converted.
  want=$(find fuzz/seeds -type f ! -name '.*' | wc -l)
  for w in $widths; do
    d=$1$(sfx "$w")
    rm -rf "$d"
    mkdir -p "$d"
    "$work/seeds" "$work/seeds-engine" "$d" "$w"
    # The past findings and CVE reproducers too (#1571). Their match
    # options word is kept; the ovector size and start offset are lost.
    past=$("$work/seeds" fuzz/seeds "$d" "$w") || die "seeds: converting fuzz/seeds failed ($w bits)"
    echo "$past"
    case $past in
      "seeds: $want seeds converted into "*) [ "$want" -gt 0 ] || die "seeds: fuzz/seeds is empty" ;;
      *) die "seeds: fuzz/seeds has $want files, but the conversion said: ${past:-nothing}" ;;
    esac
    serialize_seeds "$w" "$d" "$work/seeds-serialize$(sfx "$w")"
  done
  rm -rf "$work/seeds-engine"
  posix_seeds "$1" "$work/seeds-posix"
}

posix_seeds() { # ABI-SEEDS OUT: the POSIX target's seeds (from 8-bit ones)
  rm -rf "$2"
  mkdir -p "$2"
  # Each harness seed's pattern with no flags and 10 pmatch entries; the
  # subject is the pattern again (pattern length 0xffff, cut to the rest).
  for f in "$1"/*; do
    [ -f "$f" ] || continue
    { printf '\000\000\000\012\000\000\377\377'; tail -c +9 "$f"; } > "$2/posix-${f##*/}"
  done
  # And the lines of posix-patterns.txt, which the target writes itself.
  with_lib CG_PCRE2_POSIX_SEEDS="$2" CG_PCRE2_POSIX_PATTERNS=fuzz/abi/posix-patterns.txt "$posix"
}

serialize_seeds() { # WIDTH ABI-SEEDS OUT: streams from this library's encoder
  rm -rf "$3"
  mkdir -p "$3"
  with_lib CG_PCRE2_SERIALIZE_SEEDS="$3" CG_PCRE2_SERIALIZE_FROM="$2" \
    CG_PCRE2_SERIALIZE_PATTERNS=fuzz/abi/serialize-patterns.txt "$serialize$(sfx "$1")"
}

fuzzer_for() { # ARTIFACT [POSIX]: the binary that replays it (POSIX: the
  # POSIX target to use, default $posix)
  case ${1##*/} in
    w16-serialize-*) echo "$serialize-16" ;;
    w32-serialize-*) echo "$serialize-32" ;;
    w16-*) echo "$harness-16" ;;
    w32-*) echo "$harness-32" ;;
    serialize-*) echo "$serialize" ;;
    posix-*) echo "${2:-$posix}" ;;
    *) echo "$harness" ;;
  esac
}

report() { # ARTIFACT-DIR: 1 when a finding (crash-* or leak-*) is there
  found=0
  for f in "$1"/*; do
    [ -f "$f" ] || continue
    # A wide artifact is named as an 8-bit one after its wW- prefix.
    name=${f##*/}
    case $name in w16-*|w32-*) name=${name#w*-} ;; esac
    case $name in
      crash-*|leak-*|serialize-crash-*|serialize-leak-*|posix-crash-*|posix-leak-*) found=1; kind=FINDING ;;
      *) kind=NOTE ;;
    esac
    case ${f##*/} in
      w16-*|w32-*) input="${f##*/}"; input="${input%%-*}-input" ;;
      serialize-*) input='serialize-input' ;;
      posix-*) input='posix-input' ;;
      *) input=input ;;
    esac
    case ${f##*/} in w16-serialize-*|w32-serialize-*) input="${input%-input}-serialize-input" ;; esac
    echo "$kind ${f##*/} (base64; replay with: base64 -d > $input && sh ci/fuzz-abi.sh --replay $input):"
    base64 "$f"
    # A finding met in libFuzzer's initial merge leaves no log of its own.
    if [ $kind = FINDING ]; then
      with_lib "$(fuzzer_for "$f")" -rss_limit_mb=0 -timeout=60 "$f" 2>&1 \
        | grep -E -A 12 'cg-pcre2-abi: FINDING|ERROR: AddressSanitizer|runtime error|ERROR: LeakSanitizer' \
        | head -n 40 || true
    fi
  done
  return $found
}

# verdict STATUS ARTIFACT-DIR: 0 when a fuzz run that exited with STATUS
# and left ARTIFACT-DIR found nothing. Fork mode exits with the last
# failed job's code, even when the run's flags ignore it: 70 for a
# timeout, 71 for an OOM, which are not findings. It reports only the last
# job's code, so an earlier job's finding may show only as its artifact:
# a crash-* or leak-* artifact fails the run whatever the status.
verdict() {
  vstatus=$1
  case $vstatus in 70|71) vstatus=0 ;; esac
  vfound=0
  report "$2" || vfound=1
  [ "$vstatus" -eq 0 ] && [ $vfound -eq 0 ]
}

case $mode in
  replay)
    for a in "$@"; do
      shift
      if [ -d "$a" ]; then
        for f in "$a"/*; do [ -f "$f" ] && set -- "$@" "$f"; done
      else
        set -- "$@" "$a"
      fi
    done
    status=0
    for f in "$@"; do
      with_lib "$(fuzzer_for "$f")" -rss_limit_mb=0 -timeout=60 "$f" || status=$?
    done
    [ $status -eq 0 ] || die "replay: finding (exit $status)"
    echo "fuzz-abi: replay: no finding"
    exit 0 ;;

  selftest)
    st=$work/selftest
    rm -rf "$st"
    mkdir -p "$st"
    # widen W TEXT: TEXT's bytes as W-bit little-endian code units.
    widen() {
      if [ "$1" = 8 ]; then printf '%s' "$2"; return; fi
      pad='\000'
      [ "$1" = 32 ] && pad='\000\000\000'
      for b in $(printf '%s' "$2" | od -An -v -to1); do
        # shellcheck disable=SC2059 # the format is the unit's escapes
        printf "\\$b$pad"
      done
    }
    # every_width ROW [FUNCTION]: runs FUNCTION W (default st_ROW, with
    # ROW's - as _) at each width W, which prints its log and returns 1 on
    # a failure, then fails the row unless it passed at all of them,
    # naming the widths it passed at. On success, prints PASS with what
    # FUNCTION put in $pass at 8 bits.
    every_width() {
      ok='' bad='' msg=''
      row=$1
      fn=${2:-st_$(echo "$1" | tr - _)}
      for w in $widths; do
        pass=
        if "$fn" "$w"; then
          ok="$ok $w"
          [ "$w" != 8 ] || msg=$pass
        else
          bad="$bad $w"
        fi
      done
      [ -z "$bad" ] || die "selftest: $row fails at$bad bits (passes at:${ok:- none})"
      echo "PASS selftest-$row (8, 16 and 32 bits): $msg"
    }
    # fail LOG MESSAGE: shows LOG, says MESSAGE, returns 1 (inside st_*).
    # The st_* functions and their helpers run only through every_width,
    # which calls them by name, so shellcheck sees no call (SC2329).
    # shellcheck disable=SC2329 # called from the st_* functions
    fail() { cat "$1"; echo "fuzz-abi: selftest ($w bits): $2" >&2; return 1; }

    # Negative: without LD_LIBRARY_PATH the loader resolves Wolfi's
    # libpcre2-W.so.0, and the harness must refuse to run.
    # shellcheck disable=SC2329 # called through every_width
    st_wolfi() {
      [ -e "/usr/lib/libpcre2-$1.so.0" ] || { echo "fuzz-abi: selftest: Wolfi's /usr/lib/libpcre2-$1.so.0 is missing (pcre2-dev)" >&2; return 1; }
      log=$st/wolfi$(sfx "$1").log
      if env -u LD_LIBRARY_PATH CG_PCRE2_ABI_PREFLIGHT=1 "$harness$(sfx "$1")" > "$log" 2>&1; then
        fail "$log" "the preflight accepted Wolfi's libpcre2"; return 1
      fi
      grep -q 'not cg-pcre2, refusing to run' "$log" \
        || { fail "$log" "wrong refusal without LD_LIBRARY_PATH"; return 1; }
      pass=$(head -n 1 "$log")
    }
    every_width wolfi
    # shellcheck disable=SC2329 # called through every_width
    st_serialize_wolfi() {
      log=$st/wolfi-ser$(sfx "$1").log
      if env -u LD_LIBRARY_PATH CG_PCRE2_ABI_PREFLIGHT=1 "$serialize$(sfx "$1")" > "$log" 2>&1 \
        || ! grep -q 'not cg-pcre2, refusing to run' "$log"; then
        fail "$log" "the serialize target ran without cg-pcre2's library"; return 1
      fi
      pass="the serialize target refuses Wolfi's libpcre2"
    }
    every_width serialize-wolfi
    # The serialize target runs its streams from the patterns file clean.
    mkdir -p "$st/no-seeds"
    # shellcheck disable=SC2329 # called through every_width
    st_serialize_clean() {
      d=$st/serialize-seeds$(sfx "$1")
      log=$st/serialize$(sfx "$1").log
      serialize_seeds "$1" "$st/no-seeds" "$d" > "$log.seeds" 2>&1 \
        || { fail "$log.seeds" "the serialize target could not write its seeds"; return 1; }
      # 38 lines, two compiles each, at least 3 streams per compile.
      n=$(find "$d" -type f | wc -l)
      [ "$n" -ge 100 ] || { fail "$log.seeds" "the serialize target wrote only $n streams from serialize-patterns.txt"; return 1; }
      # Each version-1 and other-build rewrite decoded to its pattern (the
      # writer exits 1 otherwise): two per patterns-file compile.
      r=$(sed -n 's/^serialize-seeds: \([0-9]*\) version-1 and other-build streams decode$/\1/p' "$log.seeds")
      [ "${r:-0}" -ge 50 ] || { fail "$log.seeds" "only ${r:-no} version-1 and other-build streams were decoded"; return 1; }
      status=0
      with_lib "$serialize$(sfx "$1")" -runs=0 "$d" > "$log" 2>&1 || status=$?
      if [ "$status" -ne 0 ] || ! grep -q 'INITED' "$log"; then
        tail -n 40 "$log"; echo "fuzz-abi: selftest ($1 bits): the serialize target failed on its own streams (exit $status)" >&2; return 1
      fi
      pass="$n streams run clean, $r version-1 and other-build streams decode to their patterns"
    }
    every_width serialize-clean

    # The seed converter at each width: a known engine seed (compile
    # options CASELESS, pattern "a", U+00E9, U+1F600 in UTF-8, subject
    # "zz") and one that is not UTF-8 (0xff "b") become exactly these code
    # units: little-endian, a surrogate pair at 16 bits, a unit per byte
    # for the second.
    cc -std=gnu11 -O1 -Wall -Wextra -Werror fuzz/abi/seeds.c -o "$st/seeds"
    mkdir -p "$st/engine-seed"
    printf '\010\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\007\000a\303\251\360\237\230\200zz' > "$st/engine-seed/utf8"
    printf '\010\000\000\000\000\000\000\000\000\000\000\000\000\000\000\000\002\000\377b' > "$st/engine-seed/bytes"
    # shellcheck disable=SC2329 # called through every_width
    st_seeds() {
      d=$st/converted$(sfx "$1")
      log=$st/seeds$(sfx "$1").log
      rm -rf "$d" "$d.want"
      mkdir -p "$d" "$d.want"
      "$st/seeds" "$st/engine-seed" "$d" "$1" > "$log" 2>&1 \
        || { fail "$log" "the seed converter failed"; return 1; }
      opts='\000\000\000\000\010\000\000\000'
      case $1 in
        8) u='a\303\251\360\237\230\200' b='\377b' ;;
        16) u='a\000\351\000\075\330\000\336' b='\377\000b\000' ;;
        32) u='a\000\000\000\351\000\000\000\000\366\001\000' b='\377\000\000\000b\000\000\000' ;;
      esac
      # shellcheck disable=SC2059 # the formats are the units' escapes
      printf "$opts$u" > "$d.want/utf8"
      # shellcheck disable=SC2059
      printf "$opts$b" > "$d.want/bytes"
      for k in utf8 bytes; do
        found=''
        for f in "$d"/abi-*; do
          cmp -s "$f" "$d.want/$k" && found=$f
        done
        [ -n "$found" ] || { od -An -tx1 "$d"/abi-* >> "$log"; fail "$log" "no converted seed has the expected $k units"; return 1; }
      done
      [ "$(find "$d" -type f | wc -l)" -eq 2 ] || { fail "$log" "the converter wrote other than 2 seeds"; return 1; }
      pass="known seeds convert to the expected code units"
    }
    every_width seeds

    for w in $widths; do
      build_harness "$work/harness-selftest$(sfx "$w")" "$w" -DCG_PCRE2_ABI_SELFTEST
      # The input: no options (8 zero bytes), then "(a)(?C1)|x", the pattern
      # and the subject: it matches the "a" inside itself with group 1 set
      # and a callout after it, so every exercise runs.
      { printf '\000\000\000\000\000\000\000\000'; widen "$w" '(a)(?C1)|x'; } > "$st/input$(sfx "$w")"
      # A group of three units, for the faults in a later unit of a
      # substring copy.
      { printf '\000\000\000\000\000\000\000\000'; widen "$w" '(abc)(?C1)|x'; } > "$st/input-abc$(sfx "$w")"
    done
    # A mark of 300 units, past the probe's 256-unit copy; at 16 and 32
    # bits only, as an 8-bit mark has at most 255.
    mark=$(printf '%300s' '' | tr ' ' m)
    for w in 16 32; do
      { printf '\000\000\000\000\000\000\000\000'; widen "$w" "(*MARK:$mark)a"; } > "$st/input-mark$(sfx "$w")"
    done
    # shellcheck disable=SC2329 # called from the st_* functions
    run_selftest() { # NAME WIDTH [INPUT]: runs INPUT (default input) under
      # CG_PCRE2_ABI_SELFTEST=NAME
      status=0
      log=$st/$1$(sfx "$2").log
      with_lib CG_PCRE2_ABI_SELFTEST="$1" "$work/harness-selftest$(sfx "$2")" "$st/${3:-input}$(sfx "$2")" \
        > "$log" 2>&1 || status=$?
    }
    # Positive control: the same input, nothing planted, runs clean and
    # reaches the copy and the substitution.
    # shellcheck disable=SC2329 # called through every_width
    st_clean() {
      run_selftest none "$1"
      if [ "$status" -ne 0 ] || ! grep -q 'copied substring 1 (1 units)' "$log" \
        || ! grep -q 'substituted (1)' "$log" \
        || ! grep -q 'callout block checked' "$log" \
        || ! grep -q 'DFA workspace checked' "$log"; then
        fail "$log" "the clean run failed or missed the exercises (exit $status)"; return 1
      fi
      pass="substring copies, substitution, callout blocks and DFA workspace checked"
    }
    every_width clean
    # shellcheck disable=SC2329 # called through every_width
    st_overrun() {
      run_selftest overrun "$1"
      if [ "$status" -eq 0 ] || ! grep -q 'ERROR: AddressSanitizer: heap-buffer-overflow' "$log" \
        || ! grep -q 'WRITE of size 1' "$log"; then
        fail "$log" "ASan did not report the planted overrun (exit $status)"; return 1
      fi
      pass=$(grep -m 1 'ERROR: AddressSanitizer' "$log")
    }
    every_width overrun
    # shellcheck disable=SC2329 # called through every_width
    st_guard() {
      run_selftest guard "$1"
      if [ "$status" -eq 0 ] || ! grep -q 'FINDING: pcre2_substring_copy_bynumber wrote past' "$log"; then
        fail "$log" "the guard bytes did not report the library's overrun (exit $status)"; return 1
      fi
      pass=$(grep -m 1 'FINDING' "$log")
    }
    every_width guard
    # shellcheck disable=SC2329 # called through every_width
    st_internal() {
      run_selftest internal "$1"
      if [ "$status" -eq 0 ] || ! grep -q 'FINDING: pcre2_match returned PCRE2_ERROR_INTERNAL' "$log"; then
        fail "$log" "PCRE2_ERROR_INTERNAL did not abort (exit $status)"; return 1
      fi
      pass=$(grep -m 1 'FINDING' "$log")
    }
    every_width internal
    # The other planted faults: NAME, then what the finding must say.
    # shellcheck disable=SC2329 # called through every_width
    st_planted() {
      run_selftest "$name" "$1"
      if [ "$status" -eq 0 ] || ! grep -q "FINDING: $want" "$log"; then
        fail "$log" "$name: no finding \"$want\" (exit $status)"; return 1
      fi
      pass=$(grep -m 1 'FINDING' "$log")
    }
    while read -r name want; do
      every_width "$name" st_planted
    done <<EOF
leak [1-9][0-9]* general context block(s) not freed
jitstack-leak [1-9][0-9]* general context block(s) not freed
foreign general context free of 0x[0-9a-f]*, a block it did not allocate
memdata general context free called with memory_data
workspace pcre2_dfa_match wrote past its 100-int workspace (word 0)
callout callout start_match [0-9]*, current_position 11, subject 10
copy a copy whose original was freed answers differently
copy-limit-info a copy whose original was freed answers differently from the original after a limit error
EOF
    # A limit error alone on the copy's probe is no finding.
    # shellcheck disable=SC2329 # called through every_width
    st_copy_limit() {
      run_selftest copy-limit "$1"
      if [ "$status" -ne 0 ] || ! grep -q "making the copy's probe hit the match limit" "$log" \
        || ! grep -q 'copy kind 1 checked' "$log"; then
        fail "$log" "copy-limit: a limit error alone was reported (exit $status)"; return 1
      fi
      pass="a limit error on the copy's probe alone is no finding"
    }
    every_width copy-limit
    # A change in a later unit of a substring copy is a finding, so the
    # copy checks compare every unit, not as many bytes.
    # shellcheck disable=SC2329 # called through every_width
    st_tail() {
      run_selftest "$name" "$1" input-abc
      if [ "$status" -eq 0 ] || ! grep -q 'changing unit 2 of a 3-unit' "$log" \
        || ! grep -q "FINDING: $want" "$log"; then
        fail "$log" "$name: no finding \"$want\" (exit $status)"; return 1
      fi
      pass=$(grep -m 1 'FINDING' "$log")
    }
    name=substring-copy-tail want='pcre2_substring_copy_bynumber([0-9]*): wrong copy'
    every_width "$name" st_tail
    name=substring-get-tail want='pcre2_substring_get_bynumber([0-9]*): wrong copy'
    every_width "$name" st_tail
    # The long mark (16 and 32 bits): it runs clean through the copy check,
    # and a change in its unit 256, past what the probe copies, is a
    # finding, so the probe compares the whole mark.
    for w in 16 32; do
      run_selftest mark-long "$w" input-mark
      if [ "$status" -ne 0 ] || ! grep -q 'probe read a mark of 300 units' "$log" \
        || ! grep -q 'copy kind 1 checked' "$log"; then
        cat "$log"; die "selftest: mark-long: the 300-unit mark did not run clean through the copy check ($w bits, exit $status)"
      fi
      run_selftest mark-tail "$w" input-mark
      if [ "$status" -eq 0 ] || ! grep -q 'probe read a mark of 300 units' "$log" \
        || ! grep -q 'FINDING: a copy whose original was freed answers differently' "$log"; then
        cat "$log"; die "selftest: mark-tail: a change past the probe's copy of the mark was not reported ($w bits, exit $status)"
      fi
    done
    echo "PASS selftest-mark-long (16 and 32 bits): a 300-unit mark is compared whole"
    # A JIT stack through a callback (#1566): assigned to the match context
    # and freed through the tracking allocator. The harness's JIT match
    # keeps PCRE2_DISABLE_RECURSELOOP_CHECK (BASE_MATCH_OPTIONS), which
    # upstream's JIT does not take, so neither library calls the callback
    # here; the differential driver counts its calls (fuzz/diff/README.md).
    # shellcheck disable=SC2329 # called through every_width
    st_jitstack() {
      run_selftest jitstack "$1"
      if [ "$status" -ne 0 ] || ! grep -q 'JIT stack kind 3 assigned' "$log" \
        || ! grep -q 'JIT stack callback called [0-9]* times' "$log"; then
        fail "$log" "jitstack: the JIT stack callback run failed (exit $status)"; return 1
      fi
      pass=$(grep -m 1 'JIT stack callback called' "$log")
    }
    every_width jitstack
    # LeakSanitizer: fuzzing the input with a planted leak leaves a leak-*
    # artifact (wW-leak-* at the wide widths), and the verdict fails on it
    # even with the exit status of an ignored timeout (70). The control: a
    # timeout-* artifact alone passes.
    # shellcheck disable=SC2329 # called through every_width
    st_lsan() {
      s=$(sfx "$1")
      mkdir -p "$st/lsan-corpus$s" "$st/lsan-artifacts$s" "$st/timeout-artifacts$s"
      cp "$st/input$s" "$st/lsan-corpus$s/"
      status=0
      log=$st/lsan$s.log
      with_lib CG_PCRE2_ABI_SELFTEST=lsan "$work/harness-selftest$s" -runs=1 \
        -artifact_prefix="$st/lsan-artifacts$s/$(apfx "$1")" "$st/lsan-corpus$s" > "$log" 2>&1 || status=$?
      if [ "$status" -eq 0 ] || ! grep -q 'ERROR: LeakSanitizer' "$log" \
        || ! ls "$st/lsan-artifacts$s/$(apfx "$1")"leak-* > /dev/null 2>&1; then
        fail "$log" "LeakSanitizer did not report the planted leak (exit $status)"; return 1
      fi
      if verdict 70 "$st/lsan-artifacts$s" > "$st/lsan-verdict$s.log" 2>&1; then
        fail "$st/lsan-verdict$s.log" "the verdict passed a run with a leak-* artifact"; return 1
      fi
      cp "$st/input$s" "$st/timeout-artifacts$s/$(apfx "$1")timeout-selftest"
      if ! verdict 70 "$st/timeout-artifacts$s" > "$st/timeout-verdict$s.log" 2>&1; then
        fail "$st/timeout-verdict$s.log" "the verdict failed a run with only a timeout-* artifact"; return 1
      fi
      pass="$(grep -m 1 'ERROR: LeakSanitizer' "$log"), and the verdict fails on its leak-* artifact"
    }
    every_width lsan
    # The serialize target's artifacts carry its prefix: a leak of its own
    # fails the verdict too. A planted crash in the serialize target, fuzzed
    # with its prefix as a run does: libFuzzer saves a serialize-crash-*
    # artifact (wW-serialize-crash-*), the verdict fails on it even with an
    # ignored timeout's status, and fuzzer_for sends it, and the width's
    # harness artifacts, to that width's binaries.
    for w in $widths; do
      build_serialize "$work/serialize-selftest$(sfx "$w")" "$w" -DCG_PCRE2_ABI_SELFTEST
    done
    # shellcheck disable=SC2329 # called through every_width
    st_serialize_verdict() {
      s=$(sfx "$1")
      p=$(apfx "$1")
      mkdir -p "$st/serialize-artifacts$s"
      cp "$st/input$s" "$st/serialize-artifacts$s/${p}serialize-leak-selftest"
      if verdict 70 "$st/serialize-artifacts$s" > "$st/serialize-verdict$s.log" 2>&1; then
        fail "$st/serialize-verdict$s.log" "the verdict passed a run with a ${p}serialize-leak-* artifact"; return 1
      fi
      mkdir -p "$st/serialize-crash-corpus$s" "$st/serialize-crash-artifacts$s"
      cp "$st/input$s" "$st/serialize-crash-corpus$s/"
      status=0
      log=$st/serialize-crash$s.log
      with_lib CG_PCRE2_ABI_SELFTEST=crash "$work/serialize-selftest$s" -runs=1 \
        -artifact_prefix="$st/serialize-crash-artifacts$s/${p}serialize-" \
        "$st/serialize-crash-corpus$s" > "$log" 2>&1 || status=$?
      if [ "$status" -eq 0 ] || ! ls "$st/serialize-crash-artifacts$s/${p}"serialize-crash-* > /dev/null 2>&1; then
        fail "$log" "the planted serialize crash left no ${p}serialize-crash-* artifact (exit $status)"; return 1
      fi
      if verdict 70 "$st/serialize-crash-artifacts$s" > "$st/serialize-crash-verdict$s.log" 2>&1; then
        fail "$st/serialize-crash-verdict$s.log" "the verdict passed a run with a ${p}serialize-crash-* artifact"; return 1
      fi
      for a in "$st/serialize-crash-artifacts$s/${p}"serialize-crash-*; do
        [ "$(fuzzer_for "$a")" = "$serialize$s" ] \
          || { echo "fuzz-abi: selftest ($1 bits): fuzzer_for sends ${a##*/} to $(fuzzer_for "$a"), not $serialize$s" >&2; return 1; }
      done
      [ "$(fuzzer_for "$st/${p}crash-selftest")" = "$harness$s" ] \
        || { echo "fuzz-abi: selftest ($1 bits): fuzzer_for sends ${p}crash-* to $(fuzzer_for "$st/${p}crash-selftest"), not $harness$s" >&2; return 1; }
      pass="the verdict fails on a planted serialize-crash-* artifact and a serialize-leak-* one, and fuzzer_for routes each width's artifacts"
    }
    every_width serialize-verdict
    # The POSIX target (8 bits only): it refuses Wolfi's libraries, runs its
    # seeds clean, and reports each planted fault: a write past the
    # regmatch_t array, a difference in pmatch[0] (also under REG_STARTEND
    # with nmatch 0), and a write past a short regerror buffer.
    if env -u LD_LIBRARY_PATH CG_PCRE2_ABI_PREFLIGHT=1 "$posix" > "$st/wolfi-posix.log" 2>&1 \
      || ! grep -q 'not cg-pcre2, refusing to run' "$st/wolfi-posix.log"; then
      cat "$st/wolfi-posix.log"; die "selftest: the POSIX target ran without cg-pcre2's library"
    fi
    echo "PASS selftest-posix-wolfi: the POSIX target refuses Wolfi's libpcre2"
    posix_seeds "$st/no-seeds" "$st/posix-seeds"
    n=$(find "$st/posix-seeds" -type f | wc -l)
    [ "$n" -ge 50 ] || die "selftest: the POSIX target wrote only $n seeds from posix-patterns.txt"
    status=0
    with_lib "$posix" -runs=0 "$st/posix-seeds" > "$st/posix.log" 2>&1 || status=$?
    if [ $status -ne 0 ] || ! grep -q 'INITED' "$st/posix.log"; then
      tail -n 40 "$st/posix.log"; die "selftest: the POSIX target failed on its own seeds (exit $status)"
    fi
    echo "PASS selftest-posix-clean: $n seeds run clean"
    build_posix "$work/posix-selftest" -DCG_PCRE2_ABI_SELFTEST
    # REG_EXTENDED, 2 pmatch entries, (a)|b on "ab".
    printf '\000\000\000\002\000\000\005\000(a)|bab' > "$st/posix-input"
    # REG_EXTENDED, REG_STARTEND over the whole subject with nmatch 0, (b)
    # on "abcabc".
    printf '\000\000\010\000\000\000\003\000(b)abcabc' > "$st/posix-startend-input"
    # REG_EXTENDED, byte 2's n = 3 (codes 2 and 18), 2 pmatch entries, (a)|b
    # on "c": regcomp's code is 0 and regexec's REG_NOMATCH (17), so each
    # NULL-form regerror call has a code of its own.
    printf '\000\000\060\002\000\000\005\000(a)|bc' > "$st/posix-nomatch-input"
    # NAME, the input, then what the finding must say.
    while read -r name input want; do
      status=0
      with_lib CG_PCRE2_ABI_SELFTEST="$name" "$work/posix-selftest" "$st/$input" \
        > "$st/$name.log" 2>&1 || status=$?
      if [ "$status" -eq 0 ] || ! grep -q "FINDING: $want" "$st/$name.log"; then
        cat "$st/$name.log"; die "selftest: $name: no finding \"$want\" (exit $status)"
      fi
      echo "PASS selftest-$name: $(grep -m 1 'FINDING' "$st/$name.log")"
    done <<EOF
posix-guard posix-input cg-pcre2 regexec wrote past its 2-entry regmatch_t array
posix-diff posix-input regexec: pmatch.0. is
posix-startend posix-startend-input regexec: pmatch.0. is
posix-regerror posix-input cg-pcre2 regerror(-*[0-9]*) wrote past its [0-9]*-byte buffer (guard byte 0)
posix-regerror-null-0 posix-nomatch-input cg-pcre2 regerror(0) wrote past its [0-9]*-byte buffer (guard byte 0)
posix-regerror-null-17 posix-nomatch-input cg-pcre2 regerror(17) wrote past its [0-9]*-byte buffer (guard byte 0)
posix-regerror-null-2 posix-nomatch-input cg-pcre2 regerror(2) wrote past its [0-9]*-byte buffer (guard byte 0)
posix-regerror-null-18 posix-nomatch-input cg-pcre2 regerror(18) wrote past its [0-9]*-byte buffer (guard byte 0)
EOF
    # The POSIX target's artifacts carry its prefix: a planted crash
    # fuzzed with the run's posix- prefix saves a posix-crash-* artifact,
    # and the verdict fails on it, and on a posix-leak-* one.
    mkdir -p "$st/posix-crash-corpus" "$st/posix-crash-artifacts" "$st/posix-leak-artifacts"
    cp "$st/posix-input" "$st/posix-crash-corpus/"
    status=0
    with_lib CG_PCRE2_ABI_SELFTEST=crash "$work/posix-selftest" -runs=1 \
      -artifact_prefix="$st/posix-crash-artifacts/posix-" \
      "$st/posix-crash-corpus" > "$st/posix-crash.log" 2>&1 || status=$?
    if [ $status -eq 0 ] || ! ls "$st/posix-crash-artifacts"/posix-crash-* > /dev/null 2>&1; then
      cat "$st/posix-crash.log"; die "selftest: the planted POSIX crash left no posix-crash-* artifact (exit $status)"
    fi
    if verdict 70 "$st/posix-crash-artifacts" > "$st/posix-crash-verdict.log" 2>&1; then
      cat "$st/posix-crash-verdict.log"; die "selftest: the verdict passed a run with a posix-crash-* artifact"
    fi
    cp "$st/posix-input" "$st/posix-leak-artifacts/posix-leak-selftest"
    if verdict 70 "$st/posix-leak-artifacts" > "$st/posix-leak-verdict.log" 2>&1; then
      cat "$st/posix-leak-verdict.log"; die "selftest: the verdict passed a run with a posix-leak-* artifact"
    fi
    echo "PASS selftest-posix-verdict: the verdict fails on a planted posix-crash-* artifact and a posix-leak-* one"
    # fuzzer_for sends a posix-* artifact to the POSIX binary (here its
    # selftest build), which must report the planted posix-guard finding.
    mkdir -p "$st/posix-route"
    cp "$st/posix-input" "$st/posix-route/posix-crash-selftest"
    status=0
    route=$(fuzzer_for "$st/posix-route/posix-crash-selftest" "$work/posix-selftest")
    with_lib CG_PCRE2_ABI_SELFTEST=posix-guard "$route" "$st/posix-route/posix-crash-selftest" \
      > "$st/posix-route.log" 2>&1 || status=$?
    if [ $status -eq 0 ] || ! grep -q "FINDING: cg-pcre2 regexec wrote past its 2-entry regmatch_t array" "$st/posix-route.log"; then
      cat "$st/posix-route.log"; die "selftest: fuzzer_for did not send a posix-* artifact to the POSIX target (exit $status)"
    fi
    echo "PASS selftest-posix-route: $(grep -m 1 'FINDING' "$st/posix-route.log")"
    echo "fuzz-abi: selftest PASS"
    exit 0 ;;
esac

# ------------------------------------------------------------- fuzz
seconds=${1:-${FUZZ_SECONDS:-600}}
jobs=${FUZZ_JOBS:-1}
[ "$jobs" = auto ] && jobs=$(nproc)
case $seconds$jobs in
  *[!0-9]*) die "SECONDS and FUZZ_JOBS must be numbers" ;;
esac

write_seeds "$work/seeds-abi"
for w in $widths; do
  mkdir -p "$work/corpus$(sfx "$w")" "$work/corpus-serialize$(sfx "$w")"
done
mkdir -p "$work/corpus-posix" "$work/artifacts"
rm -f "$work/artifacts"/*
# Fork mode even for one job: timeouts and OOMs do not end the run, while
# a finding (a crash) does unless FUZZ_KEEP_GOING=1.
crashes=0
[ "${FUZZ_KEEP_GOING:-0}" = 1 ] && crashes=1
# The harness gets half the time, the serialize and POSIX targets a
# quarter each; the harness's and the serialize target's are split evenly
# across the three widths; each run at least a second (libFuzzer reads 0
# as no limit).
ser_seconds=$((seconds / 4))
[ "$ser_seconds" -ge 1 ] || ser_seconds=1
posix_seconds=$ser_seconds
abi_seconds=$((seconds - ser_seconds - posix_seconds))
[ "$abi_seconds" -ge 1 ] || abi_seconds=1
abi_w=$((abi_seconds / 3))
[ "$abi_w" -ge 1 ] || abi_w=1
ser_w=$((ser_seconds / 3))
[ "$ser_w" -ge 1 ] || ser_w=1
common() { # SECONDS PREFIX
  echo -max_total_time="$1" -max_len=4096 -timeout=30 -rss_limit_mb=2560 \
    -print_final_stats=1 -artifact_prefix="$work/artifacts/$2" -fork="$jobs" \
    -ignore_crashes=$crashes -ignore_timeouts=1 -ignore_ooms=1
}
status=0
for w in $widths; do
  s=$(sfx "$w")
  echo "fuzz-abi: $w bits, $abi_w s, $jobs job(s), corpus $work/corpus$s, seeds $work/seeds-abi$s"
  hstatus=0
  # shellcheck disable=SC2046 # one word per flag
  with_lib "$harness$s" $(common "$abi_w" "$(apfx "$w")") -dict=fuzz/pcre.dict \
    "$work/corpus$s" "$work/seeds-abi$s" || hstatus=$?
  case $hstatus in 70|71) hstatus=0 ;; esac
  [ "$status" -ne 0 ] || status=$hstatus
done
for w in $widths; do
  s=$(sfx "$w")
  echo "fuzz-abi: serialize target, $w bits, $ser_w s, $jobs job(s), corpus $work/corpus-serialize$s, seeds $work/seeds-serialize$s"
  sstatus=0
  # shellcheck disable=SC2046 # one word per flag
  with_lib "$serialize$s" $(common "$ser_w" "$(apfx "$w")serialize-") \
    "$work/corpus-serialize$s" "$work/seeds-serialize$s" || sstatus=$?
  case $sstatus in 70|71) sstatus=0 ;; esac
  [ "$status" -ne 0 ] || status=$sstatus
done
echo "fuzz-abi: POSIX target, $posix_seconds s, $jobs job(s), corpus $work/corpus-posix, seeds $work/seeds-posix"
pstatus=0
# shellcheck disable=SC2046 # one word per flag
with_lib "$posix" $(common "$posix_seconds" posix-) -dict=fuzz/pcre.dict \
  "$work/corpus-posix" "$work/seeds-posix" || pstatus=$?
case $pstatus in 70|71) pstatus=0 ;; esac
[ "$status" -ne 0 ] || status=$pstatus
if verdict "$status" "$work/artifacts"; then
  echo "fuzz-abi: PASS, no finding in $seconds s"
else
  echo "fuzz-abi: FAIL (exit $status)" >&2
  exit 1
fi
