#!/bin/sh
# tests/robustness/run.sh [PROFILE]: the robustness tests (gates 11 and 12
# of the release-readiness playbook; tests/robustness/README.md).
#
# Builds the cg-pcre2-capi libraries as ci/abi.sh does (or uses
# CG_PCRE2_LIBDIR, a directory that already holds libpcre2-8.so.0), then
# compiles every tests/robustness/*.c once against include/pcre2.h and
# runs it twice: against cg-pcre2's libpcre2-8.so.0, and against Wolfi's
# libpcre2 (CG_PCRE2_UPSTREAM_LIBDIR, default /usr/lib, from the pcre2
# package). A run fails if it exits non-zero (a FAIL line, or a signal),
# or if it loaded the other library. The two runs' stdout must be
# identical; stderr is for what may differ, such as allocation counts.
#
# A test whose source says "robustness: dlopen" is linked without
# -lpcre2-8 and loads the library itself. A test NAME.c with a
# NAME.shim.c beside it runs with that file, built as a shared library,
# in LD_PRELOAD. Every other tests/robustness/*.sh runs once, as
# `sh SCRIPT LIBDIR UPSTREAM_LIBDIR`, and passes when it exits 0.
#
# Without Wolfi's libpcre2 the comparison prints a SKIP line, unless
# CG_PCRE2_EXPECT_UPSTREAM=1, which makes it a failure (for CI).
#
# Every run gets an 8 MiB stack (ulimit -s 8192), the default, so a deep
# input that recursed natively would crash here whatever the caller's
# limit.
#
# Linux only; runs by hand. TODO(#1606): CI runs it
# once #1630 lands.
set -eu
profile=${1:-release}
if [ -n "${CG_PCRE2_LIBDIR:-}" ]; then
  out=$CG_PCRE2_LIBDIR
else
  flag=
  [ "$profile" = release ] && flag=--release
  cargo build --locked $flag -p cg-pcre2-capi
  sh scripts/link-so.sh "$profile"
  out=$(sh scripts/target-dir.sh)/$profile
fi
[ -e "$out/libpcre2-8.so.0" ] || { echo "FAIL: no libpcre2-8.so.0 in $out"; exit 1; }
updir=${CG_PCRE2_UPSTREAM_LIBDIR:-/usr/lib}
bindir=$out/robustness
mkdir -p "$bindir"

fail=0
bad() { echo "FAIL: $*"; fail=1; }

have_upstream=0
if [ -e "$updir/libpcre2-8.so.0" ]; then
  have_upstream=1
elif [ "${CG_PCRE2_EXPECT_UPSTREAM:-}" = 1 ]; then
  bad "no Wolfi libpcre2-8.so.0 in $updir (CG_PCRE2_EXPECT_UPSTREAM=1)"
fi

# run_one NAME LIBDIR WANT BIN [PRELOAD]: runs BIN with LIBDIR first on
# the search path (and PRELOAD in LD_PRELOAD); WANT is cg (the library
# must say cg-pcre2) or upstream (it must not). Writes
# $bindir/NAME.WANT.out and .err.
run_one() {
  rc=0
  # shellcheck disable=SC3045 # dash and busybox sh both have ulimit -s
  (ulimit -s 8192 && LD_PRELOAD=${5:-} LD_LIBRARY_PATH=$2 exec "$4") \
    > "$bindir/$1.$3.out" 2> "$bindir/$1.$3.err" || rc=$?
  lib=$(sed -n 's/^library: //p' "$bindir/$1.$3.err" | head -n 1)
  echo "$1 under $3 ($lib): exit $rc"
  case $3:$lib in
    cg:*"(cg)"*) ;;
    cg:*) bad "$1: the cg-pcre2 run loaded '$lib'" ;;
    upstream:*"(cg)"* | upstream:) bad "$1: the upstream run loaded '$lib'" ;;
  esac
  if [ "$rc" != 0 ]; then
    [ "$rc" -gt 128 ] && echo "$1 under $3: killed by signal $((rc - 128))"
    bad "$1 under $3 exited $rc"
    grep '^FAIL' "$bindir/$1.$3.out" | head -n 20
    tail -n 5 "$bindir/$1.$3.err"
  fi
  return 0
}

ran=0
for t in tests/robustness/*.c; do
  case $t in *.shim.c) continue ;; esac
  name=$(basename "$t" .c)
  bin=$bindir/$name
  echo "== $t"
  link='-Wl,--no-as-needed -lpcre2-8 -Wl,--as-needed'
  grep -q 'robustness: dlopen' "$t" && link=
  # shellcheck disable=SC2086 # LINK is a word list
  if ! cc -std=c99 -D_GNU_SOURCE -Wall -Wextra -Werror -Iinclude -o "$bin" "$t" \
      -L"$out" $link -lpthread -ldl; then
    bad "$t does not compile"
    continue
  fi
  pre=
  shim=tests/robustness/$name.shim.c
  if [ -e "$shim" ]; then
    pre=$bindir/$name.shim.so
    cc -shared -fPIC -std=c99 -D_GNU_SOURCE -Wall -Wextra -Werror -Iinclude -o "$pre" \
      "$shim" -ldl || { bad "$shim does not compile"; continue; }
  fi
  run_one "$name" "$out" cg "$bin" "$pre"
  if [ "$have_upstream" = 1 ]; then
    run_one "$name" "$updir" upstream "$bin" "$pre"
    if ! diff -u "$bindir/$name.upstream.out" "$bindir/$name.cg.out" > "$bindir/$name.diff"; then
      bad "$name: cg-pcre2's output differs from libpcre2's (- libpcre2, + cg-pcre2):"
      cat "$bindir/$name.diff"
    fi
  else
    echo "SKIP $name-compare: no Wolfi libpcre2-8.so.0 in $updir"
  fi
  ran=$((ran + 1))
done
[ "$ran" -gt 0 ] || bad "no tests ran from tests/robustness/"

for s in tests/robustness/*.sh; do
  [ "$s" = tests/robustness/run.sh ] && continue
  echo "== $s"
  up=
  [ "$have_upstream" = 1 ] && up=$updir
  sh "$s" "$out" "$up" || bad "$s"
  ran=$((ran + 1))
done

if [ "$fail" != 0 ]; then
  echo "FAIL: robustness"
  exit 1
fi
echo "PASS: robustness ($ran test(s))"
