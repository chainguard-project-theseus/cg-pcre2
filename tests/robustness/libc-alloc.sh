#!/bin/sh
# tests/robustness/libc-alloc.sh LIBDIR [UPSTREAM_LIBDIR]: libc's own
# allocator failing (gate 11 of the release-readiness playbook: under
# injected allocation failure every entry point returns upstream's error,
# never aborts; tests/robustness/README.md).
#
# Builds libc-alloc/fail.c as an LD_PRELOAD allocator and runs
# libc-alloc/sweep.c under it against each library: every scenario's
# call with libc's n-th allocation failing, for every n until the call
# succeeds. A failing call must return libpcre2's error there or give
# the answer it gives with no failure, and both libraries' answers must
# be the same.
#
# libpcre2 never aborts. Where cg-pcre2 cannot make an allocation
# fallible, the call aborts (#1658; TODO(#1658): ABI-048 documents these
# once it lands): each such abort is sorted by the
# failed allocation's call stack (addr2line over LIBDIR's library) into
#   box    one Box or Arc made with Box::new or Arc::new,
#   tls    std's setup of a thread-local on a thread's first call,
#   crate  an allocation inside a third-party crate,
#   vec    anything else (a vector or slice: these must be fallible),
# keyed by the innermost cg-pcre2 source file on the stack (for crate,
# the crate's name). libc-alloc.allow lists the keys that may abort. An
# abort not on the list fails the test, and so does a row no abort
# matched: the list only shrinks.
set -eu
lib=$1
up=${2:-}
here=$(dirname "$0")
out=$lib/robustness/libc-alloc
mkdir -p "$out"
command -v addr2line > /dev/null || { echo "FAIL: libc-alloc needs addr2line (binutils)"; exit 1; }
cc -shared -fPIC -std=c99 -D_GNU_SOURCE -Wall -Wextra -Werror -o "$out/fail.so" "$here/libc-alloc/fail.c"
cc -std=c99 -D_GNU_SOURCE -Wall -Wextra -Werror -Iinclude -o "$out/sweep" "$here/libc-alloc/sweep.c" \
  -L"$lib" -Wl,--no-as-needed -lpcre2-posix -lpcre2-8 -Wl,--as-needed -ldl

fail=0
bad() { echo "FAIL: $*"; fail=1; }

# run WHO LIBDIR: the sweep against LIBDIR's library.
run() {
  rc=0
  # shellcheck disable=SC3045 # dash and busybox sh both have ulimit -s
  (ulimit -s 8192 && LD_PRELOAD=$out/fail.so LD_LIBRARY_PATH=$2 exec "$out/sweep") \
    > "$out/$1.out" 2> "$out/$1.err" || rc=$?
  echo "libc-alloc under $1: exit $rc"
  if [ "$rc" != 0 ] || grep -q '^FAIL' "$out/$1.out"; then
    bad "libc-alloc under $1 exited $rc"
    grep '^FAIL' "$out/$1.out" | head -n 20
  fi
}

run cg "$lib"

# The aborts' keys, one line per abort: KEY<TAB>SCENARIO N.
: > "$out/aborts"
awk '/^frame /{f = f " " $3; next} /^abort /{print $2 " " $3 "|" f; f = ""}' "$out/cg.err" |
  while IFS='|' read -r what frames; do
    # shellcheck disable=SC2086 # FRAMES is a word list
    key=$(addr2line -a -f -i -C -e "$lib/libpcre2-8.so.0" $frames < /dev/null | awk '
      /^0x/ {next}
      { if (fn == "") { fn = $0; next } loc = $0; name = fn; fn = "" }
      loc ~ /thread_local/ {tls = 1}
      loc ~ /boxed\.rs|sync\.rs|rc\.rs/ && name ~ /^(box_new|new<|new_uninit)/ {box = 1}
      loc ~ /\/registry\/src\/|\/vendor\// {
        n = split(loc, p, "/")
        for (i = 1; i < n; i++) if (p[i] == "src" && p[i - 1] ~ /^index|^vendor$/) c = p[i + 1]
        if (c == "") for (i = 1; i < n; i++) if (p[i] ~ /-[0-9]+\.[0-9]+/) { c = p[i]; break }
        sub(/-[0-9]+\.[0-9]+.*/, "", c)
        print "crate " c; found = 1; exit
      }
      loc ~ /\/crates\/cg-pcre2/ {
        sub(/.*\/crates\//, "crates/", loc); sub(/:.*/, "", loc)
        print (tls ? "tls" : box ? "box" : "vec") " " loc; found = 1; exit
      }
      END { if (!found) print "unknown -" }')
    printf '%s\t%s\n' "$key" "$what" >> "$out/aborts"
  done
grep -v '^#' "$here/libc-alloc.allow" | awk 'NF {print $1 " " $2}' | sort -u > "$out/allowed"
cut -f1 "$out/aborts" | sort -u > "$out/seen"
comm -23 "$out/seen" "$out/allowed" > "$out/new"
comm -13 "$out/seen" "$out/allowed" > "$out/gone"
while read -r k; do
  bad "an abort not on libc-alloc.allow: $k ($(grep -F "$k	" "$out/aborts" | head -n 3 | cut -f2 | tr '\n' ',')...)"
done < "$out/new"
while read -r k; do
  bad "libc-alloc.allow lists $k, which no longer aborts: remove the row"
done < "$out/gone"
echo "libc-alloc: $(wc -l < "$out/aborts") abort(s) under cg-pcre2, at $(wc -l < "$out/seen") listed site(s)"

if [ -n "$up" ] && [ -e "$up/libpcre2-8.so.0" ]; then
  run upstream "$up"
  if grep -q '^abort ' "$out/upstream.err"; then
    bad "libpcre2 aborted: $(grep '^abort ' "$out/upstream.err" | head -n 3 | tr '\n' ' ')"
  fi
  grep -q '(cg)' "$out/upstream.err" && bad "the upstream run loaded cg-pcre2"
  if ! diff -u "$out/upstream.out" "$out/cg.out" > "$out/diff"; then
    bad "cg-pcre2's answers differ from libpcre2's (- libpcre2, + cg-pcre2):"
    cat "$out/diff"
  fi
elif [ "${CG_PCRE2_EXPECT_UPSTREAM:-}" = 1 ]; then
  bad "no Wolfi libpcre2-8.so.0 to compare with (CG_PCRE2_EXPECT_UPSTREAM=1)"
else
  echo "SKIP libc-alloc-compare: no Wolfi libpcre2-8.so.0"
fi
[ "$fail" = 0 ]
