#!/bin/sh
# bench/registry/run.sh [registry-bench ARGS...]: the per-call cost of
# finding a code object's pattern (bench/registry/README.md). It runs as
# a suite of ci/bench.sh (`make bench NAME=registry`), which builds
# cg-pcre2's library and sets CG_PCRE2_LIB, CG_PCRE2_ROOT and
# CG_PCRE2_BENCH_OUT. It builds registry-bench.c against
# Wolfi's pcre2-dev, runs it on libpcre2-8 (pcre2-jit) and on cg-pcre2
# (LD_LIBRARY_PATH), and fails if the match counts differ. ARGS go to
# the program (`--threads 16 --reps 9`). `--perturb`, first, adds one to
# cg-pcre2's first match count, to check that a mismatch fails the suite.
set -eu

perturb=0
if [ "${1:-}" = --perturb ]; then perturb=1; shift; fi

die() { echo "registry: $*" >&2; exit 1; }

: "${CG_PCRE2_LIB:?run through ci/bench.sh: make bench NAME=registry}"
: "${CG_PCRE2_ROOT:?run through ci/bench.sh}" "${CG_PCRE2_BENCH_OUT:?run through ci/bench.sh}"

prog=$CG_PCRE2_ROOT/target/bench/registry-bench
mkdir -p "$(dirname "$prog")" "$CG_PCRE2_BENCH_OUT"
cc -O2 -std=c99 -Wall -Wextra -Werror -pthread -o "$prog" \
  "$CG_PCRE2_ROOT/bench/registry/registry-bench.c" -lpcre2-8 ||
  die "build failed"

arch=$(uname -m)
tsv=$CG_PCRE2_BENCH_OUT/registry-$arch.tsv
"$prog" --lib pcre2-jit "$@" > "$tsv"
LD_LIBRARY_PATH=$CG_PCRE2_LIB "$prog" --lib cg-pcre2 "$@" >> "$tsv"

txt=$CG_PCRE2_BENCH_OUT/registry-$arch.txt
rc=0
awk -F '\t' -v perturb="$perturb" '
  $1 == "pcre2-jit" { ns2[$2] = $3; n2[$2] = $5 }
  $1 == "cg-pcre2" { ns3[$2] = $3; n3[$2] = $5 + (perturb && k == 0); order[++k] = $2 }
  END {
    printf "%-14s %10s %10s %8s\n", "workload", "pcre2-jit", "cg-pcre2", "ratio"
    for (i = 1; i <= k; i++) {
      w = order[i]
      printf "%-14s %10s %10s %8.2f  (ns/call)\n", w, ns2[w], ns3[w], ns3[w] / ns2[w]
      if (n2[w] != n3[w]) { print "MISMATCH " w ": " n2[w] " != " n3[w]; bad = 1 }
    }
    exit bad
  }' "$tsv" > "$txt" || rc=$?
cat "$txt"
[ "$rc" = 0 ] || die "match counts differ between pcre2-jit and cg-pcre2"
