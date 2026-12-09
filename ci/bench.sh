#!/bin/sh
# ci/bench.sh [--selftest] [SUITE] [ARGS...]: the benchmark harness
# (bench/README.md, design 9). `make bench` runs it by hand. The on-request
# bench check (.chainguard/ci/bench.yaml, label ci/run:bench) runs it on
# shared runners, whose numbers are indicative only; it never gates a merge.
#
# Without SUITE it builds cg-pcre2's libpcre2-8.so.0 (release,
# scripts/link-so.sh) and bench/cg-pcre2-bench.c (against Wolfi's pcre2-dev),
# then runs the program four times: on Wolfi's libpcre2-8 with
# pcre2_match (pcre2) and with the JIT (pcre2-jit), and on cg-pcre2 through
# LD_LIBRARY_PATH with pcre2_match (cg-pcre2) and pcre2_jit_match
# (cg-pcre2-jit, the same matcher, design 4.7). ARGS go to the program
# (`--size 4M`, `--reps 9`, `--only 'sherlock*,compile-*'`, ...;
# `cg-pcre2-bench --list` names the workloads). It prints the environment
# (source commit, CPU, nproc, library versions) and a comparison table,
# and writes $CG_PCRE2_BENCH_OUT/cg-pcre2-bench-<arch>.tsv (the program's TSV
# lines) and .txt (what it printed). The match counts must agree across
# the four runs: a workload whose counts differ prints MISMATCH and the
# run exits 1. Counts of the form rc=N (catastrophic workloads) may differ.
#
# With SUITE (a word that does not start with -) it builds the library and
# the program, prints the environment and runs bench/SUITE/run.sh ARGS
# instead, with, in its environment:
#
#   CG_PCRE2_LIB        directory holding only cg-pcre2's libpcre2-8.so*
#   CG_PCRE2_ROOT       the repository root
#   CG_PCRE2_BENCH      the built cg-pcre2-bench program
#   CG_PCRE2_BENCH_OUT  the suite's output directory ($CG_PCRE2_BENCH_OUT/SUITE)
#
# --selftest checks the harness itself: an unknown or malformed suite name
# fails with a clear message, a suite runs with that environment, a
# perturbed count prints MISMATCH and fails, and a clean run passes.
#
# Environment: CG_PCRE2_BENCH_OUT (default target/remote-out/bench, which
# `make bench` brings back), CG_PCRE2_BENCH_SUITES (default bench, the
# directory of the suites), CG_PCRE2_BENCH_PERTURB=1 (pass --perturb to the
# cg-pcre2 run, for the self-test). Linux (glibc) only; needs cargo, cc and
# pcre2-dev.
set -eu

die() { echo "bench: $*" >&2; exit 1; }

[ -f bench/cg-pcre2-bench.c ] || die "run from the repository root"
root=$(pwd)
out=${CG_PCRE2_BENCH_OUT:-$root/target/remote-out/bench}
suites=${CG_PCRE2_BENCH_SUITES:-$root/bench}
work=$root/target/bench

# ------------------------------------------------------------- selftest
# expect_fail TEXT CMD...: CMD exits non-zero and prints TEXT.
expect_fail() {
  text=$1
  shift
  if "$@" > "$tmp/log" 2>&1; then
    cat "$tmp/log"
    die "selftest: '$*' passed, want a failure"
  fi
  grep -q -- "$text" "$tmp/log" || {
    cat "$tmp/log"
    die "selftest: '$*' failed without '$text'"
  }
  echo "ok: '$*' fails with '$text'"
}

selftest() {
  tmp=$(mktemp -d)
  trap 'rm -rf "${tmp:?}"' EXIT
  CG_PCRE2_BENCH_OUT=$tmp/out
  export CG_PCRE2_BENCH_OUT
  expect_fail "unknown suite 'no-such-suite'" sh "$0" no-such-suite
  expect_fail "bad suite name" sh "$0" ../ci
  expect_fail "bad suite name" sh "$0" Demo/x
  mkdir -p "$tmp/suites/demo"
  cat > "$tmp/suites/demo/run.sh" << 'SUITE'
set -eu
[ -f "$CG_PCRE2_LIB/libpcre2-8.so.0" ] && [ -x "$CG_PCRE2_BENCH" ]
[ -f "$CG_PCRE2_ROOT/bench/cg-pcre2-bench.c" ] && [ -d "$CG_PCRE2_BENCH_OUT" ]
LD_LIBRARY_PATH=$CG_PCRE2_LIB "$CG_PCRE2_BENCH" --version | grep -q '(cg)'
echo "demo suite ran with args: $*"
SUITE
  CG_PCRE2_BENCH_SUITES=$tmp/suites sh "$0" demo --x > "$tmp/log" 2>&1 || {
    cat "$tmp/log"
    die "selftest: the demo suite failed"
  }
  grep -q 'demo suite ran with args: --x' "$tmp/log" ||
    die "selftest: the demo suite did not run"
  echo "ok: a suite runs with CG_PCRE2_LIB, CG_PCRE2_ROOT, CG_PCRE2_BENCH and CG_PCRE2_BENCH_OUT"
  set -- --size 256K --reps 1 --only sherlock,date,short-calls,cata-atomic
  # Each source cargo prefers over build.rustflags, dropping a flag.
  fn='-C llvm-args=-align-all-functions=6'
  loops='-C llvm-args=-align-loops=64'
  host=$(rustc -vV | sed -n 's/^host: //p' | tr 'a-z-' 'A-Z_')
  expect_fail "without -C llvm-args=-align-all-functions=6" env RUSTFLAGS= sh "$0" "$@"
  expect_fail "without -C llvm-args=-align-loops=64" env RUSTFLAGS="$fn" sh "$0" "$@"
  expect_fail "without -C llvm-args=-align-loops=64" \
    env CARGO_ENCODED_RUSTFLAGS="$(printf '%s\037%s' -C llvm-args=-align-all-functions=6)" \
    RUSTFLAGS="$fn $loops" sh "$0" "$@"
  expect_fail "without -C llvm-args=-align-loops=64" \
    env "CARGO_TARGET_${host}_RUSTFLAGS=$fn" sh "$0" "$@"
  echo "ok: a library built without the pinned alignment fails"
  expect_fail MISMATCH env CG_PCRE2_BENCH_PERTURB=1 sh "$0" "$@"
  sh "$0" "$@" > "$tmp/log" 2>&1 || {
    cat "$tmp/log"
    die "selftest: a clean run failed"
  }
  echo "ok: a clean run passes"
  echo "bench selftest: ok"
}

case ${1:-} in
  --selftest) selftest; exit 0 ;;
  -h | --help) sed -n '2,/^set -eu/p' "$0" | sed '$d; s/^# \{0,1\}//'; exit 0 ;;
esac

suite=
case ${1:-} in
  "" | -*) ;;
  *) suite=$1; shift ;;
esac
if [ -n "$suite" ]; then
  case $suite in
    *[!a-z0-9-]*) die "bad suite name '$suite' (lowercase letters, digits and -)" ;;
  esac
  if [ ! -f "$suites/$suite/run.sh" ]; then
    known=$(for r in "$suites"/*/run.sh; do
      [ -f "$r" ] || continue
      d=${r%/run.sh}
      printf ' %s' "${d##*/}"
    done)
    die "unknown suite '$suite': no $suites/$suite/run.sh (suites:${known:- none})"
  fi
fi

[ -f /usr/include/pcre2.h ] || die "needs Wolfi's pcre2-dev (/usr/include/pcre2.h)"

# ------------------------------------------------------------------ build
# The code alignment .cargo/config.toml pins (bench/README.md, "Code
# alignment"). Cargo takes rustflags from exactly one source, and
# CARGO_ENCODED_RUSTFLAGS, RUSTFLAGS and any target.<triple>.rustflags
# entry (CARGO_TARGET_<TRIPLE>_RUSTFLAGS, or a CARGO_HOME config) all come
# before build.rustflags, so the check is on the rustc command cargo ran.
# With fat LTO, cg-pcre2-capi's invocation generates the code of every crate,
# so its flags decide the layout. A library built without them does not
# compare with main's.
mkdir -p "$work"
cargo clean --release -p cg-pcre2-capi
cargo build --locked --release -p cg-pcre2-capi -v > "$work/build.log" 2>&1 || {
  cat "$work/build.log" >&2
  die "cargo build failed"
}
# -a: the log is text even with a NUL or a byte the locale cannot decode,
# where grep would print "Binary file ... matches" in place of the line.
rustc_line=$(LC_ALL=C grep -aF 'Running' "$work/build.log" | LC_ALL=C grep -aF -e '--crate-name cg_pcre2_capi ') ||
  die "no rustc command for cg-pcre2-capi in $work/build.log"
for f in -align-all-functions=6 -align-loops=64; do
  case $rustc_line in
    *"llvm-args=$f"*) ;;
    *) die "cg-pcre2-capi was built without -C llvm-args=$f: CARGO_ENCODED_RUSTFLAGS, RUSTFLAGS or a target rustflags entry replaced the flags in .cargo/config.toml; include both flags there (bench/README.md, \"Code alignment\")" ;;
  esac
done
sh scripts/link-so.sh release
lib=$work/lib
rm -rf "${work:?}/lib"
mkdir -p "$lib" "$out"
cp -P "$(sh scripts/target-dir.sh)"/release/libpcre2-8.so* "$lib/"
prog=$work/cg-pcre2-bench
cc -O2 -std=c99 -Wall -Wextra -Werror -o "$prog" bench/cg-pcre2-bench.c -lpcre2-8

# ------------------------------------------------------------ environment
# The source: the commit when .git is usable, else (a worktree whose .git
# points outside the tree) the git tree id of the files, which equals
# `git rev-parse HEAD^{tree}` for a clean tree.
source_id() {
  if c=$(git -c safe.directory='*' rev-parse --verify -q HEAD 2> /dev/null); then
    if [ -n "$(git -c safe.directory='*' status --porcelain 2> /dev/null)" ]; then
      echo "commit $c, with local changes"
    else
      echo "commit $c"
    fi
    return
  fi
  g=$(mktemp -d)
  if git init -q "$g" 2> /dev/null &&
    GIT_DIR=$g/.git GIT_WORK_TREE=$root git -c safe.directory='*' add -A 2> /dev/null &&
    t=$(GIT_DIR=$g/.git git write-tree 2> /dev/null); then
    echo "tree $t (no usable .git: compare with git rev-parse HEAD^{tree})"
  else
    echo "unknown (no git)"
  fi
  rm -rf "${g:?}"
}

cpu_model() {
  m=$(sed -n 's/^model name[[:space:]]*: //p' /proc/cpuinfo 2> /dev/null | head -n 1)
  if [ -z "$m" ]; then
    impl=$(sed -n 's/^CPU implementer[[:space:]]*: //p' /proc/cpuinfo 2> /dev/null | head -n 1)
    part=$(sed -n 's/^CPU part[[:space:]]*: //p' /proc/cpuinfo 2> /dev/null | head -n 1)
    case $impl/$part in
      0x41/0xd0c) m="Arm Neoverse-N1" ;;
      0x41/0xd40) m="Arm Neoverse-V1" ;;
      0x41/0xd49) m="Arm Neoverse-N2" ;;
      0x41/0xd4f) m="Arm Neoverse-V2" ;;
      0x41/0xd8e) m="Arm Neoverse-N3" ;;
      0x41/0xd84) m="Arm Neoverse-V3" ;;
      0x61/*) m="Apple" ;;
      *) m="unknown" ;;
    esac
    m="$m (CPU implementer $impl, part $part)"
  fi
  echo "$m"
}

arch=$(uname -m)
pcre2_version=$("$prog" --version)
cg_pcre2_version=$(LD_LIBRARY_PATH=$lib "$prog" --version)
env_report() {
  echo "source:    $(source_id)"
  echo "date:      $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "machine:   $arch, $(cpu_model), nproc $(nproc)"
  echo "kernel:    $(uname -r)"
  pkg=$(apk info -W /usr/lib/libpcre2-8.so.0 2> /dev/null | sed -n 's/.* is owned by //p')
  echo "libpcre2:  $pcre2_version (${pkg:-package unknown})" | tr '\t' ' '
  echo "cg-pcre2:     $cg_pcre2_version" | tr '\t' ' '
  echo "cc:        $(cc --version | head -n 1)"
  echo "rustc:     $(rustc --version)"
}

# ------------------------------------------------------------------ suite
if [ -n "$suite" ]; then
  env_report
  mkdir -p "$out/$suite"
  echo "== suite $suite: $suites/$suite/run.sh $*"
  CG_PCRE2_LIB=$lib CG_PCRE2_ROOT=$root CG_PCRE2_BENCH=$prog \
    CG_PCRE2_BENCH_OUT=$out/$suite sh "$suites/$suite/run.sh" "$@"
  exit
fi

# -------------------------------------------------------------------- run
tsv=$out/cg-pcre2-bench-$arch.tsv
txt=$out/cg-pcre2-bench-$arch.txt
corpus1=tests/upstream/testdata/testinput1
corpus2=tests/upstream/testdata/testinput2
env_report | tee "$txt"
echo "args:      ${*:-(defaults)}" | tee -a "$txt"
: > "$tsv"
for run in pcre2:interp pcre2:jit cg-pcre2:interp cg-pcre2:jit; do
  l=${run%:*} mode=${run#*:}
  echo "== $l $mode" >&2
  if [ "$l" = cg-pcre2 ]; then
    perturb=
    [ "${CG_PCRE2_BENCH_PERTURB:-}" != 1 ] || [ "$mode" != interp ] || perturb=--perturb
    LD_LIBRARY_PATH=$lib "$prog" --lib "$l" --mode "$mode" --expect cg-pcre2 \
      --corpus "$corpus1" --corpus "$corpus2" ${perturb:+"$perturb"} "$@" >> "$tsv" ||
      die "cg-pcre2-bench failed for $l $mode"
  else
    "$prog" --lib "$l" --mode "$mode" --expect pcre2 \
      --corpus "$corpus1" --corpus "$corpus2" "$@" >> "$tsv" ||
      die "cg-pcre2-bench failed for $l $mode"
  fi
done

# The comparison: one row per workload, the four values, cg-pcre2's speed-up
# (its pcre2_match run) over each libpcre2 mode (>1: cg-pcre2 is faster;
# MB/s values are rates, the others times) and the count, after checking
# the counts.
status=0
awk -F '\t' '
  BEGIN { nk = split("pcre2/interp pcre2/jit cg-pcre2/interp cg-pcre2/jit", keys, " ") }
  {
    w = $3; k = $1 "/" $2
    if (!(w in unit)) { order[++nw] = w; unit[w] = $5 }
    val[w, k] = $4; cnt[w, k] = $6; has[w, k] = 1
  }
  function ratio(w, base,   a, b, t) {
    if (!has[w, base] || !has[w, "cg-pcre2/interp"]) return "-"
    a = val[w, "cg-pcre2/interp"] + 0; b = val[w, base] + 0
    if (unit[w] != "MB/s") { t = a; a = b; b = t }
    if (b <= 0 || a <= 0) return "-"
    return sprintf(a / b >= 100 ? "%.0fx" : "%.2fx", a / b)
  }
  function num(v) {
    v += 0
    if (v >= 1000) return sprintf("%.0f", v)
    if (v >= 10) return sprintf("%.1f", v)
    if (v >= 0.01) return sprintf("%.3f", v)
    return sprintf("%.2e", v)
  }
  function show(w, k) { return has[w, k] ? num(val[w, k]) : "-" }
  END {
    fmt = "%-26s %-5s %10s %10s %10s %10s %8s %8s  %s\n"
    printf fmt, "workload", "unit", "pcre2", "pcre2-jit", "cg-pcre2", "cg-pcre2-jit", \
      "vs pcre2", "vs jit", "count"
    bad = 0
    for (i = 1; i <= nw; i++) {
      w = order[i]; ref = ""; nrc = 0; n = 0; mism = ""
      for (j = 1; j <= nk; j++) {
        k = keys[j]
        if (!has[w, k]) continue
        n++
        if (cnt[w, k] ~ /^rc=/) { nrc++; continue }
        if (ref == "") ref = cnt[w, k]
        else if (cnt[w, k] != ref) mism = "counts differ"
      }
      if (nrc > 0 && nrc < n) mism = "some runs give a return code, some a count"
      if (has[w, "pcre2/interp"] != has[w, "cg-pcre2/interp"] ||
          has[w, "pcre2/jit"] != has[w, "cg-pcre2/jit"])
        mism = "missing from one library"
      # Return codes: shown when the runs agree, else noted (allowed).
      rcs = ""; rcdiff = 0
      for (j = 1; j <= nk; j++) {
        k = keys[j]
        if (!has[w, k] || cnt[w, k] !~ /^rc=/) continue
        if (rcs == "") rcs = cnt[w, k]
        else if (cnt[w, k] != rcs) rcdiff = 1
      }
      count = ref
      if (nrc) count = rcdiff ? "rc differs (allowed)" : rcs
      printf fmt, w, unit[w], show(w, "pcre2/interp"), show(w, "pcre2/jit"), \
        show(w, "cg-pcre2/interp"), show(w, "cg-pcre2/jit"), ratio(w, "pcre2/interp"), \
        ratio(w, "pcre2/jit"), count
      detail = ""
      for (j = 1; j <= nk; j++)
        if (has[w, keys[j]]) detail = detail " " keys[j] "=" cnt[w, keys[j]]
      if (mism != "") { bad = 1; notes = notes "MISMATCH " w ": " mism ":" detail "\n" }
      else if (rcdiff) notes = notes "differs (allowed): " w ":" detail "\n"
    }
    printf "%s", notes
    printf "vs pcre2, vs jit: cg-pcre2 (pcre2_match) over pcre2 and pcre2-jit, >1 is faster\n"
    exit bad
  }
' "$tsv" > "$work/table" || status=$?
tee -a "$txt" < "$work/table"
echo "results: $tsv, $txt"
if [ "$status" != 0 ]; then
  echo "bench: MISMATCH: the libraries disagree on a match count" >&2
  exit 1
fi
