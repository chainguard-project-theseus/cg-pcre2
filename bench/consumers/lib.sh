# shellcheck shell=sh
# bench/consumers/lib.sh: sourced by each workload script (grep.sh,
# git-grep.sh, php.sh, nginx.sh), which run.sh starts with `sh`
# (README.md). It reads the settings run.sh exports:
#
#   CG_PCRE2_LIB, CG_PCRE2_ROOT  from ci/bench.sh: cg-pcre2's library, the repository
#   CB_DIR      bench/consumers (the workloads' data sub-directories)
#   CB_WORK     the scratch and cache directory, kept across runs
#   CB_TSV      the results file; every measurement appends one line
#   CB_REPS     timed runs per library and case (the median is reported)
#   CB_PERTURB  1: change cg-pcre2's output before comparing (the negative
#               check, run.sh --selftest)
#
# A workload first calls `prove PROGRAM [ARG...]`, then times a case with
# `measure WORKLOAD CASE CMD...`, or with its own medians and `report`.
# `measure` and `report` refuse to run before `prove` has passed. Each
# case also records its peak resident memory (RSS) on each library, from
# the same timed runs: `measure` through peakrss.c, a server workload with
# `hwm` before it stops the server (README.md, "Peak memory").
set -eu

die() { echo "consumers: $*" >&2; exit 1; }

: "${CG_PCRE2_LIB:?run bench/consumers/run.sh through ci/bench.sh}"
: "${CB_WORK:?run bench/consumers/run.sh through ci/bench.sh}"
: "${CB_DIR:?}" "${CB_TSV:?}" "${CB_REPS:?}" "${CG_PCRE2_ROOT:?}"
CB_PERTURB=${CB_PERTURB:-0}
# 1 once `prove` has passed in this workload. Not read from the
# environment, so a parent cannot set it for the workload.
CB_PROVED=0
CB_CACHE=$CB_WORK/cache
mkdir -p "$CB_CACHE"

# on LIB CMD...: run CMD on Wolfi's libpcre2-8 (LIB pcre2) or on cg-pcre2's
# (LIB cg-pcre2, through LD_LIBRARY_PATH as a Wolfi binary would meet it).
on() {
  case $1 in
    pcre2) shift; env -u LD_LIBRARY_PATH "$@" ;;
    cg-pcre2) shift; env LD_LIBRARY_PATH="$CG_PCRE2_LIB" "$@" ;;
    *) die "on: unknown library '$1'" ;;
  esac
}

# fetch URL SHA256 [FILE]: ci/consumers.sh's fetch, into $CB_CACHE.
fetch() { CG_PCRE2_CACHE=$CB_CACHE sh "$CG_PCRE2_ROOT/ci/consumers.sh" fetch "$@"; }

# prove PROGRAM [ARG...]: the swap is proved, not assumed. With
# LD_LIBRARY_PATH the loader initializes libpcre2-8.so.0 from $CG_PCRE2_LIB
# only (ci/consumers.sh loaded), and without it from anywhere else.
prove() {
  CG_PCRE2_WORK=$CB_WORK sh "$CG_PCRE2_ROOT/ci/consumers.sh" loaded "$@"
  ld=$(mktemp -d)
  env -u LD_LIBRARY_PATH LD_DEBUG=libs LD_DEBUG_OUTPUT="$ld/ld" \
    "$@" > /dev/null 2>&1 < /dev/null || true
  inits=$(cat "$ld"/ld.* 2> /dev/null |
    sed -n 's/.*calling init: \(.*libpcre2-8\.so.*\)$/\1/p' | sort -u)
  rm -rf "$ld"
  case $inits in
    "" | "$CG_PCRE2_LIB"/*) die "prove: $1 did not load Wolfi's libpcre2-8 without LD_LIBRARY_PATH" ;;
  esac
  CB_PROVED=1
  echo "libpcre2 loaded: $1: $inits"
}

# proved WHAT: stop unless `prove` has passed in this workload. Without
# it, a program that never loads cg-pcre2 (an RPATH, a static copy) would
# run libpcre2 on both sides and read about 1.00x.
proved() {
  [ "$CB_PROVED" = 1 ] || die "$1: the workload did not call prove, so nothing shows that cg-pcre2 was loaded"
}

# median: the median of the numbers on stdin, one per line.
median() {
  sort -g | awk '{ v[NR] = $1 }
    END { if (NR == 0) exit 1
      if (NR % 2) print v[(NR + 1) / 2]; else print (v[NR / 2] + v[NR / 2 + 1]) / 2 }'
}

# peakrss: the path of peakrss.c's program, built once into $CB_WORK.
peakrss() {
  _p=$CB_WORK/peakrss
  if [ ! -x "$_p" ] || [ "$CB_DIR/peakrss.c" -nt "$_p" ]; then
    cc -O2 -o "$_p.tmp" "$CB_DIR/peakrss.c" || die "peakrss: build failed"
    mv "$_p.tmp" "$_p"
  fi
  echo "$_p"
}

# hwm PID: the largest peak RSS in KiB (VmHWM) among PID and the
# processes below it: a server's master and its workers. That is what
# peakrss reports for a command and its children, and it counts the
# library's shared pages once, where a sum would count them per process.
# Read it before the server stops. A server that is gone fails.
hwm() {
  _k=$(cat /proc/[0-9]*/stat 2> /dev/null | awk -v root="$1" '
    { s = $0; sub(/.*\) /, "", s); split(s, f, " "); up[$1] = f[2] }
    END {
      want[root] = 1
      do { more = 0; for (p in up) if (!(p in want) && (up[p] in want)) { want[p] = 1; more = 1 } } while (more)
      for (p in want) print p
    }' | while read -r _q; do
    sed -n 's/^VmHWM:[[:space:]]*\([0-9]*\) kB$/\1/p' "/proc/$_q/status" 2> /dev/null || :
  done | awk '$1 > m { m = $1 } END { if (m > 0) print m }')
  [ -n "$_k" ] || die "hwm: no process $1"
  echo "$_k"
}

# kib_median: the median of the whole numbers on stdin, rounded to a
# whole number (an even count's middle pair can end in .5), and never in
# awk's exponent form.
kib_median() {
  sort -n | awk '{ v[NR] = $1 }
    END { if (NR == 0) exit 1
      m = (NR % 2) ? v[(NR + 1) / 2] : (v[NR / 2] + v[NR / 2 + 1]) / 2
      printf "%d\n", m + 0.5 }'
}

# now: the time in nanoseconds (GNU date: busybox's has no %N).
now() { date +%s%N; }

# summary FILE: a short description of an output, for the table: its one
# line, or its line count and SHA-256 prefix.
summary() {
  n=$(wc -l < "$1" | tr -d ' ')
  if [ "$n" -le 2 ]; then
    paste -sd ' ' "$1" | cut -c1-40
  else
    echo "$n lines, sha256 $(sha256sum "$1" | cut -c1-12)"
  fi
}

# same WORKLOAD CASE OUT2 OUT3: the libraries' outputs are identical, or
# the run fails. CB_PERTURB=1 changes cg-pcre2's first.
same() {
  [ "$CB_PERTURB" != 1 ] || echo "perturbed by --perturb" >> "$4"
  if ! cmp -s "$3" "$4"; then
    echo "--- $1 $2: pcre2 output (first lines)" >&2
    head -n 5 "$3" >&2
    echo "--- $1 $2: cg-pcre2 output (first lines)" >&2
    head -n 5 "$4" >&2
    die "MISMATCH $1 $2: the outputs differ on libpcre2 and cg-pcre2 ($3, $4)"
  fi
}

# report WORKLOAD CASE UNIT PCRE2 CG_PCRE2 OUTPUT [PCRE2_SAMPLES CG_SAMPLES
#     [PCRE2_RSS CG_RSS]]:
# one result line, appended to $CB_TSV and printed. PCRE2 and CG_PCRE2 are
# medians; the optional files hold every repetition's sample, one per line,
# which the TSV keeps for scorecard.sh's interval, and every repetition's
# peak RSS in KiB, whose medians go to columns 10 and 11 ("-" without).
# The speed-up is cg-pcre2's over libpcre2, >1 when cg-pcre2 is faster (a
# time unit is inverted).
report() {
  proved "report $1 $2"
  sp=$(awk -v u="$3" -v a="$4" -v b="$5" 'BEGIN {
    if (a <= 0 || b <= 0) { print "-"; exit }
    r = (u == "s") ? a / b : b / a
    printf (r >= 100 ? "%.0fx" : "%.2fx"), r }')
  # Columns 8 and 9: every repetition's sample, for scorecard.sh's interval.
  s8=$( [ -z "${7:-}" ] || paste -sd , "$7")
  s9=$( [ -z "${8:-}" ] || paste -sd , "$8")
  # Columns 10 and 11: the median peak RSS in KiB on each library.
  m10=- m11=-
  [ -z "${9:-}" ] || m10=$(kib_median < "$9") || die "report $1 $2: no peak RSS on pcre2"
  [ -z "${10:-}" ] || m11=$(kib_median < "${10}") || die "report $1 $2: no peak RSS on cg-pcre2"
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$1" "$2" "$3" "$4" "$5" "$sp" "$6" "$s8" "$s9" "$m10" "$m11" >> "$CB_TSV"
  printf '%-9s %-24s %-6s %10s %10s %8s  %s\n' "$1" "$2" "$3" "$4" "$5" "$sp" "$6"
}

# measure WORKLOAD CASE CMD...: CMD's stdout and exit status on each
# library, compared (`same`); then CB_REPS timed runs per library,
# alternating which goes first, each of which must give that output again;
# then `report` with the median wall times in seconds and the timed runs'
# peak RSS (peakrss.c, whose fork and exec both libraries pay alike).
# CMD runs in the current directory with its stdout in a regular file:
# GNU grep treats a stdout of /dev/null as -q.
measure() {
  proved "measure $1 $2"
  w=$1 c=$2
  shift 2
  d=$CB_WORK/out/$w
  mkdir -p "$d"
  for l in pcre2 cg-pcre2; do
    rc=0
    on "$l" "$@" > "$d/$c.$l" 2> "$d/$c.$l.err" < /dev/null || rc=$?
    echo "exit $rc" >> "$d/$c.$l"
  done
  same "$w" "$c" "$d/$c.pcre2" "$d/$c.cg-pcre2"
  : > "$d/$c.times.pcre2"
  : > "$d/$c.times.cg-pcre2"
  : > "$d/$c.rss.pcre2"
  : > "$d/$c.rss.cg-pcre2"
  pk=$(peakrss)
  i=0
  while [ "$i" -lt "$CB_REPS" ]; do
    i=$((i + 1))
    order="pcre2 cg-pcre2"
    [ $((i % 2)) = 1 ] || order="cg-pcre2 pcre2"
    for l in $order; do
      rc=0
      t0=$(now)
      on "$l" "$pk" "$d/$c.rss" "$@" > "$d/$c.timed" 2> /dev/null < /dev/null || rc=$?
      t1=$(now)
      cat "$d/$c.rss" >> "$d/$c.rss.$l"
      echo "exit $rc" >> "$d/$c.timed"
      cmp -s "$d/$c.timed" "$d/$c.pcre2" ||
        die "MISMATCH $w $c: timed run $i on $l gave another output"
      awk -v a="$t0" -v b="$t1" 'BEGIN { printf "%.4f\n", (b - a) / 1e9 }' >> "$d/$c.times.$l"
    done
  done
  report "$w" "$c" s "$(median < "$d/$c.times.pcre2")" \
    "$(median < "$d/$c.times.cg-pcre2")" "$(summary "$d/$c.pcre2")" \
    "$d/$c.times.pcre2" "$d/$c.times.cg-pcre2" "$d/$c.rss.pcre2" "$d/$c.rss.cg-pcre2"
}
