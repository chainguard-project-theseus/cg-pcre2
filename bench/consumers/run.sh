#!/bin/sh
# bench/consumers/run.sh [--only W[,W...]] [--reps N] [--size MiB]
#     [--duration T] [--perturb] | --selftest
# The consumer workloads (README.md, design 9): Wolfi programs that use
# libpcre2-8, each timed on Wolfi's libpcre2-8 and on cg-pcre2's
# libpcre2-8.so.0 (LD_LIBRARY_PATH). `make bench NAME=consumers ARGS=...`
# runs it through ci/bench.sh, which builds cg-pcre2 and sets CG_PCRE2_LIB,
# CG_PCRE2_ROOT and CG_PCRE2_BENCH_OUT.
#
# Workloads (one data sub-directory and one script each): grep (grep -P
# over a generated log), git-grep (git grep -P over the Linux tree, C and
# UTF-8 locales), php (preg_* microbenchmarks), nginx (wrk against 50
# regex locations), libselinux (matchpathcon label lookups),
# systemd (journalctl --grep), haproxy (wrk against regex ACLs and a
# map_regm), modsecurity (the OWASP CRS over generated requests),
# suricata (pcre rules over a pcap, and loading a large rule set),
# varnish (wrk against VCL regex work), glib (GRegex match, replace and
# split through a driver linked to libglib) and apache2 (wrk against 50
# mod_rewrite rules, in httpd.conf and in .htaccess). Each first checks
# that its output is identical on both libraries, and fails the run with
# MISMATCH otherwise.
#
#   --only W,...   the workloads to run (default: all)
#   --reps N       timed runs per library and case, median reported (5)
#   --size MiB     the grep log's size (256; below 200 is not reportable)
#   --duration T   each wrk run's duration (10s)
#   --perturb      change cg-pcre2's output before each comparison: the run
#                  must fail with MISMATCH (the negative check)
#   --selftest     check the above on a small grep run, that a bad
#                  option or workload is refused, and that a workload
#                  without `prove` fails
#
# Results: $CG_PCRE2_BENCH_OUT/consumers-<arch>.tsv (one line per case:
# workload, case, unit, pcre2, cg-pcre2, speed-up, output, each library's
# samples, each library's median peak RSS in KiB), .txt (the
# printed report) and scorecard-<arch>.md (scorecard.sh on this run). Scratch, downloads, the log, the Linux tree and wrk stay
# in target/bench/consumers. Needs root and apk to install the Wolfi
# packages the workloads use.
set -eu

die() { echo "consumers: $*" >&2; exit 1; }

: "${CG_PCRE2_LIB:?run through ci/bench.sh: make bench NAME=consumers}"
: "${CG_PCRE2_ROOT:?run through ci/bench.sh}" "${CG_PCRE2_BENCH_OUT:?run through ci/bench.sh}"
here=$CG_PCRE2_ROOT/bench/consumers
all="grep git-grep php nginx libselinux systemd haproxy modsecurity suricata varnish glib apache2"

# ------------------------------------------------------------- selftest
selftest() {
  tmp=$(mktemp -d)
  trap 'rm -rf "${tmp:?}"' EXIT
  # expect_fail TEXT ARG...: run.sh ARG... fails and prints TEXT.
  expect_fail() {
    text=$1
    shift
    if CG_PCRE2_BENCH_OUT=$tmp/out sh "$0" "$@" > "$tmp/log" 2>&1; then
      cat "$tmp/log"
      die "selftest: 'run.sh $*' passed, want a failure"
    fi
    grep -q -- "$text" "$tmp/log" || {
      cat "$tmp/log"
      die "selftest: 'run.sh $*' failed without '$text'"
    }
    echo "ok: 'run.sh $*' fails with '$text'"
  }
  expect_fail "unknown workload 'no-such'" --only grep,no-such
  expect_fail "--reps wants a positive number" --reps 0
  expect_fail "unknown option" --bogus
  expect_fail "MISMATCH grep literal" --only grep --size 4 --reps 1 --perturb
  CG_PCRE2_BENCH_OUT=$tmp/out sh "$0" --only grep --size 4 --reps 1 > "$tmp/log" 2>&1 || {
    cat "$tmp/log"
    die "selftest: a clean grep run failed"
  }
  n=$(grep -c '^grep' "$tmp/out/consumers-$(uname -m).tsv")
  [ "$n" = 5 ] || die "selftest: a clean grep run reported $n cases, want 5"
  # Every case keeps both libraries' samples (columns 8 and 9), one per rep,
  # and their peak RSS in KiB (columns 10 and 11).
  [ "$(awk -F '\t' '/^grep/ && NF == 11 && $8 != "" && $9 != ""' \
    "$tmp/out/consumers-$(uname -m).tsv" | wc -l)" = 5 ] ||
    die "selftest: a clean grep run did not keep each case's samples"
  [ "$(awk -F '\t' '/^grep/ && $10 ~ /^[1-9][0-9]*$/ && $11 ~ /^[1-9][0-9]*$/' \
    "$tmp/out/consumers-$(uname -m).tsv" | wc -l)" = 5 ] ||
    die "selftest: a clean grep run did not record each case's peak RSS"
  echo "ok: a clean grep run passes and reports 5 cases"
  if ! grep -q "^cg-pcre2 loaded: .*grep: $CG_PCRE2_LIB/" "$tmp/log" || ! grep -q '^libpcre2 loaded: .*grep: ' "$tmp/log"; then
    cat "$tmp/log"
    die "selftest: the clean grep run did not prove the swap"
  fi
  echo "ok: the clean grep run proves cg-pcre2 loaded with LD_LIBRARY_PATH and libpcre2 without"
  # lib.sh's peak RSS helpers. hwm: a shell whose child, an awk holding
  # 32 MiB, has the larger peak, so the answer must come from the child.
  lib() { CB_DIR=$here CB_WORK=$tmp/work CB_TSV=$tmp/w.tsv CB_REPS=1 sh -c '. "$CB_DIR/lib.sh"; "$@"' sh "$@"; }
  sh -c 'awk '"'"'BEGIN { s = sprintf("%33554432s", ""); system("sleep 5") }'"'"' & wait' &
  sp=$!
  sleep 1
  k=$(lib hwm "$sp") || die "selftest: hwm failed on a live process"
  kill "$sp" 2> /dev/null || :
  [ "$k" -ge 32768 ] || die "selftest: hwm gave $k KiB, want the child's 32768 or more"
  ! lib hwm 999999999 > /dev/null 2>&1 || die "selftest: hwm of no process did not fail"
  echo "ok: hwm reads a child's peak RSS and fails on no process"
  for c in "5000 5001:5001" "2000000 2000001:2000001" "7 5 6:6"; do
    got=$(echo "${c%%:*}" | tr ' ' '\n' | lib kib_median)
    [ "$got" = "${c#*:}" ] || die "selftest: kib_median of ${c%%:*} gave $got, want ${c#*:}"
  done
  echo "ok: kib_median gives whole KiB for an even count and a large value"
  # Workloads that skip prove: measure and report must refuse them.
  mkdir -p "$tmp/w"
  # shellcheck disable=SC2016 # expanded by the workload
  printf '. "$CB_DIR/lib.sh"\nmeasure noprove count seq 1 10\n' > "$tmp/w/noprove.sh"
  # shellcheck disable=SC2016 # expanded by the workload
  printf '. "$CB_DIR/lib.sh"\nreport server get req/s 100 100 ok\n' > "$tmp/w/server.sh"
  for w in noprove:"measure noprove count" server:"report server get"; do
    f=${w%%:*} text="${w#*:}: the workload did not call prove"
    if CB_DIR=$here CB_WORK=$tmp/work CB_TSV=$tmp/w.tsv CB_REPS=1 sh "$tmp/w/$f.sh" > "$tmp/log" 2>&1; then
      cat "$tmp/log"
      die "selftest: the $f workload passed without prove"
    fi
    grep -q -- "$text" "$tmp/log" || { cat "$tmp/log"; die "selftest: the $f workload failed without '$text'"; }
    [ ! -s "$tmp/w.tsv" ] || die "selftest: the $f workload wrote a result without prove"
    echo "ok: a workload that skips prove fails with '$text'"
  done
  sh "$here/scorecard.sh" --selftest
  echo "consumers selftest: ok"
}

# -------------------------------------------------------------- options
only=$all reps=5 size=256 duration=10s perturb=0
while [ $# -gt 0 ]; do
  case $1 in
    --selftest) selftest; exit 0 ;;
    --only) only=$(printf '%s' "${2:?--only wants a list}" | tr ',' ' '); shift ;;
    --reps) reps=${2:-}; shift ;;
    --size) size=${2:-}; shift ;;
    --duration) duration=${2:-}; shift ;;
    --perturb) perturb=1 ;;
    -h | --help) sed -n '2,/^set -eu/p' "$0" | sed '$d; s/^# \{0,1\}//'; exit 0 ;;
    *) die "unknown option '$1' (--help lists them)" ;;
  esac
  shift
done
case $reps in "" | *[!0-9]* | 0*) die "--reps wants a positive number, not '$reps'" ;; esac
case $size in "" | *[!0-9]* | 0*) die "--size wants a positive number of MiB, not '$size'" ;; esac
case $duration in "" | *[!0-9smh]*) die "--duration wants a wrk time such as 10s, not '$duration'" ;; esac
for w in $only; do
  case " $all " in
    *" $w "*) ;;
    *) die "unknown workload '$w' (workloads: $all)" ;;
  esac
done

# ------------------------------------------------------------- packages
# Wolfi packages each workload needs beyond the dev container's, installed
# with apk when missing. coreutils: GNU date (+%N) for the timings.
packages="coreutils curl"
for w in $only; do
  case $w in
    git-grep) packages="$packages xz" ;;
    php) packages="$packages php-8.5" ;;
    nginx) packages="$packages nginx-mainline luajit luajit-dev openssl-dev" ;;
    libselinux) packages="$packages libselinux libselinux-dev bzip2 findutils pcre2-dev" ;;
    systemd) packages="$packages systemd systemd-journal-remote" ;;
    haproxy) packages="$packages haproxy-3.4 luajit luajit-dev openssl-dev" ;;
    modsecurity) packages="$packages modsecurity modsecurity-config owasp-modsecurity-crs-4" ;;
    suricata) packages="$packages python-3.13 yaml-dev jansson-dev libpcap-dev zlib-dev lz4-dev libcap-ng-dev libmagic-dev" ;;
    varnish) packages="$packages varnish luajit luajit-dev openssl-dev" ;;
    glib) packages="$packages glib-dev pkgconf" ;;
    apache2) packages="$packages apache2 luajit luajit-dev openssl-dev" ;;
  esac
done
missing=
for p in $packages; do
  apk info -e "$p" > /dev/null 2>&1 || missing="$missing $p"
done
if [ -n "$missing" ]; then
  if [ "$(id -u)" != 0 ] || ! command -v apk > /dev/null 2>&1; then
    die "missing packages:$missing (and no apk as root to install them)"
  fi
  echo "apk add$missing"
  # A package index that does not answer is retried, not a failed run.
  i=0
  # shellcheck disable=SC2086 # one word per package
  until apk add --no-cache $missing > /dev/null; do
    i=$((i + 1))
    [ "$i" -lt 3 ] || die "apk add failed three times:$missing"
    sleep 15
  done
fi

# ------------------------------------------------------------------ run
arch=$(uname -m)
mkdir -p "$CG_PCRE2_BENCH_OUT"
tsv=$CG_PCRE2_BENCH_OUT/consumers-$arch.tsv
txt=$CG_PCRE2_BENCH_OUT/consumers-$arch.txt
work=$CG_PCRE2_ROOT/target/bench/consumers
rm -rf "$work/out"
mkdir -p "$work"
: > "$tsv"
CB_DIR=$here CB_WORK=$work CB_TSV=$tsv CB_REPS=$reps CB_SIZE=$size \
  CB_DURATION=$duration CB_PERTURB=$perturb
export CB_DIR CB_WORK CB_TSV CB_REPS CB_SIZE CB_DURATION CB_PERTURB

header() {
  echo "consumer workloads: $(date -u +%Y-%m-%dT%H:%M:%SZ), $arch, nproc $(nproc)"
  pkg=$(apk info -W /usr/lib/libpcre2-8.so.0 2> /dev/null | sed -n 's/.* is owned by //p')
  echo "libpcre2:  $("$CG_PCRE2_BENCH" --version | tr '\t' ' ') (${pkg:-package unknown})"
  echo "cg-pcre2:     $(LD_LIBRARY_PATH=$CG_PCRE2_LIB "$CG_PCRE2_BENCH" --version | tr '\t' ' ')"
  echo "args:      workloads $only, reps $reps, log ${size} MiB, wrk $duration"
}
header
for w in $only; do
  echo "== workload $w"
  sh "$here/$w.sh" || die "workload $w failed"
done

# The report: the environment, then one row per case.
{
  header
  printf '%-9s %-24s %-6s %10s %10s %8s %8s  %s\n' workload case unit pcre2 cg-pcre2 speed-up 'peak RSS' output
  awk -F '\t' '{ m = ($10 > 0 && $11 > 0) ? sprintf("%.2fx", $11 / $10) : "-"
    printf "%-9s %-24s %-6s %10s %10s %8s %8s  %s\n", $1, $2, $3, $4, $5, $6, m, $7 }' "$tsv"
  echo "pcre2: Wolfi libpcre2-8 (JIT where the program uses it); speed-up: cg-pcre2 over pcre2, >1 is faster"
  echo "peak RSS: cg-pcre2's median peak resident memory over pcre2's, >1 uses more (scorecard.sh has the KiB)"
} > "$txt"
echo "== report"
cat "$txt"
# This architecture's verdicts; the release verdict needs both (README.md).
sh "$here/scorecard.sh" --arches "$arch" "$tsv" > "$CG_PCRE2_BENCH_OUT/scorecard-$arch.md" || true
echo "== scorecard ($arch only)"
cat "$CG_PCRE2_BENCH_OUT/scorecard-$arch.md"
echo "results: $tsv, $txt, $CG_PCRE2_BENCH_OUT/scorecard-$arch.md"
