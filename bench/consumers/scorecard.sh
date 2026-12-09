#!/bin/sh
# bench/consumers/scorecard.sh [--pass R] [--floor R] [--target R] [--band PCT]
#     [--arches "A B"] [--exceptions FILE] [--rss R] [--memory-exceptions FILE]
#     TSV... | --selftest
# The consumer benchmark scorecard (README.md, "Consumer benchmark
# scorecard"): every case of the consumer results gets a verdict against
# a tiered bar. The ratio is cg-pcre2's speed over libpcre2's as the
# program uses it (>1 is faster).
#
#   pass       ratio >= --pass (0.95)
#   exception  --floor <= ratio < --pass, and FILE lists the case with an
#              issue (exceptions.txt beside this script)
#   block      ratio < --floor (0.90), or below --pass with no exception
#
# The target is --target (1.00x, at least the reference's speed), to be
# met with a margin over the run's noise. Each row gives a 95% interval on
# the ratio: a percentile bootstrap that resamples each library's
# per-repetition samples (TSV columns 8 and 9), with a fixed seed, so the
# same results always give the same interval. Against the target, with
# --band (2, in percent, provisional until a variance study sets it;
# TODO(#1346)):
#
#   met           the whole interval is above the target by more than the band
#   within noise  the whole interval is within the band of the target
#   below         the whole interval is below the target by more than the band
#   unclear       none of these: the run cannot tell
#
# A row with no samples (an older TSV) gets no interval, and its target
# is met or below by the median ratio alone. A case short of the target
# is work to do, but does not hold the release: the tiers above use the
# median ratio.
#
# Each TSV is one run.sh result, consumers-<arch>.tsv. Every architecture
# in --arches (aarch64 x86_64) needs one. It prints a Markdown scorecard
# and exits 0 when the release is ready (no block, no missing
# architecture), 1 when it is not, 2 on bad usage.
#
# exceptions.txt, one line per exception (# starts a comment):
#   WORKLOAD CASE ARCH|* #ISSUE REASON...
#
# Peak memory (README.md, "Peak memory"): each case's median peak RSS on
# each library (TSV columns 10 and 11), and the ratio cg-pcre2's over
# libpcre2's (>1 uses more), rounded up to the hundredth:
#
#   within     ratio <= --rss (1.25)
#   exception  above --rss, and memory-exceptions.txt (beside this script,
#              the same format) lists the case with an issue
#   over       above --rss with no exception
#   no data    the row has no peak RSS (an older TSV)
#
# The memory verdict is its own last line, and does not change the exit
# status, which stays the speed verdict's.
set -eu

die() { echo "scorecard: $*" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)

# ------------------------------------------------------------- selftest
selftest() {
  tmp=$(mktemp -d)
  trap 'rm -rf "${tmp:?}"' EXIT
  row() { printf 'w\t%s\t%s\t%s\t%s\t-\tout\n' "$@"; }
  {
    row fast s 1.0 0.5        # 2.00x: pass, meets the target
    row edge s 0.95 1.0       # 0.95x: pass, at the bar, below the target
    row waived 'req/s' 100 92 # 0.92x: exception below
    row near s 0.4051 0.4505  # 0.899x: shown as 0.89x, not 0.90x
    row slow s 1.0 4.0        # 0.25x: block
  } > "$tmp/consumers-x86_64.tsv"
  sed -e 's/\tslow\ts\t1.0\t4.0/\tslow\ts\t1.0\t1.0/' -e '/\tnear\t/d' "$tmp/consumers-x86_64.tsv" \
    > "$tmp/consumers-aarch64.tsv"
  printf 'w waived * #1 known\nw fast * #2 stale\nw gone x86_64 #3 old\n' > "$tmp/exc"
  # Rows with samples (columns 8 and 9), for the interval and the target
  # verdicts: seconds, so the ratio is the reference's median over the port's.
  srow() { printf 'w\t%s\ts\t%s\t%s\t-\tout\t%s\t%s\n' "$@"; }
  {
    srow quick 1.0 0.8 1.0,1.01,0.99,1.0,1.02 0.8,0.81,0.79,0.8,0.82       # 1.25x: met
    srow even 1.0 1.0 1.0,1.005,0.995,1.0,1.0 1.0,1.004,0.996,1.0,1.001    # 1.00x: within noise
    srow slower 1.0 1.2 1.0,1.01,0.99,1.0,1.02 1.2,1.21,1.19,1.2,1.22      # 0.83x: below
    srow noisy 1.0 0.95 1.0,1.3,0.8,1.1,0.9 0.95,1.25,0.8,1.05,0.9         # 1.05x: unclear
    srow edgy 1.013 1.0 1.013,1.013,1.013 1.0,1.0,1.0                      # 1.013x every draw: 1.01x to 1.02x
    srow exact 1.01 1.0 1.01,1.01,1.01 1.0,1.0,1.0                         # 1.01x every draw: 1.01x to 1.01x
  } > "$tmp/consumers-s390x.tsv"

  # expect WANT_RC TEXT ARG...: scorecard ARG... exits WANT_RC and prints
  # TEXT, a fixed string.
  expect() {
    want=$1 text=$2
    shift 2
    rc=0
    sh "$0" --exceptions "$tmp/exc" "$@" > "$tmp/log" 2>&1 || rc=$?
    if [ "$rc" != "$want" ] || ! grep -qF -- "$text" "$tmp/log"; then
      cat "$tmp/log"
      echo "scorecard selftest: '$*' exited $rc, want $want with '$text'" >&2
      exit 1
    fi
    echo "ok: '$*' exits $want with '$text'"
  }
  x=$tmp/consumers-x86_64.tsv a=$tmp/consumers-aarch64.tsv
  expect 1 '| w | slow | 0.25x | - | block |' "$x" "$a"
  expect 1 'NOT READY' "$x" "$a"
  expect 0 '| w | waived | 0.92x | - | exception | below | #1 known |' --arches aarch64 "$a"
  expect 0 '| w | edge | 0.95x | - | pass | below |' --arches aarch64 "$a"
  expect 0 '| w | fast | 2.00x | - | pass | met |' --arches aarch64 "$a"
  expect 0 'aarch64: 3 pass, 1 exception, 0 block; against the 1.00x target: 2 met, 0 within noise, 2 below, 0 unclear' --arches aarch64 "$a"
  expect 1 '| w | near | 0.89x | - | block | below |' --arches x86_64 "$x"
  expect 0 'stale exception: w fast *' --arches aarch64 "$a"
  expect 0 'unused exception: w gone x86_64' --arches aarch64 "$a"
  expect 0 '**READY**' --arches aarch64 "$a"
  expect 1 'missing architecture: x86_64' "$a"
  expect 1 '| w | waived | 0.92x | - | block | below |' --pass 0.95 --floor 0.93 --arches aarch64 "$a"
  expect 0 '| w | edge | 0.95x | - | pass | met |' --target 0.95 --arches aarch64 "$a"
  s=$tmp/consumers-s390x.tsv
  expect 1 '| w | quick | 1.25x | ' --arches s390x "$s"
  for v in 'quick .* pass | met' 'even .* pass | within noise' 'slower .* block | below' 'noisy .* pass | unclear'; do
    sh "$0" --exceptions /dev/null --arches s390x "$s" | grep -q "| w | $v |" ||
      { sh "$0" --exceptions /dev/null --arches s390x "$s"; echo "scorecard selftest: no row '$v'" >&2; exit 1; }
    echo "ok: a row matches '$v'"
  done
  # An upper bound between hundredths is rounded up, never truncated.
  expect 1 '| w | edgy | 1.01x | 1.01x to 1.02x |' --arches s390x "$s"
  expect 1 '| w | exact | 1.01x | 1.01x to 1.01x |' --arches s390x "$s"
  # The interval itself, and the same output on every run (the
  # bootstrap's seed is fixed).
  expect 1 '| w | slower | 0.83x | 0.81x to 0.85x | block | below |' --arches s390x "$s"
  sh "$0" --exceptions /dev/null --arches s390x "$s" > "$tmp/once" || true
  sh "$0" --exceptions /dev/null --arches s390x "$s" > "$tmp/twice" || true
  cmp -s "$tmp/once" "$tmp/twice" || { diff "$tmp/once" "$tmp/twice"; echo "scorecard selftest: two runs differ" >&2; exit 1; }
  echo "ok: two runs over the same samples print the same scorecard"
  # Peak memory: rows with columns 10 and 11, in KiB.
  mrow() { printf 'w\t%s\ts\t1.0\t1.0\t-\tout\t\t\t%s\t%s\n' "$@"; }
  {
    mrow lean 102400 92160     # 0.90x: within
    mrow bar 102400 128000     # 1.25x: within, at the bar
    mrow above 102400 128103   # 1.2510x: shown as 1.26x, over
    mrow allowed 102400 143360 # 1.40x: exception
    printf 'w\told\ts\t1.0\t1.0\t-\tout\n' # no data
  } > "$tmp/consumers-riscv64.tsv"
  printf 'w allowed * #4 known\nw lean riscv64 #5 stale\n' > "$tmp/mexc"
  m=$tmp/consumers-riscv64.tsv
  expect 0 '| w | lean | 100.0 | 90.0 | 0.90x | within |' --memory-exceptions "$tmp/mexc" --arches riscv64 "$m"
  expect 0 '| w | bar | 100.0 | 125.0 | 1.25x | within |' --memory-exceptions "$tmp/mexc" --arches riscv64 "$m"
  expect 0 '| w | above | 100.0 | 125.1 | 1.26x | over |' --memory-exceptions "$tmp/mexc" --arches riscv64 "$m"
  expect 0 '| w | allowed | 100.0 | 140.0 | 1.40x | exception | #4 known |' --memory-exceptions "$tmp/mexc" --arches riscv64 "$m"
  expect 0 '| w | old | - | - | - | no data |' --memory-exceptions "$tmp/mexc" --arches riscv64 "$m"
  expect 0 'riscv64: 2 within, 1 exception, 1 over, 1 no data' --memory-exceptions "$tmp/mexc" --arches riscv64 "$m"
  expect 0 'stale memory exception: w lean riscv64' --memory-exceptions "$tmp/mexc" --arches riscv64 "$m"
  expect 0 '**MEMORY OVER THE BAR**' --memory-exceptions "$tmp/mexc" --arches riscv64 "$m"
  sed -i '/\tabove\t/d' "$m"
  expect 0 '**MEMORY NOT MEASURED**' --memory-exceptions "$tmp/mexc" --arches riscv64 "$m"
  sed -i '/\told\t/d' "$m"
  expect 0 '**MEMORY WITHIN THE BAR**' --memory-exceptions "$tmp/mexc" --arches riscv64 "$m"
  expect 2 '--rss wants a ratio' --rss 0 "$m"
  expect 2 'wants a percentage' --band x "$a"
  expect 2 'not a consumers-<arch>.tsv' "$tmp/exc"
  printf 'w waived * 1 no hash\n' > "$tmp/exc"
  expect 2 'ARCH|* #ISSUE REASON' --arches aarch64 "$a"
  echo "scorecard selftest: ok"
}

# -------------------------------------------------------------- options
pass=0.95 floor=0.90 target=1.00 band=2 arches="aarch64 x86_64" exceptions=$here/exceptions.txt
rss=1.25 mexceptions=$here/memory-exceptions.txt
while [ $# -gt 0 ]; do
  case $1 in
    --selftest) selftest; exit 0 ;;
    --pass) pass=${2:?--pass wants a ratio}; shift ;;
    --floor) floor=${2:?--floor wants a ratio}; shift ;;
    --target) target=${2:?--target wants a ratio}; shift ;;
    --band) band=${2:?--band wants a percentage}; shift ;;
    --arches) arches=${2:?--arches wants a list}; shift ;;
    --exceptions) exceptions=${2:?--exceptions wants a file}; shift ;;
    --rss) rss=${2:?--rss wants a ratio}; shift ;;
    --memory-exceptions) mexceptions=${2:?--memory-exceptions wants a file}; shift ;;
    -h | --help) sed -n '2,/^set -eu/p' "$0" | sed '$d; s/^# \{0,1\}//'; exit 0 ;;
    -*) die "unknown option '$1' (--help lists them)" ;;
    *) break ;;
  esac
  shift
done
[ $# -gt 0 ] || die "no results given (consumers-<arch>.tsv ...)"
awk -v p="$pass" -v f="$floor" 'BEGIN { exit !(f > 0 && p >= f) }' ||
  die "--floor ($floor) must be above 0 and at most --pass ($pass)"
awk -v b="$band" 'BEGIN { exit !(b ~ /^[0-9.]+$/ && b + 0 < 100) }' ||
  die "--band wants a percentage from 0 to 100, not '$band'"
awk -v r="$rss" 'BEGIN { exit !(r ~ /^[0-9.]+$/ && r + 0 >= 1) }' ||
  die "--rss wants a ratio of at least 1, not '$rss'"
[ -f "$exceptions" ] || exceptions=/dev/null
[ -f "$mexceptions" ] || mexceptions=/dev/null

# Each TSV's architecture comes from its name.
files=
for f in "$@"; do
  case $(basename "$f") in
    consumers-*.tsv) [ -f "$f" ] || die "$f: no such file" ;;
    *) die "$f: not a consumers-<arch>.tsv" ;;
  esac
  files="$files $f"
done

# shellcheck disable=SC2086 # one word per file
awk -F '\t' -v pass="$pass" -v floor="$floor" -v target="$target" -v band="$band" -v arches="$arches" -v exf="$exceptions" \
  -v rss="$rss" -v mexf="$mexceptions" '
  function ratio(unit, a, b) {
    if (a <= 0 || b <= 0) return -1
    return (unit ~ /^(s|ms|us|ns)$/) ? a / b : b / a
  }
  # The bootstrap draws from a Park-Miller generator, not rand(): its
  # products stay below 2^53, so every awk computes the same draws.
  function draw(n) { seed = (seed * 16807) % 2147483647; return 1 + int(seed / 2147483647 * n) }
  function shellsort(v, n,   g, i, j, t) {
    for (g = int(n / 2); g > 0; g = int(g / 2))
      for (i = g + 1; i <= n; i++) {
        t = v[i]
        for (j = i; j > g && v[j - g] > t; j -= g) v[j] = v[j - g]
        v[j] = t
      }
  }
  # ceil2(x): x rounded up to two places (int() in awk truncates toward zero).
  # The 1e-9 keeps a whole hundredth, such as 1.01, from rounding up on
  # float error (1.01 * 100 is a little over 101).
  function ceil2(x,   c) { c = int(x * 100); return ((x * 100 - c > 1e-9) ? c + 1 : c) / 100 }
  function med(v, n) { shellsort(v, n); return (n % 2) ? v[(n + 1) / 2] : (v[n / 2] + v[n / 2 + 1]) / 2 }
  # ci(UNIT, REF, PORT): sets lo and hi, the 95% percentile bootstrap
  # interval on the ratio of medians from the comma-separated samples;
  # returns 0 when either side has fewer than two samples.
  function ci(unit, sa, sb,   na, nb, A, B, x, y, k, i, R, nr) {
    na = split(sa, A, ","); nb = split(sb, B, ",")
    if (na < 2 || nb < 2) return 0
    seed = 12345; nr = 0
    for (k = 1; k <= 2000; k++) {
      for (i = 1; i <= na; i++) x[i] = A[draw(na)] + 0
      for (i = 1; i <= nb; i++) y[i] = B[draw(nb)] + 0
      R[++nr] = ratio(unit, med(x, na), med(y, nb))
    }
    shellsort(R, nr)
    lo = R[int(0.025 * nr) + 1]; hi = R[int(0.975 * nr)]
    return 1
  }
  # readexc(FILE, EXC, KEY): the exceptions in FILE into EXC (the issue and
  # reason) and KEY (the first three words of each line); 0 on a bad line.
  function readexc(file, exc, exkey,   line, n, w, i, reason, k) {
    while ((getline line < file) > 0) {
      sub(/#[^0-9].*$|^#.*$/, "", line)
      if (line ~ /^[ \t]*$/) continue
      n = split(line, w, /[ \t]+/)
      if (w[1] == "") { for (i = 1; i < n; i++) w[i] = w[i + 1]; n-- }
      if (n < 5 || w[4] !~ /^#[0-9]+$/) {
        print "scorecard: " file ": \"" line "\" wants WORKLOAD CASE ARCH|* #ISSUE REASON" > "/dev/stderr"
        return 0
      }
      reason = w[5]; for (i = 6; i <= n; i++) reason = reason " " w[i]
      k = w[1] SUBSEP w[2] SUBSEP w[3]
      exc[k] = w[4] " " reason; exkey[k] = w[1] " " w[2] " " w[3]
    }
    return 1
  }
  # find(EXC, W, C, A): the key of the exception for workload W, case C on
  # architecture A, or "".
  function find(exc, w, c, a) {
    return ((w SUBSEP c SUBSEP a) in exc) ? w SUBSEP c SUBSEP a : \
      ((w SUBSEP c SUBSEP "*") in exc) ? w SUBSEP c SUBSEP "*" : ""
  }
  BEGIN {
    if (!readexc(exf, exc, exkey) || !readexc(mexf, mexc, mexkey)) { bad = 1; exit 2 }
    na = split(arches, want, " ")
  }
  FNR == 1 {
    a = FILENAME; sub(/.*consumers-/, "", a); sub(/\.tsv$/, "", a)
    seen[a] = 1; order[++nf] = a
  }
  {
    r = ratio($3, $4 + 0, $5 + 0)
    k = $1 SUBSEP $2
    e = find(exc, $1, $2, a)
    if (r < 0) v = "block"
    else if (r >= pass) v = "pass"
    else if (r >= floor && e != "") v = "exception"
    else v = "block"
    if (e != "") { used[e] = 1; if (v == "pass") stale[e] = 1 }
    cnt[a, v]++
    up = target * (1 + band / 100); down = target * (1 - band / 100)
    if (r >= 0 && ci($3, $8, $9)) {
      # Rounded outward, so the printed interval holds the one computed.
      iv = sprintf("%.2fx to %.2fx", int(lo * 100) / 100, ceil2(hi))
      t = (lo > up) ? "met" : (hi < down) ? "below" : (lo >= down && hi <= up) ? "within noise" : "unclear"
    } else {
      iv = "-"
      t = (r >= target) ? "met" : "below"
    }
    cnt[a, t]++
    rows[a] = rows[a] sprintf("| %s | %s | %.2fx | %s | %s | %s | %s |\n", $1, $2, int(r * 100) / 100, iv, v, t,
      (v == "exception") ? exc[e] : (e != "" && v == "block") ? "exception below the floor: " exc[e] : "")
    if (v == "block") blocked = 1
    # Peak memory: the ratio of the median peak RSS, rounded up.
    me = find(mexc, $1, $2, a)
    if ($10 ~ /^[0-9]+$/ && $11 ~ /^[0-9]+$/ && $10 > 0 && $11 > 0) {
      mr = ceil2($11 / $10)
      mv = (mr <= rss + 1e-9) ? "within" : (me != "") ? "exception" : "over"
      mrow = sprintf("| %s | %s | %.1f | %.1f | %.2fx | %s | %s |\n", $1, $2, $10 / 1024, $11 / 1024, mr, mv,
        (mv == "exception") ? mexc[me] : "")
    } else {
      mv = "no data"
      mrow = sprintf("| %s | %s | - | - | - | no data | |\n", $1, $2)
    }
    if (me != "") { mused[me] = 1; if (mv == "within") mstale[me] = 1 }
    mcnt[a, mv]++
    mrows[a] = mrows[a] mrow
  }
  END {
    if (bad) exit 2
    printf "# Consumer benchmark scorecard\n\n%s against %s, timed inside real programs on their critical paths (bench/consumers).\n" \
      "The ratio is the speed of %s over the speed of %s (>1 is faster).\n\n" \
      "pass at %.2fx or better; exception from %.2fx with an issue; block below; target %.2fx, with a %s%% noise band\n\n", \
      "cg-pcre2", "libpcre2", "cg-pcre2", "libpcre2", pass, floor, target, band
    for (i = 1; i <= nf; i++) {
      a = order[i]
      printf "## %s\n\n| workload | case | ratio | 95%% interval | verdict | target | exception |\n|---|---|---:|---|---|---|---|\n%s\n", a, rows[a]
      printf "%s: %d pass, %d exception, %d block; against the %.2fx target: %d met, %d within noise, %d below, %d unclear\n\n", a, cnt[a, "pass"], cnt[a, "exception"], cnt[a, "block"], target, cnt[a, "met"], cnt[a, "within noise"], cnt[a, "below"], cnt[a, "unclear"]
    }
    for (i = 1; i <= na; i++) if (!(want[i] in seen)) { print "missing architecture: " want[i]; blocked = 1 }
    for (k in exc) {
      if (!(k in used)) print "unused exception: " exkey[k] " (no such case in these results)"
      else if (k in stale) print "stale exception: " exkey[k] " (the case passes: remove it)"
    }
    print ""
    print blocked ? "**NOT READY**: a consumer benchmark blocks the release" : "**READY**: no consumer benchmark blocks the release"
    printf "\n# Peak memory\n\nThe median peak resident memory (RSS) of the timed runs of each case, in MiB, and the ratio of %s over %s (>1 uses more; README.md, \"Peak memory\").\n\n" \
      "within the bar at %.2fx or less; exception above it with an issue; over without\n\n", "cg-pcre2", "libpcre2", rss
    for (i = 1; i <= nf; i++) {
      a = order[i]
      printf "## %s, peak memory\n\n| workload | case | libpcre2 MiB | cg-pcre2 MiB | ratio | verdict | exception |\n|---|---|---:|---:|---:|---|---|\n%s\n", a, mrows[a]
      printf "%s: %d within, %d exception, %d over, %d no data\n\n", a, mcnt[a, "within"], mcnt[a, "exception"], mcnt[a, "over"], mcnt[a, "no data"]
      over += mcnt[a, "over"]; nodata += mcnt[a, "no data"]
    }
    for (k in mexc) {
      if (!(k in mused)) { print "unused memory exception: " mexkey[k] " (no such case in these results)"; mnote = 1 }
      else if (k in mstale) { print "stale memory exception: " mexkey[k] " (the case is within the bar: remove it)"; mnote = 1 }
    }
    for (i = 1; i <= na; i++) if (!(want[i] in seen)) nodata++
    if (mnote) print ""
    if (over) printf "**MEMORY OVER THE BAR**: %d case(s) above %.2fx of libpcre2 with no exception\n", over, rss
    else if (nodata) printf "**MEMORY NOT MEASURED**: %d case(s) or architecture(s) have no peak RSS\n", nodata
    else printf "**MEMORY WITHIN THE BAR**: no case above %.2fx of libpcre2 without an exception\n", rss
    exit blocked ? 1 : 0
  }' $files
