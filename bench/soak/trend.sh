#!/bin/sh
# bench/soak/trend.sh [--warmup N] [--band PCT] SAMPLES | --selftest
# The soak's verdicts (README.md): SAMPLES holds one line per sample,
# LIBRARY SERIES MINUTE RSS_KIB THROUGHPUT, tab-separated (run.sh's
# samples-<arch>.tsv). For each library and series it leaves out the first
# --warmup minutes (60), then compares the first window after them with
# the last one, each 60 minutes, or half of what is left when that is
# shorter:
#
#   memory      grows when the last window's highest RSS is above the
#               first window's by more than --band (2%) and by more than
#               1 MiB, else
#               no growth; the slope is a least-squares fit over every
#               sample after the warmup, in KiB per hour
#   throughput  slows when the last window's median is below the first
#               window's by more than --band, else no slowdown
#   too short   fewer than 2 minutes after the warmup
#
# It prints a Markdown report and exits 0 when no cg-pcre2 series grows,
# slows or is too short, 1 when one does, 2 on bad usage. libpcre2's
# rows are there to compare with: both libraries run at once, so a
# slowdown on both is the machine's.
set -eu

die() { echo "trend: $*" >&2; exit 2; }

selftest() {
  tmp=$(mktemp -d)
  trap 'rm -rf "${tmp:?}"' EXIT
  # series NAME RSS0 RSS_PER_MIN THR0 THR_PER_MIN: 240 minutes of it on
  # cg-pcre2 and a flat one on pcre2.
  series() {
    awk -v n="$1" -v r="$2" -v dr="$3" -v t="$4" -v dt="$5" 'BEGIN {
      for (m = 1; m <= 240; m++) {
        printf "cg-pcre2\t%s\t%d\t%d\t%.1f\n", n, m, r + dr * m, t + dt * m
        printf "pcre2\t%s\t%d\t%d\t%.1f\n", n, m, r, t
      } }'
  }
  # expect WANT_RC TEXT FILE: trend.sh FILE exits WANT_RC and prints TEXT.
  expect() {
    rc=0
    sh "$0" "$3" > "$tmp/log" 2>&1 || rc=$?
    if [ "$rc" != "$1" ] || ! grep -qF -- "$2" "$tmp/log"; then
      cat "$tmp/log"
      echo "trend selftest: $3 exited $rc, want $1 with '$2'" >&2
      exit 1
    fi
    echo "ok: $(basename "$3") exits $1 with '$2'"
  }
  series flat 50000 0 1000 0 > "$tmp/flat"
  expect 0 '| flat | cg-pcre2 | 48.8 | 48.8 | +0.0% | 0 | no growth | 1000 | 1000 | +0.0% | no slowdown |' "$tmp/flat"
  expect 0 '**SOAK PASS**' "$tmp/flat"
  # 20 KiB a minute: 1.2 MiB an hour, 2.3 MiB (4.6%) from minute 120's
  # highest to minute 240's.
  series leak 50000 20 1000 0 > "$tmp/leak"
  expect 1 '| leak | cg-pcre2 | 51.2 | 53.5 | +4.6% | 1200 | grows |' "$tmp/leak"
  expect 1 '**SOAK FAIL**' "$tmp/leak"
  # Growth must pass both the band and 1 MiB: 480 KiB on 10.5 MiB (4.5%)
  # and 1200 KiB on 488 MiB (0.2%) are no growth.
  series small 10240 4 1000 0 > "$tmp/small"
  expect 0 '| small | cg-pcre2 | 10.5 | 10.9 | +4.5% | 240 | no growth |' "$tmp/small"
  series big 500000 10 1000 0 > "$tmp/big"
  expect 0 'no growth | 1000 | 1000 | +0.0% | no slowdown |' "$tmp/big"
  # Growth in the warmup only, then flat.
  awk 'BEGIN { for (m = 1; m <= 240; m++) printf "cg-pcre2\twarm\t%d\t%d\t100\n", m, (m < 50 ? 1000 * m : 50000) }' > "$tmp/warm"
  expect 0 '| warm | cg-pcre2 | 48.8 | 48.8 | +0.0% | 0 | no growth |' "$tmp/warm"
  # Throughput down 0.3 a minute from 1000: 3.7% from the first window to the last.
  series slow 50000 0 1000 -0.3 > "$tmp/slow"
  expect 1 "| 973 | 937 | -3.7% | slows |" "$tmp/slow"
  # Under 2% either way passes.
  series drift 50000 1 1000 -0.005 > "$tmp/drift"
  expect 0 '**SOAK PASS**' "$tmp/drift"
  awk 'BEGIN { for (m = 1; m <= 61; m++) printf "cg-pcre2\tshort\t%d\t1000\t1\n", m }' > "$tmp/short"
  expect 1 'too short' "$tmp/short"
  # A one-hour run with no warmup: two 30-minute windows.
  rc=0
  sh "$0" --warmup 0 "$tmp/short" > "$tmp/log" || rc=$?
  if [ "$rc" != 0 ] || ! grep -q 'windows of 30 minutes' "$tmp/log"; then
    cat "$tmp/log"
    echo "trend selftest: --warmup 0 over 61 minutes" >&2
    exit 1
  fi
  echo "ok: --warmup 0 over 61 minutes compares two 30-minute windows"
  echo "trend selftest: ok"
}

warmup=60 band=2
while [ $# -gt 0 ]; do
  case $1 in
    --selftest) selftest; exit 0 ;;
    --warmup) warmup=${2:?--warmup wants minutes}; shift ;;
    --band) band=${2:?--band wants a percentage}; shift ;;
    -h | --help) sed -n '2,/^set -eu/p' "$0" | sed '$d; s/^# \{0,1\}//'; exit 0 ;;
    -*) die "unknown option '$1' (--help lists them)" ;;
    *) break ;;
  esac
  shift
done
[ $# = 1 ] && [ -f "$1" ] || die "wants one samples file"
case $warmup in "" | *[!0-9]*) die "--warmup wants minutes, not '$warmup'" ;; esac
awk -v b="$band" 'BEGIN { exit !(b ~ /^[0-9.]+$/ && b + 0 < 100) }' ||
  die "--band wants a percentage from 0 to 100, not '$band'"

sort -t "$(printf '\t')" -k2,2 -k1,1r -k3,3n "$1" | awk -F '\t' -v warmup="$warmup" -v band="$band" '
  function med(v, n,   i, j, t) {
    for (i = 2; i <= n; i++) { t = v[i]; for (j = i; j > 1 && v[j - 1] > t; j--) v[j] = v[j - 1]; v[j] = t }
    return (n % 2) ? v[(n + 1) / 2] : (v[n / 2] + v[n / 2 + 1]) / 2
  }
  function pct(a, b) { return sprintf("%+.1f%%", (b - a) / a * 100) }
  function flush(   last, post, win, i, m, fmax, lmax, nf, nl, F, L, sx, sy, sxx, sxy, n, slope, mv, tv) {
    if (key == "") return
    last = mins[cnt]; post = last - warmup
    win = (post >= 120) ? 60 : int(post / 2)
    if (win < 1) {
      rows = rows sprintf("| %s | %s | - | - | - | - | too short | - | - | - | too short |\n", ser, lib)
      if (lib == "cg-pcre2") fail = 1
      key = ""; cnt = 0; return
    }
    if (minwin == "" || win < minwin) minwin = win
    fmax = lmax = -1; nf = nl = 0; sx = sy = sxx = sxy = n = 0
    for (i = 1; i <= cnt; i++) {
      m = mins[i]
      if (m <= warmup) continue
      if (m <= warmup + win) { if (rss[i] > fmax) fmax = rss[i]; F[++nf] = thr[i] }
      if (m > last - win) { if (rss[i] > lmax) lmax = rss[i]; L[++nl] = thr[i] }
      n++; sx += m; sy += rss[i]; sxx += m * m; sxy += m * rss[i]
    }
    slope = (n > 1 && n * sxx - sx * sx > 0) ? (n * sxy - sx * sy) / (n * sxx - sx * sx) * 60 : 0
    mv = (lmax - fmax > fmax * band / 100 && lmax - fmax > 1024) ? "grows" : "no growth"
    fm = med(F, nf); lm = med(L, nl)
    tv = (fm > 0 && lm < fm * (1 - band / 100)) ? "slows" : "no slowdown"
    if (lib == "cg-pcre2" && (mv == "grows" || tv == "slows")) fail = 1
    rows = rows sprintf("| %s | %s | %.1f | %.1f | %s | %.0f | %s | %.0f | %.0f | %s | %s |\n", ser, lib,
      fmax / 1024, lmax / 1024, pct(fmax, lmax), slope, mv, fm, lm, (fm > 0) ? pct(fm, lm) : "-", tv)
    key = ""; cnt = 0
  }
  NF < 5 { print "trend: a line with fewer than 5 fields: " $0 > "/dev/stderr"; exit 2 }
  {
    k = $1 SUBSEP $2
    if (k != key) { flush(); key = k; lib = $1; ser = $2 }
    cnt++; mins[cnt] = $3 + 0; rss[cnt] = $4 + 0; thr[cnt] = $5 + 0
  }
  END {
    flush()
    printf "# Soak\n\nRSS and throughput sampled every minute; the first %d minutes are left out, then the first and the last windows of %s minutes are compared, with a %s%% noise band (README.md).\n\n", warmup, (minwin == "") ? "-" : minwin, band
    print "| series | library | RSS first, MiB | RSS last, MiB | change | slope, KiB/h | memory | throughput first | throughput last | change | throughput |"
    print "|---|---|---:|---:|---:|---:|---|---:|---:|---:|---|"
    printf "%s\n", rows
    print "Throughput is nginx requests per second, and rounds per minute for a churn mode."
    print ""
    print fail ? "**SOAK FAIL**: a cg-pcre2 series grows, slows or is too short" : "**SOAK PASS**: no cg-pcre2 series grows or slows after the warmup"
    exit fail ? 1 : 0
  }'
