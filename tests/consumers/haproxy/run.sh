#!/bin/sh
# tests/consumers/haproxy/run.sh: haproxy's regex reg-tests on cg-pcre2
# (README.md). Builds the haproxy release Wolfi's haproxy-3.4 ships with
# USE_PCRE2=1 USE_PCRE2_JIT=1 against Wolfi's pcre2-dev, builds VTest2 at a
# pinned commit, then runs the reg-tests that compile regexes twice with
# vtest: once on the system libpcre2-8 (the baseline, for the log) and once
# with LD_LIBRARY_PATH=$CG_PCRE2_LIB, so haproxy and vtest's own `expect ~`
# both run on cg-pcre2. Test ids are the .vtc paths under reg-tests/ without
# the suffix (http-rules/map_regm_with_backref), FILE:skip for one that
# skipped.
set -eu

# Wolfi haproxy-3.4-3.4.7-r0 (tag v3.4.7, 2026-10-14). VTest2 at the commit
# varnish 9.1.0 pins as its vtest2 submodule (VTest2 2.1 plus a fix,
# 2026-09-19), from its GitHub mirror: code.vinyl-cache.org, where
# haproxy's scripts/build-vtest.sh clones it, refuses archive downloads.
haproxy_version=3.4.7
haproxy_sha256=ccfd342f3724c2cd659574044d788f44e20b212467c6bd5edbbfc517a2775dca
vtest_commit=da5d692cc03553338a39ebb384557b78e1d2090b
vtest_sha256=05334097b7eff1b285049d9f785e6c38b00750fe088a3519b7ded1c7455d7c2d
jobs=$(nproc 2> /dev/null || echo 4)

# The reg-tests whose haproxy configuration compiles a regex: -m reg ACLs
# and header matches, regsub, map_reg/map_regm, replace-header,
# replace-value, replace-path(q), and the rstring/rstatus health-check
# expectations. Picked by the grep in README.md.
tests="
checks/healthcheck-section checks/http-check checks/http-check-expect
checks/tcp-check_min-recv
http-rules/converters_ipmask_concat_strcmp_field_word http-rules/del_header
http-rules/map_redirect http-rules/map_regm_in_acl
http-rules/map_regm_with_backref http-rules/path_and_pathq
http-rules/replace_header_host_authority http-rules/replace_header_limits
sample_fetches/vars
"

src=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://www.haproxy.org/download/3.4/src/haproxy-$haproxy_version.tar.gz" \
  "$haproxy_sha256")
vt=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://codeload.github.com/varnish/VTest2/tar.gz/$vtest_commit" \
  "$vtest_sha256" "VTest2-$vtest_commit.tar.gz")
tar -xzf "$src"
tar -xzf "$vt"

# VTest2, as haproxy's scripts/build-vtest.sh builds it.
echo "build VTest2 $vtest_commit (-j$jobs)"
(cd "VTest2-$vtest_commit" && make -j"$jobs" FLAGS="-O2 -s -Wall") \
  > vtest-build.log 2>&1 || { tail -n 30 vtest-build.log; exit 1; }
vtest=$CG_PCRE2_WORK/VTest2-$vtest_commit/vtest

# haproxy, with the PCRE2 options of Wolfi's haproxy-3.4.yaml and OpenSSL
# (checks/healthcheck-section needs it). Lua, Prometheus and the rest are
# left out: no chosen test needs them.
echo "build haproxy $haproxy_version (-j$jobs)"
cd "haproxy-$haproxy_version"
make -j"$jobs" TARGET=linux-glibc USE_THREAD=1 USE_PCRE2=1 USE_PCRE2_JIT=1 \
  USE_OPENSSL=1 USE_GETADDRINFO=1 > ../haproxy-build.log 2>&1 ||
  { tail -n 30 ../haproxy-build.log; exit 1; }
haproxy=$PWD/haproxy
"$haproxy" -vv > ../haproxy-vv.txt 2>&1
for f in '+PCRE2 ' '+PCRE2_JIT '; do
  grep -q -e "$f" ../haproxy-vv.txt ||
    { echo "haproxy was built without $f"; exit 1; }
done

# The proof the harness requires: haproxy initialized cg-pcre2's library. Its
# -vv reports the library's JIT support, which cg-pcre2 says it has (ABI-008).
sh "$CG_PCRE2_HARNESS" loaded "$haproxy" -vv
LD_LIBRARY_PATH=$CG_PCRE2_LIB "$haproxy" -vv 2>&1 | grep -e 'PCRE2 version' -e 'PCRE2 library'

# suite NAME LIB: run every test with vtest, LD_LIBRARY_PATH=LIB, and write
# ../NAME.failures (ids, FILE:skip for a skipped one). vtest prints a
# `#    top  TEST FILE passed|FAILED|skipped` line per test, the whole log
# of each test that failed (not with -q, which drops it), then
# `F tests failed, S tests skipped, P tests passed`. A failure's log is
# printed here too, so that the check's output says what went wrong.
suite() {
  name=$1
  files=
  n=0
  for t in $tests; do
    files="$files reg-tests/$t.vtc"
    n=$((n + 1))
  done
  mkdir -p "$CG_PCRE2_WORK/$name.tmp"
  echo "== $n reg-tests on $name"
  rc=0
  # shellcheck disable=SC2086 # one word per file
  HAPROXY_PROGRAM=$haproxy HAPROXY_ARGS='-dM -dI -dW' \
    TMPDIR=$CG_PCRE2_WORK/$name.tmp LD_LIBRARY_PATH=$2 \
    "$vtest" -b $((2 << 20)) -k -j"$jobs" -t 30 $files \
    > "../$name.log" 2>&1 || rc=$?
  summary=$(grep -E '^[0-9]+ tests failed, [0-9]+ tests skipped, [0-9]+ tests passed' "../$name.log" | tail -n 1)
  echo "  vtest exited $rc: ${summary:-no summary}"
  # A run that stopped early would hide failures.
  total=$(echo "$summary" | awk '{ print $1 + $4 + $7 }')
  [ "${total:-0}" = "$n" ] || {
    tail -n 40 "../$name.log"
    echo "vtest reported ${total:-no} results for $n tests"
    exit 1
  }
  awk '$2 == "top" && $3 == "TEST" && ($5 == "FAILED" || $5 == "skipped") {
      t = $4; sub(/^reg-tests\//, "", t); sub(/\.vtc$/, "", t)
      print ($5 == "skipped" ? t ":skip" : t) }' "../$name.log" |
    sort -u > "../$name.failures"
  sed 's/^/  not ok /' "../$name.failures"
  if [ -s "../$name.failures" ]; then
    echo "  vtest output without the passed lines (../$name.log):"
    grep -v -E '^#    top  TEST .* passed' "../$name.log" | sed 's/^/  | /'
  fi
}

suite system-libpcre2 ""
echo "baseline failures (system libpcre2-8): $(paste -sd ' ' ../system-libpcre2.failures)"

suite cg-pcre2 "$CG_PCRE2_LIB"
cat ../cg-pcre2.failures >> "$CG_PCRE2_FAILURES"
echo "failures on cg-pcre2: $(wc -l < ../cg-pcre2.failures | tr -d ' ')"
