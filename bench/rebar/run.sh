#!/bin/sh
# bench/rebar/run.sh [--selftest | --fetch-only] [REBAR-MEASURE-ARGS...]:
# rebar with a cg-pcre2 engine (bench/rebar/README.md, design 9). It runs as
# a suite of ci/bench.sh (`make bench NAME=rebar`), which builds cg-pcre2's
# library and sets CG_PCRE2_LIB, CG_PCRE2_ROOT and CG_PCRE2_BENCH_OUT.
#
#  1. Fetches rebar at the pinned commit by URL and SHA-256, through
#     `ci/consumers.sh fetch` (the SHA-256 is checked on every use, cached
#     or not), and unpacks a fresh copy under target/bench/rebar/.
#  2. Patches the copy: rebar's pcre2 runner (engines/pcre2) links Wolfi's
#     libpcre2-8.so.0 from pcre2-dev instead of building its vendored PCRE2
#     source, which is deleted; engines.toml gains the engines cg-pcre2 and
#     cg-pcre2/jit, which are the pcre2 and pcre2/jit runs of the same runner
#     with LD_LIBRARY_PATH=$CG_PCRE2_LIB; and every benchmark that lists
#     pcre2 or pcre2/jit lists cg-pcre2 or cg-pcre2/jit too, both held to the
#     count expected of libpcre2's interpreter.
#  3. Builds rebar and the pcre2 and rust/regex runners, and proves the
#     swap: the runner reports Wolfi's version on its own and cg-pcre2's
#     (PCRE2_CONFIG_VERSION names cg-pcre2) under the cg-pcre2 engines, and the
#     loader initializes libpcre2-8.so.0 only from $CG_PCRE2_LIB
#     (`ci/consumers.sh loaded`).
#  4. `rebar measure --verify` on the selected benchmarks: a wrong count
#     or an error from cg-pcre2 or cg-pcre2/jit fails the run, unless libpcre2
#     fails the same way (rebar's expectation is not PCRE2 10.49's). A
#     timeout is verified again with a longer one (see step 4 below).
#     Failures of the other engines are printed and do not fail the run.
#  5. `rebar measure`, writing $CG_PCRE2_BENCH_OUT/rebar-<arch>.csv, then
#     `rebar rank` and `rebar cmp` on it into rebar-<arch>.txt (and stdout).
#     A cg-pcre2 measurement that reports an error fails the run.
#
# ARGS go to `rebar measure`. Without a -f/--filter the curated set runs
# (-f '^curated/'); without a -e/--engine the engines are pcre2,
# pcre2/jit, cg-pcre2, cg-pcre2/jit and rust/regex. With --verify the run stops after step
# 4. Examples: `-f '^curated/01-' --max-time 1s`, `-e '^cg-pcre2' -f .
# --verify` (verify cg-pcre2 and cg-pcre2/jit on every benchmark).
#
# --fetch-only stops after step 1. --selftest checks that a copy of this
# script with a tampered SHA-256 fails the fetch, even with the genuine
# tarball in its cache, and that this script fetches.
#
# Environment: CG_PCRE2_REBAR_CACHE (default target/bench/rebar-cache) holds
# the tarball; CG_PCRE2_REBAR_VERIFY_TIMEOUT (default 300s) is the longer
# timeout. Linux (glibc), in the dev container; needs cargo, cc,
# readelf, pcre2-dev and curl (installed with apk when missing).
set -eu

rebar_commit=463d00f31887e84c38467805b9e3122c314b9521
rebar_sha256=58b0d48297657a67908fd41518a7178bfec0036d13192935613e46058ef72569
rebar_url=https://github.com/BurntSushi/rebar/archive/$rebar_commit.tar.gz

die() { echo "rebar: $*" >&2; exit 1; }

: "${CG_PCRE2_ROOT:?run through ci/bench.sh (make bench NAME=rebar)}"
work=$CG_PCRE2_ROOT/target/bench/rebar
cache=${CG_PCRE2_REBAR_CACHE:-$CG_PCRE2_ROOT/target/bench/rebar-cache}

# The dev image has no curl: install it (as ci/consumers.sh installs a
# consumer's packages) when it is missing.
need_curl() {
  command -v curl > /dev/null 2>&1 && return 0
  if ! command -v apk > /dev/null 2>&1 || [ "$(id -u)" != 0 ]; then
    die "needs curl (and there is no apk as root to install it)"
  fi
  echo "apk add curl" >&2
  apk add --no-cache curl > /dev/null || die "apk add curl failed"
}

fetch() {
  need_curl
  CG_PCRE2_CACHE=$cache sh "$CG_PCRE2_ROOT/ci/consumers.sh" fetch \
    "$rebar_url" "$rebar_sha256" "rebar-$rebar_commit.tar.gz"
}

selftest() {
  tmp=$(mktemp -d)
  trap 'rm -rf "${tmp:?}"' EXIT
  tarball=$(fetch)
  # The tampered copy: the last hex digit of the SHA-256 changed.
  last=${rebar_sha256#"${rebar_sha256%?}"}
  if [ "$last" = 0 ]; then bad=1; else bad=0; fi
  tampered=${rebar_sha256%?}$bad
  sed "s/^rebar_sha256=.*/rebar_sha256=$tampered/" "$0" > "$tmp/run.sh"
  grep -q "^rebar_sha256=$tampered\$" "$tmp/run.sh" || die "selftest: could not tamper the SHA-256"
  mkdir "$tmp/cache"
  cp "$tarball" "$tmp/cache/"
  if CG_PCRE2_REBAR_CACHE=$tmp/cache sh "$tmp/run.sh" --fetch-only > "$tmp/log" 2>&1; then
    cat "$tmp/log"
    die "selftest: a tampered SHA-256 fetched"
  fi
  grep -q "SHA-256 mismatch" "$tmp/log" || {
    cat "$tmp/log"
    die "selftest: a tampered SHA-256 failed without 'SHA-256 mismatch'"
  }
  [ ! -e "$tmp/cache/rebar-$rebar_commit.tar.gz" ] || die "selftest: the rejected tarball was kept"
  echo "ok: a tampered SHA-256 fails the fetch (and drops the cached tarball)"
  echo "ok: the pinned SHA-256 fetches $tarball"
  echo "rebar selftest: ok"
}

case ${1:-} in
  --selftest) selftest; exit 0 ;;
  --fetch-only) fetch; exit 0 ;;
  -h | --help) sed -n '2,/^set -eu/p' "$0" | sed '$d; s/^# \{0,1\}//'; exit 0 ;;
esac

: "${CG_PCRE2_LIB:?run through ci/bench.sh (make bench NAME=rebar)}"
: "${CG_PCRE2_BENCH_OUT:?run through ci/bench.sh (make bench NAME=rebar)}"
[ -f "$CG_PCRE2_LIB/libpcre2-8.so.0" ] || die "no libpcre2-8.so.0 in $CG_PCRE2_LIB"
case $CG_PCRE2_LIB in
  /*) ;;
  *) die "CG_PCRE2_LIB must be absolute: $CG_PCRE2_LIB" ;;
esac
case $CG_PCRE2_LIB in
  *[!A-Za-z0-9._/-]*) die "CG_PCRE2_LIB has characters engines.toml cannot hold: $CG_PCRE2_LIB" ;;
esac
# The pcre2 engines must load Wolfi's library, and the runner paths in
# engines.toml are relative to cargo's default target directory.
unset LD_LIBRARY_PATH LD_PRELOAD CARGO_TARGET_DIR

# ------------------------------------------------------------- 1. fetch
tarball=$(fetch)
src=$work/rebar-$rebar_commit
rm -rf "${work:?}"
mkdir -p "$work"
tar -xzf "$tarball" -C "$work"
[ -f "$src/benchmarks/engines.toml" ] || die "unexpected tarball layout: no $src/benchmarks/engines.toml"

# ------------------------------------------------------------- 2. patch
runner_dir=$src/engines/pcre2
rm -rf "${runner_dir:?}/upstream"
cat > "$runner_dir/build.rs" << 'EOF'
// Written by cg-pcre2's bench/rebar/run.sh: link the system libpcre2-8.so.0
// (Wolfi's pcre2-dev) instead of building the vendored PCRE2 source, so
// that LD_LIBRARY_PATH can put cg-pcre2's library in its place.
fn main() {
    println!("cargo:rustc-link-lib=dylib=pcre2-8");
}
EOF
# Its own workspace, as rebar's other runners say: the copy lives inside
# cg-pcre2's workspace.
printf '\n[workspace]\n' >> "$runner_dir/Cargo.toml"

engine() { # NAME MODE
  cat << EOF

# Added by cg-pcre2's bench/rebar/run.sh: the $2 run of the pcre2 runner on
# cg-pcre2's libpcre2-8.so.0.
[[engine]]
  name = "$1"
  cwd = "../engines/pcre2"
  [engine.version]
    bin = "./target/release/main"
    args = ["$2", "--version"]
    envs = [{ name = "LD_LIBRARY_PATH", value = "$CG_PCRE2_LIB" }]
  [engine.run]
    bin = "./target/release/main"
    args = ["$2"]
    envs = [{ name = "LD_LIBRARY_PATH", value = "$CG_PCRE2_LIB" }]
EOF
}
{
  engine cg-pcre2 interp
  engine cg-pcre2/jit jit
} >> "$src/benchmarks/engines.toml"

# Each benchmark's engine list gains cg-pcre2 after pcre2 and cg-pcre2/jit after
# pcre2/jit. A count line (rebar matches its engine regex against the whole
# engine name) whose regex names pcre2 names pcre2|cg-pcre2|cg-pcre2/jit there
# instead: both cg-pcre2 engines are held to the count expected of libpcre2's
# interpreter, because cg-pcre2's JIT functions answer as its matcher: native
# code is proved to (JS3, JS3'), and a pattern without native code runs the
# matcher (docs/jit.md 1). A count given only for pcre2/jit does not apply to
# cg-pcre2/jit.
# Commented-out entries stay as they are.
cat > "$work/patch.awk" << 'AWK'
/^[ \t]*'pcre2',[ \t]*$/ { print; sub(/pcre2/, "cg-pcre2"); print; next }
/^[ \t]*'pcre2\/jit',[ \t]*$/ { print; sub(/pcre2/, "cg-pcre2"); print; next }
/^[ \t]*\{ *engine *= *'[^']*pcre2/ {
  gsub(/pcre2\/jit/, "\001")
  gsub(/pcre2/, "(pcre2|cg-pcre2|cg-pcre2/jit)")
  gsub(/\001/, "pcre2/jit")
}
{ print }
AWK
find "$src/benchmarks/definitions" -name '*.toml' | while read -r f; do
  awk -f "$work/patch.awk" "$f" > "$f.new"
  mv "$f.new" "$f"
done
n2=$(grep -rhcE "^[[:space:]]*'pcre2(/jit)?',[[:space:]]*$" "$src/benchmarks/definitions" | awk '{ s += $1 } END { print s + 0 }')
n3=$(grep -rhcE "^[[:space:]]*'cg-pcre2(/jit)?',[[:space:]]*$" "$src/benchmarks/definitions" | awk '{ s += $1 } END { print s + 0 }')
[ "$n2" -gt 0 ] && [ "$n2" = "$n3" ] || die "patching the definitions: $n2 pcre2 entries, $n3 cg-pcre2 entries"
# What is left of a count line without its patched groups and its
# pcre2/jit names must not name pcre2. The group goes first, because
# cg-pcre2/jit holds pcre2/jit.
if grep -rhE "engine *= *'[^']*pcre2" "$src/benchmarks/definitions" |
  sed -e 's:(pcre2|cg-pcre2|cg-pcre2/jit)::g' -e 's:pcre2/jit::g' | grep -E "pcre2"; then
  die "patching the definitions: a count line names pcre2 but not cg-pcre2"
fi
echo "rebar: $rebar_commit, $n3 benchmark entries for cg-pcre2 and cg-pcre2/jit"

# ------------------------------------------------------------- 3. build
# rebar's build.rs asks git for the revision; outside a rebar checkout it
# would find cg-pcre2's repository, so it gets none.
(cd "$src" && GIT_DIR=/dev/null cargo build --release --quiet)
rebar=$src/target/release/rebar
(cd "$src" && "$rebar" build -e '^(pcre2|rust/regex)$')
runner=$runner_dir/target/release/main
[ -x "$runner" ] || die "the pcre2 runner did not build"
readelf -d "$runner" | grep -q 'NEEDED.*\[libpcre2-8\.so\.0\]' ||
  die "the pcre2 runner does not link libpcre2-8.so.0 dynamically"

pcre2_version=$("$runner" interp --version)
cg_pcre2_version=$(LD_LIBRARY_PATH=$CG_PCRE2_LIB "$runner" interp --version)
case $pcre2_version in
  *"(cg)"*) die "the pcre2 engine reports cg-pcre2's version: $pcre2_version" ;;
esac
case $cg_pcre2_version in
  *"(cg)"*) ;;
  *) die "the cg-pcre2 engine does not report cg-pcre2's version: $cg_pcre2_version" ;;
esac
mkdir -p "$work/loaded"
CG_PCRE2_WORK=$work/loaded sh "$CG_PCRE2_ROOT/ci/consumers.sh" loaded "$runner" interp --version

# ------------------------------------------------------------ arguments
has_filter=no has_engine=no verify_only=no
for a in "$@"; do
  case $a in
    --verify) verify_only=yes ;;
    -f | -f?* | --filter | --filter=*) has_filter=yes ;;
    -e | -e?* | --engine | --engine=*) has_engine=yes ;;
  esac
done
[ "$has_filter" = yes ] || set -- -f '^curated/' "$@"
[ "$has_engine" = yes ] || set -- -e '^(pcre2|pcre2/jit|cg-pcre2|cg-pcre2/jit|rust/regex)$' "$@"

# The engine versions rebar records (benchmark, model, engine, version):
# the cg-pcre2 engines must report cg-pcre2's, the pcre2 engines Wolfi's.
(cd "$src" && "$rebar" measure --list "$@") > "$work/list.csv"
awk -F, '
  { n[$3]++ }
  $3 ~ /^cg-pcre2(\/jit)?$/ && $4 !~ /\(cg\)/ { print "rebar: engine " $3 " reports version " $4 > "/dev/stderr"; bad = 1 }
  $3 ~ /^pcre2(\/jit)?$/ && $4 ~ /\(cg\)/ { print "rebar: engine " $3 " reports version " $4 > "/dev/stderr"; bad = 1 }
  END {
    for (e in n) printf "rebar: %d benchmarks for %s\n", n[e], e
    exit bad
  }
' "$work/list.csv" || die "an engine reports the wrong library version"

# ------------------------------------------------------------- 4. verify
# `rebar measure --verify` runs each selected benchmark once and writes a
# CSV line per failure: benchmark, model, engine, version, error. The
# first four fields hold no commas. Each cg-pcre2 failure is looked at again:
#
#   - A timeout (rebar allows 10s for the run) is verified again with
#     --timeout $verify_timeout. cg-pcre2 is slow there, which is listed, but
#     its count is still checked. If cg-pcre2/jit still times out on a
#     benchmark that leaves out the interpreters (it lists pcre2/jit but
#     not pcre2), it is listed as unverified, not failed: a timeout shows
#     speed, not a wrong count. Native code answers as the matcher (JS3,
#     JS3'), and a pattern without native code runs the matcher, which can
#     be too slow for a benchmark written for libpcre2's JIT.
#   - Any other failure fails the run, unless libpcre2 (pcre2 or
#     pcre2/jit) fails that benchmark with the same message. Then rebar's
#     expected count is not PCRE2 10.49's (rebar's own PCRE2 is older),
#     cg-pcre2 agrees with libpcre2, and that is listed.
verify_timeout=${CG_PCRE2_REBAR_VERIFY_TIMEOUT:-300s}

# verify OUT ARGS...: rebar measure --verify ARGS, failures in OUT as
# benchmark<TAB>engine<TAB>error lines.
verify() {
  vout=$1
  shift
  vstatus=0
  (cd "$src" && "$rebar" measure --verify "$@") > "$vout.csv" 2> "$vout.log" || vstatus=$?
  if [ "$vstatus" != 0 ] && [ ! -s "$vout.csv" ]; then
    cat "$vout.log" >&2
    die "rebar measure --verify $* failed (status $vstatus)"
  fi
  awk '{
    b = $0; for (i = 0; i < 4; i++) sub(/^[^,]*,/, "", b)
    split($0, f, ",")
    if (b ~ /^".*"$/) { b = substr(b, 2, length(b) - 2); gsub(/""/, "\"", b) }
    print f[1] "\t" f[3] "\t" b
  }' "$vout.csv" > "$vout"
}

# The benchmark or engine name as a whole-name rebar filter.
whole() { printf '^%s$' "$(printf '%s' "$1" | sed 's/[].[^$*+?(){}|\\]/\\&/g')"; }

echo "== rebar measure --verify $*"
verify "$work/verify" "$@"
cat "$work/verify.csv"
other=$(awk -F '\t' '$2 !~ /^cg-pcre2(\/jit)?$/' "$work/verify" | wc -l)
[ "$other" = 0 ] || echo "rebar: $other failures of other engines (above): not cg-pcre2's"

: > "$work/slow" && : > "$work/unverified" && : > "$work/agree" && : > "$work/wrong"
awk -F '\t' '$2 ~ /^cg-pcre2(\/jit)?$/' "$work/verify" > "$work/fail-cg-pcre2"
while IFS="$(printf '\t')" read -r b e msg; do
  case $msg in
    timeout:*)
      echo "rebar: $b on $e: $msg; verifying with --timeout $verify_timeout"
      verify "$work/retry" -e "$(whole "$e")" -f "$(whole "$b")" --timeout "$verify_timeout"
      if [ -s "$work/retry" ]; then
        if [ "$e" = cg-pcre2/jit ] && cut -f3 "$work/retry" | grep -q '^timeout:' &&
          [ -z "$(cd "$src" && "$rebar" measure --list -e '^cg-pcre2$' -f "$(whole "$b")")" ]; then
          printf '%s\t%s\t%s\n' "$b" "$e" "$(cut -f3 "$work/retry")" >> "$work/unverified"
        else
          cat "$work/retry" >> "$work/wrong"
        fi
      else
        printf '%s\t%s\t%s\n' "$b" "$e" "$msg" >> "$work/slow"
      fi
      ;;
    *) printf '%s\t%s\t%s\n' "$b" "$e" "$msg" >> "$work/wrong" ;;
  esac
done < "$work/fail-cg-pcre2"
if [ -s "$work/wrong" ]; then
  benches=$(cut -f1 "$work/wrong" | sort -u | while read -r b; do whole "$b"; echo; done | paste -sd '|' -)
  echo "rebar: checking libpcre2 on the benchmarks cg-pcre2 failed"
  verify "$work/libpcre2" -e '^pcre2(/jit)?$' -f "$benches" --timeout "$verify_timeout"
  : > "$work/wrong2"
  while IFS="$(printf '\t')" read -r b e msg; do
    if awk -F '\t' -v b="$b" -v m="$msg" '$1 == b && $3 == m { found = 1 } END { exit !found }' "$work/libpcre2"; then
      printf '%s\t%s\t%s\n' "$b" "$e" "$msg" >> "$work/agree"
    else
      printf '%s\t%s\t%s\n' "$b" "$e" "$msg" >> "$work/wrong2"
    fi
  done < "$work/wrong"
  mv "$work/wrong2" "$work/wrong"
fi
if [ -s "$work/slow" ]; then
  echo "rebar: cg-pcre2 needed more than rebar's timeout for one run, count verified:"
  sed 's/^/  slow: /' "$work/slow"
fi
if [ -s "$work/unverified" ]; then
  echo "rebar: too slow to verify on cg-pcre2/jit, where rebar leaves out the interpreters:"
  sed 's/^/  unverified: /' "$work/unverified"
fi
if [ -s "$work/agree" ]; then
  echo "rebar: rebar's expected count is not libpcre2 10.49's; cg-pcre2 agrees with libpcre2:"
  sed 's/^/  agrees with libpcre2: /' "$work/agree"
fi
if [ -s "$work/wrong" ]; then
  echo "rebar: cg-pcre2 failed rebar's verification (each is a kind/bug issue):" >&2
  sed 's/^/  FAIL: /' "$work/wrong" >&2
  exit 1
fi
echo "rebar: verification passed for cg-pcre2"
[ "$verify_only" = no ] || exit 0

# ------------------------------------------------------------ 5. measure
arch=$(uname -m)
csv=$CG_PCRE2_BENCH_OUT/rebar-$arch.csv
txt=$CG_PCRE2_BENCH_OUT/rebar-$arch.txt
mkdir -p "$CG_PCRE2_BENCH_OUT"
echo "== rebar measure $*"
(cd "$src" && "$rebar" measure "$@") > "$csv"
{
  echo "rebar:     $rebar_commit ($rebar_url)"
  echo "date:      $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "machine:   $arch, nproc $(nproc)"
  echo "pcre2:     $pcre2_version"
  echo "cg-pcre2:     $cg_pcre2_version"
  echo "args:      $*"
  echo
  echo "== rebar rank"
  (cd "$src" && "$rebar" rank "$csv")
  echo
  echo "== rebar cmp"
  (cd "$src" && "$rebar" cmp "$csv")
} > "$txt"
cat "$txt"
echo "results: $csv, $txt"

# A measurement that failed has a non-empty err column (the sixth: the
# fields before it hold no commas). A timeout means cg-pcre2 is slower there
# than rebar allows, and is listed; any other error fails the run.
awk -F, '
  NR == 1 { next }
  $4 ~ /^cg-pcre2(\/jit)?$/ && $6 != "" {
    if ($6 ~ /^"?timeout/) print "rebar: no measurement, slower than the timeout: " $1 " on " $4
    else { print "rebar: measurement error: " $0; bad = 1 }
  }
  END { exit bad }
' "$csv" || die "cg-pcre2 reported a measurement error (above)"
