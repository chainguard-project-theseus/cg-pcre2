#!/bin/sh
# ci/fuzz.sh [SECONDS]: the fuzz harness (fuzz/, design 8). Builds the
# `regex` target (cg_pcre2::Regex on 8-bit units) and the `regex_wide` target
# (Regex<u16> and Regex<u32>, #216) with libFuzzer on the stable toolchain,
# writes their seed corpora from upstream's testinput files, then fuzzes
# for SECONDS (default $FUZZ_SECONDS, else 600), split between the two
# targets: half to `regex`, then the rest to `regex_wide`. Exit 1 on a
# finding in either, after printing each reproducer as base64; the files
# stay under target/fuzz/artifacts/seen, the wide target's named
# regex_wide-*.
#
# The committed seeds are fuzz/seeds (regex) and fuzz/seeds-wide
# (regex_wide, #1572). The seeds also come from every testinput-* file in target/corpora (or
# $CG_PCRE2_CORPORA) when that directory exists: the real-world corpora in
# pcre2test input format (#202). The target's mutator is grammar-aware
# (fuzz/src/grammar.rs), and libFuzzer gets the PCRE syntax dictionary
# fuzz/pcre.dict.
#
# cargo-fuzz needs nightly only for its sanitizer flags. This passes the
# SanitizerCoverage flags cargo-fuzz uses, which are all stable `-C`
# options, and no sanitizer: the engine is safe Rust, so a finding is a
# panic (overflow and debug assertions are on), a timeout or an OOM.
#
# CG_PCRE2_CROSS_WIDTH=1 turns on regex_wide's cross-width property (#446,
# fuzz/src/wide.rs), which is advisory: off by default here, so presubmit
# fails only on the other properties. The crate's tests run it regardless.
#
# FUZZ_JOBS=N (default 1) runs N libFuzzer workers (-fork=N); `auto` is one
# per CPU. The working corpora target/fuzz/corpus and
# target/fuzz/corpus-wide are kept between runs. Replay one input with
# target/fuzz/<host>/release/regex FILE (regex_wide for a regex_wide-*
# finding).
#
# FUZZ_BASE=REV (the on-request fuzz check sets it to the pull request's
# base, #1363) classifies each timeout and slow-unit finding against REV:
# the script builds REV's targets with the same flags (only when there is
# such a finding; it prints how long that took) and replays the input on
# both builds. A finding whose base replay takes at least half the limit
# and at least 80% of the head's time is pre-existing on the base (the
# slow-input classes of #622): it is printed, with both times and its
# base64, as "pre-existing on base (#622)", and does not fail; it leaves
# the corpus and seeds, and its target fuzzes on for the time it has
# left. One faster on the base, every crash, OOM or other finding, and a
# failed run with no artifact fail as before. Without FUZZ_BASE
# (fuzz-nightly, and `make fuzz`) every finding fails.
# `ci/fuzz.sh --selftest-classify` checks the classification and the
# per-run verdicts with stand-in fuzzers.
#
# Linux only; runs by hand (`make fuzz`) and in the on-request fuzz check. Needs cargo and a C++ compiler (libFuzzer); FUZZ_BASE needs git
# and a clone holding REV.
set -eu

# The limit libFuzzer's -timeout puts on one input (seconds), and the one a
# replay gets, so that a replay measures the input's time rather than stops
# at the limit.
limit=10
replay_limit=60

# replay_ms FUZZER INPUT: the input's time on FUZZER in milliseconds, from
# libFuzzer's "Executed INPUT in N ms"; the replay limit when it timed out.
# Prints nothing when the replay neither finished nor timed out (a crash).
replay_ms() {
  _out=$("$1" -timeout="$replay_limit" -rss_limit_mb=2048 "$2" 2>&1) || true
  _ms=$(printf '%s\n' "$_out" | sed -n 's/^Executed .* in \([0-9][0-9]*\) ms$/\1/p' | tail -n 1)
  if [ -n "$_ms" ]; then
    echo "$_ms"
  elif printf '%s\n' "$_out" | grep -Eq 'ALARM: working on the last Unit|ERROR: libFuzzer: timeout'; then
    echo $((replay_limit * 1000))
  fi
}

# classify NAME HEAD_FUZZER BASE_FUZZER INPUT: 0 when the timeout or slow
# input INPUT is pre-existing on the base (its base replay at least 80% as
# slow as its head replay), else 1. Prints the two times either way.
classify() {
  h=$(replay_ms "$2" "$4")
  b=$(replay_ms "$3" "$4")
  if [ -z "$h" ] || [ -z "$b" ]; then
    echo "fuzz: $1: replay did not finish (head: ${h:-crashed} ms, base: ${b:-crashed} ms)"
    return 1
  fi
  # Slow on the base in its own right (at least half the limit), not only
  # relative to a head replay that may itself be fast: an input that does
  # not reproduce as slow is not shown to be pre-existing.
  if [ $((b * 5)) -ge $((h * 4)) ] && [ "$b" -ge $((limit * 500)) ]; then
    echo "fuzz: $1: pre-existing on base (#622): head $h ms, base $b ms"
    return 0
  fi
  echo "fuzz: $1: not slow on the base: head $h ms, base $b ms"
  return 1
}

# The base's targets (FUZZ_BASE), built the first time a finding needs them:
# FUZZ_BASE's tree, from git, under $work/base, and its build under
# $work/base-target (build_targets, below). Prints the base build's time.
# Fails (and every later call with it) when the base cannot be built: its
# findings then fail.
base_bin=
base_failed=0
build_base() {
  [ -z "$base_bin" ] || return 0
  [ $base_failed -eq 0 ] || return 1
  base_failed=1
  _t0=$(date +%s)
  rm -rf "$work/base" "$work/base.tar"
  mkdir -p "$work/base" || return 1
  git -c safe.directory='*' archive --format=tar -o "$work/base.tar" "$base_rev" || return 1
  tar -xf "$work/base.tar" -C "$work/base" || return 1
  CARGO_TARGET_DIR=$work/base-target build_targets "$work/base/$manifest" || return 1
  base_bin=$work/base-target/$host/release
  base_failed=0
  base_build_s=$(($(date +%s) - _t0))
  echo "fuzz: built base $base_rev in $base_build_s s"
}
base_build_s=0

# report_new CORPUS SEEDS: prints each artifact the run just made wrote,
# with its base64, as a finding or (FUZZ_BASE, a timeout or slow input
# that classify takes, or one an earlier run's classify took) as
# pre-existing, then moves it to $work/artifacts/seen, so that the next
# run's artifacts, even one rewritten under the same name, are its own.
# A pre-existing input is taken out of CORPUS and SEEDS, so the next run
# gets past it. Sets found or known for the script, and for the run
# run_new (artifacts it wrote) and run_bad (findings among them).
known_names=' '
found=0
known=0
report_new() {
  run_new=0
  run_bad=0
  mkdir -p "$work/artifacts/seen"
  for f in "$work/artifacts"/*; do
    [ -f "$f" ] || continue
    name=${f##*/}
    run_new=$((run_new + 1))
    case $name in
      regex_wide-*) tgt=regex_wide ;;
      *) tgt=regex ;;
    esac
    fuzzer=$bin/$tgt
    pre=0
    case ${name#regex_wide-} in
      timeout-*|slow-unit-*)
        if [ -n "$base_rev" ]; then
          case $known_names in
            *" $name "*)
              echo "fuzz: $name: pre-existing on base (#622), classified earlier"
              pre=1 ;;
            *)
              if ! build_base; then
                echo "fuzz: could not build base $base_rev; $name counts as a finding"
              elif classify "$name" "$fuzzer" "$base_bin/$tgt" "$f"; then
                pre=1
                known_names="$known_names$name "
              fi ;;
          esac
        fi ;;
    esac
    if [ $pre -eq 1 ]; then
      known=1
      echo "PRE-EXISTING $name on base $base_rev (#622; base64; replay with: base64 -d > input && $fuzzer input):"
      # libFuzzer names a corpus entry and an artifact by the input's
      # SHA-1; the seeds have other names, so one sha1sum finds those.
      hash=${name##*-}
      rm -f "$1/$hash"
      sha1sum "$2"/* 2> /dev/null | while read -r sum s; do
        if [ "$sum" = "$hash" ]; then rm -f "$s"; fi
      done
    else
      found=1
      run_bad=1
      echo "FINDING $name (base64; replay with: base64 -d > input && $fuzzer input):"
    fi
    base64 "$f"
    mv -f "$f" "$work/artifacts/seen/$name"
  done
}

# fuzz TARGET SECONDS CORPUS SEEDS: one target's share. The dictionary holds
# 8-bit tokens, so only `regex` gets it. libFuzzer stops at its first
# finding; when every artifact of that run is pre-existing on the base, the
# target runs again for the time it has left, so a known slow input does
# not cut its fuzzing short. Any other non-zero exit (a finding, or an exit
# with no artifact) sets status, and the target stops.
status=0
fuzz() {
  target=$1 corpus=$3 seeds=$4
  deadline=$(($(date +%s) + $2))
  left=$2
  while :; do
    set -- -max_total_time="$left" -max_len=4096 -timeout="$limit" -rss_limit_mb=2048 \
      -print_final_stats=1
    if [ "$target" = regex ]; then
      set -- "$@" -dict=fuzz/pcre.dict -artifact_prefix="$work/artifacts/"
    else
      set -- "$@" -artifact_prefix="$work/artifacts/$target-"
    fi
    if [ "$jobs" -gt 1 ]; then
      set -- "$@" -fork="$jobs" -ignore_crashes=0 -ignore_timeouts=0 -ignore_ooms=0
    fi
    echo "fuzz: $target, $left s, $jobs job(s), corpus $corpus, seeds $seeds" \
      "(corpora: ${CG_PCRE2_CORPORA:-none})"
    rc=0
    "$bin/$target" "$@" "$corpus" "$seeds" || rc=$?
    # The base build (once, in the time the check reserves for it) does
    # not come out of the target's share.
    built=$base_build_s
    report_new "$corpus" "$seeds"
    deadline=$((deadline + base_build_s - built))
    [ $rc -ne 0 ] || return 0
    if [ $run_new -eq 0 ] || [ $run_bad -ne 0 ]; then
      status=$rc
      return 0
    fi
    left=$((deadline - $(date +%s)))
    [ $left -ge 1 ] || return 0
    echo "fuzz: $target: only pre-existing findings; fuzzing on for the $left s left"
  done
}

# The classification's self-test: stand-in fuzzers that print libFuzzer's
# replay line, one input as slow on both builds and one slow only on the
# head, and one that times out on both. Then fuzz and report_new over
# stand-in targets: `regex` writes a timeout as slow on the base and exits
# 70 on its first run only, and must run again; `regex_wide` exits 1 with
# no artifact, which must set status although the first was pre-existing.
# A run with FUZZ_BASE runs it first, so the check never relies on a
# classification that does not hold.
# The $ signs in the stand-ins are theirs, not this shell's.
# shellcheck disable=SC2016
selftest_classify() {
  t=$(mktemp -d)
  for side in head base; do
    if [ "$side" = head ]; then own=11000; else own=900; fi
    {
      echo '#!/bin/sh'
      echo 'for a; do f=$a; done'
      echo 'case $(cat "$f") in'
      echo '  both) ms=12000 ;;'
      echo '  quick) ms=5 ;;'
      echo '  hang) echo "ALARM: working on the last Unit for 60 seconds"; exit 70 ;;'
      echo "  head) ms=$own ;;"
      echo 'esac'
      echo 'echo "Executed $f in $ms ms"'
    } > "$t/$side"
    chmod +x "$t/$side"
  done
  printf both > "$t/slow-unit-both"
  printf head > "$t/timeout-head"
  printf hang > "$t/timeout-hang"
  printf quick > "$t/timeout-quick"
  ok=1
  classify slow-unit-both "$t/head" "$t/base" "$t/slow-unit-both" || ok=0
  if classify timeout-head "$t/head" "$t/base" "$t/timeout-head"; then ok=0; fi
  classify timeout-hang "$t/head" "$t/base" "$t/timeout-hang" || ok=0
  if classify timeout-quick "$t/head" "$t/base" "$t/timeout-quick"; then ok=0; fi

  # The per-run verdicts, over stand-in targets. `regex` writes the same
  # pre-existing timeout on its first two runs (as a seed and a corpus
  # entry would, and a rediscovery) and exits 70, then runs clean; the
  # input must leave the seeds and the corpus, the second must count as
  # classified earlier, and a third run must happen.
  mkdir -p "$t/bin" "$t/base-bin" "$t/artifacts" "$t/corpus" "$t/seeds"
  sha=$(printf both | sha1sum)
  sha=${sha%% *}
  printf both > "$t/seeds/slow-seed"
  printf both > "$t/corpus/$sha"
  printf other > "$t/seeds/other-seed"
  {
    echo '#!/bin/sh'
    echo 'for a; do case $a in -artifact_prefix=*) p=${a#-artifact_prefix=} ;; esac; f=$a; done'
    echo 'if [ -f "$f" ]; then echo "Executed $f in 12000 ms"; exit 0; fi'
    echo "runs=$t/regex-runs"
    echo 'echo run >> "$runs"'
    echo "if [ \"\$(wc -l < \"\$runs\")\" -le 2 ]; then printf both > \"\${p}timeout-$sha\"; exit 70; fi"
    echo 'exit 0'
  } > "$t/bin/regex"
  printf '#!/bin/sh\nexit 1\n' > "$t/bin/regex_wide"
  cp "$t/bin/regex" "$t/base-bin/regex"
  chmod +x "$t/bin/regex" "$t/bin/regex_wide" "$t/base-bin/regex"
  (
    work=$t bin=$t/bin base_bin=$t/base-bin jobs=1 base_rev=selftest
    fuzz regex 5 "$t/corpus" "$t/seeds" > "$t/log" 2>&1
    if [ "$status" -ne 0 ] || [ "$known" -ne 1 ] || [ "$found" -ne 0 ] ||
      [ "$(wc -l < "$t/regex-runs")" -ne 3 ] || [ -e "$t/seeds/slow-seed" ] ||
      [ -e "$t/corpus/$sha" ] || [ ! -e "$t/seeds/other-seed" ] ||
      ! grep -q 'classified earlier' "$t/log"; then
      exit 1
    fi
    fuzz regex_wide 5 "$t/corpus" "$t/seeds" >> "$t/log" 2>&1
    [ "$status" -eq 1 ] || exit 1
    # A slow unit only on the head, from a run that exits 0 (libFuzzer
    # writes slow units without stopping): a finding all the same.
    status=0 found=0
    {
      echo '#!/bin/sh'
      echo 'for a; do case $a in -artifact_prefix=*) p=${a#-artifact_prefix=} ;; esac; f=$a; done'
      echo 'if [ -f "$f" ]; then echo "Executed $f in MS ms"; exit 0; fi'
      echo 'printf head > "${p}slow-unit-head"'
      echo 'exit 0'
    } > "$t/wide"
    sed 's/MS/11000/' "$t/wide" > "$t/bin/regex_wide"
    sed 's/MS/900/' "$t/wide" > "$t/base-bin/regex_wide"
    chmod +x "$t/bin/regex_wide" "$t/base-bin/regex_wide"
    fuzz regex_wide 5 "$t/corpus" "$t/seeds" >> "$t/log" 2>&1
    if [ "$status" -ne 0 ] || [ "$found" -ne 1 ] ||
      ! grep -q '^FINDING regex_wide-slow-unit-head' "$t/log"; then
      exit 1
    fi
  ) || { ok=0; cat "$t/log"; }
  rm -rf "$t"
  if [ $ok -ne 1 ]; then
    echo "fuzz: classification self-test FAILED" >&2
    exit 1
  fi
  echo "fuzz: classification self-test PASS"
}
if [ "${1:-}" = --selftest-classify ]; then
  selftest_classify
  exit 0
fi
# The base revision the functions above classify against (FUZZ_BASE).
base_rev=${FUZZ_BASE:-}
status=0 found=0 known=0
if [ -n "$base_rev" ]; then
  selftest_classify
fi

seconds=${1:-${FUZZ_SECONDS:-600}}
jobs=${FUZZ_JOBS:-1}
[ "$jobs" = auto ] && jobs=$(nproc)
case $seconds$jobs in
  *[!0-9]*) echo "fuzz: SECONDS and FUZZ_JOBS must be numbers" >&2; exit 2 ;;
esac

corpora=${CG_PCRE2_CORPORA:-${CARGO_TARGET_DIR:-$PWD/target}/corpora}
if [ -d "$corpora" ]; then
  export CG_PCRE2_CORPORA="$corpora"
else
  unset CG_PCRE2_CORPORA
fi
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$PWD/target}/fuzz"
work=$CARGO_TARGET_DIR
host=$(rustc -vV | sed -n 's/^host: //p')
manifest=fuzz/Cargo.toml

# The harness's own tests and the seed writer: a plain build (the
# instrumented one needs libFuzzer).
cargo test --locked --release --manifest-path "$manifest" --lib
cargo build --locked --release --manifest-path "$manifest" --bin seed
rm -rf "$work/seeds" "$work/seeds-wide"
"$work/release/seed" "$work/seeds"
if [ -d fuzz/seeds ]; then cp fuzz/seeds/* "$work/seeds/"; fi # past findings (#205)
"$work/release/seed" --wide "$work/seeds-wide" # testinput11/12 at 16 and 32 bits
if [ -d fuzz/seeds-wide ]; then cp fuzz/seeds-wide/* "$work/seeds-wide/"; fi # (#1572)

# The target, instrumented as cargo-fuzz does. --target keeps the flags off
# build scripts and puts the build under target/fuzz/<host>.
# build_targets MANIFEST: builds the two targets of MANIFEST's workspace
# into $CARGO_TARGET_DIR/<host>/release.
build_targets() {
  RUSTFLAGS="-Cpasses=sancov-module \
    -Cllvm-args=-sanitizer-coverage-level=4 \
    -Cllvm-args=-sanitizer-coverage-inline-8bit-counters \
    -Cllvm-args=-sanitizer-coverage-pc-table \
    -Cllvm-args=-sanitizer-coverage-trace-compares \
    -Cllvm-args=-sanitizer-coverage-stack-depth \
    --cfg fuzzing -Cdebug-assertions -Coverflow-checks" \
    cargo build --locked --release --manifest-path "$1" \
    --target "$host" --bin regex --bin regex_wide
}
build_targets "$manifest"
bin=$work/$host/release

mkdir -p "$work/corpus" "$work/corpus-wide" "$work/artifacts"
rm -rf "$work/artifacts"/*

# Each target gets at least a second: libFuzzer reads 0 as no time limit.
narrow=$((seconds / 2))
[ "$narrow" -ge 1 ] || narrow=1
wide=$((seconds - narrow))
[ "$wide" -ge 1 ] || wide=1
fuzz regex "$narrow" "$work/corpus" "$work/seeds"
fuzz regex_wide "$wide" "$work/corpus-wide" "$work/seeds-wide"

# A target's findings are reported (report_new) after each of its runs. A
# finding, or a run that failed with only pre-existing artifacts or none,
# fails the check; pre-existing findings alone do not.
if [ $found -ne 0 ] || [ $status -ne 0 ]; then
  echo "fuzz: FAIL (exit $status)" >&2
  exit 1
fi
if [ $known -ne 0 ]; then
  echo "fuzz: PASS, only findings pre-existing on base $base_rev (#622) in $seconds s"
  exit 0
fi
echo "fuzz: PASS, no findings in $seconds s"
