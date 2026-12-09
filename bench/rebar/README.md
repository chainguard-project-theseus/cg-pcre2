# rebar with a cg-pcre2 engine

[rebar](https://github.com/BurntSushi/rebar) is BurntSushi's regex
barometer: curated benchmark sets, an expected count for every benchmark,
and runner programs that speak one protocol for every engine. It already
has `pcre2` (PCRE2's interpreter) and `pcre2/jit`. This suite adds `cg-pcre2`
and `cg-pcre2/jit`, so cg-pcre2 is compared like for like with libpcre2's
interpreter, its JIT and `rust/regex` (design 9).

`cg-pcre2` is not a new runner. It is rebar's own pcre2 runner
(`engines/pcre2`), built against Wolfi's `pcre2-dev`, run with
`LD_LIBRARY_PATH` pointing at a directory that holds only cg-pcre2's
`libpcre2-8.so*`. Every engine makes the same calls through the same
binary:

| engine | library | calls |
|---|---|---|
| `pcre2` | Wolfi libpcre2-8 | `pcre2_match` |
| `pcre2/jit` | Wolfi libpcre2-8 | `pcre2_jit_compile`, then `pcre2_match` |
| `cg-pcre2` | cg-pcre2 | `pcre2_match` |
| `cg-pcre2/jit` | cg-pcre2 | the same calls as `pcre2/jit`: cg-pcre2's native code where a pattern has it, the matcher otherwise ([docs/jit.md](../../docs/jit.md) 1) |
| `rust/regex` | the regex crate, rebar's pin | |

## Running it

```sh
make bench NAME=rebar
make bench NAME=rebar ARGS="-f '^curated/0[1-3]-' --max-time 1s"
make bench NAME=rebar ARGS="-e '^cg-pcre2' -f . --verify"
make bench NAME=rebar ARGS=--selftest             # the SHA-256 negative check
```

The default run measures rebar's curated set (52 benchmarks) for `pcre2`,
`pcre2/jit`, `cg-pcre2`, `cg-pcre2/jit` and `rust/regex`, with rebar's
defaults (3 s per benchmark after 1.5 s of warm-up). With four engines,
before `cg-pcre2/jit` joined the default, it took about 25 minutes on a
builder. By rebar's defaults the fifth adds about 4 minutes of measuring
(52 benchmarks at 4.5 s each), more where its verification retries a
timeout; this is arithmetic, not a measured time.
`ARGS` go to `rebar measure`:

| argument | default | effect |
|---|---|---|
| `-f REGEX` | `^curated/` | benchmarks, by `group/name` (`-f .` is all of them) |
| `-e REGEX` | `^(pcre2\|pcre2/jit\|cg-pcre2\|cg-pcre2/jit\|rust/regex)$` | engines: both libraries with and without the JIT, and rust/regex |
| `--max-time D` | `3s` | time per benchmark (`1s`, `500ms`) |
| `--verify` | | stop after the verification |

`make` expands `$`, so a regex in `ARGS` ends with `\z` instead
(`-e '^(pcre2|cg-pcre2)\z'`). The results go to
`target/remote-out/bench/rebar/rebar-<arch>.csv` (rebar's CSV) and
`rebar-<arch>.txt` (the versions, `rebar rank` and `rebar cmp`), which
`make bench` brings back. rebar can compare saved CSVs again:
`rebar cmp a.csv b.csv`, `rebar rank`, `rebar diff`.

Reportable numbers come from an otherwise idle builder, as for
`make bench` (`bench/README.md`).

## What run.sh does

1. **Fetch.** rebar at the pinned commit, from
   `https://github.com/BurntSushi/rebar/archive/<commit>.tar.gz`, through
   `ci/consumers.sh fetch`, which checks the SHA-256 on every use, cached
   or not. The cache is `target/bench/rebar-cache`. `--selftest` runs a
   copy of `run.sh` whose SHA-256 is tampered with, with the genuine
   tarball in its cache, and requires the fetch to fail.
2. **Patch a fresh copy** (`target/bench/rebar/`):
   - `engines/pcre2/build.rs` links `-lpcre2-8` instead of compiling
     rebar's vendored PCRE2, which is deleted;
   - `benchmarks/engines.toml` gains `cg-pcre2` and `cg-pcre2/jit`: the pcre2
     runner's `interp` and `jit` modes with
     `LD_LIBRARY_PATH=$CG_PCRE2_LIB`;
   - every benchmark that lists `pcre2` or `pcre2/jit` lists `cg-pcre2` or
     `cg-pcre2/jit` too. A count line whose engine regex names `pcre2` names
     `pcre2|cg-pcre2|cg-pcre2/jit` instead, so both cg-pcre2 engines are held to the
     count expected of libpcre2's interpreter: cg-pcre2's JIT functions
     answer as its matcher (native code is proved to, JS3 and JS3', and a
     pattern without native code runs the matcher; docs/jit.md 1). A count
     given only for `pcre2/jit` (where the PCRE2 JIT and interpreter
     disagree) does not apply to `cg-pcre2/jit`.
3. **Build and prove the swap.** rebar, the pcre2 runner (which must have
   `NEEDED libpcre2-8.so.0`) and the `rust/regex` runner. The runner
   reports Wolfi's `PCRE2_CONFIG_VERSION` on its own and cg-pcre2's
   (`10.49 2026-09-28 (cg)`) under `LD_LIBRARY_PATH`. `ci/consumers.sh
   loaded` checks with `LD_DEBUG` that the loader initializes
   `libpcre2-8.so.0` from `$CG_PCRE2_LIB` and nowhere else. The versions
   rebar records for the selected benchmarks must name cg-pcre2 for the cg-pcre2
   engines and not for the pcre2 ones.
4. **Verify** (`rebar measure --verify`): each selected benchmark runs
   once and its count is checked. A cg-pcre2 failure fails the run, except:
   - a timeout (rebar allows 10 s for the one run) is verified again with
     `--timeout 300s` (`CG_PCRE2_REBAR_VERIFY_TIMEOUT`). If the count is then
     right, the benchmark is listed as slow;
   - a failure libpcre2 shares, with the same message, is listed as a
     benchmark whose expected count is not PCRE2 10.49's. rebar's
     expectations come from its vendored PCRE2 10.47, with older Unicode
     tables.

   A wrong count from cg-pcre2 is an engine bug: file it as a `kind/bug`
   issue, never skip the benchmark.
5. **Measure** (`rebar measure`), then `rebar rank` and `rebar cmp`. A
   cg-pcre2 measurement error fails the run. A timeout is listed instead,
   since step 4 checked that benchmark's count.

## What cg-pcre2 runs

rebar is 8-bit only, so the 16-bit and 32-bit libraries are not
measured. cg-pcre2 refuses no feature rebar uses. It runs every benchmark
that lists `pcre2` or `pcre2/jit`: 221 for `cg-pcre2` and 285 for
`cg-pcre2/jit` across all of rebar's sets, 43 and 45 of them in the curated
set. rebar leaves `pcre2` (the interpreter) out of some benchmarks because
it is too slow there, and `cg-pcre2` follows it.

Verification of all of rebar's benchmarks (`-e '^cg-pcre2' -f . --verify`)
passes. It lists:

- **slow** (rebar's 10 s timeout for the one verification run is exceeded;
  the count is right with `--timeout 300s`), on `cg-pcre2/jit`:
  `wild/ruff/whitespace-around-keywords` (a leading `(\s*)` makes every
  position an attempt). rebar leaves `pcre2` out of it, so `cg-pcre2` does
  not run it. `unicode/codepoints/any-one` and
  `unicode/word/boundary-any-russian`, which rebar also leaves `pcre2` out
  of, verify in time since the `MATCH_INVALID_UTF` subject check stopped
  reading the rest of the subject on every call.
- **expected count is not PCRE2 10.49's**, on `cg-pcre2/jit`:
  `unicode/codepoints/letters-one` (`\p{L}{100}`) counts 1333, as
  libpcre2 10.49's JIT does (Unicode 17); rebar expects 1289 of PCRE2
  (Unicode 16) and 1333 of engines on Unicode 17.

Every other benchmark verified at once (arm64, 2026-10-25).

## Pinned rebar

| | |
|---|---|
| commit | `463d00f31887e84c38467805b9e3122c314b9521` (2026-06-27) |
| tarball SHA-256 | `58b0d48297657a67908fd41518a7178bfec0036d13192935613e46058ef72569` |

To move the pin, change `rebar_commit` and `rebar_sha256` in `run.sh`
together (`curl -sSfL <url> | sha256sum`), and publish a new baseline.

## Baseline

The default run (rebar's curated set, rebar's default 3 s per benchmark)
on each GCE builder, on 2026-10-23. Both measure main `8cbc200` plus this
suite (tree `46047fd`), with no other container using the CPU, and pass
rebar's verification for every benchmark. The full output is checked in:
`baseline/rebar-<arch>.txt` (the versions, `rebar rank`, `rebar cmp`) and
`baseline/rebar-<arch>.csv` (rebar's CSV, for `rebar cmp` or `rebar diff`
against a later run).

The baseline was measured before the project was renamed cg-pcre2; its
files use the current name.

| builder | machine | file |
|---|---|---|
| arm64 (c4a-standard-32) | aarch64, Arm Neoverse-V2, 32 vCPU | `baseline/rebar-aarch64.txt` |
| amd64 (c4-standard-32) | x86_64, Intel Xeon Platinum 8581C, 32 vCPU | `baseline/rebar-x86_64.txt` |

`rebar rank`, the geometric mean of each engine's speed ratio to the
fastest engine on each benchmark it runs (1.00 would be the fastest
everywhere; lower is better):

| engine | arm64 | amd64 | benchmarks |
|---|---|---|---|
| `rust/regex` 1.12.4 | 2.15 | 2.16 | 52 |
| `pcre2/jit` 10.49 (Wolfi) | 3.02 | 3.65 | 45 |
| `cg-pcre2` 0.1.0 | 17.65 | 20.78 | 43 |
| `pcre2` 10.49 (Wolfi) | 21.35 | 25.64 | 43 |

Each comparison (arm64 numbers; amd64 gives the same picture):

- **cg-pcre2 against `pcre2`** (the interpreter, the like-for-like engine):
  ahead overall. cg-pcre2 is faster on the ASCII literal, alternation, ASCII
  bounded-repeat and ReDoS benchmarks, where its linear-time engine runs:
  `02-literal-alternate/sherlock-en` 4.0 GB/s against 596 MB/s,
  `08-words/long-english` 490 against 54 MB/s, `06-cloud-flare-redos/
  simplified-long` 218 MB/s against 27 KB/s. It is slower on
  `04-ruff-noqa/tweaked`, `07-unicode-character-data/parse-line`,
  `08-words/all-english`, `11-unstructured-to-json/extract` and the
  `09-aws-keys` searches, and compiles 8 to 38 times slower
  (`03-date/compile-ascii` 7.05 ms against 186 us), except
  `10-bounded-repeat/compile-capitals`, where it compiles 2.3 times
  faster.
- **cg-pcre2 against `pcre2/jit`**: behind on most benchmarks, by about 6x
  in the geometric mean. cg-pcre2 is ahead on the English
  `02-literal-alternate` benchmarks (sherlock-en 4.0 against 1.16 GB/s),
  `08-words/long-english`, `10-bounded-repeat/letters-en`,
  `14-quadratic/10x` and the simplified `06-cloud-flare-redos` benchmarks
  (simplified-long 218 MB/s against 380 KB/s).
- **cg-pcre2 against `rust/regex`**: within 2x on the ASCII literal and
  alternation benchmarks, `08-words/long-english`,
  `10-bounded-repeat/context` and `capitals` and `14-quadratic/2x` and
  `10x`; further behind on the rest.
- **Non-ASCII haystacks**: on the Russian and Chinese benchmarks
  (`sherlock-ru`, `sherlock-zh`, `letters-ru`, `all-russian`,
  `long-russian`) cg-pcre2 runs at about the interpreter's speed, 168 KB/s
  to 43 MB/s, 28 to 9000 times slower than the JIT (before the fix that
  made cg-pcre2's per-call cost under rebar's `PCRE2_MATCH_INVALID_UTF`
  independent of the rest of the subject).

These are the targets of the performance work.
