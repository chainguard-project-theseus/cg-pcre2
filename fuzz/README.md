# Fuzzing cg-pcre2

cg-pcre2 has six fuzz targets. Two drive the Rust API (`regex`,
`regex_wide`), and four drive the C ABI: the differential driver,
which compares every answer with Wolfi's libpcre2, the ABI
harness (`fuzz/abi/`), which runs upstream's OSS-Fuzz harness under ASan
and UBSan, the serialize target (`fuzz/abi/serialize.c`), which decodes
arbitrary serialized streams under the same sanitizers, and the POSIX
target (`fuzz/abi/posix.c`), which compares cg-pcre2's POSIX wrapper with
upstream's over the same engine. This file maps what each target reaches
against what consumers call, and lists what no target reaches. What a
release must show is gate 6 of the release checks: every function a
consumer calls is reached. The design is `docs/design.md`, section 8.

## Setup

None beyond the development environment. The Rust targets build on the
stable toolchain: `ci/fuzz.sh` passes the SanitizerCoverage flags
cargo-fuzz would (all stable `-C` options, with `--cfg fuzzing`, debug
assertions and overflow checks) and no sanitizer, and runs the libFuzzer
binaries itself. The crate is its own workspace (`fuzz/Cargo.toml`), held
to the committed `fuzz/Cargo.lock`. The two C targets build with clang-21,
which their scripts install with `apk` when it is missing. They link a
copy of cg-pcre2's library built with the same SanitizerCoverage flags, so
libFuzzer sees the Rust engine's coverage through the real C entry points.

```sh
make fuzz FUZZ_SECONDS=1200              # regex, then regex_wide, half each
make run CMD='sh ci/fuzz-abi.sh 600'     # ABI harness
make run CMD='FUZZ_SECONDS=28800 FUZZ_JOBS=auto sh ci/fuzz.sh'   # a long campaign
```

`ci/fuzz.sh` takes one time for both Rust targets and gives each half.
Each script keeps its working corpus under `target/` for later runs:
`target/fuzz/corpus` and `corpus-wide`, and `target/fuzz-abi/corpus`
(`corpus-16`, `corpus-32`).

## Targets

The "reaches" column is measured, not read from the source (the functions
that the error-text, copy, old-names, JIT-stack and POSIX checks added
after the first replay are read from the source until the next replay):
each target's corpus was grown for 30 minutes and replayed through a
coverage build of the C libraries (below, "Did it reach the code"). An
exported function counts as reached when its entry count is above 0.

| Target | Entry points it reaches | Options and modes it sets | Consumers that rely on them |
|---|---|---|---|
| `regex` (`fuzz/fuzz_targets/regex.rs`, `fuzz/src/lib.rs`) | `cg_pcre2::Regex` at 8 bits: compile, match on the VM and the linear engine, `pattern_info`; no C function. Its corpus, replayed through the differential driver, reaches the same 28 C functions as the driver's own | Every public compile and extra compile option, every match option, the newline and `\R` conventions, match, depth and heap limits (small tables), offset limit, start offset, ovector size; grammar-aware mutator, `fuzz/pcre.dict` | Every consumer that compiles user patterns: php `preg_*`, `grep -P`, `git grep -P`, nginx `location ~`, haproxy, varnish, glib, R, rspamd, suricata (where the API is the small part) |
| `regex_wide` (`fuzz/fuzz_targets/regex_wide.rs`, `fuzz/src/wide.rs`) | `Regex<u16>` and `Regex<u32>`; no C function. Its corpus through the driver at 16 and 32 bits reaches the same 28 C functions | As `regex`, at 16 and 32 bits, plus surrogate and above-U+10FFFF units; the cross-width property only with `CG_PCRE2_CROSS_WIDTH=1` | qt5 and qt6 (16 bits), fish (32 bits), rizin (all widths) |
| differential | At each width: `pcre2_compile`, `pcre2_code_free`, the compile and match context create and free, `pcre2_set_newline`, `_bsr`, `_compile_extra_options`, `_match_limit`, `_depth_limit`, `_heap_limit`, `_offset_limit`, `pcre2_pattern_info`, `pcre2_match_data_create` and `_create_from_pattern`, `pcre2_match_data_free`, `pcre2_match`, `pcre2_dfa_match`, `pcre2_substitute`, `pcre2_jit_compile`, `pcre2_jit_match`, `pcre2_get_ovector_pointer`, `_count`, `pcre2_get_mark`, `pcre2_get_startchar`, `pcre2_config`, `pcre2_get_error_message` (28: each compile or match error's code and its two neighbours, into buffers of 0, 1, the text's length, one more and 256 units, with guard units after them); in copy mode also `pcre2_code_copy`, `pcre2_code_copy_with_tables`, `pcre2_compile_context_copy` and `pcre2_match_context_copy` on cg-pcre2's side (32); in old-names mode also `pcre2_general_context_create`, `pcre2_general_context_free` and `pcre2_set_recursion_limit` on cg-pcre2's side; with a JIT stack also `pcre2_jit_stack_create`, `pcre2_jit_stack_assign` and `pcre2_jit_stack_free` on both sides; `pcre2_callout_enumerate` on every code, and in conversion mode `pcre2_pattern_convert`, `pcre2_converted_pattern_free`, the convert context create and free, `pcre2_set_glob_escape` and `_separator` (45 with every mode) | The `regex` header: every defined compile, extra and match option bit (`NO_UTF_CHECK` aside), the `PCRE2_SUBSTITUTE_*` bits of the match word, newline, `\R`, limits, offset limit, start offset, ovector size; DFA (limits bit 6) and substitute (bit 7); copy mode (extra options bits 30 and 31); a JIT stack (none, small, large, or through a callback: bits 26-27) and `PCRE2_JIT_TEST_ALLOC` (bit 28); conversion (match options bit 23, with extra options bits 18 to 22 choosing it: POSIX basic and extended, the three glob forms, `PCRE2_CONVERT_UTF`, a glob escape and separator); the JIT mode the match options need. cg-pcre2's own JIT is checked against its `pcre2_match` | The core API of all 43 families; `dfa_match` (exim, glib, openresty, ingress-nginx, semgrep); `substitute` (fish, mod-auth-openidc); `jit_compile` (24 families) and `jit_match` (git, glib, haproxy, php, rspamd, modsecurity, ugrep); `set_newline` (fish, glib, rizin, rspamd); `set_bsr` (glib); extra options (grep, njs, php); 16 and 32 bits (qt, fish, rizin) |
| ABI harness (`fuzz/abi/`, `ci/fuzz-abi.sh`; [README](abi/README.md)) | At 8, 16 and 32 bits: `pcre2_compile`, `pcre2_code_free`, the compile and match context create and free, `pcre2_general_context_create`, `pcre2_set_match_limit`, `_depth_limit`, `_callout`, `_max_pattern_compiled_length`, `pcre2_pattern_info`, `pcre2_match_data_create` and `_free`, `pcre2_match`, `pcre2_dfa_match`, `pcre2_jit_compile`, `pcre2_substitute`, `pcre2_get_ovector_pointer`, `_count`, `pcre2_get_mark`, `pcre2_get_startchar`, `pcre2_substring_copy_bynumber`, `_get_bynumber`, `_length_bynumber`, `_free`, `_list_get`, `_list_free`, `pcre2_serialize_encode`, `pcre2_serialize_free`, `cg_pcre2_serialize_decode_n`, `pcre2_config` (32); with the copy checks also `pcre2_code_copy`, `pcre2_code_copy_with_tables`, `pcre2_general_context_copy` and `_free`, `pcre2_compile_context_copy`, `pcre2_match_context_copy`, `pcre2_set_heap_limit` and `pcre2_match_data_create_from_pattern` (40); with a JIT stack also `pcre2_jit_stack_create`, `pcre2_jit_stack_assign` and `pcre2_jit_stack_free` (43); with the enumerate and convert checks also `pcre2_callout_enumerate`, `pcre2_pattern_convert`, `pcre2_converted_pattern_free`, the convert context create, copy and free, `pcre2_set_glob_escape` and `_separator` (51) | Upstream's allowed compile options (no `MATCH_INVALID_UTF`, `NEVER_UTF`, `NEVER_UCP`, no extra options, no newline or `\R` setting) and match options (`ANCHORED`, `ENDANCHORED`, `NOTBOL`, `NOTEOL`, `NOTEMPTY`, `NOTEMPTY_ATSTART`, `PARTIAL_HARD`, `PARTIAL_SOFT`), match and depth limit 100, a callout, a tracking general context, guard bytes after caller buffers; three inputs in four run on code and context copies whose originals are freed; every pattern also converted (a conversion and glob characters from a hash of the pattern) into guarded buffers | Consumers that pass their own buffers and allocators: suricata and mod-auth-openidc (substrings), semgrep (callouts), git, nginx, php, exim, clamav, njs (general context), libselinux (serialization) |
| serialize (`fuzz/abi/serialize.c`, run by `ci/fuzz-abi.sh`; [README](abi/README.md)) | At 8, 16 and 32 bits: `pcre2_serialize_get_number_of_codes`, `pcre2_serialize_decode`, `cg_pcre2_serialize_decode_n`, `pcre2_serialize_encode`, `pcre2_serialize_free`, then on each decoded code `pcre2_pattern_info`, `pcre2_match`, `pcre2_dfa_match`, `pcre2_jit_compile`, `pcre2_substitute`, the substring functions by number, `pcre2_code_free`, and the match context, match data and limit setters (31) | The first 4 input bytes: the number of codes asked for (or -1), match options, JIT and DFA, a NULL general context, fixed-size match data; the rest is the stream, ending at an unreadable page | libselinux (`file_contexts.bin`) |
| POSIX (`fuzz/abi/posix.c`, run by `ci/fuzz-abi.sh`; [README](abi/README.md)) | `pcre2_regcomp`, `pcre2_regexec`, `pcre2_regerror`, `pcre2_regfree` of cg-pcre2's `libpcre2-posix.so.3`, against Wolfi's wrapper (read from the source) | The `REG_*` cflags (`REG_ICASE`, `REG_NEWLINE`, `REG_DOTALL`, `REG_NOSUB`, `REG_UTF`, `REG_UNGREEDY`, `REG_UCP`, `REG_PEND`, `REG_NOSPEC`), the eflags (`REG_NOTBOL`, `REG_NOTEOL`, `REG_NOTEMPTY`, `REG_STARTEND`), `nmatch` 0 to 255, `regerror` codes and buffer sizes; guard entries after `pmatch` and guard bytes after the error buffer | frr (as-path access lists), mariadb's tools, tig (search), xterm (`charClass`, selection) |

The diff driver at 16 and 32 bits reaches the same 45 functions at that
width. The ABI harness and the serialize target run at 8, 16 and 32
bits; their 16- and 32-bit rows are read from the source, as
the same code at another width, until the next replay measures them.
The POSIX target reaches `libpcre2-posix.so.3` at 8 bits, its only
width.

### What no target reaches

The exported functions of `crates/cg-pcre2-capi/maps/` with an entry count
of 0 in every replay. "Consumers" lists the known families that import the
function. A row with consumers is a gap to close before a release (gate
6), each with its status.

| Function (at every width unless named) | Consumers | Status |
|---|---|---|
| `pcre2_maketables`, `pcre2_set_character_tables`, `pcre2_maketables_free` | R, git, gitaly, grep, php, semgrep | open: a differential of the API surfaces no harness checks, part 1 in draft |
| `pcre2_substring_number_from_name`, `pcre2_substring_nametable_scan` | glib, semgrep | open: a differential of the API surfaces no harness checks, part 1 in draft |
| `pcre2_next_match`, `pcre2_substring_copy_byname`, `_get_byname`, `_length_byname`, `pcre2_set_substitute_callout`, `pcre2_set_substitute_case_callout` | none | open: a differential of the API surfaces no harness checks |
| `pcre2_get_match_data_size`, `pcre2_get_match_data_heapframes_size`, `pcre2_jit_free_unused_memory`, `pcre2_set_max_pattern_length`, `pcre2_set_max_varlookbehind`, `pcre2_set_optimize`, `pcre2_set_parens_nest_limit`, `pcre2_set_compile_recursion_guard`, `pcre2_set_recursion_memory_management`; cg-pcre2's own `cg_pcre2_get_leftchar`, `cg_pcre2_get_rightchar`, `cg_pcre2_pattern_flags`, `cg_pcre2_version` | none | none: these read no untrusted input |

Options consumers use and no target sets: the custom character tables.
Every other compile, extra, match, substitute, newline and `\R` option
that known consumers use is a header bit of the differential driver and of
`regex`/`regex_wide`. Only the differential driver sets
`MATCH_INVALID_UTF`, the extra options and the newline and `\R`
conventions at the C ABI; the ABI harness, the target that runs under
ASan, uses upstream's narrower set (above).

### Did it reach the code

Measured on main 13d10a6e (the serialize target on 3c88aeae, after it was
added), amd64, on 8 vCPU machines, to map the targets. Each target
ran 30 minutes (the C targets with `FUZZ_KEEP_GOING=1`) from its usual
seeds:

| Target | Workers | Final `cov:` | `cov:` at 22.5 min | Corpus | Crashes or divergences |
|---|---:|---:|---:|---:|---|
| `regex` | 4 | 28434 | 28224 | 18575 | none |
| `regex_wide` | 4 | 16502 | 16398 | 17042 | none |
| differential, 8 bits | 3 | 33109 | 32775 | 11145 | none |
| differential, 16 bits | 2 | 9751 | 9657 | 6677 | none |
| differential, 32 bits | 2 | 8961 | 8905 | 4950 | none |
| ABI harness | 14 | 29510 | 29471 at 28 min | 19456 | none (with a fix for the harness's preflight applied locally) |
| serialize (main 3c88aeae) | 14 | 25391 | 24988 | 10384 | none |

Coverage was still growing in the last quarter of every run, so 30
minutes is a sample of what each target reaches, not a campaign; the
release campaign runs each target for at least 4 hours per architecture.

The coverage replay, step by step:

1. Build `cg-pcre2-capi` again with `RUSTFLAGS="-Cinstrument-coverage
   --cfg fuzzing -Cdebug-assertions -Coverflow-checks"` (no LTO, 16
   codegen units, as the fuzz scripts build it).
2. Link `libpcre2-8/16/32.so.0` from that archive, adding the objects of
   rustc's
   `libprofiler_builtins-*.rlib` and `-Wl,-u,__llvm_profile_runtime`: the
   staticlib leaves the profiler runtime out.
3. Run each target's built driver over its corpus and seeds, 50 files per
   process (`-runs=1`), with `LLVM_PROFILE_FILE` set and the differential
   driver pointed at the coverage library (`CG_PCRE2_DIFF_CG_PCRE2`,
   `CG_PCRE2_DIFF_CONTINUE=1`), the ABI harness through
   `LD_LIBRARY_PATH`. The `regex` and `regex_wide` corpora go through the
   differential driver, whose input formats they share.
4. `llvm-profdata merge` the profiles per target, then `llvm-cov export
   -format=lcov` against the width's library, and read each exported
   function's `FNDA` entry count. rustc's LLVM is 22, so the tools are
   `llvm-22`'s, which conflicts with clang-21's `llvm-21`: install it after
   the drivers are built.

A few 50-file processes hit the 120-second replay timeout and wrote no
profile, so the counts are a lower bound; no function's reached or
unreached status rests on them alone.

### Scheduled runs

Gate 6 needs `fuzz-nightly` green for the last 7 days. From 2026-11-19 to
2026-11-25:

| Date (UTC) | Check | Result |
|---|---|---|
| 2026-11-19 | fuzz-nightly | green |
| 2026-11-20 | fuzz-nightly | red on both architectures: a slow unit and a timeout on `regex`, which run in 2 ms on main 13d10a6e |
| 2026-11-21 to 2026-11-25 | fuzz-nightly | green, five nights |
| 2026-11-22 | fuzz-diff-weekly | green, all four instances |

So the condition does not hold yet: the green run starts on 2026-11-21,
and reaches 7 days with the nightly of 2026-11-27 if each night stays
green.

## Seed corpus

Each script writes its seeds at the start of a run:

- **Upstream's testinput files** (`tests/upstream/testdata/testinput1` to
  `29`): every pattern, with the compile options its modifiers set, once
  per subject line (`fuzz/src/seed.rs`). `seed --wide` writes testinput11
  and 12 at 16 and 32 bits. Each subject line's modifiers, after the
  `#subject` defaults and the pattern controls pcre2test copies into a
  subject (`replace=`, `global`, `substitute_*`; a pattern's option
  modifiers stay compile options), set the rest of the header
  (`seed::Matching`): the match option modifiers the match options word,
  `offset=` the start offset (at most 255), `ovector=` the ovector pairs
  (at most 127), `dfa` limits bit 6 and `dfa_shortest`
  `PCRE2_DFA_SHORTEST`, and `replace=` (without its `[n]` buffer size, at
  most 255 code units) limits bit 7 and the trailer, with `global` and the
  `substitute_*` controls as `PCRE2_SUBSTITUTE_*` bits. The `regex`
  targets' decoders leave the trailer out of the subject, as the
  differential driver does. `match_limit=`, `depth_limit=` and
  `heap_limit=` pick the differential driver's smallest limit at or above
  the value (index 0, the library's default, above them all), so a subject
  that needs its limit to end, such as testinput2's `(?0)` with
  `disable_recurseloop_check`, does not run the driver out of memory.
  Other modifiers are ignored.
- **The consumer tests' and workloads' inputs** (`fuzz/src/consumers.rs`):
  the patterns of `bench/consumers/` (grep, git grep, systemd, apache2,
  haproxy, nginx, varnish, suricata) and `tests/consumers/` (systemd,
  gdal, tig, postfix, syslog-ng, lighttpd, semgrep), each with the compile
  options its consumer passes, and two subjects from its directory. `seed`
  writes them after the testinput seeds, so every 8-bit target starts from
  them.
- **The real-world corpora**: every `testinput-*` file in `target/corpora`
  (`ci/corpora.sh`), when that directory exists. Every CI fuzzing check
  (fuzz, fuzz-nightly, fuzz-diff and fuzz-diff-weekly at 8 bits, fuzz-abi)
  runs `ci/corpora.sh` first, in a step of its own, so their seeds include
  them; the run logs `(corpora: .../target/corpora)`.
- **`fuzz/seeds/`**: past findings and the CVE inputs below, in the
  18-byte header format. `ci/fuzz.sh` (`regex`) and the differential
  driver (8 bits) copy them in, and `ci/fuzz-abi.sh` converts them for the
  ABI harness.
- **`fuzz/seeds-wide/`**: the 16- and 32-bit targets' past findings and
  CVE inputs, in `regex_wide`'s format (`fuzz/src/wide.rs`: the width
  byte, then the 18-byte header, with the pattern and subject in
  little-endian units). `ci/fuzz.sh` (`regex_wide`) copies them all in,
  and the differential driver at 16 or 32 bits those whose width byte
  names that width.
- **The dictionary** `fuzz/pcre.dict`, for `regex`, the differential
  driver and the ABI harness.


### CVE inputs

Each CVE in PCRE's and PCRE2's history with a public reproducer is in a
seed: either upstream added it to a testinput file (so every run's seeds
hold it), or it is a file `fuzz/seeds/cve-<id>-<what>`. The crate's test
`cve_seeds_pass` runs every `cve-*` file through the `regex` property
check, and the differential driver finds no divergence on any of them.

In testinput files (the line of the pattern):

| CVE | Where |
|---|---|
| CVE-2006-7225 | testinput1:3913 (a variant, `[[,abc,]+]`) |
| CVE-2006-7230 | testinput1:3918, 3921; testinput5:998, 1002 |
| CVE-2007-1659 | testinput2:2250, 2252, 2254 |
| CVE-2007-1661 | testinput4:1388, 1392, 1396 |
| CVE-2007-1662 | testinput2:2294 |
| CVE-2007-4767 | testinput5:877, 879, 889 |
| CVE-2007-4768 | testinput5:881 |
| CVE-2008-2371 | testinput4:588 |
| CVE-2015-2325 | testinput2:4542 |
| CVE-2015-2326 | testinput2:4544; testinput8:144 |
| CVE-2015-2328 | testinput1:5006 |
| CVE-2015-8382 | testinput1:5829 |
| CVE-2015-8384 | testinput2:4711 |
| CVE-2015-8385 | testinput1:5855 |
| CVE-2015-8389 | testinput17:236 |
| CVE-2015-8390 | testinput2:4738, 4740 |
| CVE-2015-8391 | testinput2:4742 |
| CVE-2015-8394 | testinput2:4797, 4799 |
| CVE-2016-3191 | testinput8:181, 183 |
| CVE-2025-58050 | testinput2:6913, 6916 |
| CVE-2026-86145 | testinput6:5270 (the seed selects the DFA) |
| CVE-2026-89156 | testinput17:361 (the seed has `offset=2,ps`) |
| CVE-2026-89160 | testinput10:590, 594; testinput12:503, 507 |
| CVE-2026-89162 | testinput5:297; testinput10:428 (the serialize target's seeds are streams encoded from the testinput patterns) |

In `fuzz/seeds/`, from the bug reports, advisories and ChangeLog entries
behind the project's vulnerability classes: CVE-2005-2491 (a group with a
huge repeat), CVE-2014-8964, CVE-2014-9769 (the Emerging Threats pattern;
its subject was never published, so the seed's is a path), CVE-2015-2327,
CVE-2015-3210, CVE-2015-3217, CVE-2015-5073, CVE-2015-8380 (one ovector
pair), CVE-2015-8381 (two), CVE-2015-8382 (the bug report's pattern;
testinput1:5829 holds upstream's), CVE-2015-8388, CVE-2016-1283 (two),
CVE-2017-6004, CVE-2017-11164, CVE-2017-16231 (its 23,812-byte subject cut
to 4,008 bytes, the targets' length limit) and CVE-2022-1586.

In `fuzz/seeds-wide/`, at 32 bits, from the pcretest `-32` inputs of
github.com/asarubbo/poc. Each file there holds many patterns and subject
lines; the seed is the one pattern and subject line that has what the bug
needed, read as pcretest 8.40 reads its input (a NUL ends the line's text,
the bytes are units, the data escapes resolved). `\o{...}` with more than
12 digits and no closing brace gives a unit past U+10FFFF and leaves the
rest of the line literal. pcretest's own steps (`\C0`'s copy, `\O`'s
ovector size) are calls the targets do not make, so the seed keeps only
the pattern, the subject and the match options. The wide crate's test
`committed_wide_seeds_pass` runs every file through the `regex_wide`
check.

| CVE | Input | Seed |
|---|---|---|
| CVE-2017-7186 | 00204, the first pattern, `/W` (UCP), its second subject line | `cve-2017-7186-ucd-above-10ffff`: `\D+\pP` on a subject with the unit 0x7fffffff |
| CVE-2017-7244 | 00206, the first pattern, `[PM\W\xd0]?0` with `/EW` (DOLLAR_ENDONLY, UCP), its third subject line (`\P`: PARTIAL_SOFT) | `cve-2017-7244-xclass-above-10ffff`: a class with `\W` on a subject with the unit 0x49249249 |
| CVE-2017-7245 | 00207, the second pattern, `\S+\d+` with `/W`, the first subject line whose `\C0` copies a match past 64 units (`\D`: the DFA, limits bit 6) | `cve-2017-7245-copy-long-match` |
| CVE-2017-7246 | 00209, the third pattern, `\S+\d+` with `/W`, the subject line whose `\C0` copies a 67-unit match | `cve-2017-7246-copy-longer-match` |

Longer than the targets' 4096-byte `-max_len`, so tests instead, each on
a 256 KiB thread stack as `crates/cg-pcre2/tests/native_stack.rs` runs
the stack-exhaustion cases:

| CVE | Test |
|---|---|
| CVE-2005-4872, CVE-2006-7227 | `crates/cg-pcre2/tests/oversized_cves.rs`: name tables of 36,000 bytes (1,000 names) and 1,310,000 bytes (10,000 names of 128 units), every entry in upstream's layout, and one name past either limit refused with error 149 or 148 |
| CVE-2017-16231 | `crates/cg-pcre2/tests/oversized_cves.rs`: the whole 23,812-byte subject, VM and DFA |
| CVE-2026-103111 | `crates/cg-pcre2-capi/tests/oversized_cves.rs`: upstream's testinput17 case after 10.49's tag (commit 2b403829), the 11,222-byte expanded pattern, through `pcre2_match` and `pcre2_jit_match` with a `pcre2_jit_stack_create(1, 192 * 1024)` stack |

CVE-2026-89157 and CVE-2026-89158 need hundreds of megabytes and a
32-bit `size_t`. The other CVEs have no published input, or are in the
test tools only (pcretest, pcregrep, pcre2test).

## Regression files

cg-pcre2 keeps its regression inputs in `fuzz/seeds/` (16- and 32-bit
ones in `fuzz/seeds-wide/`), not `fuzz/regressions/`: every run starts from them, and the crate's `--lib`
tests replay the ones a property depends on. A file's name says where it
came from: `engine-<issue>-<kind>-<hash>` (a `regex` finding), `limits-...`, and
`cve-<id>-...`.

## A crash workflow

1. A run that finds a crash fails. libFuzzer leaves the input under the
   script's artifacts directory (`target/fuzz/artifacts`,
   `target/fuzz-abi/artifacts`), and the
   script prints it as base64, since a check's machine is deleted
   afterwards. From a check's log, turn the base64 lines back into the
   file with `base64 -d`.
2. Minimize it (below).
3. File an issue citing the input and the failure. A timeout or slow
   input of a class an open issue already tracks goes on that issue as a
   comment (CONTRIBUTING.md, "Scheduled checks are read the day they go
   red").
4. Land the minimized input in `fuzz/seeds/` **with the fix**, not
   before. A divergence that is a deliberate difference gets its
   `docs/abi-changes.md` entry instead, and the differential driver
   tolerates it from then on.

## Reproducing

```sh
host=$(rustc -vV | sed -n 's/^host: //p')
base64 -d > input <<EOF
...
EOF
target/fuzz/$host/release/regex input              # regex_wide for regex_wide-*
target/fuzz/$host/release/regex -minimize_crash=1 -runs=10000 \
  -exact_artifact_path=minimized input
sh ci/fuzz-abi.sh --replay input                   # an ABI finding
```

## CI integration

The CI checks:

- `fuzz` (label `ci/run:fuzz`), 17.5 minutes per Rust target per
  architecture, and the daily `fuzz-nightly`, 20 minutes: `ci/fuzz.sh`.
- `fuzz-diff` (label `ci/run:fuzz-diff`) and the weekly
  `fuzz-diff-weekly`: the differential driver, 8 bits for 10 minutes and
  16 and 32 bits for 5 minutes each, per architecture, each after its
  self-test.
- `fuzz-abi` (label `ci/run:fuzz-abi`): the ABI harness, then the
  serialize target, then the POSIX target, 10 minutes per architecture
  in all (half of it on the harness, a quarter on each target), after
  their self-test.
- `known-citations`, on every pull request and merge: every divergence
  the differential driver tolerates cites an active ABI entry or an open
  issue.

`ci/fuzz.sh` runs the fuzz crate's `--lib` tests before it fuzzes, and
`make lint` runs clippy over the crate.
