# tests/upstream

PCRE2's own test suite, run against cg-pcre2 (design 8).
`ci/conformance.sh testdata` (`make conformance`, the
`conformance / pcre2-testdata` check) builds upstream's `pcre2test` against
cg-pcre2's `libpcre2-8.so.0`, `libpcre2-16.so.0`, `libpcre2-32.so.0` and
`libpcre2-posix.so.3` and compares its output at each width with
upstream's expected output, one pattern block at a time.

## Provenance

Everything under `src/` and `testdata/` is unmodified PCRE2 10.49:

- tag `pcre2-10.49`, release tarball `pcre2-10.49.tar.bz2` from
  <https://github.com/PCRE2Project/pcre2/releases/tag/pcre2-10.49>
- SHA-256 of the tarball:
  `53c156e1ba416a20da8e65395daa132da0d80e76910424caca3fcdae7831d384`
- `testdata/`: the whole directory. It is public domain (`LICENCE.md`).
- `src/`: `pcre2test.c`, `pcre2test_inc.h`, and the sources they include:
  `pcre2_internal.h`, `pcre2_intmodedep.h`, `pcre2_ucp.h`, `pcre2_util.h`,
  `pcre2_tables.c`, `pcre2_ucd.c`, `pcre2_ucptables_inc.h` and
  `pcre2_valid_utf.c`. These are BSD-licensed (`NOTICE`). `pcre2test` uses
  their macros, tables and UTF checker itself; it never reads cg-pcre2's
  objects through them once patched.

`pcre2.h` and `pcre2posix.h` come from `include/` (upstream's, plus the
cg-pcre2 additions block).

## Our files

| file | what |
|---|---|
| `patches/0001-pcre2test-public-api-only.patch` | replaces every read or write of libpcre2's private structures in `pcre2test` with public API calls, prints `bytecode not available` for `/B`, drops `pcre2_printint_inc.h` and skips `-unittest` |
| `patches/0002-pcre2test-no-linear.patch` | applied after 0001: leaves cg-pcre2's `CG_PCRE2_EXTRA_NO_LINEAR` out of `/I`'s "Extra options:" line; `ci/conformance.sh` sets `CG_PCRE2_NO_LINEAR` for testinput15 so its limit tests run on the backtracking matcher (ABI-013) |
| `cg-pcre2-shim.h` | the helpers the patch calls: shadow compile and match contexts (with `CG_PCRE2_NO_LINEAR`), code facts, option and JIT wrappers, defined once per width (`_8`, `_16`, `_32`) |
| `config.h` | a minimal Unicode, no-JIT `config.h` for building `pcre2test`: 8-bit, plus 16- and 32-bit with `CG_PCRE2_PCRE2TEST_WIDE` |
| `normalize.awk` | removes what cg-pcre2 need not match (below) from both outputs |
| `blocks.awk` | splits outputs into pattern blocks and compares them |
| `deviations.txt` | the 8-, 16- and 32-bit blocks that differ on cg-pcre2, each with its reason (the allowed-deviation list) |
| `differential.txt` | the blocks that differ from Wolfi's libpcre2-8, -16 and -32 in the differential mode, each with its reason (the advisory deviation list) |

## What the patch changes

cg-pcre2's contexts, code objects and match data are opaque, with their own
layout (design 3.3). Upstream `pcre2test` reads and writes their fields
directly, so the patch makes it use only the public API:

- **Contexts.** The modifier table writes compile and match context fields
  by offset and copies whole contexts with `memcpy`. Those now go to shadow
  structures (`p3_compile_context`, `p3_match_context`). `P3_CC()` and
  `P3_MC()` copy a shadow into a real library context with the
  `pcre2_set_*` functions before each call that takes one. The shadows start
  from the library's `pcre2_config()` defaults.
- **Code.** `overall_options` comes from `PCRE2_INFO_ALLOPTIONS`, a JIT
  compile from a non-zero `PCRE2_INFO_JITSIZE`, and the POSIX sanity check
  from `PCRE2_INFO_CAPTURECOUNT`. The private flags that `/I` prints are
  recomputed and kept per code pointer: the newline or `\R` convention that
  start-of-pattern items or a `newline` modifier forced, and the
  optimization flags (context flags minus the `NO_*` options).
- **Match data.** `pcre2_get_ovector_pointer()` and `pcre2_get_mark()`. A
  smaller `ovector` count gets a fresh match data block. The private
  heap-frame, copied-subject and matched-by checks are dropped.

- **Widths.** `pcre2test_inc.h` is compiled once per width. The shim
  defines its width-specific helpers once per width too (it includes
  itself with `P3W` set to 8, 16 or 32), and the patch maps the plain
  names (`p3_cc_apply`, `p3_match_context`, ...) to the width's, as
  `pcre2test_inc.h` maps its own globals with `PCRE2_SUFFIX`. The compile
  context shadow is one type for all widths; the match context shadow has
  one type per width (its callbacks take the width's types) with the same
  layout, as libpcre2's contexts do, so the modifier table's offsets
  (`PCRE2_REAL_MATCH_CONTEXT`, the 8-bit one) hold for every width.
- **cg-pcre2's own accessors.** Two facts have no PCRE2 API: the
  ` (caseless)` suffix on first and last code units, and the
  consulted-text bounds behind `allusedtext` and the `<` markers of
  partial matches. The shim reads them with `cg_pcre2_pattern_flags()`,
  `cg_pcre2_get_leftchar()` and `cg_pcre2_get_rightchar()` (the `cg-pcre2
  additions` block of `pcre2.h`, version node `CG_PCRE2_0`), so the patched
  `pcre2test` builds only against cg-pcre2.

**Check of the patch.** Before the shim used those accessors (when it
reported "not caseless" and the match bounds instead), the patched
`pcre2test` built against Wolfi's real libpcre2-8 10.49 passed 8839 of the
8899 blocks this harness runs, and all 60 failures were those two facts.

To change the patch: copy `src/` twice, apply the patch to one copy, edit
it, and regenerate with `diff -ruN` from the pristine copy (paths `a/<file>`
and `b/<file>`). Keep the header text at the top of the patch.

## How a run works

`ci/conformance.sh testdata` builds one `pcre2test` with 8-, 16- and
32-bit support (`-DCG_PCRE2_PCRE2TEST_WIDE`, linked with all three
libraries) and fails at once if `pcre2test -C pcre2-16` or `pcre2-32` says
a width is not built in, or if `pcre2test -<bits> -C` does not name cg-pcre2
at some width. It then runs each test at each width the way 10.49's
`RunTest` does (`pcre2test -q -<bits> [opt] testinputN`), the three widths
in parallel, with the same extra steps: test 2 appends the `-error`
listing, test 21 also runs with `-dfa`, and test 3 runs only when a French
locale can be set. Each width compares with RunTest's expected output for
it (`testoutput11-16`, `testoutput14-32`, `testoutput22-8`, ...). At 8
bits, tests 18 and 19 (19 needs Unicode) go through cg-pcre2's
`libpcre2-posix.so.3`; the patch's POSIX sanity check reads `re_nsub`
against `PCRE2_INFO_CAPTURECOUNT` of `re_pcre2_code`. The script prints
why each skipped test does not apply: 0 (not compared upstream either), 8
(code sizes and bytecode), 16 and 17 (JIT-specific), 28 and 29 (EBCDIC)
and `heap` (frame sizes) at every width; 11-13 at 8 bits, and 9, 10, 18
and 19 at 16 and 32 bits, as RunTest. Tests 1-5, 9-12, 21, 22, 26 and 27
run a second time with `-jit`, as RunTest runs them when JIT is
available, against the same expected output: on aarch64 that pass runs
cg-pcre2's native code for the patterns that get it (design 4.7, 8).

**Normalizer.** `normalize.awk` removes these from both outputs (design 2):
`/M` memory lines, frame and heap-frame sizes, `Minimum match/depth/heap
limit`, `Subject length lower bound`, the JIT annotations
(`JIT compilation was successful`, a trailing ` (JIT)`), and `/B` bytecode
listings, which become the patched `pcre2test`'s fixed line.

**Blocks.** A block starts at a pattern line (or a `#pop`/`#popcopy`) of
`testinputN` and runs to the next one. It is named `testinputN:<line>`
at 8 bits and `testinputN-16:<line>` or `testinputN-32:<line>` at the
wide widths (`testinput21-dfa:<line>`, `testinput21-16-dfa:<line>` for the
`-dfa` run, `testinput1-jit:<line>`, `testinput1-16-jit:<line>` for a
`-jit` run). `pcre2test` echoes its input, so `blocks.awk` finds each
pattern line in both outputs, in order, and compares the text between
them. When `pcre2test` stops early, the blocks
after that point are missing and fail.

**Deviation list.** Each file prints `testinputN: P/T blocks pass`
(`testinputN-16: P/T blocks pass` at 16 bits), and each width a total. The
failing blocks of all three widths must be exactly the ones
`deviations.txt` lists, and each line there is `<block> <reason>`
(`testinputN:<line>`, `testinputN-16:<line>`, `testinputN-32:<line>`), a
one-line reason that starts with the active `docs/abi-changes.md` entry
for the difference (`ABI-014: ...`). The run fails (exit 1) on a failing
block that is not listed (the first few are shown with their expected and
actual text), on a listed block that passes or is not a block of the run,
and on a line without a reason, whose reason does not start with
`ABI-nnn:`, or whose `ABI-nnn` is not active. A selftest runs the
deviation check on fixture lists first and fails the check if any of these
rules stops holding. `ci/conformance.sh testdata --update` (`make conformance
ARGS=--update`) drops the listed blocks that pass or are stale and keeps
the rest with their reasons; it never adds a line. A new failure is a
regression to fix, not a line to add. The outputs of the last run are in
`target/conformance/out/`.

**Wide blocks.** The 16- and 32-bit blocks follow the same rules as the
8-bit ones, in the same list. The wide blocks first ran against a separate
list whose reasons could be a TODO; the separate list's only lines were
testinput15's blocks 12 and 15 at both widths, the 8-bit ABI-004
deviations, so those lines moved into `deviations.txt` and the separate
list was dropped.

## Differential mode

`ci/conformance.sh differential [-8] [-16] [-32] [--jit] [--update] [FILE...]`
(`ci/conformance-diff.sh`; the on-request `differential` check, label
`ci/run:differential`) compares cg-pcre2 with Wolfi's **installed**
libpcre2-8, -16 and -32 (10.49, JIT on) instead of with the recorded
testoutputs, so it works on any pcre2test input. `-8`, `-16` and `-32`
pick the widths (default all three), which run one after the other, each
with its per-file summary and total.

**Two builds.** The cg-pcre2 side is the testdata mode's patched `pcre2test`,
with `CG_PCRE2_PCRE2TEST_WIDE`, against `target/release`. The reference side
is upstream's **unpatched** `pcre2test.c` from `src/`, also with
`CG_PCRE2_PCRE2TEST_WIDE`, with Wolfi's `pcre2.h`, against
`/usr/lib/libpcre2-8.so.0`, `libpcre2-16.so.0` and `libpcre2-32.so.0`
(Wolfi's `pcre2-dev` brings all three): the patched one cannot link there, because it
calls cg-pcre2's accessors (ABI-015), and `src/`'s 10.49 internals match
Wolfi's library. It is built with `SUPPORT_JIT`, because the match
context's layout depends on it, and with a stand-in
`pcre2_printint_inc.h` (not vendored) that prints only the closing rule of
a `/B` listing, which the normalizer replaces anyway. Both use `config.h`,
and each links its side's `libpcre2-posix.so.3` for tests 18 and 19.
Before any comparison, at each width run, `pcre2test -<bits> -C` must
name cg-pcre2 on the cg-pcre2 side and must not on the reference side, and with
`--jit` the reference must report JIT at that width.

**Inputs.** Without FILE, at each width: the testinputs the testdata mode
runs at that width (as `run_width` does: 9, 10, 18 and 19 at 8 bits only,
11, 12 and 13 at 16 and 32 bits only), with the same flags (test 2's
`-error` listing, `-dfa` for 21, `CG_PCRE2_NO_LINEAR` on cg-pcre2's side
for 15), then every `target/corpora/testinput-*` file (`CG_PCRE2_CORPORA`
overrides the directory; absent means SKIP). With FILEs, only those, at
each width. `--jit` adds a `pcre2test -jit` pass on both sides, the real
JIT against cg-pcre2's emulation (ABI-008), over the same inputs, leaving
out 15 and the `-dfa` run as RunTest does and adding testinput17, which
turns JIT on itself. On the testdata, the plain pass differs in exactly
the testdata mode's deviations, so Wolfi's build adds no difference of its
own.

**Normalizer.** `normalize.awk -v diff=1` also drops `JIT compilation was
not successful` lines (jitverify, when the real JIT declines a pattern or
`(*NO_JIT)` forbids it). Results such as `JIT stack limit reached` stay.
`CG_PCRE2_DIFF_FILTER=<awk file>` runs one more program on cg-pcre2's side,
which the self-test uses to plant a difference.

**Blocks and report.** Keys are `<file>:<line>`, with `:jit` in the -jit
pass, where `<file>` is the input's basename and, at 16 and 32 bits,
carries the width as `deviations.txt`'s keys do (`testinput2-16:12`,
`testinput21-32-dfa:5`, `testinput-rebar-16:4415:jit`). Each differing block's two
normalized outputs are in `target/conformance-diff/report.txt`, in diff
form (`-` the reference, `+` cg-pcre2).

**Deviation list.** `differential.txt` has the same strictness as
`deviations.txt`, for the files and passes the run covered: a differing
block that is not listed fails, and so does a listed one that agrees or is
gone. A corpora line is not checked when the corpora are absent, a `-16`
or `-32` line when its width did not run, nor a `:jit` line without
`--jit`. Each line is `<file>:<line>[:jit] <reason>`,
and the reason starts with an active `ABI-nnn` entry or an open issue `#n`
labelled `kind/bug`. `gh` checks the issue when it is installed and logged
in; otherwise the run prints `SKIP` and checks the format only. Unlike
`deviations.txt`, bugs may be listed: the list is advisory and collects
findings until they are fixed. `--update` drops stale lines of the files,
widths and passes the run covered, and never adds one. `ci/conformance-diff.sh lint` checks the reasons alone, with no build
(it runs on any host; with `gh` it checks the issues).

**Self-test.** Each run first checks, at 8 and at 16 bits, that a
reference build that loads cg-pcre2's library fails before any comparison and
that a planted change on cg-pcre2's side is reported, in `report.txt` too;
and that list lines without a reason, without `ABI-nnn` or `#n`, or
citing an inactive entry or a closed issue fail. `ci/conformance-diff.sh selftest` runs only that.

**Where it runs.** The CI check runs the testdata at all three widths
with `--jit`, in one run (about two minutes with the build on an 8-vCPU
machine). Corpora runs go on a larger machine:
`make run CMD='sh ci/corpora.sh && sh ci/conformance.sh differential --jit'`.

## Updating to a new upstream release

Replace `src/` and `testdata/` from the new tarball, record its tag and
SHA-256 here, and refresh the patch (the context lines move). Then rerun
with `--update`. Block names are input line numbers, so the whole list
changes.
