# Contributing to cg-pcre2

We don't accept pull requests from external contributors. If you and your
organization would seriously like to get involved, email
dlorenc@chainguard.dev.

The rest of this file is how maintainers work on cg-pcre2.

Read `README.md`, then `docs/design.md`.

## Support scope

cg-pcre2 supports Wolfi and Chainguard OS on x86_64 and aarch64 (glibc). It
targets one upstream release at a time, currently PCRE2 10.49. Other
operating systems, EBCDIC, and Windows builds are out of scope.

## Development environment

cg-pcre2 builds Linux shared libraries, and its C ABI checks only mean
something on Linux. Run them natively on Wolfi (or in a Wolfi container),
which needs nothing but the packages. Plain `cargo test` and `cargo clippy`
on any host are fine for fast iteration on the safe crates.

### Natively on Wolfi

Install the packages below (the Verus and Kani packages only for `make
verus` and `make kani`), on a Wolfi host or in a
`cgr.dev/chainguard/wolfi-base` container with the repository mounted,
and run the `Makefile` targets:

```sh
apk add rust-1.99 build-base binutils grep glibc-locale-en make git pcre2-dev
export CG_PCRE2_EXPECT_LATIN1_LOCALE=1

make build                  # cargo build --release + scripts/link-so.sh
make test                   # cargo test --workspace + ci/abi.sh
make lint                   # fmt, clippy -D warnings, ci/lint-unsafe.sh, ci/header-check.sh
make smoke                  # build + ci/abi.sh
make conformance            # ARGS=--update rewrites tests/upstream/deviations.txt
make miri                   # cg-pcre2-capi's tests under Miri (ci/miri.sh, pinned nightly)
make install PREFIX=/usr DESTDIR=/tmp/cg-pcre2-root
make verus VERUS_BASE=none  # the Verus proofs and the coverage floor
make kani                   # the Kani harnesses
make run CMD='cargo test'   # one command (escape $ as $$)
```

The `Makefile` has the full command of each target (`lint` also covers
`fuzz/` and `scripts/ucdgen`). These reproduce the presubmit `test`,
`lint` (rustfmt, clippy, source-rules) and `conformance` checks; CI also
runs `test32`, `msrv`, the hardened profile's tests, the C API's tests
on x86_64 without its default `x86-jit` feature and clippy there without
and with it (`x86jit`, which despite its name tests the build without
the feature),
`shellcheck`, `shellcheck-self-test` (the pinned download's retry),
`on-request-tests` (the fixture tests for the on-request
checks' scripts and labels),
`verus`, `kani` and `known-citations`, and the on-request checks
(fuzzing, the differential conformance run, consumers, the benchmarks)
by label (`ci/run:<check>`).
`ci/README.md` lists every script and the check that runs it;
reportable benchmark numbers come from GCE spot VMs (`make bench-vm`,
"Benchmarks" below).

Toolchain: the Wolfi stream `rust-1.99` is used in the CI check
definitions, in the development environment, in `contrib/wolfi/cg-pcre2.yaml`'s `rust-version` (the shipped
build, which the Verus theorems name) and in `ci/test-32.sh`'s pinned
rustup toolchain; bump them together. `ci/miri.sh` pins a dated nightly of
its own, for Miri only. The `verus` package
(the `verus` check's definition and the development environment, pinned
`verus~<release>`) depends on that rust stream, and its release is the one
`Cargo.toml`'s `vstd` pin names, so a Verus bump moves the stream, both
`verus` pins and the vstd pin together. The `kani` package (the same two
places, pinned `kani~<release>`) is built against that stream too, and
its release is the one the Makefile's `KANI_VERSION` and the seam records
name, so a Kani bump moves both `kani` pins, `KANI_VERSION` and the
records together.
`rust-version` in `Cargo.toml` is 1.99, and CI's `msrv` check builds with it.

## Hard rules

- **ABI.** cg-pcre2 matches PCRE2 10.49: the header constants, exported names,
  sonames, version nodes, error codes and texts, and the public struct
  layouts (design 3.3). Any deliberate difference gets a
  `docs/abi-changes.md` entry in the same PR, in that file's format.
- **Exports.** Every exported function is a `pub extern "C"` function
  with `#[unsafe(no_mangle)]`, listed in its library's map:
  `crates/cg-pcre2-capi/maps/libpcre2-8.map`, or `libpcre2-posix.map` for
  the POSIX wrapper (`src/posix.rs`). `ci/abi.sh` fails if an export set
  and its map differ. Never edit a `PCRE2_10.4x` node except to add a
  new upstream node.
- **Per-width exports** (design 4.9 rule 7). An entry point with `_8`,
  `_16` and `_32` names is one `unsafe fn` generic over the code unit
  (`U: Unit`), which runs under `guard()`, checks its arguments and
  builds its slices. `width::exports!` takes its doc comment (with a
  `# Safety` section), the three full names and the signature written
  with `U`, and generates the three `#[unsafe(no_mangle)] pub unsafe
  extern "C"` wrappers inside `verus!`, which only call the generic body,
  so the body is inside `verus!` too. A C function pointer argument is
  written as its `width::fn_ptr!` struct (`Option<CalloutPtr>`), since
  `verus!` rejects function pointer types. Each object's
  magic word names its width (`width::magic`). Invoke the macro once per
  module, at the end.
- **Headers.** `include/pcre2.h` and `include/pcre2posix.h` are upstream's.
  Only the `cg-pcre2 additions` block of `pcre2.h` is ours.
  `ci/header-check.sh` must pass.
- **Stable Rust only.**
- **Generated files** (`crates/cg-pcre2-syntax/src/error_tables.rs`,
  `crates/cg-pcre2-unicode/src/{case_tables,props_tables,names}.rs`) are
  regenerated with their generator, never edited by hand. The Unicode
  tables come from `scripts/ucdgen` (`cargo run --release --manifest-path
  scripts/ucdgen/Cargo.toml -- --ucd DIR`; `--check` checks them).

## Security rules (design 6)

1. `unsafe` exists only in `cg-pcre2-capi`. Every other crate root says
   `#![forbid(unsafe_code)]`, or, in a crate Verus checks,
   `#![cfg_attr(not(verus_keep_ghost), forbid(unsafe_code))]`, which
   forbids it in every ordinary build. Each `unsafe`
   block has a `SAFETY:` comment naming the invariant or caller contract
   it relies on. Keep one unsafe operation per block. New dependencies
   with `unsafe` inside need a reason in the PR. memchr, aho-corasick and
   regex-automata are already accepted.
2. No panic unwinds into C. Every `extern "C"` body runs under `guard()`,
   and a panic becomes `PCRE2_ERROR_INTERNAL` or NULL. Never set
   `panic = "abort"`.
3. No length pre-pass (the one exception is the verified native emitter's
   layout, design 6.2), no fixed-size workspace, no unbounded native
   recursion. Use growable `Vec`s and explicit work stacks. Bound nesting
   by `parens_nest_limit`.
4. Size arithmetic is checked (`checked_*` or `try_from`). Release builds
   keep `overflow-checks = true`. Numbers are bounded at the lexer.
5. Compiled programs use index jumps, are verified before use, and are
   accessed with checked indexing.
6. All matcher memory and steps are charged to the one budget that
   enforces `match_limit`, `depth_limit` and `heap_limit`. Input-sized
   allocations use `try_reserve`, and failure returns
   `PCRE2_ERROR_NOMEMORY`.
7. UTF decoding is total, and `PCRE2_NO_UTF_CHECK` is never undefined
   behaviour.
8. Executable memory only for native code from `cg_pcre2::linear::native`,
   on aarch64 and x86-64 Linux, and only for code proved correct by
   construction: the emitters' postconditions carry JS1, JS2, JS3
   (JS3') and JS7 (for x86-64's bytes, JS3, JF1 and JS7 over them,
   `templates::xlowered`, and for backtracking code JS3' and JS7,
   `templates::xlowered_bt`, each with the same operations' aarch64
   certificate), and the C API maps only the types that carry
   those proofs (`Encoded`, `EncodedFind`, `btcall::BtEncoded`), never
   writable and executable at once (JS5; `docs/jit.md`). The checkers
   run only in tests.
   Serialization recompiles from the pattern.

## Code style

- Run `cargo fmt` before committing. Clippy runs with `-D warnings` and the
  workspace lints in `Cargo.toml`.
- Comments describe the code as it is. History goes in commit messages.
  Cite design sections ("design 5.3") rather than repeating them.

## Tests

- Every behaviour change comes with a test.
- **New executable code comes with its proofs.** A function added to a
  shipped crate sits inside `verus!` and verifies. Code that cannot (a C
  boundary, a std call vstd does not specify) is a seam with a row in its
  theorem's table; one Kani can check gets a harness and a record. The
  `verus` check fails when a proof or a Kani harness fails, or when a
  change lowers the verified share of the shipped crates or the rlimit
  headroom, or adds a function a C caller reaches without recording it. The recorded shares rise in a pull request of their own,
  to the figures the check names, never in the pull request that earns
  them. The counter, `verus-count`, and the make targets that run it are the
  proved-port kit's, from the `theseus-proved-port` package, and cg-pcre2
  carries no copy: a change to
  either lands in the kit first and reaches cg-pcre2 with the next release,
  when the deps kit entry moves the pin.
- **Security-relevant behaviour gets negative tests.** Examples: NULL
  arguments, truncated buffers, bad magic or foreign pointers, invalid UTF,
  limits that must trip, overflowing sizes, unknown option bits. Show that
  the bad input is refused with the right code and that nothing was
  written.
- A test that cannot check its claim on a host prints a `SKIP <name>
  <reason>` line. It never passes silently.
- C ABI behaviour is tested from C as well (`tests/abi/`, run by
  `ci/abi.sh`).
- Keep CI lean. There is no cargo cache, so prefer adding steps to an
  existing check over adding new checks, and keep slow modes (fuzzing,
  consumer builds) behind on-request checks.
- **Scheduled checks are read the day they go red.** `fuzz-nightly`,
  `fuzz-diff-weekly`, `miri-tree-weekly`, `bench-weekly` (the bench
  check's match counts and indicative ratios, for a trend across weeks)
  and `conformance-latest` (advisory by design: PCRE2 10.49's testdata
  against the newest libpcre2 Wolfi ships) run on main with no pull
  request. CI reports each run
  only on the main commit it ran at and notifies no one, so the port's
  owner reads them every day (the failed checks on main's head, with
  their logs). A red one gets an issue that
  day; it is not left for the next run to clear. A fuzz red whose input
  is a timeout or slow input of a class an open issue already tracks
  (the "pre-existing on main" slow-input issues) gets the input as a
  comment on that issue instead of a new one. The on-request `fuzz`
  check on a pull request does not fail on such an input when it is as
  slow on the base's build: it prints it as "pre-existing on base"
  with both times, and its base64 goes on the open slow-input issue the
  same way. The nightly has no base, so every finding there is red.

## Benchmarks

`make bench` (`ci/bench.sh`, `bench/README.md`) compares cg-pcre2 with
Wolfi's libpcre2-8, both its interpreter and its JIT. The on-request
`bench` check (label `ci/run:bench`) runs the same script on shared
runners: advisory, it shows that the match counts agree and gives
indicative ratios, but its numbers are not reportable (`bench/README.md`,
"Running it"), because shared runners are noisy and it has no main arm.

- A PR labelled `kind/perf` includes before/after numbers from
  `make bench-vm PROJECT=<gcp-project>` (c4a and c4 spot VMs), in the
  format of `bench/README.md` "Reporting numbers in a PR".
- A PR that changes the compile pipeline or the matchers reports that
  nothing regressed by more than noise.
- Code alignment is pinned in `.cargo/config.toml` so that a row does
  not move when unrelated code changes size (`bench/README.md`, "Code
  alignment"). Keep those flags in any build you compare, including one
  that sets `RUSTFLAGS`.

## Sending a change

- One logical change per PR: start from an issue, work on a branch,
  start the PR body with `Fixes #n`, and squash-merge on green.
- A bug we find in upstream PCRE2 rather than in cg-pcre2 gets an issue
  labelled "upstream issue" (`ci/setup-labels.sh` creates the label). A
  pull request that works around it or records it says `Refs #n`, not
  `Fixes #n`: the issue stays open while upstream has the bug. The
  reviewer cannot read issue labels, so it asks for `Refs` in place of a
  closing keyword (`Fixes`, `Closes`, `Resolves`) only when the pull
  request's text or diff shows that the closed issue tracks an upstream
  bug. No body line is needed otherwise.
- By contributing you agree that your contribution is licensed under the
  Apache License 2.0 (`LICENSE`).

## Code review

Every pull request gets an automated code reviewer pass,
`reviewer/cg-pcre2`, declared in the repository's reviewer configuration
with its focus in the reviewer's prompt file. The pass posts inline findings
tagged Blocking, Question or Pre-existing, one `reviewer/cg-pcre2` check
run, and a summary comment. A draft gets no pass until it is marked
ready for review. The check run is never required. Both files are read
from the default branch, so a change to them takes effect once it
merges. A pass reads the diff, among other things.

The reviewer is an owner of every path but the reserved ones. The `*`
entry of the code owners sidecar names the maintainers and
`bot:cg-pcre2`, with `gate: 1`, so each changed path needs one approval
from a maintainer or the reviewer's `approve` verdict. The entries after
it name the maintainers alone, so `SECURITY.md`, the CI check definitions,
`ci/`, `Cargo.toml`, `clippy.toml`, `crates/cg-pcre2-capi/maps/`,
`docs/abi-changes.md` and the public export's lockfile need a
maintainer's approval. That is the template's set plus the export's
lockfile, not every input a gate reads: every other path, the
`Makefile`, the Verus files and the crates' `Cargo.toml` files among
them, stays with the reviewer, held to its prompt. When every changed
path has one, the reviewer submits an approving review as `chainguard[bot]`:
the root reviewer configuration sets `approve: true`. It never approves
a pull request a bot opened or pushed. The reviewer ignores CI by
design, so its approval presumes the required presubmit aggregate check.

Some paths always need a maintainer who is neither the author nor a
pusher of the head: the code owners sidecar, the reviewer configuration,
the prompt file and any file GitHub sends no patch for (a binary, a pure
rename, a diff too large to show). The verdict alone can approve
GitHub's generated `CODEOWNERS` file, and nothing here checks it against
the sidecar, so never edit it by hand: it is generated from the sidecar.
Change both together, with a change request applied from this
repository's root.

Answer a finding in its thread: fix it and say where, or say why it does
not apply.
