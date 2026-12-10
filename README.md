# cg-pcre2

A memory-safe Rust reimplementation of [PCRE2](https://github.com/PCRE2Project/pcre2),
built for [Wolfi](https://wolfi.dev). It is a drop-in
replacement for `libpcre2-8.so.0`, `libpcre2-16.so.0`, `libpcre2-32.so.0`
and `libpcre2-posix.so.3`, with the same `pcre2.h`, sonames, symbol
versions (`PCRE2_10.47` and later), error codes and pattern language as
PCRE2 10.49. Programs built against PCRE2 run on it unmodified.

Underneath is a `forbid(unsafe_code)` engine: `unsafe` lives only in the
C ABI layer. On aarch64, and on x86-64 Linux with BMI1 in the default
build, `pcre2_jit_compile` lets the C API run native code for the
patterns it takes. Only code proved memory safe, bounded and answering
as the program it was built from is mapped. Elsewhere, and in an x86-64 build
without the `x86-jit` feature, the JIT API is accepted and runs the
normal matcher. The 8-bit library runs regular patterns on a
linear-time engine, and every other match runs under PCRE2's match, depth
and heap limits through one budget that charges match calls and matcher
memory.
[SECURITY.md](SECURITY.md) describes the threat model.

## About Chainguard Project Theseus

cg-pcre2 is part of [Chainguard Project Theseus](https://github.com/chainguard-project-theseus), an
effort to rebuild the core components of open source and eliminate entire
classes of bugs. Each Guarded Component replaces a core open source
component and is built so a whole class of bugs isn't possible in it.

**Status:** experimental. Try it in a test environment, and file an issue
in [chainguard-project-theseus/feedback](https://github.com/chainguard-project-theseus/feedback/issues) if something breaks or behaves differently from PCRE2.

## Where it stands

**cg-pcre2 0.1.0** is the first release. It ships the four libraries
PCRE2 ships: `libpcre2-8`, `libpcre2-16` and `libpcre2-32`, one for each
code unit width, and the POSIX wrapper `libpcre2-posix`. The Wolfi
package `cg-pcre2` and its library subpackages
([`contrib/wolfi/cg-pcre2.yaml`](contrib/wolfi/cg-pcre2.yaml)) swap with
Wolfi's `pcre2`: `apk add` replaces Wolfi's library files in one
transaction, and `apk del` brings them back.

What works today:

- All 79 PCRE2 exports at each of the 8-, 16- and 32-bit widths, and the
  POSIX wrapper library: compile, match, DFA match, substitute, callouts,
  serialization, pattern conversion, the JIT API (native code on aarch64, and on x86-64 Linux with BMI1
  in the default build). No export is
  a stub.
- **Conformance:** PCRE2 10.49's own testdata, run through upstream's
  `pcre2test` against cg-pcre2, passes 48362 of 48444 pattern blocks in
  the runs `ci/conformance.sh testdata` makes at the three widths: plain,
  with `-jit`, and testinput21 with `-dfa`. That count is from CI's
  runners, which have no French locale, so testinput3 is skipped there as
  RunTest skips it; each test the script skips is named with its reason.
  Each remaining block is a reasoned deviation
  ([`tests/upstream/deviations.txt`](tests/upstream/deviations.txt)): 6
  under ABI-004 (a `(*LIMIT_HEAP=21)` test that fits cg-pcre2's stack) and 76 under ABI-031 (`\C` is a
  compile error in UTF-8 and UTF-16 mode). Every deliberate difference
  from libpcre2 is in
  [`docs/abi-changes.md`](docs/abi-changes.md).
- **Consumers:** the regex test suites of over 35 programs pass with cg-pcre2
  swapped in for libpcre2, among them GNU grep, git, GLib, nginx, PHP,
  Apache httpd, HAProxy, ModSecurity with the OWASP CRS, Suricata,
  systemd, Qt (16-bit) and fish (32-bit)
  ([`tests/consumers/`](tests/consumers/README.md)).
- **Fuzzing:** libFuzzer targets on the engine, and upstream's ABI fuzz
  harness under ASan and UBSan.

Known gaps:

- Some patterns run slower than libpcre2's interpreter, and much slower
  than its JIT ([`bench/`](bench/README.md)).
- Some real programs run below libpcre2's speed: PHP, Suricata and
  libselinux's open of compiled file contexts, at 0.69x to 0.90x of
  libpcre2's speed on the 2026-12-07 consumer benchmark scorecard
  ([`bench/consumers/`](bench/consumers/README.md)).
- Some programs use more peak memory than on libpcre2: libselinux
  lookups (6x to 15x), multi-threaded servers such as Apache httpd,
  nginx and HAProxy, and programs with thousands of patterns such as
  ModSecurity, Suricata and PHP (1.26x to 4.69x), on the same run.
- Some VM patterns (recursion, backtracking verbs, `\X` and
  wide-character repeats among them) still do more work per charged
  match call than libpcre2, so a match limit does not yet cap their time
  as tightly: seconds where libpcre2 stops in milliseconds under the
  same limit.
- A limit error libpcre2 returns can be a real result on cg-pcre2
  (ABI-013, ABI-021).
- The libpcre2 serialization format is not read (ABI-002).

Supported platforms: Linux with glibc on x86_64 and aarch64.

## Build and test

cg-pcre2 builds Linux shared libraries. You need Rust 1.99 or later, a C
compiler and binutils; the C ABI tests also use GNU grep, `make`, `git`,
PCRE2's headers (`pcre2-dev`) and an `en_US.ISO-8859-1` locale. On Wolfi,
or in a `cgr.dev/chainguard/wolfi-base` container:

```sh
apk add rust-1.99 build-base binutils grep glibc-locale-en make git pcre2-dev
export CG_PCRE2_EXPECT_LATIN1_LOCALE=1

cargo build --locked --release && sh scripts/link-so.sh release   # target/release/libpcre2-*.so*
cargo test --locked --workspace                                   # the Rust tests
sh ci/abi.sh release                                              # the C ABI tests
sh ci/conformance.sh testdata                                     # PCRE2's testdata through pcre2test
```

The `Makefile` wraps these;
[CONTRIBUTING.md](CONTRIBUTING.md) has the targets and the other checks
(lint, fuzzing, consumers, benchmarks).

## Use it in place of libpcre2

Try it with an existing program by putting the built libraries first on
the loader's path:

```sh
echo aab | LD_LIBRARY_PATH=$PWD/target/release grep -P 'a+b'
```

To install the full file set at Wolfi's paths (libraries, headers,
pkg-config files and `pcre2-config`, with the same output as `pcre2-dev`):

```sh
make install NATIVE=1 PREFIX=/usr DESTDIR=/tmp/cg-pcre2-root
```

Applications compile against `pcre2.h` and link `-lpcre2-8` (or use
`pkg-config libpcre2-8`) exactly as they do with PCRE2.

## Documents

- [CONTRIBUTING.md](CONTRIBUTING.md): how maintainers build, test and land a change, and the rules every change follows.
- [SECURITY.md](SECURITY.md): the threat model, and how to report a security issue.
- [docs/design.md](docs/design.md): the design as built, and the decisions that bind.
- [docs/abi-changes.md](docs/abi-changes.md): every deliberate difference from libpcre2.
- [docs/jit.md](docs/jit.md): the JIT's design (aarch64 and x86-64): its two profiles, ABIs and instruction subsets.

## Status and contributing

We're building cg-pcre2 in the open at Chainguard. We don't publish it to
any package registry; it ships only from Chainguard's own repositories.

We don't accept pull requests from external contributors. If you and your
organization would seriously like to get involved, email
dlorenc@chainguard.dev.

## Trademark

Chainguard and cg-pcre2 are trademarks of Chainguard, Inc., governed by Chainguard's Trademark Use Policy. PCRE2, Unicode, Rust, Linux, GNU, glibc, Git, GLib, nginx, PHP, Apache httpd, HAProxy, ModSecurity, OWASP CRS, Suricata, systemd, SELinux, Qt, fish and all other names used here belong to their owners; no affiliation or endorsement is implied.

## License

cg-pcre2 is licensed under Apache-2.0 ([LICENSE](LICENSE)). The headers, error
texts and symbol map come from PCRE2 under its BSD license
([NOTICE](NOTICE)). The Unicode tables in `cg-pcre2-unicode`, compiled into
the library, are generated from the Unicode Character Database under the
Unicode License v3 ([NOTICE](NOTICE)).
