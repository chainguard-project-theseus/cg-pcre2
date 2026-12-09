# Security

cg-pcre2 replaces libpcre2 in programs that match patterns and subjects they
did not write: web servers, WAFs, mail filters, IDS rules, `grep -P`. This
file describes what cg-pcre2 treats as untrusted, where its trust boundaries
are, what it defends against, and what it does not. The binding rules
behind it are `docs/design.md` sections 5.3 ("Rules for every entry
point"), 6 ("Security rules") and 7 ("Limits and DoS posture"), which
come from a study of PCRE's CVE history.

To report a vulnerability, email security@chainguard.dev. Where the
repository's Security tab offers "Report a vulnerability", GitHub's
private vulnerability reporting is a second route. Please do not open a
public issue for one.

## Untrusted input

cg-pcre2 assumes an attacker may choose any of these:

- **Patterns**, with any compile options, including inline settings such
  as `(*LIMIT_MATCH=)`, `(*UTF)` and `(*UCP)`.
- **Subjects**, of any length and content, including invalid UTF matched
  with `PCRE2_NO_UTF_CHECK` or `PCRE2_MATCH_INVALID_UTF`.
- **Replacement strings** for `pcre2_substitute`.
- **Serialized code** passed to `cg_pcre2_serialize_decode_n` with its
  length. cg-pcre2 stores the pattern and its settings and recompiles on
  decode; a libpcre2 byte stream is refused (`PCRE2_ERROR_BADMAGIC`,
  ABI-002 in `docs/abi-changes.md`), and a header that declares more
  bytes than the length is `PCRE2_ERROR_BADSERIALIZEDDATA` (ABI-035).
  `pcre2_serialize_decode` takes no length, as in libpcre2: it reads as
  many bytes as the stream's header declares, so it trusts the caller
  that the stream is whole. Its contents are checked as
  `cg_pcre2_serialize_decode_n` checks them, but a forged header can make it
  read past the caller's buffer. Decode a stream from outside the
  process with `cg_pcre2_serialize_decode_n`.
- **Glob and POSIX patterns** passed to `pcre2_pattern_convert`.

## Trust boundaries

- **The safe engine.** `cg-pcre2-syntax`, `cg-pcre2-unicode` and `cg-pcre2` (the
  parser, compiler, analysis passes, linear-time engine, backtracking VM
  and DFA matcher) forbid `unsafe` in every ordinary build; it is only
  denied, with `#[allow]`s on the Verus contracts, while Verus runs.
  `ci/lint-unsafe.sh` checks the crate roots.
  Every pattern, subject and replacement is handled here as a Rust
  slice. The compiled program uses index jumps, is verified before
  a code object is returned, and is read with checked indexing, so a
  miscompile is a wrong answer or `PCRE2_ERROR_INTERNAL`, never memory
  corruption.
- **The C ABI layer.** `cg-pcre2-capi` is the only crate with `unsafe`. It
  turns the caller's pointers and lengths into slices after upstream's
  NULL and length checks, validates each object's magic word on entry,
  writes caller buffers through one capacity-checked writer or a
  bounds-checked slice of the caller's stated length, and runs
  every entry point under a guard that turns a panic into
  `PCRE2_ERROR_INTERNAL` or NULL. No panic or foreign unwind crosses into
  C. Each `unsafe` block names the invariant or caller contract it relies
  on.
- **Third-party crates.** memchr, aho-corasick, regex-automata and Verus's
  `vstd` (whose raw-pointer helpers `cg-pcre2-capi` calls) contain `unsafe`
  and are trusted. They are pinned to exact versions and updates are
  reviewed; a formal dependency-trust policy (cargo-vet) is still open
  (design 11, Q9).
- **The caller's code.** Callouts, the recursion guard, the callout
  enumerator and a general context's `malloc`/`free` are the caller's
  and are trusted. cg-pcre2 calls them with thread cancellation disabled,
  and aborts the process rather than unwind through C if one throws.
- **Verification.** Most of the shipped crates' code is checked by Verus
  proofs, and the functions the proofs take on trust are listed as
  seams. The proofs
  strengthen the boundaries above; they do not replace them.

## What cg-pcre2 defends against

- **Memory corruption from untrusted input.** No out-of-bounds read or
  write, use-after-free, or uninitialized read is reachable from a
  pattern, subject, replacement or serialized blob, provided the caller
  honours the C ABI contract. These root causes account for 66 of PCRE's
  68 historical CVEs. On aarch64, and on x86-64 Linux with BMI1 in the
  default build (the C API's `x86-jit` feature), cg-pcre2 maps native code
  for patterns `pcre2_jit_compile` was called on. It maps only code whose
  memory safety, bounded run time and answers were proved as it was
  built, and never as writable and executable at once (theorems JS1 to
  JS5 and JS7, `docs/jit.md`). Those proofs trust a
  model of each aarch64 or x86-64 instruction the code uses (S-jit-2 and
  S-jit-2-x64, co-simulated against the hardware) and the mapping and
  call seams (S-jit-3 and S-jit-3-x64). Elsewhere, and in an x86-64 build
  without `x86-jit`, the `pcre2_jit_*` functions run the normal matcher.
- **Integer overflow in sizes.** Size arithmetic is checked, release
  builds keep `overflow-checks = true`, numbers in patterns are bounded
  at the lexer, and a 32-bit target runs the safe crates' tests in CI.
- **Stack exhaustion.** There is no unbounded native recursion. The
  parser, analysis and matchers use explicit heap stacks, nesting is
  bounded by the parentheses nesting limit, and pattern recursion is
  frames on the budgeted backtrack stack.
- **Unbounded time and memory (ReDoS).** Patterns without backreferences
  or other non-regular features run on a linear-time engine by default
  in the 8-bit library, so catastrophic backtracking is impossible for
  them (a search whose worst case would pass the limits goes to the
  backtracking VM). Patterns that are regular except for lookaround and
  atomic groups (no backreferences, recursion, conditions, verbs,
  callouts or `\K`; ABI-021 has the full list) memoize failed states, so
  they backtrack in linear time too, except for partial matching and
  when a match or depth limit is lowered (including by the `hardened`
  build). Every other match runs on the backtracking VM under PCRE2's
  match, depth and heap limits, enforced through one budget that charges
  match calls and matcher memory. The defaults are upstream's; the
  `hardened` build feature lowers them (design 7). Input-sized
  allocations are fallible and fail with `PCRE2_ERROR_NOMEMORY`.
  **Known gap:** some VM patterns (recursion, backtracking verbs, `\X`
  and wide-character repeats among them) still do more work per charged
  match call than libpcre2, so a match limit does not yet cap their time
  as tightly as it does on libpcre2: seconds where libpcre2 stops in
  milliseconds under the same limit.
- **Invalid UTF.** UTF decoding is total. `PCRE2_NO_UTF_CHECK` with an
  invalid subject is defined behaviour: invalid sequences never match.
- **Type confusion and some use-after-free by callers.** Objects carry a
  magic word that is checked on entry. This is a cheap tripwire, not a
  guarantee (see below).

## Out of scope

- **Callers that break the C ABI contract.** A dangling, misaligned or
  wrong-type pointer, a length longer than its buffer, an object freed
  and then used, or one object used from two threads where PCRE2 does
  not allow it (a match data block, a context being modified) is
  undefined behaviour in cg-pcre2 as in libpcre2. The magic word check
  catches some of these, not all. A stream passed to
  `pcre2_serialize_decode` that is shorter than its header declares is
  one of these: the stream's own length is the only one that function
  has (use `cg_pcre2_serialize_decode_n`).
- **The caller's own code**: callouts, recursion guards, custom
  allocators, and character tables the caller builds or supplies.
- **Resource use the caller allows.** A match that runs to the configured
  limits uses the work those limits allow; a caller that raises the
  limits, or a pattern the caller lets run under the default limits,
  gets the cost of those limits. Lowering a limit, by the caller or by
  the pattern, is always honoured. (Where a match limit allows more
  time on cg-pcre2 than on libpcre2, that is the known gap above, and a
  bug.)
- **Results that differ from libpcre2 by design.** A limit error that
  libpcre2 returns can be a real result on cg-pcre2 (ABI-013, ABI-021), and
  other deliberate differences are listed in `docs/abi-changes.md`. A
  difference not listed there is a bug, and a security bug when an
  attacker can use it to bypass a filter.
- **Timing side channels.** Match time depends on the pattern and the
  subject; cg-pcre2 makes no constant-time claims.
- **Unsupported platforms**: anything other than Linux with glibc on
  x86_64 and aarch64 (`CONTRIBUTING.md`, "Support scope").
- **Bugs in PCRE2 itself.** Report those to the PCRE2 project
  (<https://github.com/PCRE2Project/pcre2>).
