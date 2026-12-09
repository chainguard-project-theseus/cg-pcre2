# The ABI fuzz harness

`ci/fuzz-abi.sh` builds and runs it (design 8, "ABI fuzz harness (as
built)"). It is upstream's OSS-Fuzz driver, `pcre2_fuzzsupport.c`, built
with clang-21 `-fsanitize=fuzzer,address,undefined
-fno-sanitize-recover=undefined` and linked with `-lpcre2-W` against
cg-pcre2's `target/fuzz-abi/lib/libpcre2-W.so.0`, once for each code-unit
width W of 8, 16 and 32 bits (`-DPCRE2_CODE_UNIT_WIDTH=W`; binaries
`harness`, `harness-16` and `harness-32`). The three libraries are one
archive linked with each width's map, as `scripts/link-so.sh` links them,
built with the SanitizerCoverage flags of `ci/fuzz.sh` and debug
assertions, so libFuzzer gets coverage
from the engine. qt (16 bits), fish and rizin (32 bits) use the wide
libraries.

It drives the C ABI the way a careless consumer would and looks for misuse
at the boundary: writes past a caller's buffer, bad frees through the
general context, blocks never freed, callout blocks and marks pointing
outside their objects, and `PCRE2_ERROR_INTERNAL`, which is what a panic
becomes once `guard()` catches it (design 5.3 rule 1). Comparing results
with libpcre2 is the differential fuzzer's job.

## Provenance

`pcre2_fuzzsupport.c` is `src/pcre2_fuzzsupport.c` of PCRE2 10.49,
unmodified: tag `pcre2-10.49`, release tarball `pcre2-10.49.tar.bz2`
(SHA-256
`53c156e1ba416a20da8e65395daa132da0d80e76910424caca3fcdae7831d384`, as in
`tests/upstream/README.md`). The file's SHA-256 is
`3a9006701fd0c8ed5784d87210a9ce56a194f2e03a17df527cb0c1eaf1e9fad2`. It is
BSD-licensed (`NOTICE`).

## Files

| file | what |
|---|---|
| `pcre2_fuzzsupport.c` | upstream's harness, unmodified |
| `patches/0001-fuzzsupport-public-api.patch` | includes `cg-pcre2-abi.h` instead of libpcre2's private `pcre2_internal.h`, and gates the JIT compile on `pcre2_pattern_info(PCRE2_INFO_SIZE)` instead of `code->blocksize` |
| `patches/0002-fuzzsupport-cg-pcre2-checks.patch` | calls `p3_init()` from `LLVMFuzzerInitialize` and `p3_end_input()` at the end of each input |
| `cg-pcre2-abi.h` | `pcre2.h`, `SUPPORT_JIT`, and the checking wrappers below, at every width: `pcre2.h`'s unsuffixed names, `PCRE2_UCHAR` and `PCRE2_SPTR` buffers, sizes in code units, guards in bytes |
| `seeds.c` | converts the engine fuzzer's seeds to this harness's input format at a width |
| `serialize.c` | the serialize target (below) |
| `serialize-seeds.c` | its seeds, which it writes itself: streams from the fuzzed library's encoder |
| `serialize-patterns.txt` | file_contexts-style regexes for those seeds |
| `posix.c` | the POSIX target (below) |
| `posix-patterns.txt` | its pattern seeds: consumers' POSIX patterns, flags and subjects |

To change a patch: copy `pcre2_fuzzsupport.c` twice, apply the earlier
patches to both and the one being changed to one copy, edit it, and
regenerate with `diff -ruN` (paths `a/<file>` and `b/<file>`). Keep the
header text at the top of the patch.

## Input format

Upstream's: the first 8 bytes are a native-endian `uint64_t`, whose high
32 bits are the compile options and low 32 bits the match options (each
masked to the harness's allowed set); the rest is the pattern, as code
units of the harness's width (native-endian, so little-endian on both
architectures; a trailing partial unit is dropped), and its first 1000
units are also the subject. The harness compiles with and
without the options, matches with `pcre2_match` with and without them
(and through the JIT dispatch after `pcre2_jit_compile`), then runs
`pcre2_dfa_match`, under a match and depth limit of 100 and a callout
that stops after 100 calls.

The seeds are `fuzz/src/bin/seed.rs`'s (the testinput patterns, plus every
`testinput-*` file under `target/corpora` when it exists) and every file
of `fuzz/seeds/` (past findings and CVE reproducers), converted by
`seeds.c`: the header's compile and match option words become the 8 bytes,
the pattern follows, and the seed's subject is dropped. At 16 and 32
bits (`seeds IN OUT 16`, `target/fuzz-abi/seeds-abi-16` and `-32`) a
pattern that is valid UTF-8 is written as its code points in UTF-16 or
UTF-32, any other one a unit per byte. `fuzz/seeds-wide/` is in the
differential driver's wide format and is not converted. libFuzzer also
gets `fuzz/pcre.dict`.

## Checks (`cg-pcre2-abi.h`)

cg-pcre2's library is Rust without ASan instrumentation, so ASan sees the
harness, these checks, and every `malloc`, `free` and `memcpy` that goes
through libc, but not the library's own loads and stores. The header adds
what ASan cannot see:

- **`PCRE2_ERROR_INTERNAL`.** Every `pcre2_*` call the harness makes is a
  wrapper that aborts on it (`pcre2_compile` through its error code).
- **The library.** `p3_init()` exits 1 unless `PCRE2_CONFIG_VERSION`
  contains `(cg-pcre2`, printing the version and the path the loader picked.
  With `CG_PCRE2_ABI_PREFLIGHT=1` it prints them and exits 0 (the script's
  preflight).
- **The general context.** Contexts and match data are created from one
  general context whose `malloc` and `free` tag their blocks. A free with
  the wrong `memory_data`, or of a block it did not hand out, is a
  finding; a double free is a use after free that ASan reports; at the end
  of each input every block must be freed.
- **The DFA workspace** is on the heap with guard words after it.
- **After `pcre2_match`:** each set ovector pair lies within the subject
  (and the subject bytes it covers are read); the mark, if any, is read
  through its length unit and must be NUL-terminated; `startchar` lies
  within the subject. For each set group, `pcre2_substring_length_bynumber`
  agrees with the ovector, `pcre2_substring_copy_bynumber` copies into a
  buffer of exactly length + 1 units followed by guard bytes, and into a
  buffer one unit short, which must give `PCRE2_ERROR_NOMEMORY` and stay
  untouched; `pcre2_substring_get_bynumber` and `pcre2_substring_list_get`
  blocks are checked and freed. Then `pcre2_substitute` with
  `PCRE2_SUBSTITUTE_MATCHED` reuses the match data: first with no room
  (`PCRE2_SUBSTITUTE_OVERFLOW_LENGTH` gives the size, nothing written),
  then into exactly that many units followed by guard bytes.
- **Copies**. Each code `pcre2_compile` returns is copied with
  `pcre2_code_copy` and `pcre2_code_copy_with_tables`, and each copy must
  answer a probe as the original does: one `pcre2_match` of the input's
  first 1000 bytes under small limits, with match data made from a
  `pcre2_general_context_copy` that is freed first and a
  `pcre2_match_context_copy`, comparing the rc, ovector, mark and four
  `pcre2_pattern_info` items. A hash of the pattern then picks one of four
  modes: keep the original, or hand the harness the plain copy, the copy
  with tables, or a `pcre2_code_copy` of the copy with tables made after
  both earlier codes are freed. In the last three, the original is freed
  before the copy answers the probe again, the compile runs on a
  `pcre2_compile_context_copy` freed right after it (and once more on the
  harness's own context, whose compile result and probe answer the copy's
  must equal), and each `pcre2_match` runs on a copy of the harness's
  match context. The tracking free overwrites each block it frees, and the
  harness sets ASan's `max_free_fill_size` so libc's free does too
  (cg-pcre2's own heap), so a copy that still reads its original's memory
  gives another answer. A limit error on either side is no comparison, as
  in the differential driver (ABI-004, ABI-013): cg-pcre2 can run a later
  call of the same pattern on another engine, which counts differently;
  the four `pcre2_pattern_info` items, which come from the code, are still
  compared.
- **JIT stacks**. Another hash of the pattern picks the JIT stack the
  harness's match context takes: none, a small one
  (`pcre2_jit_stack_create(1, 1)`), a large one (32 KiB growing to 1 MiB),
  or the large one through a `pcre2_jit_stack_assign` callback that must
  get its data pointer back. Each comes from the tracking general context
  and is freed with `pcre2_jit_stack_free` after the match context, so the
  end-of-input count checks the free. The harness's JIT match keeps
  `PCRE2_DISABLE_RECURSELOOP_CHECK`, which upstream's JIT does not take,
  so neither library calls the callback here; the differential driver
  counts its calls.
- **cg-pcre2's code cache.** Each thread's cache of resolved patterns
  drops a freed code's entry only at its next lookup, so the next input
  would free this one's patterns and libFuzzer, which checks an input for
  leaks only where it makes more mallocs than frees, would skip a leaking
  input. At the end of each input the harness makes one lookup on a
  throwaway code, which drops them within the input.
- **Callout enumeration**. `pcre2_callout_enumerate` runs on
  each code `pcre2_compile` returns, to the end and then stopped at a
  block the pattern's length picks, whose nonzero return must come back
  as the call's result. Each block's pattern position, next item length
  and callout string offset and length must lie within the pattern, the
  string must be NUL-terminated, start past offset 0, and be the
  pattern's text from its offset to the closing delimiter, where a
  doubled delimiter stands for one and a lone one ends the string. A
  numbered callout's number must be at most 255, and its string offset
  and length 0.
- **Pattern conversion**. `pcre2_pattern_convert` runs on each
  input's pattern, with a conversion a hash of the pattern picks (POSIX
  basic or extended, or one of the three glob forms, with
  `PCRE2_CONVERT_UTF` or not) and, for a glob, the pattern's last two
  units as the escape and separator, on a convert context or its
  `pcre2_convert_context_copy`. The output goes to an allocated buffer
  (NUL-terminated, freed with `pcre2_converted_pattern_free`), then the
  length alone, then caller buffers of 0 units, of the length without
  its NUL, and exactly the length with it, each followed by guard bytes:
  the first two must give `PCRE2_ERROR_NOMEMORY`, the last the same
  text. The converted pattern is then compiled. An error offset must lie
  within the pattern.
- **Serialization.** Each code `pcre2_compile` returns is encoded with
  `pcre2_serialize_encode` and decoded with the width's
  `cg_pcre2_serialize_decode_n_W` (ABI-035, found with `dlsym`) from a
  buffer that ends at an unreadable page: the whole
  stream, the stream cut short by the pattern's first byte, and a forged
  copy, with the pattern's bytes XORed over it (header and records) and
  its declared length set from the pattern (past the buffer, or up to
  `UINT64_MAX`). A read past the given length faults; the decoder
  recompiles whatever settings and pattern a forged record holds. Every
  decoded code is freed.
- **Callouts.** The harness's callout is wrapped: the block's subject must
  be the match's, its positions and set ovector pairs within the subject,
  its pattern position within the pattern, its mark readable as above and
  its callout string NUL-terminated at its length.

A finding prints `cg-pcre2-abi: FINDING: ...` and aborts, or is a sanitizer
report; libFuzzer saves the input as a `crash-*` artifact. LeakSanitizer
is on too (`-fsanitize=fuzzer,address`): a leak, in the harness or in
cg-pcre2's library (its allocations go through libc's `malloc`), is saved as
a `leak-*` artifact. Both kinds fail the run, whatever libFuzzer's exit
status: in fork mode that is only the last failed job's. The 16- and
32-bit binaries' artifacts carry a `w16-` or `w32-` prefix
(`w16-crash-*`, `w32-serialize-leak-*`), which `--replay` reads to pick
the width's binary.

At 16 and 32 bits the guards stay 16 bytes after each buffer, the
planted overrun stays a one-byte write, and the copy probe keeps a
mark's first 256 units and a hash of all of them (a mark has up to 255
units at 8 bits and 65535 at 16 and 32).

## The serialize target

`serialize.c` fuzzes the serialized-stream functions. libselinux hands
every regex stored in `file_contexts.bin` to `pcre2_serialize_decode` on
each `selabel_open`, so a stream is input read from a file. It is a second
libFuzzer binary, built with the same flags at the same three widths
(`serialize`, `serialize-16`, `serialize-32`) and linked against the same
libraries, and it includes `cg-pcre2-abi.h`, so the tracking allocator, the
`PCRE2_ERROR_INTERNAL` wrappers and the checks after each match apply.

Input: 4 bytes of settings, then the stream. Byte 0 picks the number of
codes asked for (bits 0 to 2, 0 to 7; bit 3 asks for -1); bytes 1 and 2
pick match options, one bit each; byte 3 turns on `pcre2_jit_compile`
(bit 0), `pcre2_dfa_match` (bit 1), a NULL general context for the
decodes (bit 2) and match data of a fixed size instead of from the
pattern (bit 3). The stream is bytes at every width; its header names the
width, and a library refuses another width's stream
(`PCRE2_ERROR_BADMODE`), as upstream's does.

Each input:

1. The stream is copied to end at the unreadable page, so a read past
   it faults even from the library's uninstrumented code. A stream whose
   header declares fewer bytes than it has is also decoded with
   `pcre2_serialize_decode` from a copy that ends at the page at the
   declared length, so a read past the declared length faults too; it
   must give the same result.
2. `pcre2_serialize_get_number_of_codes` runs on 8 bytes or more (28
   when the magic is cg-pcre2's). `pcre2_serialize_decode` runs when the
   bytes meet its contract: at least 8, and when the magic is cg-pcre2's,
   the whole header and the length it declares. A buffer shorter than
   that is the caller's error with libpcre2 too.
   `cg_pcre2_serialize_decode_n` runs on every input, empty ones
   included.
3. Findings: the two decodes return different results; a success that
   is not `min(asked, number of codes)`; a slot at or past the count
   asked for that a decode wrote; a NULL code in a slot a success
   counts.
4. The stream's bytes are overwritten (the codes own their bytes), then
   each decoded code gets every `pcre2_pattern_info` item (its size, then
   its value; the first code unit bitmap and the name table are read
   through), match data (from the pattern, as libselinux makes it), a
   `pcre2_match` under match, depth and heap limits, and
   `pcre2_code_free`.
5. The codes `cg_pcre2_serialize_decode_n` made are encoded again with
   `pcre2_serialize_encode`. The new stream must report as many codes and
   decode to as many, and is freed with `pcre2_serialize_free`.

Seeds (`serialize-seeds.c`, which the target includes and runs when
`CG_PCRE2_SERIALIZE_SEEDS` names an output directory, so a stream comes
from the fuzzed library, carries its build id and decodes lazily; no
other process can load the instrumented library): each pattern of the
harness's seeds compiled with its options, and each line of
`serialize-patterns.txt` compiled as libselinux compiles a spec
(`^LINE$` with `PCRE2_DOTALL`, and once more with
`PCRE2_EXTRA_MATCH_LINE`). Each pattern that compiles gives its one-code
stream (the one-code fast path), that stream cut short and with one bit
flipped. A `serialize-patterns.txt` line also gives the stream as
format version 1 and with its build id changed, both recompiled on
decode. Runs of 2 to 4 patterns give multi-code streams (the lazy decode
of several codes), cut short and bit-flipped too. At 16 and 32 bits the
harness's seeds are its wide ones, and each `serialize-patterns.txt`
byte becomes a code unit.

`ci/fuzz-abi.sh` gives the target a quarter of the time, after the
harness, split evenly across the three widths (the harness's half is
split the same way). Its corpora are `target/fuzz-abi/corpus-serialize`,
`corpus-serialize-16` and `corpus-serialize-32`, and its artifacts are
named `serialize-*` (`w16-serialize-*`, `w32-serialize-*`); `--replay`
sends those to it.

## The POSIX target

`posix.c` fuzzes the POSIX wrapper, `libpcre2-posix.so.3`. frr (as-path
access lists), mariadb's tools, tig (search) and xterm (`charClass` and
selection regexes) call `pcre2_regcomp`, `pcre2_regexec`, `pcre2_regerror`
and `pcre2_regfree` on patterns from users and configuration files. Each
input runs through two wrappers over one engine, cg-pcre2's
`libpcre2-8.so.0`: cg-pcre2's `libpcre2-posix.so.3`, which the target
links, and upstream's, Wolfi's `/usr/lib/libpcre2-posix.so.3`, loaded with
`dlopen`. Its `libpcre2-8.so.0` need resolves to the cg-pcre2 library
already in the process, which the target checks before it runs (the two
wrappers are different objects, and upstream's binds `pcre2_compile_8` to
the one the target links), so any difference is the wrapper's: the option
mapping, `nmatch` and `REG_STARTEND`, `re_nsub` and the `regerror` texts.
Engine differences are the differential fuzzer's.

It is built with the harness's flags and includes `cg-pcre2-abi.h` for
the preflight and the findings. A finding: the two wrappers give
different results, or a write past the caller's `regmatch_t` array
(guard entries) or `regerror` buffer (guard bytes), or an unterminated
`regerror` text. LeakSanitizer reports a `regex_t` that `regfree` leaves
allocated. An engine error that both wrappers map to the same `REG_*`
code is invisible here; the engine is the other targets' to check.

Input: 8 bytes of settings, then the pattern and the subject.

| bytes | field |
|---|---|
| 0-1 | `regcomp` cflags, little-endian, masked to `REG_ICASE`, `REG_NEWLINE`, `REG_DOTALL`, `REG_NOSUB`, `REG_UTF`, `REG_UNGREEDY`, `REG_UCP`, `REG_PEND` and `REG_NOSPEC` (`REG_EXTENDED` is 0) |
| 2 | bits 0-3: `REG_NOTBOL`, `REG_NOTEOL`, `REG_NOTEMPTY`, `REG_STARTEND`; bits 4-7: n, for two more `regerror` codes, n - 1 and n + 15 (-1 to 30 between them) |
| 3 | `nmatch`, 0 to 255; 0 without `REG_STARTEND` passes a NULL `pmatch` |
| 4 | `REG_STARTEND`: `rm_so`, at most `rm_eo` |
| 5 | `REG_STARTEND`: the units cut from the subject's end (`rm_eo`) |
| 6-7 | the pattern's length, little-endian, at most what follows |
| then | the pattern, then the subject; an empty subject is the pattern again |

Both strings are copied NUL-terminated. With `REG_PEND`, `re_endp` marks
the pattern's end, so NULs inside it are pattern units.

Each input: `regcomp` on both wrappers (rc, `re_nsub`, and on an error
`re_erroffset`, compared); on success `regexec` with the same eflags,
`nmatch` and prefilled `pmatch` (rc and every entry compared, and the
guard entries after the array checked); `regerror` for the `regcomp`
code, the `regexec` code and byte 2's two codes, each with the `regex_t`
`regcomp` filled in (compiled, or holding the error offset) and with
NULL, into buffers of 0 bytes, half the needed size and the
needed size (sizes and texts compared); then `regfree`. The calls whose
behaviour is undefined upstream (ABI-016: `REG_STARTEND` offsets out of
order or past the subject, a NULL `errbuf` with a nonzero size, an
unterminated subject) are never made.

It runs at 8 bits only: `libpcre2-posix` exists only at 8 bits.
`ci/fuzz-abi.sh` runs it last, with a quarter of the time; its corpus is
`target/fuzz-abi/corpus-posix`, and its artifacts are named `posix-*`.
Under `CG_PCRE2_ABI_SELFTEST`, `posix-guard` writes the first guard entry
after cg-pcre2's `pmatch` array, `posix-diff` changes cg-pcre2's
`pmatch[0].rm_eo`, `posix-startend` changes it under `REG_STARTEND` with
`nmatch` 0, and `posix-regerror` writes one byte past cg-pcre2's short
`regerror` buffer; `posix-regerror-null-N` makes the same write only with
a NULL `regex_t` and code N; each must be reported. `crash` reports a finding on
every input, for the artifact-name check.

Seeds: each harness seed's pattern with no flags and 10 `pmatch`
entries, and each line of `posix-patterns.txt` (`CFLAGS`, `EFLAGS`,
`NMATCH`, `PATTERN` and `SUBJECT`, tab-separated, the flags as `REG_*`
names joined by `|`, and `\n` in `SUBJECT` a newline), which the target writes itself when
`CG_PCRE2_POSIX_SEEDS` names an output directory and
`CG_PCRE2_POSIX_PATTERNS` the file. The lines hold frr's as-path
patterns, xterm's selection regexes, mariadb's flags, tig's searches
(`tests/consumers/tig/cases.txt`) and one line for each flag the
wrapper maps.

## Self-test

`ci/fuzz-abi.sh --selftest`, which the on-request check runs before it
fuzzes. Steps 1, 2, 3 and 5 run every row at 8, 16 and 32 bits, and a
row fails unless it passes at all three (the message names the widths it
passed at), except `mark-long` and `mark-tail`, which test marks longer
than 256 units and so run at 16 and 32 bits; step 4, the POSIX target,
runs at 8 bits.

1. The harness run without `LD_LIBRARY_PATH` loads Wolfi's
   `/usr/lib/libpcre2-W.so.0` and must refuse to run.
2. A harness built with `-DCG_PCRE2_ABI_SELFTEST` runs one input,
   `(a)(?C1)|x` (in the width's code units) with no options, under
   `CG_PCRE2_ABI_SELFTEST=`:
   - `none`: clean, and it must reach the substring copies of groups 0
     and 1, the substitution, a callout block and the DFA workspace check;
   - `overrun`: a planted one-byte write past a caller buffer of exactly
     the substring's size, in C; ASan must report a heap buffer overflow;
   - `guard`: `pcre2_substring_copy_bynumber` is told the buffer is one
     unit longer than the space before the guard bytes, so the library's
     own terminator lands in them; the check must report it;
   - `internal`: `pcre2_match`'s result is replaced by
     `PCRE2_ERROR_INTERNAL`, which must abort;
   - `leak`: the `pcre2_substring_get_bynumber` blocks are not freed, so
     the end-of-input check must count them;
   - `foreign`: a block from `calloc` is freed through the tracking
     allocator, which must refuse it;
   - `memdata`: the tracking allocator's free is called with the wrong
     `memory_data`;
   - `workspace`: a write, in C, into the first guard word after the DFA
     workspace, which the guard check must report;
   - `callout`: the callout checks see the block with `current_position`
     one past the subject;
   - `copy`: in copy mode 1, the answer of the copy whose original was
     freed is changed, which the copy check must report;
   - `copy-limit`: that copy's probe hits the match limit instead, with
     another ovector, which the check must let pass; `copy-limit-info`:
     it also reports one more capture group, which the check must report;
   - `substring-copy-tail`, `substring-get-tail`: on `(abc)(?C1)|x`, the
     last unit of the `pcre2_substring_copy_bynumber` or
     `_get_bynumber` copy is changed, which the copy check must report,
     so it compares every unit and not as many bytes;
   - at 16 and 32 bits, on `(*MARK:` and 300 `m`s then `)a`: `mark-long`,
     clean in copy mode 1 with the probe reading all 300 units, and
     `mark-tail`, where the copy's probe reads unit 256 of the mark, the
     first past the units it keeps, as another one, which the copy check
     must report, so the probe compares the whole mark.
3. The serialize target, run without `LD_LIBRARY_PATH`, must refuse to
   run too, and with it, must run the streams `serialize-seeds.c` writes
   from `serialize-patterns.txt` clean. Writing them, each version-1 and
   other-build rewrite must decode to a code with its original's
   pattern, options and capture count, or the writer exits 1, and the row
   wants at least 50 of them. Built with
   `-DCG_PCRE2_ABI_SELFTEST` and run under `CG_PCRE2_ABI_SELFTEST=crash`
   with the run's `serialize-` prefix (`w16-serialize-`, `w32-serialize-`),
   it must save a `serialize-crash-*` artifact, and the verdict must fail
   on it, and on a `serialize-leak-*` artifact, as on a `leak-*` one; the
   script's `fuzzer_for` must send it, and a harness artifact of the same
   width, to that width's binaries. `seeds.c` must convert a known engine
   seed (`a`, U+00E9 and U+1F600 in UTF-8) and one that is not UTF-8 to
   exactly the expected code units at each width.
4. The POSIX target, run without `LD_LIBRARY_PATH`, must refuse to run,
   and with it must run the seeds of `posix-patterns.txt` clean; built
   with `-DCG_PCRE2_ABI_SELFTEST`, it must report a planted write past
   cg-pcre2's `regmatch_t` array (`posix-guard`), a planted difference
   in `pmatch[0]` (`posix-diff`), the same under `REG_STARTEND` with
   `nmatch` 0 (`posix-startend`) and a planted write past a short
   `regerror` buffer (`posix-regerror`). On an input where `regcomp`
   returns 0, `regexec` `REG_NOMATCH` and byte 2 picks 2 and 18, the same
   write made only with a NULL `regex_t` and one of those codes
   (`posix-regerror-null-N`) must be reported for each, so every
   NULL-form call is covered. Run under
   `CG_PCRE2_ABI_SELFTEST=crash` with the run's `posix-` prefix, it must
   save a `posix-crash-*` artifact, and the verdict must fail on it and
   on a `posix-leak-*` artifact. A `posix-*` artifact holding the
   `posix-guard` input must go to the POSIX target (the script's
   `fuzzer_for`, which `--replay` and the report use) and be reported.
5. The same harness fuzzes that input once under `CG_PCRE2_ABI_SELFTEST=lsan`,
   which leaks a `malloc`: LeakSanitizer must report it and libFuzzer save
   a `leak-*` artifact, and the script's verdict must fail on that
   artifact with exit status 70 (an ignored timeout's), while a `timeout-*`
   artifact alone passes.

## Running it

```sh
make run CMD='sh ci/fuzz-abi.sh --selftest'
make run CMD='sh ci/fuzz-abi.sh 300'
make run CMD='FUZZ_SECONDS=7200 FUZZ_JOBS=auto FUZZ_KEEP_GOING=1 sh ci/fuzz-abi.sh'
sh ci/fuzz-abi.sh --replay target/fuzz-abi/artifacts/crash-...
```

The corpora are kept in `target/fuzz-abi/corpus` (`corpus-16`,
`corpus-32`). Timeouts and OOMs are
notes, not findings: the engine fuzzer owns those.
