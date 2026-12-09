# ABI and behaviour changes vs PCRE2 10.49

Every deliberate, observable difference between cg-pcre2 and libpcre2 10.49
is listed here (design 3.4). Add an entry in the PR that introduces the
difference, and update it when the difference changes. When the
difference goes away, the entry's status becomes `removed` and it keeps
its id. A difference without an entry is a bug.

The format is fixed so that an agent can turn an entry into a Wolfi package
patch, or into a decision that no patch is needed, without other context.

## Entry format

```markdown
### <ID>: <one-line summary>

- **Status:** active | planned | removed (<date>)
- **Since:** cg-pcre2 <version>
- **Area:** compile | match | config | serialize | jit | substitute | posix | header | symbols | limits
- **Surface:** the exact functions, macros, options or error codes involved
- **libpcre2 10.49:** what upstream does
- **cg-pcre2:** what cg-pcre2 does instead
- **Why:** one or two sentences, with a design reference
- **Affected consumers:** Wolfi packages that hit this, and how; "none
  known" if there are none
- **Detection:** how a consumer or test can tell (a probe, a grep pattern
  for consumer sources, a test name)
- **Patch recipe:** what a package patch must change: file, function, and
  the replacement logic. Write "none needed" if consumers cope unchanged,
  and say why.
```

IDs are `ABI-<nnn>`, assigned in order and never reused.

## Entries

### ABI-001: PCRE2_CONFIG_VERSION carries cg-pcre2's identity

- **Status:** active (renamed 2026-11-14: the suffix took the
  repository's name, `"(cg-pcre2 <version>)"`; changed 2026-12-03:
  the suffix is `"(cg)"`, fixed and at most 24 code units with the NUL, as
  the manuals through 10.47 allowed callers to assume; the old suffix
  carried the crate version and wrote 34 units)
- **Since:** cg-pcre2 0.1.0 (bootstrap)
- **Area:** config
- **Surface:** `pcre2_config(PCRE2_CONFIG_VERSION, ...)`
- **libpcre2 10.49:** `"10.49 2026-09-28"`
- **cg-pcre2:** `"10.49 2026-09-28 (cg)"` (22 code units with the NUL).
  The header macros (`PCRE2_MAJOR`, `PCRE2_MINOR`, `PCRE2_DATE`) are
  unchanged.
- **Why:** libselinux decodes the precompiled regexes in
  `file_contexts.bin` only when the stored version string matches. A
  string that never equals a real libpcre2 string makes it recompile from
  text instead of passing a libpcre2 blob to our decoder (design 3.2,
  ABI-002).
- **Affected consumers:** libselinux, which recompiles: correct, slightly
  slower to load. Of the 11 families that read the string, the ones that
  parse it read only the leading `major.minor`.
- **Detection:** `pcre2_config(PCRE2_CONFIG_VERSION)` contains `"(cg)"`.
- **Patch recipe:** none needed.

### ABI-002: serialization uses cg-pcre2's own format

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** serialize
- **Surface:** `pcre2_serialize_encode`, `pcre2_serialize_decode`,
  `pcre2_serialize_get_number_of_codes`, `pcre2_serialize_free`;
  `PCRE2_ERROR_BADMAGIC`, `PCRE2_ERROR_BADMODE`,
  `PCRE2_ERROR_BADSERIALIZEDDATA`, `PCRE2_ERROR_MIXEDTABLES`
- **libpcre2 10.49:** writes compiled bytecode, which depends on the
  version and the architecture, behind a header with magic `0x50523253`.
  Codes compiled with different table pointers are
  `PCRE2_ERROR_MIXEDTABLES`.
- **cg-pcre2:** stores each code's pattern and compile settings (options,
  extra options, newline, bsr, the compile context's limits and
  optimization flags) and one copy of the character tables, little-endian
  behind the magic `"pcre3sz\0"`, and recompiles on decode
  (`crates/cg-pcre2/src/serialize.rs`). A libpcre2 stream returns
  `PCRE2_ERROR_BADMAGIC`, from any version or architecture. So does a
  buffer that is neither stream, where libpcre2's decode reads its
  header's code count (the 32-bit word at offset 12) before the magic:
  one whose count is zero or negative (all zeros, all 0xff) is
  `PCRE2_ERROR_BADSERIALIZEDDATA` there;
  `pcre2_serialize_get_number_of_codes` gives `PCRE2_ERROR_BADMAGIC` on
  it in both. On a stream of its own whose header count is 0, or 2^31 or
  more, `pcre2_serialize_get_number_of_codes` returns
  `PCRE2_ERROR_BADSERIALIZEDDATA` in cg-pcre2, where libpcre2 returns
  the raw count (0, or a negative number such as -1, which reads as an
  error code); only a hand-edited or corrupted stream has one. A
  cg-pcre2 stream decodes on any architecture. `PCRE2_ERROR_MIXEDTABLES`
  compares the tables' bytes, so codes compiled with equal tables from
  different blocks encode where upstream refuses them. Decoding checks
  the whole stream even when fewer codes are asked for. The compile
  recursion guard is not stored (upstream's decoded codes have none
  either). `pcre2_serialize_encode` writes format version 2, which
  adds the writing build's id and each code's capture count, name table
  and first code unit bitmap; decoding reads versions 1 and 2. A version
  2 stream from the same build (the same compile sources and features)
  decodes without compiling: each code compiles on its first use, which
  checks the stored facts against the compile. So for such a stream a
  pattern that no longer compiles, or facts the compile does not give
  back (only a corrupted or hand-made stream has either), decode
  successfully and make every use of that code fail with
  `PCRE2_ERROR_BADSERIALIZEDDATA` (`pcre2_match`, `pcre2_pattern_info`,
  ...; `pcre2_code_copy` returns NULL), where upstream may fail the
  decode. `pcre2_match_data_create_from_pattern` on such a code sizes the
  block from the stored capture count. Decode refuses a stream whose
  capture count disagrees with the code's own facts (more groups than
  half the pattern's length in bytes, or than 65535), and returns
  `PCRE2_ERROR_BADSERIALIZEDDATA`; every record is checked, also when
  fewer codes are asked for. Any other stream is compiled on
  decode, and a pattern that no longer compiles is
  `PCRE2_ERROR_BADSERIALIZEDDATA` there.
- **Why:** decoding bytecode means trusting it; recompiling does not
  (design 6, rule 10). Compiling on first use keeps that and makes
  opening a stream cheap: libselinux decodes every regex of
  `file_contexts.bin` on each `selabel_open` and uses a few.
- **Affected consumers:** libselinux. It decodes a `file_contexts.bin`
  that `sefcontext_compile` wrote on the same library, and recompiles
  from text when the stored version string differs (ABI-001), so a
  libpcre2 `.bin` is never decoded here.
- **Detection:** `pcre2_serialize_decode` returns `PCRE2_ERROR_BADMAGIC`
  on a libpcre2 stream; a cg-pcre2 stream starts with `pcre3sz\0`
  (`tests/abi/serialize.c`).
- **Patch recipe:** none needed while ABI-001 holds: no consumer can be
  handed a libpcre2 stream it expects cg-pcre2 to decode, and streams cg-pcre2
  writes are read back by cg-pcre2.

### ABI-003: skeleton "not implemented" error codes (temporary)

- **Status:** removed (2026-10-23): the macros, the message text and
  both codes are gone; nothing returns them.
- **Since:** cg-pcre2 0.1.0 (bootstrap)
- **Area:** header
- **Surface:** a compile error code 999 and a match error code -999, both
  in the library's own additions block of `pcre2.h`, under the project's
  earlier name; `pcre2_get_error_message` text "not implemented yet",
  after that name.
- **libpcre2 10.49:** has no such codes.
- **cg-pcre2:** (before removal) returned them from unfinished entry points
  and constructs. Every export is now implemented (the convert API
  without glob conversion, ABI-014) and the compiler handles every construct.
  `pcre2_get_error_message` for 999 or -999 is `PCRE2_ERROR_BADDATA`, as
  in libpcre2.
- **Why:** every symbol had to exist so that binaries load, and before
  the engine existed they had to fail cleanly.
- **Affected consumers:** none. A consumer that tested for the macros
  (none known) no longer finds them.
- **Detection:** none needed; `pcre2.h` no longer defines either code.
- **Patch recipe:** none needed.

### ABI-004: match, depth and heap limits trip at different counts

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** limits
- **Surface:** `pcre2_set_match_limit`, `pcre2_set_depth_limit`,
  `pcre2_set_heap_limit`, `(*LIMIT_MATCH=)`, `(*LIMIT_DEPTH=)`,
  `(*LIMIT_HEAP=)`; `PCRE2_ERROR_MATCHLIMIT`, `PCRE2_ERROR_DEPTHLIMIT`,
  `PCRE2_ERROR_HEAPLIMIT`
- **libpcre2 10.49:** counts calls of its internal `match()` function,
  the depth of its heap-frame chain, and the KiB of its frame vector.
- **cg-pcre2:** counts the attempt, each backtracking frame pushed and each
  backward jump (one loop iteration) that no frame pushed, and no choice
  point resumed, since the previous one has paid for (a resumed choice
  point's push was charged, so an alternation's last branch costs no call
  of its own, as upstream's `OP_BRA` tries its last branch in the same
  frame), plus each frame a lookbehind's end walks over when its body
  ended at the wrong place (design 4.3). A fixed count of a
  non-capturing group of anchors (`(?:^){100}`, `(?:\b$){3}`) is
  compiled as the group once, so it costs no call, as upstream's copies
  of a one-branch `OP_BRA` cost none: as a counted loop it charged each
  iteration, and a repeated non-atomic lookahead before `(?:^){100}b`
  (the differential fuzzer's crash-a05c87eb) needed 80,281,041 calls
  where upstream needs 1,565,842; it needs 1,565,841. Any other fixed
  count of a non-capturing group is a counted loop, which charges each
  iteration that pushed no frame one call for its jump back, where
  upstream's copy of a one-branch `OP_BRA` costs none. Least match
  limits, libpcre2 10.49 against cg-pcre2: `^()\1.*(?:z?){100}Xy` on
  `aaaaaaaaXzy` 113 against 6,253 (`{1}`: 14 against 13),
  `(?:z?y?){100}` there 5,162 against 183,104, nested
  `(?:(?:z?){10}){100}` 1,014 against 564,203, `^()\1(?:ab){100}c` on a
  run of `ab` 3 against 101, and the fuzzer's
  `(?*\S*(?:.{8,16})+?){2,}(?:z?){100}b` (crash-a05c87eb's form, seed
  `diff-abi004-fixed-count-group-limit`) 1,565,842 against 80,281,041,
  where cg-pcre2 hits the default limit and upstream answers. Where an
  iteration pushes a frame the counts agree: a body of alternatives
  (`(?:a|b){100}`, `(?:z?|y){100}`, `(?:zz|){100}`, whose upstream
  copies cost a call per branch tried), a capture group (`(ab){100}`,
  `(?:(z?)){100}`, a call per copy upstream) or an atomic group, within
  one call or a few percent (`(?:z?|y){100}` 172,913 against 172,915,
  where it was 178,063 before the resumed choice point paid for the jump
  back; `(?:(z?)){100}` 6,263 against 6,363). Copying the group as
  upstream does would grow the program and the compile's proved work
  with the count, and not charging the jump back would leave the VM's
  measure of a run (each backward jump paid for, design 4.3) without its
  bound, so the difference stays; the differential fuzzer's class for it
  takes only a one-branch body (no `|` in it, nested or not) that is not
  only anchors or nothing (compiled once, above) and opens no group but
  `(?:...)` (a nested capture, atomic or lookaround group pays for each
  iteration), in a pattern that quotes no text (`\Q`), read with every
  class, callout string, comment and `\c` escape taken as literals, and
  never under `PCRE2_LITERAL`. A capture group's entry costs one call,
  as upstream's `OP_CBRA` does, but for a recursion's into the group it
  calls, which its frame paid, as upstream's `OP_RECURSE` runs the
  group's branches without its `OP_CBRA`, and for a group whose code
  starts with a branch point (a group of alternatives, or one whose
  first item is a group repeat or a group of alternatives); and a greedy
  repeat of a class upstream compiles to a class opcode (`OP_CLASS`,
  `OP_NCLASS`, `OP_XCLASS`, `OP_ECLASS`; not `[^c]`, a case pair, a
  type, or a class of every code unit of the 8-bit library, which
  upstream folds to `OP_ALLANY`) one more at its minimum count, as
  upstream's class loop makes one there. Upstream's `OP_CBRA` makes one
  call per branch it tries, the last included, where cg-pcre2's branch
  point pays for each branch but the last, so a capture group of
  alternatives whose last branch runs costs one call less than
  upstream's (with pcre2test's `find_limits`, libpcre2 10.49 against
  cg-pcre2's VM: `(a|b)[ad]x` on `adx` 3 against 2, the constant one
  being upstream's first call, and on `bdx` 4 against 2; `(a|b|c)x` on
  `cx` 5 against 3; `(a|b)*c` on four `ab` and a `c` 25 against 19).
  Charging the entry as well would count one call over upstream whenever
  a branch before the last matched. Without these charges cg-pcre2
  charged about 74% of upstream's calls on nested `(*scan_substring:)`
  and recursion: a differential fuzzer timeout returned a match after
  8.5 seconds under the default limits, where libpcre2 returns
  `PCRE2_ERROR_MATCHLIMIT` in 0.12 seconds, and now returns it too, in
  0.35 seconds; `^(a+)+$` on 12 `a` and a `b` needs 10,239 calls, where
  upstream needs 10,240 and cg-pcre2 needed 6,143. A non-atomic
  assertion costs one call for its body and a `(*scan_substring:)` one
  more for what follows, as upstream's. A lookbehind with fewer
  characters before it than its shortest length is charged one call, as
  upstream's assertion `match()` that finds out in its `OP_REVERSE`, so
  a chain of them that cannot fit is counted. A one-character repeat is
  charged one call per count tried, not per character, as upstream's,
  and so is a `\R` repeat. A greedy one's run of give-backs whose
  follower fails at once on the unit at each new end (a character, a
  literal run, a class, a one-step lookahead or a `\R`) skips the loop's
  dispatch but is charged a call per item given back, as upstream
  charges each give-back of a repeat it leaves unpossessed (a repeat
  upstream possessifies and cg-pcre2 does not is charged one call for
  the run, as upstream gives nothing back, ABI-029): `\w+e!` on `abcde`
  repeated 40 times then `e?!` needs a match limit of 201, upstream 202.
  In earlier builds such a run was one call in all (44 here), which let
  nested greedy repeats run past the limit: `.+.+.+%\x00(?C1)` on 400
  `e` and a NUL answered no match after 9.75 s, where libpcre2 returns
  `PCRE2_ERROR_MATCHLIMIT` in 0.09 s, as cg-pcre2 now does (0.09 s); a
  `\X` repeat is a run with one frame too: a possessive one costs
  nothing per character, as upstream's, and a greedy, lazy or bounded
  one (`\X*`, `\X+?`, `\X{2,}`) is charged one call per count tried. So
  `^\X*$` on 4,000,000 `a` needs a match limit of 2 and a depth limit of
  1, where upstream needs 3 and 3 (as a counted loop it needed 4,000,002
  and 4,000,001, and tripped the default match limit on a longer line);
  `\X*\D` on 10 `\xff` needs 3 and 1, where upstream needs 4 and 3; and
  the differential fuzzer's `\X*\D\X+\d\X+\S\X+\s\X+\W\X+\w\X` then 70
  `\xff` (`PCRE2_EXTENDED`, on 194 units) needs 9,502,817 calls, where
  upstream needs 9,502,818 and the counted loop needed 10,310,586. A
  greedy run gives a cluster back at the boundary its forward match
  found, where upstream steps back over every character its pairwise
  table joins, which takes a Regional_Indicator run, or a ZWJ and the
  Extended_Pictographic after it, back in one step; a script run's check
  is charged one call per character it reads, where upstream charges
  none. The attempt keeps, per start, the furthest end known to pass
  with the check's state there and an end known to fail, in a table of
  the starts the attempt checked (theorem SC1), so a check that a
  backtrack shrinks reads nothing and one that grows reads only past the
  furthest end known to pass: each character after a start is read once
  per attempt. A `(*sr:\S*)` that backtracking re-checks one
  character shorter each time costs about one call per character, where
  reading the run again on each check cost n²/2: the differential
  fuzzer's crash-43108f5e (a chain of `\H+` repeats before
  `(*sr:\S*)\xe3`, 678 bytes) needs 2,184,844 calls, where upstream
  needs 2,194,437 and cg-pcre2 needed 114,367,370 (2,170,574 with `(?:` for
  `(*sr:`). The table is a cache of about 100 bytes an entry, and each
  entry names its start, so where two starts share a slot a check only
  reads its run again. A start `d` units past the attempt's start takes
  slot `d` while the table reaches it, and slot `d` modulo the table's
  length beyond. Where another start holds that slot it takes a second,
  its start modulo one less than the length: starts a power of two
  apart, which share the first slot at every power-of-two length, keep
  an entry each. The table is bounded by the starts the attempt recorded,
  F, counting each time a start displaces another's entry (so two starts
  that keep sharing a slot grow the table apart): it grows to take a
  start directly while that stays within
  max(16, 4 × (F + 1)) entries, and past that it doubles, from 16, only
  once F reaches half its slots. So its size follows the starts checked,
  not how far apart they are or the subject: `.*(*sr:\w)` on a 50 MB line
  takes 16 entries, where a table indexed by distance alone takes about
  4.8 GB. Each recorded slot is a start's first check, which read at
  least one character and so cost a match call. So at worst the table
  holds max(16, 4 × (F + 1)) entries for the largest F of the match data's
  attempts: F is at most an attempt's match calls, so at most
  `match_limit`, and at most the starts from the attempt's start to the
  subject's end. That is about 400 bytes a match call, within the heap
  limit; the table stays in the match data until a later call drops it
  or the match data is freed. A start before the attempt's, in a
  lookbehind, has no entry.

  The bound costs time where a check is cheap. Same-build timing on
  aarch64 (release, an untracked test timing each workload's median of
  15 runs, the dense table and the bounded one in alternating rounds,
  medians of three rounds; the run-to-run spread is 1.5 to 2.5%): `^.*(*sr:\S*)\d`
  on 2,000 characters +3.7%, `^.*?(*sr:\S*)\d` on 2,000 characters
  +3.2%, crash-43108f5e +1.8%, two unanchored script runs over 20,000
  words +1.4%, a first checked start 100,001 units past the attempt's
  start 23% faster, and one start shrinking over 3,000 characters and
  patterns without a script run unchanged. The call counts are the dense
  table's but for 0.3% more on crash-43108f5e and 0.6% on the far start,
  so most of the cost is not re-reads: a build that made the dense
  table's calls everywhere, without the count of recorded starts, was as
  slow. The table is charged to the heap limit as the class run
  table is: it grows within the heap slack the attempt has, and the heap
  check drops it, with the class runs and their buffers, before it would
  trip the limit. So it never turns an answer into
  `PCRE2_ERROR_HEAPLIMIT`, nor, since a failed allocation leaves it as it
  was, into `PCRE2_ERROR_NOMEMORY`; where it does not fit, could not be
  allocated or was dropped, each check reads its run again as before,
  and a run that backtracking shrinks costs n²/2 calls again. Upstream
  has no such table and charges no call for the check, so it can trip
  neither limit there. A failed allocation of the class run table is
  `PCRE2_ERROR_NOMEMORY`; a recursion's return is charged one call, where
  upstream charges none, so a pattern that backtracks across a chain of
  returns counts about one call per level per retry: `|(?0).` with
  `PCRE2_ENDANCHORED` on n characters counts about n²/2 calls where
  upstream counts 2n (2n is 6,452 for the differential fuzzer's
  3,225-byte reproducer, cg-pcre2 needs 5.2 million, under the default 10
  million). Upstream redoes the same returns without counting them;
  cg-pcre2 keeps that work, proportional to the recursion depth, in the
  budget (design 6 rule 6). Near the default limit that turns an answer
  into `PCRE2_ERROR_MATCHLIMIT`: testinput2's palindrome pattern
  (`^\W*(?:(?<one>(?<two>.)\W*(?&one)\W*\k<two>|)|...`, caseless) on the
  fuzzer's 34-byte subject needed 10.08 million calls before the
  capture-entry charges were added, where upstream needs 9.78 million
  and returns no match (without the return charges cg-pcre2 would need
  8.72 million). Where subroutine calls nest, each level a step runs
  under adds a return to retry, so the factor grows with the nesting: on
  10 `a`, a newline and 40 `b`, `(.*)\n(?1)\d` needs 94 calls where
  upstream needs 54, and `(.*)\n((?1)(?1))(?2)\d` 434,613 where upstream
  needs 149,869. Under the default limits the differential fuzzer's
  crash-cb39b39f (calls two levels deep, `PCRE2_EXTENDED`, 142-unit
  subject) needed 23.9 million calls before the capture-entry charges,
  where upstream needs 8.59 million and returns no match. The recursion
  loop check costs nothing per call it passes: it looks up the innermost
  recursion into the called group, where upstream walks its group chain
  uncounted. Depth is frames on the
  backtrack
  stack, where upstream counts its attempt's first frame and the frame
  of the pattern's outer group, both pushed before the pattern's first
  item. So a depth limit of 0 or 1 trips on both libraries at the
  first attempt, before any item runs (no mark is seen, no callout is
  called, and the linear engine sends such a call to the VM), after the
  match limit's check, and not on a call the start-of-match
  optimizations end with no attempt. From 2 on the counts
  differ: at 2 libpcre2 trips `(*MARK:mk)a` on `a` after the mark
  (`PCRE2_ERROR_DEPTHLIMIT`, mark `mk`), and cg-pcre2 matches. Heap is
  the bytes in use for the stack, the undo trail, the
  capture slots and the registers (design 4.3). Upstream sizes its frame
  vector against the heap limit before its start-of-match optimizations
  (at least 20 KiB, or 10 frames, cut to the limit, and
  `PCRE2_ERROR_HEAPLIMIT` when the limit holds less than one frame of
  120 bytes plus 16 per group on 64-bit targets). The VM's search checks
  an attempt's slots and registers there too, so a limit of 0 trips on
  every call that reaches the VM on both libraries, even one the
  optimizations end with no attempt, but the smallest limit to trip
  differs: `(*LIMIT_HEAP=1)` followed by 25 `()` and `xyz`, on `ab`,
  is `PCRE2_ERROR_HEAPLIMIT` on cg-pcre2 and no match on libpcre2, whose
  frame fits 1 KiB up to 56 groups. A call with the default limits on a
  pattern whose start-of-match facts are made from its program (design
  4.3) may skip starts upstream attempts, never the reverse, so it
  counts fewer calls and can answer where upstream reaches the default
  limit. The limits, defaults and
  error codes are upstream's; only the count at which a given pattern and
  subject trip a limit differs, in either direction. On a counted repeat
  of a group that holds repeats, cg-pcre2 counts 5 to 25% more:
  `Holmes(?:\s*.+\s*){0,10}Watson` (on the VM, because of another
  alternative) needs 10,726,515 calls for the differential fuzzer's
  subject, where libpcre2 needs 9,164,241, so that subject trips the
  default limit on cg-pcre2 only. The other way, a one-character
  repeat keeps one frame for all its counts (design 4.3), where
  upstream's lazy repeat calls `match()` for each count it tries and
  that call is a frame on its chain while the count runs, so a lazy
  one-character repeat can answer on cg-pcre2 at lower depth and match
  limits than on libpcre2: `\*\*(.+?)\*\*` on `a **bold text here** b`
  answers at a match limit of 16 and a depth limit of 1, where libpcre2
  needs 17 and 4, and `x*?y` (`PCRE2_NO_AUTO_POSSESS`,
  `PCRE2_NO_START_OPTIMIZE`) on ten `x`s and a `y` at 12 and 1, where
  libpcre2 needs 13 and 3. cg-pcre2's literal prefilter (design 4.3
  "Driver") also skips start positions where it proves no match starts,
  beyond upstream's start-of-match optimizations, so an attempt there
  that would have reached a limit is not made: `.(?:a+)+xyz` on 30 `a`s
  and a `z` returns `PCRE2_ERROR_NOMATCH` where libpcre2 returns
  `PCRE2_ERROR_MATCHLIMIT`, because `xyz` does not occur. It skips only
  under the build's default limits: never with a match, depth or heap
  limit lowered by `pcre2_set_*_limit` or `(*LIMIT_*=)`, and never with
  callouts (`PCRE2_AUTO_CALLOUT` included), verbs, partial matching,
  `PCRE2_ANCHORED` (or an anchored pattern), `PCRE2_FIRSTLINE`, or start
  optimization off (`PCRE2_NO_START_OPTIMIZE`, `(*NO_START_OPT)`,
  `pcre2_set_optimize`). `pcre2_dfa_match` uses the same prefilter under
  the same conditions, never on a pattern with a recursion or an item it
  cannot run (whose errors an attempt raises), and only with a workspace
  of at least 1000 `int`s (pcre2test's); there a full workspace
  (`PCRE2_ERROR_DFA_WSSIZE`) or a limit an attempt at a skipped position
  would reach becomes a no-match or the next match. Under
  `PCRE2_MATCH_INVALID_UTF`, where the search finds the first fragment's
  end as it reads (`pcre2_match`, no callouts, no partial matching, no
  `ENDANCHORED`, no `FIRSTLINE`; design 4.3 "Driver"), a search the
  prefilter ends, finding no match from there to the end of the subject,
  does not go on to the later valid fragments either. Where a first code
  unit, a start bitmap or the start-of-line rule picks the positions,
  each of those fragments would first make one attempt at its first
  candidate before the prefilter runs there; that attempt cannot match,
  and is not made, so a limit it would have reached becomes
  `PCRE2_ERROR_NOMATCH`: `(a)(?:b+)+\1xyz` (UTF, `MATCH_INVALID_UTF`) on
  `a`, 5,000,100 `c`s, `\xff`, then `a`, 30 `b`s, `z` and 5,000,100 `c`s
  returns no match, where the second fragment by itself returns
  `PCRE2_ERROR_MATCHLIMIT`
  (`match_semantics::later_fragment_attempt_the_prefilter_rules_out`;
  the fragments are longer than the required unit's scan limit, which
  otherwise rules the attempt out first). The search then needs no
  validation of the rest of the subject, which `git grep -P` calls in a
  UTF-8 locale make on every file with no match (theorem LZ1).
- **Why:** cg-pcre2's VM is not upstream's interpreter, so its internal step
  and frame counts cannot be identical (design 2).
- **Affected consumers:** those that set limits: php
  (`pcre.backtrack_limit`, `pcre.recursion_limit`), clamav,
  ingress-nginx-controller, modsecurity, openresty, rspamd, semgrep,
  suricata, varnish. A pattern near a configured limit can succeed on one
  library and fail with the limit error on the other. Catastrophic
  patterns trip on both. The prefilter's skips run only under the
  build's default limits, so they reach the consumers that leave the
  limits alone, and its skips of later fragments those that match with
  `PCRE2_MATCH_INVALID_UTF`: `git grep -P` in a UTF-8 locale, GNU
  `grep -P` in a UTF-8 locale (it raises only the depth limit, to twice
  the default, on `PCRE2_ERROR_DEPTHLIMIT`), and ugrep `-P` in UTF-8 mode
  once the whole input is buffered (before that it matches with
  `PCRE2_PARTIAL_HARD`, which turns the prefilter off). On a file with
  no match where an invalid UTF-8 sequence comes before a fragment whose
  first attempt reaches the match limit, libpcre2 returns
  `PCRE2_ERROR_MATCHLIMIT` and cg-pcre2 `PCRE2_ERROR_NOMATCH`: git dies
  with `pcre2_match failed with error code -47: match limit exceeded`
  (`pcre2_jit_match` with the JIT) and GNU grep with `exceeded PCRE's
  backtracking limit` (exit status 2), where on cg-pcre2 both report the
  file as not matching (exit status 1).
- **Detection:** `pcre2test`'s `find_limits` prints different numbers.
  testinput15's first two blocks, `(*LIMIT_HEAP=21)` with about 60
  capture groups, match on cg-pcre2, whose frames and capture slots for
  them fit in 21 KiB, where libpcre2's frame vector does not and it
  returns `PCRE2_ERROR_HEAPLIMIT`, at every width (they stay in
  `tests/upstream/deviations.txt`).
  `crates/cg-pcre2/tests/driver_startopt.rs`
  (`heap_limit_precedes_start_optimizations`) pins the 25-group example.
  `crates/cg-pcre2/tests/vm_repeat.rs` (`ruled_out_lazy_counts_are_charged`)
  pins cg-pcre2's least limits for five lazy repeats, and that each answers
  at libpcre2's.
- **Patch recipe:** none needed: consumers treat the limit errors as
  failures already, and the defaults are unchanged.

### ABI-005: the recursion loop check compares positions only

- **Status:** removed (2026-10-23): the check now compares upstream's
  "last used" position too (design 4.3)
- **Since:** cg-pcre2 0.1.0
- **Area:** match
- **Surface:** `PCRE2_ERROR_RECURSELOOP`,
  `PCRE2_DISABLE_RECURSELOOP_CHECK`
- **libpcre2 10.49:** a call into group `n` fails with
  `PCRE2_ERROR_RECURSELOOP` when the innermost active recursion into `n`
  started at the same subject position and its internal "last used"
  pointer (the furthest position any backtrack or assertion reached) has
  not moved since.
- **cg-pcre2:** compares the subject positions only, so it can report the
  loop one recursion level earlier, in patterns where a branch or an
  assertion between the two calls got past the furthest position reached
  so far and then failed back.
- **Why:** the "last used" pointer is a by-product of upstream's
  interpreter with no counterpart in cg-pcre2's VM (design 4.3). Both
  versions stop a recursion that cannot consume input.
- **Affected consumers:** none known. The error only arises for patterns
  that recurse without consuming input.
- **Detection:** such a pattern returns `PCRE2_ERROR_RECURSELOOP` on
  cg-pcre2 and a result or a limit error on libpcre2 (testinput2's
  `/|(?0)./endanchored`).
- **Patch recipe:** none needed: consumers that set
  `PCRE2_DISABLE_RECURSELOOP_CHECK` get identical behaviour, and the
  others already treat the error as a failed match.

### ABI-006: a general context's allocator serves object blocks only

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** compile, match
- **Surface:** `pcre2_general_context_create` (`private_malloc`,
  `private_free`, `memory_data`) and every function that allocates through
  a general, compile or match context or a code object
- **libpcre2 10.49:** every allocation goes through the user's functions:
  the object blocks, plus compile workspace beyond the stack buffers, the
  copied tables of `pcre2_code_copy_with_tables`, match heap frames and the
  `PCRE2_COPY_MATCHED_SUBJECT` copy.
- **cg-pcre2:** the user's functions allocate and free the outer block of each
  context, code object and match data block, with the same allocator
  choice as upstream. An ovector of up to 4 pairs is part of its match
  data block, so it comes from the user's functions too. Everything else
  (compiled program, an ovector of 5 pairs or more, match state, subject
  copy, `pcre2_substitute`'s private match data block) uses Rust's
  global allocator, which is libc `malloc`. A user `malloc` returning a
  block not aligned to 8 bytes is treated as failure. So a `pcre2_match`
  whose general context's `private_malloc` refuses every request once
  the match data is made answers as usual, where libpcre2's returns
  `PCRE2_ERROR_NOMEMORY` when it allocates the match data's heap frames.
- **Why:** threading a user allocator through every engine collection is a
  large cost for little gain; the blocks consumers create and free stay
  in their heaps (design 5.3 rule 8).
- **Affected consumers:** php (`emalloc`-backed contexts): its
  `memory_limit` accounting no longer sees engine memory, which is bounded
  by `heap_limit` instead. git, nginx, exim, clamav and njs use custom
  allocators for pooling or accounting and only ever free what they were
  handed; none known to depend on internal allocations.
- **Detection:** a counting allocator sees one `malloc` per object and
  none per match (`tests/abi/contexts.c`).
- **Patch recipe:** none needed: every block a consumer gets back is still
  freed through its own allocator.

### ABI-007: compiled sizes are cg-pcre2's own

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** compile, limits
- **Surface:** `pcre2_set_max_pattern_compiled_length`,
  `PCRE2_ERROR_PATTERN_COMPILED_SIZE_TOO_BIG` (201), `PCRE2_INFO_SIZE`,
  `PCRE2_INFO_FRAMESIZE`, `PCRE2_ERROR_PATTERN_TOO_LARGE` (120)
- **libpcre2 10.49:** the size is the bytes of the `pcre2_real_code`
  block: the header, the name table and the bytecode. A compile whose
  block would exceed `max_pattern_compiled_length` fails with error 201
  at offset 0. Separately, a compile whose bytecode outgrows the link
  size (64 Ki code units with Wolfi's `LINK_SIZE` 2) fails with error 120
  "regular expression is too large". A repeated group is copied once per
  count, so a pattern such as php's `bug74183`
  (`(...|...){1,300}`, 37 alternatives) hits it. `PCRE2_INFO_FRAMESIZE`
  is the size of one interpreter `heapframe`, which grows by two
  `PCRE2_SIZE`s per capture (on 64-bit targets 120 for `abc`, 136 for
  `(a)`, 184 for `(a)(b)(c)(d)`).
- **cg-pcre2:** `PCRE2_INFO_FRAMESIZE` is the size of one backtracking
  frame (`size_of::<cg_pcre2::vm::Frame>()`, 32 bytes on 64-bit targets),
  the same for every pattern: captures go on the undo trail, not in the
  frame (design 4.3 and 5.3). It is the stack's share only: the heap
  limit charges each stack entry at that size plus the undo trail, the
  slots and the registers (`core_need` in `vm/exec.rs`, ABI-004), so
  frame size times depth is less than the matcher charges, where with
  libpcre2 it bounds the frame vector. `PCRE2_INFO_SIZE` is the length of the code block, which is
  self-contained as upstream's is, so a bytewise copy of that many bytes
  works (design 5.3, ABI-017). The block is a fixed header (104 bytes on
  64-bit targets; 88 before the lazy decode state was added), the name
  table, the 32-byte first code unit bitmap when there is one, and the
  pattern in cg-pcre2's serialized form (81 bytes plus the pattern, plus
  1088 with custom character tables); the compiled program is not in it.
  That serialized form is a memory cost every code object carries beside
  its compiled `Regex`. The limit is checked against an estimate of the
  compiled pattern's memory: the VM instructions, every side table
  (classes, literals, group lists, names) and the name table
  (`cg_pcre2::compile::compiled_size`), plus what the verifier builds
  beside the program, the memoization plan, the tables of repeated
  classes, the tables of classes no `RepeatOne` repeats that have more
  than `SEARCH_ABOVE` (6) ranges, and the index of repeated one-unit
  items (4 bytes each; design 4.3 "Memoization" and "Hot path",
  `VerifiedProgram::side_size`). It is checked after the program is
  built and again after it is verified, with the same error and offset,
  and the limit is inclusive as upstream's. The same pattern can trip
  the limit on one library and not the other, and `PCRE2_INFO_SIZE` is
  not the number the limit measures. No pattern fails with error 120:
  `pcre2_config(PCRE2_CONFIG_LINKSIZE)` still reports 2, but jumps are
  indices into a `Vec`, not 16-bit offsets, so there is no link size to
  outgrow. Compile memory is bounded instead by the pattern length
  (`max_pattern_length`), the program growing linearly with it (counted
  repeats are loops, so `{1,300}` costs what `{1,2}` does, and nested
  `{65535}`s add a constant per level), `max_pattern_compiled_length`
  when set, and `parens_nest_limit`. The linear-time engine's expansion
  is capped at 100,000 items (design 4.4) and the DFA's copies at 2^20
  (ABI-011). Matching a huge repeat is charged to the `Budget` (design 7).
- **Why:** cg-pcre2 compiles to a typed instruction vector, not upstream's
  bytecode, so the byte counts cannot match (design 2). The program grows
  linearly with the pattern (counted repeats are loops, never copies), so
  the limit still bounds compile memory. Emulating error 120 would mean
  computing upstream's bytecode length opcode by opcode (its length
  pre-pass, which design 6 rule 2 drops); an estimate would refuse
  patterns libpcre2 accepts or accept ones it refuses, so cg-pcre2 does not
  try.
- **Affected consumers:** none known set the limit. libselinux and
  semgrep read `PCRE2_INFO_SIZE` for accounting only. rspamd
  (`src/libutil/regexp.c` at 50bde752, `rspamd_regexp_post_process`)
  reads both sizes to decide on JIT. It skips `pcre2_jit_compile` when
  `PCRE2_INFO_SIZE` is above 64 KiB, when `PCRE2_INFO_FRAMESIZE` is
  above 16 KiB, or when the pattern has more than 128 captures. Its raw
  form of the same pattern gets only the first two checks, and only when
  the normal form passed all three. The frame check never trips on
  cg-pcre2 (32 bytes). On libpcre2 it trips only above about 1,000
  captures, which the capture check already refuses with the same
  pattern, so rspamd's JIT decision does not change. The size check
  measures different things (cg-pcre2's is about the pattern's length
  plus 200 bytes), so a short pattern with large bytecode, such as a big
  counted repeat, is refused JIT on libpcre2 and JIT-compiled on
  cg-pcre2. Its matches are the same either way (ABI-008). varnish uses
  it to size a bytewise copy of the code that must work on its own
  (`VRE_export`, its bans), which it does (ABI-017). php's
  `ext/pcre/tests/bug74183.phpt` expects error 120
  (`PREG_INTERNAL_ERROR`) and gets a match
  (`tests/consumers/php/expected-failures.txt`). rspamd is the one known
  reader of `PCRE2_INFO_FRAMESIZE`.
- **Detection:** `pcre2_pattern_info(PCRE2_INFO_SIZE)` or
  `pcre2_pattern_info(PCRE2_INFO_FRAMESIZE)` differs from libpcre2's
  value for the same pattern; a pattern libpcre2 refuses with error 120
  compiles.
- **Patch recipe:** none needed: consumers do not depend on the exact sizes
  for what they match (varnish depends only on the copy working; rspamd's
  JIT checks above only choose between JIT and the interpreter, which
  answer alike on cg-pcre2), and no known consumer relies
  on error 120 outside its own tests. One
  that wants to cap compile memory sets
  `pcre2_set_max_pattern_compiled_length`.

### ABI-008: JIT emulation runs the interpreter

- **Status:** active (renamed 2026-11-14: `JITTARGET`'s strings begin
  `"cg-pcre2 "`, the repository's name; narrowed 2026-11-18:
  `PCRE2_JIT_INVALID_UTF` sets `PCRE2_MATCH_INVALID_UTF`, and only its
  serialization differs; narrowed 2026-11-18: `(*NO_JIT)` is honoured;
  narrowed 2026-11-19: the JIT stack callback is called; extended
  2026-12-07: what a callout reports on the JIT path is stated,
  `callout_flags` among it)
- **Since:** cg-pcre2 0.1.0
- **Area:** jit
- **Surface:** `pcre2_jit_compile` (`PCRE2_JIT_INVALID_UTF`),
  `pcre2_jit_match`, `pcre2_jit_stack_assign`, `PCRE2_INFO_JITSIZE`,
  `pcre2_config(PCRE2_CONFIG_JITTARGET)`; on the JIT path (a pattern
  after `pcre2_jit_compile`, matched by `pcre2_match` without
  `PCRE2_NO_JIT` or by `pcre2_jit_match`), the `pcre2_callout_block`
  fields `callout_flags` and `start_match`, which callouts are made, and
  results that depend on a callout's return
- **libpcre2 10.49:** compiles machine code per mode. `PCRE2_JIT_INVALID_UTF`
  turns on `PCRE2_MATCH_INVALID_UTF` in the pattern. A `(*NO_JIT)` pattern
  is never JIT-compiled: `jit_compile` returns 0, `jit_match` returns
  `PCRE2_ERROR_JIT_BADOPTION` and `JITSIZE` stays 0. `jit_match` calls the
  assigned JIT stack callback on each match. `JITSIZE` is the machine code
  size. `JITTARGET` is sljit's platform name (`_pcre2_jit_get_target`):
  `"ARM-64 64bit (little endian + unaligned)"` on aarch64 (`"ARM-64 (LSE)
  64bit (little endian + unaligned)"` when built for LSE atomics) and
  `"x86 64bit (little endian + unaligned)"` on x86-64; a build without JIT
  returns `PCRE2_ERROR_BADOPTION` for it. Its JIT makes callouts itself:
  `callout_flags` is always 0 there, as pcre2callout(3) says ("always
  zero ... when JIT is being used"), where its interpreter sets
  `PCRE2_CALLOUT_STARTMATCH` and `PCRE2_CALLOUT_BACKTRACK`: on
  `(?C1)abc(?C2)` and `xxabcx` the first callout's flags are 0 under its
  JIT and `PCRE2_CALLOUT_STARTMATCH` under its interpreter. Its JIT also
  differs from its interpreter in which callouts are made and where:
  `^a(\d)` under `PCRE2_AUTO_CALLOUT` on `xabx` makes 2 callouts (at
  start 0) under its JIT and none under its interpreter, whose start
  checks skip the attempt; `a\Kb(?C1)c` on `abc` gives the callout
  `start_match` 1 under its JIT (pcre2callout's rule for `\K`) and 0 under
  its interpreter. A result that depends on a callout's return can differ
  too: with a callout that returns 1 on its first call and 0 after,
  `.+(?C{t})` on `cba` matches 1..3 under its interpreter and not at all
  under its JIT, `a*+(?C1)b` on `aab` likewise, and `\d+(?C1)\b` on
  `123 45` matches 1..3 under its interpreter and 4..6 under its JIT.
- **cg-pcre2:** records the modes. Where the C API maps native code (aarch64,
  and x86-64 Linux on a processor with BMI1; design 4.7), the code answers as the normal matcher does
  (theorem JIT1); otherwise the normal matcher runs. `JITTARGET` is
  `"cg-pcre2 aarch64 (native code)"` where the C API maps native code
  (aarch64, the `jit` feature, not Miri), `"cg-pcre2 x86-64 (native
  code)"` where it maps x86-64 code (x86-64 Linux, the `x86-jit`
  feature, not Miri; the C API's default since x86-64 runs both the
  linear and the backtracking profiles, so a default x86-64 Linux build
  reports it where it reported `"cg-pcre2 (no machine code)"` before;
  the string is static, so a processor without BMI1 reports it and maps
  no code), and `"cg-pcre2 (no machine code)"` on every other build,
  `--no-default-features --features jit` on x86-64 among them (design
  4.7); it is never `PCRE2_ERROR_BADOPTION`, as JIT is reported
  available. `pcre2_jit_match` checks no UTF, as upstream's
  (pcre2jit(3), "JIT fast path API"): on a subject that is not valid UTF
  the answer is unspecified, as with `PCRE2_NO_UTF_CHECK` (design 5.3
  rule 6), but never a read outside the subject; under
  `PCRE2_MATCH_INVALID_UTF` it matches fragment by fragment, as
  `pcre2_match` does. `PCRE2_JIT_INVALID_UTF` sets
  `PCRE2_MATCH_INVALID_UTF` as upstream's does, with upstream's error
  when a mode was compiled without it: `pcre2_match`, `pcre2_jit_match`,
  `ALLOPTIONS` and `pcre2_dfa_match` see the option, `ARGOPTIONS` does
  not, and `pcre2_code_copy` and a bytewise copy made after the call
  keep it. One difference is left, in serialization:
  `pcre2_serialize_encode` of such a UTF pattern stores the option among
  its compile options, so the decoded pattern's `ARGOPTIONS` has it too,
  and a pattern that is not UTF (where the option changes no
  `pcre2_match` result) decodes without it. A `(*NO_JIT)` pattern gets
  no mode, as upstream's: `jit_compile` returns 0 after the
  `PCRE2_JIT_INVALID_UTF` step, `jit_match` returns
  `PCRE2_ERROR_JIT_BADOPTION`, `JITSIZE` stays 0, and no native code is
  made for it. The JIT stack callback is called once per JIT match, as
  upstream's: by `jit_match` with a recorded mode, and by `pcre2_match`
  with a recorded mode and options upstream's JIT takes, so never on a
  `(*NO_JIT)` pattern. Two calls differ from upstream's: one with an
  argument error that cg-pcre2's `jit_match` checks before (upstream's
  checks none) makes no call, and one whose UTF check fails calls it,
  where upstream's `pcre2_match` checks first; `pcre2_substitute`'s
  matches never call it. The stack it returns is not used, and
  `PCRE2_ERROR_JIT_STACKLIMIT` is never returned: a match too deep for
  upstream's JIT stack meets the interpreter's limits instead (ABI-004),
  as it does on libpcre2 without JIT. That includes the heap limit,
  which libpcre2's JIT ignores: `a(b)c` on `xabc` under a heap limit of
  0 gives `PCRE2_ERROR_HEAPLIMIT` from JIT code here, as from both
  libraries' interpreters, where libpcre2's JIT matches at 1..4. A
  `pcre2_jit_stack` holds no memory, so `pcre2_jit_stack_create` returns
  NULL only for a zero size, a `maxsize` that cannot be rounded up, a
  foreign general context, or a failed allocation of the stack object
  itself (a few bytes): a size libpcre2 cannot reserve (`1 << 40` bytes)
  returns a stack here and NULL there. `JITSIZE` is 4 once a mode is
  recorded. Where libpcre2's JIT and its own interpreter disagree,
  `jit_match` gives the interpreter's result, so an upstream JIT bug is
  not reproduced: libpcre2 10.49's JIT misses the soft partial match of
  `(.)*Ac` (UTF, `MATCH_INVALID_UTF`, `CASELESS`, `UNGREEDY`,
  `FIRSTLINE`) on `\n\xd7\0 cc` that its interpreter reports at 2..6,
  and cg-pcre2 reports it. Under PARTIAL_HARD, its JIT reports a partial
  match of `(?<=\?(())|(>|))` on `}` at 0..0, which stops short of the
  subject's end. Its interpreter and cg-pcre2 report 1..1. Its JIT also
  gives a complete match of `(.*)\1e` (`PCRE2_MATCH_INVALID_UTF`,
  PARTIAL_HARD) on `le\xff\x0e` at 1..2, where its interpreter and
  cg-pcre2 report a partial match at 3..4, and on longer subjects where
  they report no match. Its JIT gives `(?<=\R)` on `\r\n` a match at
  1..1 and `(?<=\R)\n` one at 1..2, accepting the CR inside the CRLF
  that the atomic `\R` takes whole; its interpreter and cg-pcre2 report
  2..2 and no match. Callouts on the JIT path are the normal matcher's:
  a call whose match context has a callout function, on a pattern with
  callout points, runs the matcher and no native code (`docs/jit.md`
  JS8), through `pcre2_match` and `pcre2_jit_match` alike. So
  every callout block is the one `pcre2_match` with `PCRE2_NO_JIT` gives
  (ABI-012 says where that differs from libpcre2's interpreter), and
  `callout_flags` is not always 0: the first callout of `(?C1)abc(?C2)`
  on `xxabcx` carries `PCRE2_CALLOUT_STARTMATCH`, where libpcre2's JIT
  gives 0. The callouts made, `start_match` after `\K` (0 for
  `a\Kb(?C1)c` on `abc`) and the results that depend on a callout's
  return (1..3 in each example above) are its interpreter's too.
  `offset_vector[0]` and `[1]` are unset, as on libpcre2's JIT and
  interpreter. The differential
  fuzzer counts such cases under this entry, also when the interpreter
  stopped at a limit and the JIT is the only upstream voice.
- **Why:** cg-pcre2's native code, on aarch64 and x86-64 Linux, is built to answer as its
  own matcher (JIT1), so none of libpcre2's JIT compiler's own behaviour
  (its stacks, their limit, what it declines) is reproduced, and elsewhere
  there is no machine code; the serialized form holds a pattern and its
  compile options to compile again, not upstream's two option words
  (ABI-002). A callout runs the matcher because native code makes no
  callouts (JS8), so its fields are the matcher's.
- **Affected consumers:** none known: no known consumer uses
  `PCRE2_JIT_INVALID_UTF`, the stack callbacks seen only return a stack,
  and `JITSIZE` readers (php) test it against 0. The one known caller of
  `pcre2_set_callout`, semgrep, does not call `pcre2_jit_compile`, and
  none reads `callout_flags`. php reports `PREG_RECURSION_LIMIT_ERROR`
  where its tests expect `PREG_JIT_STACKLIMIT_ERROR`
  (`tests/consumers/php`). php and rspamd read `JITTARGET`; nothing
  under `tests/consumers` compares it.
- **Detection:** `JITSIZE` is 4 once a mode is recorded; `JITTARGET` starts with `"cg-pcre2 "`; `tests/abi/jit.c`
  `interpreter_result` and `config` (`invalid_utf` checks what
  `PCRE2_JIT_INVALID_UTF` sets); `crates/cg-pcre2-capi/src/jit.rs`
  `a_lookbehind_r_keeps_a_crlf_whole_under_the_jit`; a callout on the
  JIT path whose `callout_flags` is nonzero, and `tests/abi/callout.c`'s
  JIT path checks (`jit_path`: the flags, `\K`'s `start_match` and a
  result after a callout's return).
- **Patch recipe:** none needed: every difference turns a fallback or an
  error into the interpreter's correct result, and a callout on the JIT
  path reports what the same call reports without the JIT, as
  libpcre2's interpreter does.

### ABI-009: fewer repeats auto-possessified inside repeated groups

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** compile, match
- **Surface:** auto-possessification (on unless `PCRE2_NO_AUTO_POSSESS`,
  `(*NO_AUTO_POSSESS)` or `pcre2_set_optimize(PCRE2_AUTO_POSSESS_OFF)`);
  what callouts see and where limits trip
- **libpcre2 10.49:** copies a group repeated a bounded number of times
  (`(a+){2}`, `(?:a+){0,3}`) and possessifies each copy's repeats on its
  own: in `(a+){2}b` the second copy's `a+` becomes `a++`. Some
  one-character classes compile to a character opcode (`(?i)[aA]` is
  `OP_CHARI`), which possessifies more than a class.
- **cg-pcre2:** possessifies a repeat inside a copied group only when
  upstream would possessify it in every copy, and reads those classes as
  classes (`analysis/possess.rs`, design 4.1). Everywhere else it makes
  upstream's choices, except where they change match results: the
  property comparisons ABI-027 corrects, the type comparisons with a
  caller's tables ABI-028 corrects, and the type pairs, NUL and atomic
  branches ABI-029 corrects. Match results are the same; callout traces
  (backtracking into the repeat) and match-limit counts can differ.
  `pcre2_dfa_match`, which lists every match, makes upstream's per-copy
  choice for the copies that are their repeat's last (`(?:a?){2}` on
  `a` gives only `a`, design 4.5). In the other copies it keeps
  the every-copy rule, which lists the same matches: a skip state
  upstream drops there goes on to a later copy that cannot match the
  character.
- **Why:** the IR has one node for all copies of a repeated group and does
  not keep the item count of a class, so it cannot express per-copy
  choices; possessifying less never makes a match that upstream's rules
  would refuse to give back wrong (design 4.1).
- **Affected consumers:** none known: consumers that use callouts
  do not depend on traces through repeated groups.
- **Detection:** `pcre2test` with `/C` (auto callouts) on such a pattern
  shows extra backtracking steps into the repeat.
- **Patch recipe:** none needed: results are upstream's for the patterns
  consumers use; only traces and counts differ.

### ABI-010: PCRE2_SUBSTITUTE_MATCHED accepts a match by a bytewise copy of the code

- **Status:** active, narrowed (2026-11-02). Until then the check compared
  only the compiled pattern, so a match by a `pcre2_code_copy` was
  accepted, and so was one by a separately compiled code object whenever
  the compile cache (CK1) gave both one pattern. Now a match by an
  original code object (from `pcre2_compile` or `pcre2_code_copy`) is
  accepted only with that object, as upstream.
- **Since:** cg-pcre2 0.1.0
- **Area:** substitute
- **Surface:** `pcre2_substitute` with `PCRE2_SUBSTITUTE_MATCHED` and a
  match data whose last match (by `pcre2_match`, `pcre2_jit_match` or a
  `pcre2_substitute` without `PCRE2_SUBSTITUTE_MATCHED`) went through a
  bytewise copy of a code object (ABI-017); `PCRE2_ERROR_DIFFSUBSPATTERN`,
  `pcre2_code_copy`
- **libpcre2 10.49:** the match data's code pointer must equal the `code`
  argument; a match made with any other code object is
  `PCRE2_ERROR_DIFFSUBSPATTERN`.
- **cg-pcre2:** such a match is accepted with any code object that resolves
  to the pattern the copy cache gave the copy: the copy itself, another
  bytewise copy with the same tail (of the same original, or of the
  copy), and a `pcre2_code_copy` of the copy. The original is
  `PCRE2_ERROR_DIFFSUBSPATTERN`, as upstream: a bytewise copy's pattern
  is the copy cache's, compiled from the tail, not the original's. So is
  any code object if the copy cache evicts the tail between the match and
  the substitution, the copy itself included, since the copy then
  resolves to a new pattern.
- **Why:** the match data records the code object's address only for a
  match through the registry of originals (its `code_key`); a bytewise
  copy is not registered, so for it only the pattern it matched with is
  known (`crates/cg-pcre2-capi/src/substitute.rs`, `check_existing`).
- **Affected consumers:** none known: no Wolfi package uses
  `PCRE2_SUBSTITUTE_MATCHED`.
- **Detection:** `existing_match_by_a_bytewise_copy` in
  `crates/cg-pcre2-capi/src/substitute/tests.rs`; the originals' side,
  which matches upstream, in `existing_match_and_copies`,
  `existing_match_of_a_cached_compile` and the
  `existing_match_by_a_substitution` tests there.
- **Patch recipe:** none needed: a call that libpcre2 refuses succeeds with
  the result it would have had with the code object that matched.

### ABI-011: pcre2_dfa_match differs in workspace use and refused input

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** match, limits
- **Surface:** `pcre2_dfa_match`; `PCRE2_ERROR_DFA_WSSIZE`,
  `PCRE2_ERROR_DFA_BADRESTART`, `PCRE2_ERROR_DFA_UITEM` (and the other
  `PCRE2_ERROR_DFA_U*` codes), `PCRE2_ERROR_MATCHLIMIT`,
  `PCRE2_ERROR_NOMEMORY`, `pcre2_set_callout`
- **libpcre2 10.49:** runs its DFA over the compiled bytecode, reads
  `PCRE2_DFA_RESTART` states from the workspace unchecked, refuses at
  compile time (error 120) a pattern whose copied group repeats pass 64
  KiB of code, and checks the code's magic word after the workspace size
  and the start offset.
- **cg-pcre2:** runs the same algorithm over the IR in upstream's bracket
  layout (design 4.5), after upstream's start-of-match optimizations, and
  on PCRE2 10.49's testinput 1, 2 and 4 to 7 gives upstream's results
  except in ABI-009's auto-possessification cases (which change the
  matches the DFA lists).
  Its repeat ops are not upstream's one for one (an unbounded repeat
  merges its states past its minimum), so the number of states, and where
  `PCRE2_ERROR_DFA_WSSIZE` trips, can differ slightly.
  A restart whose saved states are not states of the pattern is
  `PCRE2_ERROR_DFA_BADRESTART`. A pattern whose copied repeats pass
  2^20 items (upstream would not compile it) fails the match with
  `PCRE2_ERROR_NOMEMORY`. A foreign code pointer is
  `PCRE2_ERROR_BADMAGIC` (a code object of another width
  `PCRE2_ERROR_BADMODE`, ABI-022) before the workspace and offset checks.
- **Why:** these follow from simulating the IR rather than
  upstream's bytecode, and from refusing input upstream leaves undefined
  (design 6).
- **Affected consumers:** the `pcre2_dfa_match` users (design 4.5): glib
  (`g_regex_match_all`), exim, openresty, ingress-nginx and semgrep. All
  grow the workspace on `PCRE2_ERROR_DFA_WSSIZE` or use a fixed large one,
  and treat limit and `DFA_U*` errors as failures. semgrep sets a callout.
- **Detection:** a workspace just large enough for libpcre2 can return
  `PCRE2_ERROR_DFA_WSSIZE` on cg-pcre2, or the reverse.
- **Patch recipe:** none needed for the workspace, restart and size
  differences. Consumers that pass user patterns containing
  backreferences or other unsupported items to `pcre2_dfa_match` already
  handle the `DFA_U*` errors.

### ABI-012: callout flags and callout enumeration follow cg-pcre2's program

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** match
- **Surface:** `pcre2_callout_enumerate`, `pcre2_set_callout`,
  `pcre2_callout_block.callout_flags` (`PCRE2_CALLOUT_BACKTRACK`)
- **libpcre2 10.49:** `pcre2_callout_enumerate` walks the compiled
  bytecode, where a group with a counted repeat (`{2}`, `{2,3}`, `{2,}`) is
  compiled once per copy, so a callout inside it is reported once per
  copy. `PCRE2_CALLOUT_BACKTRACK` is set whenever the interpreter returns
  from one of its frames, which includes an assertion that succeeds. It
  calls a NULL enumerate callback (and crashes).
- **cg-pcre2:** a callout point is reported once for each place it appears
  in cg-pcre2's program, which repeats a group with a counter instead of
  copying it: one entry where upstream lists one per copy. The match-time
  trace is the same (each iteration calls the callout), except after a
  `(*SKIP:NAME)` that finds no mark, where libpcre2's interpreter runs
  the attempt again and calls the callouts before it again (ABI-058).
  `PCRE2_CALLOUT_BACKTRACK` is set when the matcher backtracks, so a
  callout right after a successful assertion does not see it where
  upstream's does. A NULL callback is `PCRE2_ERROR_NULL`.
- **Why:** cg-pcre2 has no bytecode to walk; it enumerates the callout table
  its compiler records, and its frames are not upstream's (design 4.3).
- **Affected consumers:** none known: no Wolfi package calls
  `pcre2_callout_enumerate` or reads `callout_flags`. semgrep sets a
  callout through pcre2-ocaml; a callout that reads
  `PCRE2_CALLOUT_BACKTRACK` after an assertion sees it less often.
- **Detection:** `pcre2_callout_enumerate` on `(?:a(?C1)){2}` reports one
  callout (`tests/abi/callout.c`); pcre2test's `callout_extra` output after
  an assertion.
- **Patch recipe:** none needed.

### ABI-013: regular patterns run on a linear-time engine, where match limits rarely trip

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** match, limits, header
- **Surface:** `pcre2_match`, `pcre2_jit_match`, `pcre2_substitute` and
  the POSIX wrapper's `pcre2_regexec` (`regexec`, whose `REG_ESPACE`
  stands for a limit error) on
  patterns of regular constructs; `pcre2_set_match_limit`,
  `pcre2_set_depth_limit`, `pcre2_set_heap_limit`, `(*LIMIT_MATCH=)`,
  `(*LIMIT_DEPTH=)`, `(*LIMIT_HEAP=)`; `PCRE2_ERROR_MATCHLIMIT`,
  `PCRE2_ERROR_DEPTHLIMIT`, `PCRE2_ERROR_HEAPLIMIT`; the cg-pcre2 addition
  `CG_PCRE2_EXTRA_NO_LINEAR` (`pcre2_set_compile_extra_options`,
  `PCRE2_INFO_EXTRAOPTIONS`)
- **libpcre2 10.49:** backtracks on every pattern. A catastrophic pattern
  such as `(a+)+b` or `(\w+\s?)+;` on a long non-matching subject runs
  until `match_limit` (10,000,000 calls per start position by default) or
  `depth_limit` and returns `PCRE2_ERROR_MATCHLIMIT` or
  `PCRE2_ERROR_DEPTHLIMIT`. Its POSIX wrapper's `regexec` runs such a
  match under the default limits and returns `REG_ESPACE` (14) for
  `PCRE2_ERROR_MATCHLIMIT`: 8 bits, default cflags, `(a+)+$` on 100
  `a`s then `!` gives `REG_ESPACE` where cg-pcre2 gives `REG_NOMATCH`,
  and `(a*)*$` on the same subject gives `REG_ESPACE` where cg-pcre2
  matches at 101..101. The extra option bit `0x40000000` is undefined:
  compiling with it is error 117.
- **cg-pcre2:** runs patterns made only of regular constructs (design 4.4)
  on a linear-time engine by default, with the same match, captures and
  `startchar`. Such a match never backtracks, so it returns the real
  result, match or no match, where libpcre2 returns a limit error. It
  charges `match_limit` one call per subject position, libpcre2's least
  per start position, so the charge alone never trips a limit of 1 or
  more (an alternation of 1,000 words under a limit of 1,000 answers); a
  limit of 0 runs the match on the backtracking matcher, which trips it
  as libpcre2 does. The search's worst case answers to the limits before
  it runs (design 4.4): a call whose worst case, in NFA states visited,
  passes the build's default match limit for the whole subject
  (10,000,000; 1,000,000 in the hardened profile) and `match_limit` at
  one position runs on the backtracking matcher, and so can trip the
  limit as libpcre2 does. Under a limit of 1,000 that is
  `(?:(x+x+)+y|word0|...|word999)` (6,904 states) on more than about
  1,450 bytes (145 hardened), or the largest CRS 4.30.0 pattern (6,268
  states) on more than about 1,600 bytes (160 hardened); a literal
  alternation is a trie of few states (1,000 words make 210) and
  never moves. `depth_limit` does not apply, but for a limit of 0 or 1,
  which runs the match on the backtracking matcher, whose first attempt
  trips it as libpcre2's does. A call the meta engine would
  search whose cache bound (BD1, every engine's cache at its most) passes
  `heap_limit` runs on the backtracking matcher before the search, whose
  heap accounting decides. In earlier builds the
  cache was measured after the search, and a cache past the limit sent
  the call to the backtracking matcher. That made the answer
  depend on what earlier calls had left in the cache:
  `(*LIMIT_HEAP=1)z(|){2,100}a` on `z`, 100 `b` and `a` gave no match on
  the first call and `PCRE2_ERROR_HEAPLIMIT` on later ones, where
  libpcre2 gives `PCRE2_ERROR_HEAPLIMIT` every time. Now each call gives
  the same answer, there libpcre2's. That holds after
  `pcre2_jit_compile` too: in earlier builds a pattern with no groups
  waiting for its dense route's decision held its dense DFA back for 8
  searches, which under such a heap limit went to the backtracking
  matcher, so `x|y|z` on `z` under a match limit of 2 and a heap limit
  of 50,000 KiB gave `PCRE2_ERROR_MATCHLIMIT` on its first 8 calls and a
  match from the 9th on; now such a search builds the DFA at once and
  every call matches, as without the JIT. The cost is that a call whose
  heap limit is below the pattern's cache bound runs on the backtracking
  matcher even when the cache would have fitted. Every bound holds the
  three lazy DFAs' 18,432 KiB and the visited set's 256 KiB, so a heap
  limit below about 18,700 KiB sends every call the meta engine would
  search to the backtracking matcher, whatever the pattern. Measured on
  upstream's testinput1 and testinput2 (1,533 patterns the linear engine
  takes) and the bench workloads' patterns (apache2, git-grep, grep,
  haproxy, nginx, php, suricata: 208), bounds run from 19,149 KiB to
  85,204 KiB, with a median of about 39,000 KiB for the workloads and
  56,000 KiB for the test patterns. Under the default heap limit
  (20,000,000 KiB) and the hardened one (131,072 KiB) none of them is
  routed. rspamd is the one known consumer that sets a heap limit, 64
  MiB (65,536 KiB); there a pattern whose bound passes it now runs on
  the backtracking matcher: 107 of the 1,533 test patterns, 1 of the 57
  apache2 rules, and the 131-capture pattern of rspamd's limits test
  (69,851 KiB), which now trips the heap limit on 60,000 units as
  libpcre2 does (on 30,000 the backtracking matcher's frames still fit,
  ABI-004). rspamd's own rule regexes (126 from its `rules/regexp`) have
  bounds of 23,158 to 62,378 KiB, so none is routed, and matching them
  against its 244 test messages under its limits takes the same time as
  before (0.63 to 0.65 s for 20 rounds, either way). A routed pattern
  loses the linear engine: the 108 patterns above 65,536 KiB (the 107
  test patterns and the apache2 rule) took 0.80 to 0.88 s over those
  messages before and 3.69 s after (libpcre2's JIT, 0.15 s), most of it
  `(?<word> \w+ )*\.` under `(?x)`, which the backtracking matcher runs
  to the match limit as libpcre2 does (3.35 s, where the linear engine
  took 0.0004 s). A search the dense DFA runs (group 0 only, when the
  call is anchored, its start is a run or it has a prefilter) allocates
  nothing and takes no heap check after it. A call whose fallback
  matcher's capture state (16 bytes for every capture slot of every NFA
  state) would pass it runs on the backtracking matcher instead (unless
  the engine's search state alone already passes it, as under a limit of
  0, which stays `PCRE2_ERROR_HEAPLIMIT`), whose heap accounting
  decides: 60 groups under `(*LIMIT_HEAP=21)` fail there as on libpcre2
  (testinput15, ABI-004 at 8 bits too), and 20 groups on a short subject
  under 50 KiB answer, as on libpcre2. The lowering that builds the
  engine answers to `heap_limit` too: a call whose heap limit is below
  what the pattern's `Hir` takes, as the compile-time check counts it (a
  class by its ranges, and a counted repeat's child once per copy the
  engine's NFA makes of it, so `\w{20000}` counts as `\w` x 20,000
  does), runs on the backtracking matcher without building it, so `\w` x
  20,000 under `PCRE2_UTF | PCRE2_UCP` with a 1 KiB limit grows the
  process by about 9 MiB instead of 180 MiB (libpcre2: 176 KiB), and a
  limit of 0 now always reaches the backtracking matcher, which trips
  it. A pattern whose `Hir` would take more than 32 MiB, as that check
  counts it, never builds the engine whatever the limit, so the same
  pattern under the default limit runs on the backtracking matcher too.
  The text bounds reported for `allusedtext` are the match plus one
  character for `\b`, `\B`, multiline `^` and `$` at its ends,
  and the newline a final `$` read (under `PCRE2_MATCH_INVALID_UTF`, no
  character of an invalid sequence, as on libpcre2). A pattern's first 8 calls run on the backtracking
  matcher, under a match limit at the linear engine's worst case on the
  subject, counted over the call (below the caller's; a call where it
  would not be, one with more than 256 units from the start offset, and
  one the linear engine turns away by its options go on as with no
  window), while the linear engine waits to be built
  (TIER: a pattern used a few times never pays for the automaton); they
  report libpcre2's bounds, which include the unit a greedy repeat read
  to stop (`\w+` on `the cat`: 0 to 4), and the calls after them the
  linear engine's (0 to 3). A call among the 8 that trips that limit, or the caller's
  depth or heap limit, is answered by the linear engine, which then answers
  every later call; the result is the same either way, and no call among
  them returns a limit error that the linear engine would not. The window
  is skipped where the process's patterns have mostly outlived their
  windows (a process-wide reuse score, design 4.4 "Tiering"): then a
  pattern's first call is the linear engine's, and reports its bounds (0
  to 3), except one first call in 32, which keeps its window. Which
  bounds a pattern's first calls report so depends on the patterns used
  earlier in the process; the match result does not. A pattern the fast
  compile tier takes (an 8-bit pattern with no callouts, verbs, limits or
  `{0}` repeats of its own; design 4.1 "The compile tier") runs its calls
  on the backtracking matcher before any of this, and reports libpcre2's
  bounds, until it tiers up: once its calls' work passes the tier-up
  budget (400 or 2500 subject units plus 6 a call, by a second
  process-wide reuse score), or at a partial match, a caller's limit below
  PHP's defaults, a call with more than 256 units from the start offset,
  a limit error (its calls run under a match limit of 1000 per start
  position, and a call that reaches it runs again on the full compile), or a
  `pcre2_pattern_info` query of a study fact other than the start bitmap
  (ALLOPTIONS, the first and last code units, JCHANGED, MATCHEMPTY,
  MINLENGTH); its window starts then. A tier-up fails only when memory
  runs out; the pattern then stays on the fast tier, a later call or
  query tiers it up again, and until one succeeds those
  `pcre2_pattern_info` keys answer from the fast compile, which has no
  study facts (MINLENGTH 0, FIRSTCODETYPE and LASTCODETYPE 0, no
  study-added `PCRE2_ANCHORED` in ALLOPTIONS), where libpcre2's
  `pcre2_compile` would have failed. Matches are unaffected.
  `CG_PCRE2_EXTRA_NO_LINEAR`
  (`0x40000000`, in the `cg-pcre2 additions` block of `pcre2.h`) compiles a
  pattern for the backtracking matcher only, with libpcre2's limit
  behaviour; `PCRE2_INFO_EXTRAOPTIONS` reports it.
- **Why:** catastrophic backtracking is the main DoS risk of a regex
  library that takes user patterns; a linear-time engine removes it for
  the regular subset (design 6 rule 9).
- **Affected consumers:** those that set limits: php
  (`pcre.backtrack_limit`, `pcre.recursion_limit`: its tests that expect
  `PREG_BACKTRACK_LIMIT_ERROR` or `PREG_RECURSION_LIMIT_ERROR` from a
  regular pattern get the real result), clamav,
  ingress-nginx-controller, modsecurity, openresty, rspamd, semgrep,
  suricata, varnish; and GNU grep, whose `pcre-abort` test expects
  "exceeded PCRE's backtracking limit" for `((a+)*)+$`
  (`tests/consumers/*/expected-failures.txt` list these tests). A
  pattern that tripped a limit on libpcre2 now completes. modsecurity
  flags the transaction on a limit error (`TX:MSC_PCRE_LIMITS_EXCEEDED`)
  and loses the rule's detection, so a CRS rule that libpcre2 misses
  under `SecPcreMatchLimit 1000` can detect on cg-pcre2. The other
  direction: a CRS pattern of more than 1,000 NFA states (23 of the 294
  that run on the linear engine, at most 6,268) on a value longer than
  10,000,000 over its states bytes (1,600 to 10,000; a tenth of that in
  the hardened profile) runs on the backtracking matcher, so under
  `SecPcreMatchLimit 1000` it can lose a detection to ABI-004's counts
  where libpcre2 has it. The CRS regression tests
  (`tests/consumers/modsecurity/`, default profile) show one such case:
  rule 932236 (about 4,200 states) on the 2,484-byte value of stages
  942521-16 and 942522-8, where a value of 2,367 bytes or more runs on
  the backtracking matcher, which returns `PCRE2_ERROR_MATCHLIMIT` under
  1,000 as libpcre2's interpreter does, while libpcre2's JIT, which
  libmodsecurity uses, matches. The others rely on the error only to
  report a failure.
- **Detection:** `(a+)+b` with `match_limit=1000` on 30 `a`s, `c` and `b`
  returns a match at the `b` on cg-pcre2 and `PCRE2_ERROR_MATCHLIMIT` on
  libpcre2 (`tests/abi/linear.c`); `pcre2test`'s `find_limits` on such a
  pattern prints different minimums.
- **Patch recipe:** none needed: a limit error was a failure to answer,
  and the answer is the one libpcre2 gives with large enough limits. A
  consumer that must reproduce libpcre2's limit errors (a test suite)
  sets `CG_PCRE2_EXTRA_NO_LINEAR` with `pcre2_set_compile_extra_options`
  under `#ifdef CG_PCRE2_EXTRA_NO_LINEAR`.

### ABI-014: pcre2_pattern_convert has no glob converter

- **Status:** removed (2026-10-23): glob conversion is upstream's
  `convert_glob()` (design 4.5), and testinput24 and 25 pass in full
- **Since:** cg-pcre2 0.1.0; later narrowed to glob conversion
- **Area:** compile
- **Surface:** `pcre2_pattern_convert` with `PCRE2_CONVERT_GLOB`,
  `PCRE2_CONVERT_GLOB_NO_WILD_SEPARATOR` or
  `PCRE2_CONVERT_GLOB_NO_STARSTAR`; `pcre2_set_glob_escape` and
  `pcre2_set_glob_separator`, whose values nothing read
- **libpcre2 10.49:** converts a glob into a PCRE2 pattern, honouring the
  convert context's separator and escape characters.
- **cg-pcre2:** (before removal) the convert context was real: create, copy
  and free use the
  general context's allocator, and the glob setters accept and refuse
  upstream's values (`PCRE2_ERROR_BADDATA`). POSIX basic and extended
  conversion is upstream's (design 4.5). A glob conversion ran upstream's
  checks (NULL arguments, the option word, the pattern's UTF validity) and
  then returned `PCRE2_ERROR_BADOPTION` with error offset 0, upstream's
  answer for a conversion type it does not support; it wrote no output
  and allocated nothing. Like the other contexts, a NULL or foreign
  convert context given to a setter is `PCRE2_ERROR_NULL` or
  `PCRE2_ERROR_BADMAGIC`, and copy returns NULL (upstream dereferences it).
- **Why:** no Wolfi binary imports the convert API, so glob conversion
  was left as its own completeness work. `PCRE2_ERROR_BADOPTION` is
  upstream's own error for a conversion request it cannot serve, so
  callers that handle a failed conversion handle this one.
- **Affected consumers:** none known. pcre2test's `convert=glob` modifier
  (testinput24 and 25) reported the error instead of a converted pattern.
- **Detection:** (before removal) `pcre2_pattern_convert((PCRE2_SPTR)"*",
  1, PCRE2_CONVERT_GLOB, &buf, &len, NULL)` returned
  `PCRE2_ERROR_BADOPTION`; it now converts (`tests/abi/smoke.c`,
  `convert()`).
- **Patch recipe:** none needed now.

### ABI-015: cg-pcre2 exports accessors for facts libpcre2 keeps private

- **Status:** active (renamed 2026-11-14: the functions, macros
  and version node below took the repository's name, with no aliases kept
  for their earlier names)
- **Since:** cg-pcre2 0.1.0
- **Area:** symbols, header
- **Surface:** `cg_pcre2_pattern_flags_8`, `cg_pcre2_get_leftchar_8`,
  `cg_pcre2_get_rightchar_8` in `libpcre2-8.so.0`, their `_16` and `_32`
  forms in `libpcre2-16.so.0` and `libpcre2-32.so.0`, and
  `cg_pcre2_version` in all three (version node `CG_PCRE2_0` in each);
  `CG_PCRE2_FIRSTCASELESS`, `CG_PCRE2_LASTCASELESS`, the declarations of all
  three widths (`CG_PCRE2_FUNCTIONS`) and the generic names
  `cg_pcre2_pattern_flags`, `cg_pcre2_get_leftchar`, `cg_pcre2_get_rightchar`, all
  in the `cg-pcre2 additions` block of `pcre2.h`
- **libpcre2 10.49:** has no such symbols. Whether the first and last
  code units are caseless (`PCRE2_FIRSTCASELESS`, `PCRE2_LASTCASELESS`)
  and the text a match inspected (`leftchar`, `rightchar`) live in its
  private structures, which its own `pcre2test` reads directly.
- **cg-pcre2:** exports three functions for them. `cg_pcre2_pattern_flags`
  writes `CG_PCRE2_FIRSTCASELESS` and `CG_PCRE2_LASTCASELESS` for a code
  (returning 0, `PCRE2_ERROR_NULL` or `PCRE2_ERROR_BADMAGIC`);
  `cg_pcre2_get_leftchar` and `cg_pcre2_get_rightchar` return the bounds of
  the text the last match or partial match inspected (0 after any other
  result, or for a NULL or foreign block). After a match the backtracking
  JIT's native code answered (a VM program compiled with
  `pcre2_jit_compile`), they are the attempt's start and the match's
  end, which may be narrower than what the VM would have inspected (a
  `\b` reads the unit before the start); upstream's JIT keeps neither. No
  upstream function, key or constant changes.
- **Why:** cg-pcre2's objects are opaque (design 3.3), so the conformance
  harness's patched `pcre2test` needs a public source for the
  ` (caseless)` suffix of `/I` and for `allusedtext`
  (`tests/upstream/cg-pcre2-shim.h`).
- **Affected consumers:** none known: they are new names in cg-pcre2's own
  version node; nothing that links against libpcre2 references them.
- **Detection:** `nm -D libpcre2-8.so.0 | grep cg_pcre2_` (likewise
  `libpcre2-16.so.0`, `libpcre2-32.so.0`); `#ifdef CG_PCRE2_FIRSTCASELESS`
  (`tests/abi/info.c`, `tests/abi/wide/wide.c`).
- **Patch recipe:** none needed.

### ABI-016: the POSIX wrapper refuses what upstream leaves undefined

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** posix
- **Surface:** `pcre2_regcomp`, `pcre2_regexec`, `pcre2_regerror`,
  `pcre2_regfree` (`regcomp` and friends via `pcre2posix.h`)
- **libpcre2 10.49:** a NULL `preg` crashes; `REG_PEND` with `re_endp`
  before the pattern, `REG_STARTEND` with `rm_so < 0` or `rm_eo < rm_so`,
  and a subject longer than `INT_MAX` give a wrapped length and read
  outside the buffer (`rm_eo == rm_so - 1` happens to mean "NUL-terminated
  from `rm_so`"); a NULL `errbuf` with a nonzero size is written through;
  `regfree` leaves dangling pointers in the `regex_t`, so a second
  `regfree` or a `regexec` after it is a use after free.
- **cg-pcre2:** these return `REG_INVARG` (`regfree(NULL)` does nothing, a
  NULL `errbuf` is a zero-size buffer and `regerror` still returns the
  needed size). `regfree` sets `re_pcre2_code` and `re_match_data` to
  NULL, so a freed `regex_t` behaves like a zeroed one: `regexec` returns
  `REG_INVARG` and `regfree` does nothing. Everything with defined
  behaviour upstream is unchanged.
- **Why:** design 4.8 and 5.3: undefined behaviour in the C API is refused
  with an error code rather than reproduced.
- **Affected consumers:** none known (frr, the mariadb tools, tig and
  xterm pass valid arguments).
- **Detection:** `tests/abi/posix/posix.c` (`negative`); a consumer would
  only notice if it read `re_pcre2_code` after `regfree`.
- **Patch recipe:** none needed: only calls that crash or read out of
  bounds upstream behave differently.

### ABI-017: a bytewise copy of a code object is validated and may recompile

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** compile, match
- **Surface:** a `pcre2_code` copied with `memcpy` of `PCRE2_INFO_SIZE`
  bytes, passed to `pcre2_match`, `pcre2_jit_match`, `pcre2_dfa_match`,
  `pcre2_substitute`, `pcre2_pattern_info`,
  `pcre2_match_data_create_from_pattern`, `pcre2_code_copy`,
  `pcre2_code_free` and the other functions that take a code;
  `PCRE2_ERROR_BADDATA`, `PCRE2_ERROR_BADMAGIC`
- **libpcre2 10.49:** the code block is self-contained, so a bytewise copy
  is a code object; nothing checks it, and a corrupt copy is undefined
  behaviour. `pcre2_code_free` on a copy calls the allocator the copy's
  header names.
- **cg-pcre2:** a bytewise copy is also a code object, and it works after the
  original is freed and when it is released with plain `free()`. The
  differences: a copy whose header or contents are corrupt is refused with
  `PCRE2_ERROR_BADDATA` (`PCRE2_ERROR_BADMAGIC` without the magic word)
  and `pcre2_code_free` leaves it alone. A copy is valid only in the
  process that made it, since its header carries a keyed hash with a
  per-process key; upstream's copy also holds process-local pointers. A
  code pointer not aligned to 8 bytes is `PCRE2_ERROR_BADMAGIC`. The first
  use of a copy whose pattern is not in cg-pcre2's copy cache (256 patterns,
  16 MiB) recompiles the pattern from the copy. Each use of a copy also
  hashes its contents. So a copy costs more per call than the original,
  and a working set of more than 256 copied patterns recompiles on every
  use. The original itself costs one sharded read lock per call.
- **Why:** cg-pcre2's compiled program is a Rust `Regex` that cannot live in
  a block a consumer copies and frees without telling the library, so the
  block carries the serialized pattern and the `Regex` lives out of band
  (design 5.3). Validating the copy keeps a corrupt one from reaching
  undefined behaviour.
- **Affected consumers:** varnish: every regex ban is a bytewise copy
  (`VRE_export` in `lib/libvinyl/vre.c`; `bin/vinyld/cache/cache_ban_build.c`),
  matched by the ban lurker and on lookups. Its bans work. Thousands of
  distinct live regex bans exceed the copy cache and recompile on use.
- **Detection:** `tests/abi/bytewise_copy.c`; in consumer sources, grep
  for `PCRE2_INFO_SIZE` next to `memcpy`.
- **Patch recipe:** none needed: copies behave as on libpcre2. A consumer
  with a very large set of copied patterns that wants the original's speed
  keeps the `pcre2_code` from `pcre2_compile` (or `pcre2_code_copy`)
  instead of a bytewise copy.

### ABI-018: (*ACCEPT) reached by a subroutine call into an assertion ends the call

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** match
- **Surface:** `pcre2_match` run by the interpreter, on a pattern with
  `(*ACCEPT)` inside a group that is inside an assertion of any kind
  (`(?=`, `(?!`, `(?<=`, `(?<!`, `(?*`, `(?<*`), when the group runs
  through a subroutine call or recursion from outside every assertion:
  `(?1)(?=(b(*ACCEPT)))`, `(?1)(?*(b(*ACCEPT)))`, or from inside another
  assertion: `(?=((?2))\d)(?=(a(*ACCEPT)))`. With a non-atomic
  assertion (`(?*`, `(?<*`) around the `(*ACCEPT)` also
  `pcre2_jit_compile`, and so `pcre2_jit_match` and `pcre2_match` after
  it.
- **libpcre2 10.49:** compiles such an `(*ACCEPT)` to `OP_ASSERT_ACCEPT`,
  which ends the innermost assertion. Reached through the call from
  outside, there is no assertion to end, so the interpreter's internal
  `MATCH_ACCEPT` (-999) leaks out of `pcre2_match` as the return code,
  which is not a PCRE2 error code (`pcre2_get_error_message(-999)` fails
  with `PCRE2_ERROR_BADDATA`). It does so on every subject where the call
  reaches the `(*ACCEPT)`, including ones that would match (`b` and `xbb`
  for each kind; on `a` the answer is no match). The JIT does not leak
  it. For the four atomic kinds `pcre2_jit_compile` succeeds and the JIT
  answers as cg-pcre2 does. For the two non-atomic kinds the JIT does not
  take `OP_ASSERT_ACCEPT` (`check_opcode_types`): `pcre2_jit_compile`
  returns `PCRE2_ERROR_JIT_UNSUPPORTED` (-68), `pcre2_match` then runs
  the interpreter and returns -999, and `pcre2_jit_match` returns
  `PCRE2_ERROR_JIT_BADOPTION` (-45). Reached through a call made inside
  an assertion, the interpreter's `OP_ASSERT_ACCEPT` ends the calling
  assertion instead: nothing leaks, but the rest of that assertion is
  skipped and the groups opened in it stay unset.
  `(?=((?2))\d)(?=(a(*ACCEPT)))` on `ab` matches 0..0 with group 1 unset
  and group 2 at 0..1, and on `a1` gives the same, as does
  `(?=(^|(?2))\d)(?=(a(*ACCEPT)|))` on `a1`. Its JIT answers as cg-pcre2 does: no
  match on `ab`, and on `a1` 0..0 with groups 1 and 2 at 0..1. The same
  holds where the call sits in the `(*ACCEPT)`'s own assertion
  (`(?=(?1)y(x(*ACCEPT)))` on `xy`: interpreter 0..0, JIT no match) and
  in a negative one (`(?!(?1)z(\w(*ACCEPT)))` on `1x`: interpreter 2..2,
  JIT 0..0), and with the `(*ACCEPT)` in a non-atomic assertion
  (`(?=((?2))\d)(*napla:(a(*ACCEPT)))` on `a1`), where
  `pcre2_jit_compile` returns -68 and no JIT answers.
- **cg-pcre2:** `(*ACCEPT)` ends the innermost of the enclosing assertion and
  the subroutine call, as it does when the group is not inside an
  assertion (design 4.3): the call returns and matching goes on, so
  `(?1)(?=(b(*ACCEPT)))` does not match `b` and matches `xbb` at 1..2
  with group 1 at 2..3, as Perl does. The JIT gives the same answers: for
  the non-atomic kinds `pcre2_jit_compile` returns 0 and
  `pcre2_jit_match` answers, where libpcre2 returns -68 and -45.
- **Why:** -999 is an upstream bug, not behaviour anyone can rely on; the
  cg-pcre2 result is the documented meaning of `(*ACCEPT)` in a subroutine
  call (`pcre2pattern`, "Backtracking control").
- **Affected consumers:** none known; the construct only appears in fuzzer
  output.
- **Detection:** `crates/cg-pcre2/tests/match_semantics.rs`
  (`accept_in_called_assertion_group`, and
  `accept_in_called_assertion_group_every_kind` for all six kinds, and
  `accept_in_assertion_group_called_from_assertion` for the call made
  inside another assertion); with
  libpcre2, `pcre2_match` returning -999, or `pcre2_jit_compile`
  returning -68 for the non-atomic kinds. Where the call is made inside
  another assertion, `pcre2_match` and `pcre2_jit_match` answering
  differently on the same code. The differential fuzzer's
  class `upstream_accept_call_in_assertion` takes that
  form only where the call's innermost assertion is not the
  `(*ACCEPT)`'s and libpcre2's JIT, on the pattern compiled afresh, gives
  cg-pcre2's answer; the other forms above stay findings.
- **Patch recipe:** none needed: a consumer that treated -999 as an
  unknown error gets an ordinary result instead, and one whose matches
  run through libpcre2's JIT already gets cg-pcre2's answer for a call
  made inside another assertion.

### ABI-019: a callback is called with thread cancellation disabled, and an unwind out of it aborts

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** match, compile, substitute
- **Surface:** the caller's functions that cg-pcre2 calls back: the
  `pcre2_set_callout` callout (from `pcre2_match`, `pcre2_jit_match`,
  `pcre2_dfa_match` and `pcre2_substitute`), `pcre2_set_substitute_callout`,
  `pcre2_set_substitute_case_callout`, the `pcre2_callout_enumerate`
  callback, `pcre2_set_compile_recursion_guard`, and the `malloc`/`free`
  given to `pcre2_general_context_create`; `pthread_cancel`,
  `pthread_exit`, C++ exceptions
- **libpcre2 10.49:** calls them with the caller's cancel state. A
  deferred cancel acts at a cancellation point inside the callback (a
  `write`, `pthread_testcancel`), and glibc unwinds the thread from there
  through libpcre2's C frames, leaking whatever the call had allocated on
  the heap. `pthread_exit` in a callback, or a C++ exception thrown from
  one, unwinds through libpcre2 the same way.
- **cg-pcre2:** calls each of them with cancellation disabled
  (`PTHREAD_CANCEL_DISABLE`) and restores the caller's state when it
  returns. A cancel made or pending during the callback stays pending: the
  callback's cancellation points return, the entry point finishes with its
  normal result, and the thread is cancelled at its next cancellation point
  after the call. A callback that unwinds anyway (`pthread_exit`, a C++
  exception, or one that re-enables cancellation and then reaches a
  cancellation point) aborts the process ("FATAL: exception not rethrown").
  libc's default `malloc`/`free` are no cancellation points and are called
  as they are.
- **Why:** nothing unwinds through cg-pcre2's Rust frames into C (design 5.3
  rule 1). The entry point's `catch_unwind` cannot pass a foreign unwind
  on, so deferring the cancel is the only way to keep the thread and the
  process alive (design 5.3 rule 9).
- **Affected consumers:** none known. Only semgrep sets a match callout
  (an OCaml closure), nobody sets the substitute callouts or the recursion
  guard, and the general context allocators of git, nginx, php, exim,
  clamav and njs make no cancellation point; none calls `pthread_exit`
  from one.
- **Detection:** `tests/abi/cancel_callback.c`; in consumer sources, a
  callout or allocator that does I/O, waits, or calls `pthread_exit`, in a
  program that cancels threads.
- **Patch recipe:** none needed for cancellation: the thread is still
  cancelled, after the call instead of inside it. A consumer whose callback
  ends its thread with `pthread_exit` must instead return a failure code
  from the callback (a negative callout return, a NULL from `malloc`) and
  end the thread after the entry point returns.

### ABI-020: a repeated UTF class of code points at or above U+0100 matches no ASCII

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** match
- **Surface:** `pcre2_match` (and `pcre2_jit_match`) in UTF mode on a
  repeated class whose members are all at or above U+0100, a range and
  several single code points:
  `[\x{100}-\x{7fff}\x{d7b0}\x{f7b1}\x{7b3}\x{d7b4}\x{7b6}\x{d7b7}\x{7b9}\x{d7ba}]{2}`.
  At 16 and 32 bits outside UTF mode too, where the class's code points
  are plain units: `pcre2_match_32` matches `\x{100}(` at 0..2 with the
  `{2}` pattern above. Also `pcre2_match` and `pcre2_dfa_match` on such
  a class anywhere in a pattern, repeated or not, as below.
- **libpcre2 10.49:** after the first repeat, the class matches an ASCII
  character it does not contain: `{2}` matches `\x{100}(` at 0..3, `{3}`
  matches `\x{800}\x{7000}(` at 0..7, and `+` takes `\x{800}((` at 0..5.
  The shorter `[\x{100}-\x{7fff}\x{d7b0}]{2}` is right. The fuzz-diff
  harness found it. The cause is wider than the repeat: the interpreter
  and the DFA take every unit below 0x100 as a member of a class that
  has no member below 0x100, holds the range U+0100-U+0101 (written, or
  `\x{100}` or `\x{101}` under CASELESS with UCP or in UTF mode) and
  five or more other items: at 16 bits in UTF mode with CASELESS,
  `[^\x{100}\x{2c00}\x{6000}\x{7000}\x{8000}]b` does not match `+b`. In
  `pcre2_dfa_match` an item the DFA refuses (`PCRE2_ERROR_DFA_UITEM`, a
  backreference) after such a negated class is never reached upstream,
  which answers no match where cg-pcre2 reaches it and fails with that
  error. With `PCRE2_PARTIAL_SOFT`,
  `[^\x{2c00}\x{ff00}\x{ffff}\x{2cff}\x{100}]0` (16 bits, UTF, CASELESS)
  reports no match on `ab` upstream, where cg-pcre2 reports a partial
  match at 1..2, and so does
  `[^\x{2c00}\x{ff00}\x{ffff}\x{2cff}\x{100}\E]0`, whose `\E` PCRE2
  ignores. With `PCRE2_PARTIAL_HARD`,
  `[^\x{7d00}\x{5d00}\x{2c00}\x{ff00}\x{100}]+\W+ x(*:n)` (16 bits, UTF,
  CASELESS) reports a partial match at 2..3 on `}]\x{5d01}` upstream,
  where cg-pcre2 reports 0..3: upstream's class takes neither `}` nor
  `]`. A property item in the class does not stop it:
  `[^\pL\x{2c00}\x{ff00}\x{ff5d}\x{ffff}\x{100}]x` (16 bits, UTF,
  CASELESS) does not match `\x` upstream, where cg-pcre2 matches 0..2,
  and with `PCRE2_PARTIAL_HARD` and a CJK literal in place of `x`
  upstream reports no match where cg-pcre2 reports a partial match.
  Where the class is the pattern's first item, the start-up
  optimisations reject such a unit at its first character, hence the
  repeat above; elsewhere the first character is affected too: at 16 and
  32 bits `b[\x{100}-\x{101}\x{1000}\x{1100}\x{1200}\x{1300}\x{1400}]`
  matches `bI`, `b(` and `b\x{ff}` at 0..2, and the negated class does
  not match `bI`. The JIT gives cg-pcre2's answers there (the wide
  fuzz-diff campaign). A negated class as the first item shows it too:
  at 8 (UTF), 16 and 32 bits
  `[^\x{100}-\x{101}\x{1000}\x{2000}\x{3000}\x{4000}\x{5000}]` does not
  match `+` upstream (its JIT and cg-pcre2: 0..1), and with a literal
  after the class and `PCRE2_PARTIAL_HARD` upstream reports no match
  where cg-pcre2 and upstream's JIT report a partial match at 0..1.
  Upstream's cause (10.49 source): `pcre2_compile_class.c` gives a
  character list whose first range starts at the list's own start
  (U+0100 for the low 16-bit list) `XCL_BEGIN_WITH_RANGE` and no start
  item, and `PRIV(xclass)` in `pcre2_xclass.c`, with no bitmap for a
  class without members below 0x100, sends a unit below 0x100 into that
  list, where a value below the first item returns that flag.
- **cg-pcre2:** the class matches only its members, so `{2}` and `{3}` do not
  match those subjects and `+` matches `\x{800}` at 0..3.
- **Why:** an upstream bug, not behaviour anyone can rely on; cg-pcre2 gives
  the class's documented meaning (`pcre2pattern`, "Character classes").
- **Affected consumers:** none known; the class only appears in fuzzer
  output.
- **Detection:** `crates/cg-pcre2/tests/match_semantics.rs`
  (`wide_only_class_repeat_matches_no_ascii`, 8-bit UTF;
  `caseless_negated_wide_class_matches_ascii`) and
  `crates/cg-pcre2/tests/regex_wide.rs`
  (`wide_only_class_repeat_matches_no_ascii_without_utf`, 16 and 32 bits
  outside UTF mode); with libpcre2, the `{2}` pattern above matching
  `\x{100}(`.
- **Patch recipe:** none needed: a consumer gets the correct, narrower
  match.

### ABI-021: the backtracking matcher memoizes failed states, where match limits rarely trip

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** match, limits
- **Surface:** `pcre2_match`, `pcre2_jit_match`, `pcre2_substitute` on
  patterns that run on the backtracking matcher without backreferences,
  recursion, subroutine calls, conditions, verbs, callouts, `\K`,
  script runs, `(*napla:)` or `(*scan_substring:)` (lookaround and
  atomic groups, `CG_PCRE2_EXTRA_NO_LINEAR`, or the 16- and 32-bit
  libraries); `PCRE2_ERROR_MATCHLIMIT`
- **libpcre2 10.49:** backtracks without memory of what failed. A
  catastrophic pattern such as `^(?:a|a)*(?=b)`, `^(\w+\s?)*(?<=x)$` or
  `^(?:(?>a|aa)a?)*b` on a long non-matching subject runs until
  `match_limit` (10,000,000 calls per start position by default) and
  returns `PCRE2_ERROR_MATCHLIMIT`; `(?>a|aa)*b` takes time quadratic in
  the subject across start positions.
- **cg-pcre2:** once a search has charged more than 1,000 match calls plus
  the program size times the subject span inspected, the matcher
  remembers the states that failed and skips them (design 4.3
  "Memoization"), so such a pattern answers, match or no match, in time
  linear in the subject, where libpcre2 returns
  `PCRE2_ERROR_MATCHLIMIT`. The exception is a repeat's give-backs: a
  greedy repeat's give-back or a lazy repeat's count that is skipped as
  known to fail is still charged the match call libpcre2 makes for it (a
  give-back down to the minimum only for a class repeat, as libpcre2
  calls there only for a class), so a repeat that gives back over the
  rest of the subject each time it is entered, at each of N positions,
  charges about N²/2 calls and returns `PCRE2_ERROR_MATCHLIMIT` about
  where libpcre2 does: `^(\w+\s?)*(?<=x)$`, `^(?:a+)+(?=b)` and
  `^(?=(?:a|a|a){12}b|)a*?.*[xy]` on more than about 4,500 `a`s (on
  fewer they answer, as before). Results are libpcre2's with large
  enough limits; the match calls charged only go down, but for those
  give-backs, which are charged as on libpcre2, the depth and heap never
  exceed what the same search needs without memoization (the table gives
  way before `heap_limit` trips), and `heap_limit=0` still trips. Only
  when the match and depth limits are at least upstream's default
  10,000,000: a limit lowered by `pcre2_set_match_limit`,
  `pcre2_set_depth_limit`, `(*LIMIT_MATCH=)`, `(*LIMIT_DEPTH=)` or the
  hardened profile's defaults (design 7) keeps libpcre2's behaviour.
  Never with partial matching. The match, captures, mark, `startchar`
  and the text bounds reported for `allusedtext` are the ones the
  matcher gives without memoization. Under `PCRE2_NOTEMPTY` or
  `PCRE2_NOTEMPTY_ATSTART` (as options or as a leading `(*NOTEMPTY)` or
  `(*NOTEMPTY_ATSTART)`), each start position needs a table of its own,
  so a call memoizes at most 4 of its start positions and runs the rest
  as libpcre2 does, each bounded by the match limit: such a call
  answers within those 4 attempts or behaves as on libpcre2, so
  `(?>(?:a|a)*[bc])` on a long run of `a`s with `PCRE2_NOTEMPTY` returns
  `PCRE2_ERROR_MATCHLIMIT`, as libpcre2 does, where without the option it
  returns no match.
- **With native backtracking code** (`pcre2_jit_compile` on a program
  with memo points): while memoization warms up, an attempt the native
  code answers counts as one match call toward the 1,000 plus size times
  span threshold, not the match calls the matcher would have charged,
  and adds its start (no match) or match end (match) to the span, not
  the furthest unit it read. So memoization can switch on later than
  without the JIT, or earlier. Earlier only bounds the calls sooner.
  Later matters only when 1,000 plus size times span exceeds the match
  limit, that is on subjects longer than about 10,000,000 / size units
  at the default limit: there an attempt can return
  `PCRE2_ERROR_MATCHLIMIT` (as libpcre2 would) where the same call with
  `PCRE2_NO_JIT` answers. No such pattern has been constructed. Answers
  that are not limit errors are the same either way. Charging native
  work into the warm-up exactly would remove both differences; that is
  not done yet.
- **Why:** catastrophic backtracking is the main DoS risk of a regex
  library that takes user patterns; memoization removes it for patterns
  that are regular except for lookaround and atomic groups (design 7).
- **Affected consumers:** those that rely on the default limits to stop a
  catastrophic pattern now get its result. A consumer that sets a limit
  below 10,000,000 (php's `pcre.backtrack_limit` of 1,000,000,
  modsecurity's `SecPcreMatchLimit`, and clamav,
  ingress-nginx-controller, openresty, rspamd, semgrep, suricata or
  varnish where configured so) keeps libpcre2's limit errors, so the
  consumer limit tests (php's and grep's, listed in
  `tests/consumers/*/expected-failures.txt` for ABI-013) are unaffected;
  one that raises a limit to 10,000,000 or more gets memoization.
- **Detection:** `^(?:a|a)*(?=b)` on 40 `a`s returns no match on cg-pcre2
  and `PCRE2_ERROR_MATCHLIMIT` on libpcre2
  (`crates/cg-pcre2/tests/vm_memo.rs`); `pcre2test`'s `find_limits` prints
  the same minimums as before, as it lowers the limits.
- **Patch recipe:** none needed: a limit error was a failure to answer,
  and the answer is the one libpcre2 gives with large enough limits. A
  consumer that must reproduce libpcre2's limit errors sets a match limit
  below 10,000,000 (`pcre2_set_match_limit(mcontext, 9999999)`).

### ABI-022: a code object of another width is refused before pcre2_substitute's and pcre2_dfa_match's other checks

- **Status:** active, narrowed (2026-10-27). Until then every
  entry point below returned `PCRE2_ERROR_BADMAGIC` for another width's
  code where libpcre2 says `PCRE2_ERROR_BADMODE`. Now each returns
  `PCRE2_ERROR_BADMODE` (`code::mode_in`), so only the order in
  `pcre2_substitute` and `pcre2_dfa_match` still differs.
- **Since:** cg-pcre2 0.1.0
- **Area:** match, symbols
- **Surface:** `pcre2_substitute` and `pcre2_dfa_match`, at every width,
  given a `pcre2_code` compiled by another width's library (a cast in a
  multi-width program); `PCRE2_ERROR_BADMODE`, `PCRE2_ERROR_BADOPTION`,
  `PCRE2_ERROR_NULL`, `PCRE2_ERROR_BADOFFSET`,
  `PCRE2_ERROR_DFA_WSSIZE`, `*outlengthptr`. (`pcre2_match`,
  `pcre2_pattern_info` and `pcre2_callout_enumerate` return
  `PCRE2_ERROR_BADMODE` at upstream's point, and cg-pcre2's
  `pcre2_jit_match` returns it through `pcre2_match`'s checks.)
- **libpcre2 10.49:** every width's code has the same magic number.
  `pcre2_substitute` writes `*outlengthptr = PCRE2_UNSET`, then runs its
  partial-option, NULL and offset checks, and gets
  `PCRE2_ERROR_BADMODE` only from `pcre2_match`
  (`pcre2_substitute.c:779`, `797` to `959`, `984`). `pcre2_dfa_match`
  checks the workspace size and the start offset before the magic number
  and the width (`pcre2_dfa_match.c:3437` to `3461`).
- **cg-pcre2:** each width's code has its own magic word (design 4.9 rule
  7), and the code is checked first. `pcre2_substitute` returns
  `PCRE2_ERROR_BADMODE` before it writes `*outlengthptr` and before its
  other checks. `pcre2_dfa_match` returns it before the workspace and
  offset checks (ABI-011). For example,
  `pcre2_substitute_16(code8, ..., PCRE2_PARTIAL_HARD, ...)` is
  `PCRE2_ERROR_BADOPTION` with `*outlengthptr` set to `PCRE2_UNSET`
  upstream, and `PCRE2_ERROR_BADMODE` with it untouched here. The object
  is never read as another width's.
- **Why:** cg-pcre2 checks every object before using it (design 4.9 rule
  7, 5.3), and these bodies resolve the code first. The difference only
  shows when another argument is also wrong.
- **Affected consumers:** none known: the wrong-width call is a
  programming error that libpcre2 refuses too. Qt (16-bit) and fish
  (32-bit) use one width; rizin uses all three.
- **Detection:** `crates/cg-pcre2-capi/tests/wide_modules.rs` `cross` (the
  substitute call on another width's code leaves the length unwritten);
  `tests/abi/wide/mixed.c` and `crates/cg-pcre2-capi/tests/wide.rs` `cross`
  for the `PCRE2_ERROR_BADMODE` cases.
- **Patch recipe:** none needed: the call is refused either way, with a
  negative error code.

### ABI-023: the return code after a recursion return list counts only set groups

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** match
- **Surface:** `pcre2_match` (and `pcre2_jit_match`) return code after a
  recursion or subroutine call with a 10.47 return list (`(?1(1))`,
  `(?R(...))`, `(?&name(...))`) whose listed group the recursion left
  unset
- **libpcre2 10.49:** the return-list restore (`recurse_update_offsets()`)
  sets its `offset_top` from the listed groups, set or not, so
  `^(?1(1))(?(DEFINE)((..)#))xx#` on `aa#xx#` returns 2 with pair 1
  unset, against its documentation of the return code ("one more than
  the highest numbered pair that has been set"). The differential fuzzer
  found it.
- **cg-pcre2:** the return code is one more than the highest group whose
  pair is set: 1 for that match. The ovector is the same.
- **Why:** an upstream quirk that contradicts `pcre2api`; following it
  would mean carrying a separate "top" through every return and
  backtrack for an unset pair.
- **Affected consumers:** none known: return lists are new in 10.47, and
  a consumer that loops over `rc` pairs already skips unset ones.
- **Detection:** `crates/cg-pcre2/tests/match_semantics.rs`
  (`recursion_return_list_rc_counts_set_groups`); `pcre2test` prints a
  `1: <unset>` line for libpcre2 that cg-pcre2 does not print.
- **Patch recipe:** none needed: the pairs past the return code are
  `PCRE2_UNSET` on both libraries.

### ABI-024: a UTF `\C` repeat never gives back below its minimum

- **Status:** removed (2026-11-01, superseded by ABI-031): in UTF-8 and UTF-16 mode `\C` no longer compiles, so no repeat of it is reached (a UTF-32 unit is a whole character, so there the repeat never splits one)
- **Since:** cg-pcre2 0.1.0
- **Area:** match
- **Surface:** `pcre2_match` (and `pcre2_jit_match`) in UTF mode on a
  greedy repeat of `\C` (`OP_ANYBYTE`) followed by something that fails
  until the repeat gives back past its minimum
- **libpcre2 10.49:** gives the repeat back one character at a time
  (`BACKCHAR`), and the last step can cross a multi-unit character to
  below the repeat's minimum, or below its start, where matching goes on:
  `\C+\A` matches 0..0 on `\x{e9}a` (with or without
  `PCRE2_PARTIAL_SOFT`), and `\C\C+(\A)` matches 0..0, group 1 at 0..0,
  on `\x{20ac}`.
- **cg-pcre2:** a repeat never ends below its minimum (design 4.3,
  "One-character repeats"): `\C+\A` does not match `\x{e9}a` (a soft
  partial match at 0..3), nor does `\C\C+(\A)` match `\x{20ac}`.
- **Why:** an upstream bug: a `\C+` that matches no code unit, or a
  match that ends before a group it passed starts, is not what the
  pattern says (`pcre2pattern` already warns that `\C` in UTF mode can
  split characters).
- **Affected consumers:** none known: `\C` in UTF mode is rare, and
  consumers that care lock it out with `PCRE2_NEVER_BACKSLASH_C`.
- **Detection:** `crates/cg-pcre2/tests/match_semantics.rs`
  (`utf_anybyte_repeat_keeps_its_minimum`); with libpcre2, `\C+\A` in UTF
  mode matching `\x{e9}a`.
- **Patch recipe:** none needed: the match libpcre2 finds this way is not
  one the pattern describes.

### ABI-025: case forcing of invalid UTF can give a different result

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** substitute
- **Surface:** `pcre2_substitute` with `PCRE2_SUBSTITUTE_EXTENDED` case
  forcing (`\L`, `\U`, `\l`, `\u`) on text that is not valid UTF, which
  `PCRE2_MATCH_INVALID_UTF` lets into a subject (or `PCRE2_NO_UTF_CHECK`
  into a replacement): the default case conversion, and the first
  character `do_case_copy` copies out for a case callout
- **libpcre2 10.49:** takes a UTF-8 lead byte at or above 0xc0 and the
  continuation bytes its value asks for (one to five) as one character,
  and a UTF-16 high surrogate and the next unit as a pair: `D5 74` is
  U+0574, lower-cased in place to `D5 B4`; `F8 80 90 90 80` and
  `FC 80 80 90 90 80` are U+10400.
- **cg-pcre2:** gives the same results where the followers lie inside the
  copied text and the value is at most 0x10ffff. Otherwise the lead unit
  is a character on its own, as every other invalid unit is (a byte below
  0xc0 is its own Latin-1 value).
- **Why:** every read stays inside the text (design 4.5).
- **Affected consumers:** none known: case forcing in replacements of
  subjects that are not valid UTF is rare.
- **Detection:** `crates/cg-pcre2/tests/substitute_wide.rs`
  (`invalid_utf_case_forcing_reads_as_upstream`,
  `case_callout_first_character_of_invalid_utf`); the differential
  fuzzer's class `substitute_case_invalid_utf`.
- **Patch recipe:** none needed.

### ABI-026: at 32 bits, a caseless UCP backreference never matches 0xffffffff

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** match
- **Surface:** `pcre2_match_32` and `pcre2_jit_match_32` on a
  backreference compiled with `PCRE2_CASELESS | PCRE2_UCP`, where the
  unit `0xffffffff` is on one side of the comparison: outside UTF mode,
  or in UTF mode with `PCRE2_NO_UTF_CHECK`. For example `(.)\1`. The two
  functions diverge on mirror-image subjects. `pcre2_dfa_match_32` is
  not affected: it rejects backreferences.
- **libpcre2 10.49:** each list in `ucd_caseless_sets` ends with
  `NOTACHAR` (`0xffffffff`, `pcre2_internal.h`), and a character with no
  caseless set points at a lone `NOTACHAR`. The two matchers walk a set
  from opposite sides:
  - `pcre2_match_32` matches `X\x{ffffffff}` at 0..2 for every `X`
    (`i`, `a`, `1`, `\x{4e2d}`, `s`, `k`), and does not match
    `\x{ffffffff}X`. `match_ref` (`pcre2_match.c`) walks the captured
    character's set and takes a subject character equal to an entry as a
    match, so a subject `0xffffffff` equals every set's terminator.
  - `pcre2_jit_match_32` matches `\x{ffffffff}X` at 0..2 when `X` has a
    caseless set (`s`, `k`), not when it has none (`i`, `a`), and does
    not match `X\x{ffffffff}`. `compile_ref_matchingpath`
    (`pcre2_jit_compile.c`) looks up the subject character's record,
    fails when it has no set, and walks the subject character's set for
    the captured character, so a captured `0xffffffff` equals the
    terminator of any real set. Under UTF with `PCRE2_NO_UTF_CHECK` the
    JIT also indexes the Unicode tables with a subject `0xffffffff`
    unchecked: for `i\x{ffffffff}`, Wolfi's x86_64 build read out of
    bounds and crashed (SIGSEGV), where pcre2test on another build gave
    no match. That subject is invalid UTF, which the option leaves
    undefined.
  - Both match `iI`, `s\x{17f}`, `k\x{212a}` and
    `\x{ffffffff}\x{ffffffff}` at 0..2. Neither matches with
    `PCRE2_CASELESS` or `PCRE2_UCP` alone, nor `i\x{fffffffe}` or
    `i\x{110000}`. A local differential probe of the two 32-bit
    libraries found the interpreter's form; review against pcre2test
    with `jit,jitverify` found the JIT's.
- **cg-pcre2:** `0xffffffff` is a caseless match only for itself, so `(.)\1`
  matches neither form, through either entry point (the JIT functions
  run the same matcher); `iI`, `s\x{17f}`, `k\x{212a}` and
  `\x{ffffffff}\x{ffffffff}` still match at 0..2.
- **Why:** an upstream bug, not behaviour anyone can rely on: the
  terminator is not a member of any caseless set, and cg-pcre2 gives the
  backreference its documented meaning (`pcre2pattern`, "Backreferences").
- **Affected consumers:** none known: the unit only occurs in 32-bit
  subjects that are not valid UTF-32, and few consumers link
  libpcre2-32.
- **Detection:** `crates/cg-pcre2/tests/regex_wide.rs`
  (`caseless_ucp_backreference_never_matches_notachar`) pins both forms
  as no match: the interpreter's `X\x{ffffffff}` (`X` in `i`, `a`, `1`,
  `\x{4e2d}`, `s`, `k`, and `i\x{ffffffff}` under UTF with
  `PCRE2_NO_UTF_CHECK`) and the JIT's `\x{ffffffff}s`, `\x{ffffffff}k`
  and `\x{ffffffff}i` (and `\x{ffffffff}s` under UTF with
  `PCRE2_NO_UTF_CHECK`). With libpcre2, `(.)\1` compiled
  `CASELESS | UCP` at 32 bits matching `i\x{ffffffff}` through
  `pcre2_match_32`, or `\x{ffffffff}s` through `pcre2_jit_match_32`.
- **Patch recipe:** none needed: a consumer gets the correct, narrower
  match.

### ABI-027: property repeats are not possessified past a shared character

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** compile, match
- **Surface:** auto-possessification (on unless `PCRE2_NO_AUTO_POSSESS`,
  `(*NO_AUTO_POSSESS)` or `pcre2_set_optimize(PCRE2_AUTO_POSSESS_OFF)`) of
  a repeated character or property item before a Unicode property item,
  in UTF or UCP mode: `\w`, `\s` and `\d` under UCP, and `\p{..}`
- **libpcre2 10.49:** `check_char_prop()` and `compare_opcodes()`'s
  property tables decide some pairs disjoint that are not, so the repeat
  becomes possessive and gives nothing back:
  - WORD is L, N and `_`, but `\p{Xwd}` (`\w` under UCP) is L, N, Mn and
    Pc: `\w+\x{300}` on `a\x{300}`, `\x{300}+\w`, `\w+\p{M}`, and with
    `posspropstab`'s Po for Pc, `\w+\p{Pc}` on `a_`, all fail to match;
  - SPACE is Z and Cc, but U+180E, a space to PCRE, is Cf: `\s+\p{Cf}`
    on `\x{180e}\x{180e}` fails;
  - LAMP against ALNUM, one negated, is always disjoint, but `\P{L&}`
    and `\p{Xan}` share the digits: `\P{L&}+\p{Xan}` on `11` fails;
  - two negated categories or scripts are disjoint when they differ, but
    both hold for whatever neither names: `\P{Lu}+\P{Ll}` and
    `\P{Greek}+\P{Latin}` on `11` fail;
  - scripts and script extensions (`\p{Greek}` is the extension) are
    disjoint when they differ, but a character has several extensions:
    `\p{Greek}+\p{Latin}` on `\x{b7}\x{b7}` and
    `\p{sc=Inherited}+\p{scx=Greek}` on `\x{342}\x{342}` and
    `\p{Dogra}+\p{Gunjala_Gondi}` on `\x{964}\x{964}` fail.
  Each matches with `PCRE2_NO_AUTO_POSSESS`.
- **cg-pcre2:** tests a character against a property by the matcher's rules
  (WORD as L, N, Mn and Pc), and possessifies a property before a
  property only where upstream does and no character holds for both:
  decided over the 30 general categories, PCRE's listed spaces, one
  script per character, and for two scripts or script extensions every
  record of the Unicode tables (`props_disjoint`, `scripts_disjoint`), so
  pairs no character shares, such as `\p{Han}+\p{Arabic}`, stay
  possessive. These patterns match as they do without the pass; cg-pcre2
  never possessifies where upstream does not. Every other choice is
  upstream's (ABI-009).
- **Why:** these are wrong results upstream; the property rules disagree
  with the matcher's own (theorem AP1, which states the criterion the
  pass must meet and fails on upstream's rules).
- **Affected consumers:** none known: the patterns need UCP or explicit
  properties next to marks, connectors or U+180E.
- **Detection:** `crates/cg-pcre2/tests/analysis_possess.rs`
  (`property_repeats_keep_their_matches`,
  `property_repeats_still_possessified`); `pcre2test` `/B` shows `++`
  upstream where cg-pcre2 keeps `+`.
- **Patch recipe:** none needed: cg-pcre2 returns the result the pattern
  has without auto-possessification, which is what upstream returns with
  `PCRE2_NO_AUTO_POSSESS`.

### ABI-028: with a caller's tables, type repeats follow the tables

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** compile, match
- **Surface:** auto-possessification (on unless `PCRE2_NO_AUTO_POSSESS`,
  `(*NO_AUTO_POSSESS)` or `pcre2_set_optimize(PCRE2_AUTO_POSSESS_OFF)`) of
  a repeated `\d`, `\s`, `\w` or a negation before another character
  type, outside UCP, with character tables from `pcre2_maketables` or
  `pcre2_set_character_tables`
- **libpcre2 10.49:** decides two types by `autoposstab` alone, which
  assumes the C locale's relations: no digit or word character is a
  space, every digit is a word character, and no vertical or horizontal
  space below 256 is a digit or a word character. Tables that break one
  make a repeat possessive though the next type matches its last
  character: with `1` a digit and a space, `\d+\s` on `11` fails.
- **cg-pcre2:** possessifies a type before a type where `autoposstab` says
  so and the two types' sets, which come from the tables, share no
  character (`types_disjoint` in `analysis/possess.rs`, AP1). With the
  default tables it makes upstream's choices but for the pairs that share
  a character there too (ABI-029, `type_pairs_follow_the_table`).
- **Why:** a wrong result upstream; AP1 proves the comparison against the
  sets, whatever the tables.
- **Affected consumers:** none known: the C locale and the locales glibc
  ships keep the relations.
- **Detection:** `crates/cg-pcre2/tests/analysis_possess.rs`
  (`type_pairs_follow_the_tables_contents`); `pcre2test` with
  `#loadtables` and such tables shows `\d++` upstream where cg-pcre2 keeps
  `\d+`.
- **Patch recipe:** none needed: cg-pcre2 returns the result the pattern
  has without auto-possessification, which is what upstream returns with
  `PCRE2_NO_AUTO_POSSESS`.

### ABI-029: auto-possessification never loses a match

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** compile, match
- **Surface:** auto-possessification (on unless `PCRE2_NO_AUTO_POSSESS`,
  `(*NO_AUTO_POSSESS)` or `pcre2_set_optimize(PCRE2_AUTO_POSSESS_OFF)`)
  of a repeated character type before another type, of a NUL before `$`
  or `\Z`, of a repeat before an atomic group with several branches
  or with an optional group in it, and of a repeat before a possessive
  optional group
- **libpcre2 10.49:** possessifies these repeats though what follows can
  take back a character from them, and each fails to match where
  `PCRE2_NO_AUTO_POSSESS` matches:
  - eleven `autoposstab` entries share a character with the default
    tables: `\S` before `\h`, `\v` (U+0085 and U+00A0 are not C spaces,
    and every space above 255 is `\S`), before `\R` (under
    `BSR_UNICODE`), and before `$`, `\Z` and multiline `$` (under
    `NEWLINE_ANY` or `NEWLINE_NUL`); `\h` and `\v` before `\S`; `.`
    before `\R` and `\R` before `.` (under every newline convention but
    `NEWLINE_ANY`, and `NEWLINE_ANYCRLF` with `BSR_ANYCRLF`: CR, VT, FF
    and NEL are both under `NEWLINE_LF`, VT under `NEWLINE_ANYCRLF`); `\R`
    before `\s`. For example `\S+\h` on `\xa0\xa0`, `\R+\s` on `\n\n`,
    `.+\R` on `a\r`, `(*ANYCRLF).+\R` on `a\x0b`;
  - `compare_opcodes()` compares a character with `$` and `\Z` against
    the vertical spaces only, but NUL is the newline under
    `NEWLINE_NUL`: `\x00+$(?s:.)` on `\0\0`;
  - every branch of a group but the last is checked by a recursive call
    whose `entered_a_group` starts false, so a branch that reaches the end
    of its own atomic group stops there as if the repeat were inside it:
    `a+(?>b?|c)a` on `aa` (and matches with the branches swapped);
  - what follows an `OP_BRAZERO` group is checked by a recursive call
    whose `entered_a_group` starts false too, so inside an atomic group
    entered after the repeat that call stops at the atomic group's end:
    `a+(?>(?:b)?)a`, `a+(?>(?:b){0,2})a`, `a+(?>(b)?)a` and
    `a+(?>(?:b)?c?)a` on `aa`;
  - a possessive optional group (`(?:b)?+`, `(?:b){0,2}+`) is an
    `OP_BRAZERO` group inside `OP_ONCE`, so that recursive call stops at
    the `OP_ONCE`'s end and nothing after the group is compared with the
    repeat: `a+(?:b)?+a` and `a+(?:b){0,2}+a` on `aa`. When enough items
    come before the repeat, upstream's auto-possess budget (`rec_limit`,
    1000 calls) runs out first and it matches, so the result also
    depends on what precedes the repeat: `x*` and ten `(?:y?)?` before
    `a+(?:b)?+a` match on `aa`, nine do not.
- **cg-pcre2:** possessifies a type before a type only where the two types'
  sets share no character (`types_disjoint`), with `.`, `$`, `\Z` and
  multiline `$` taking their newlines from the newline convention and
  `\R` its characters from the BSR setting (so `\S+$` stays possessive
  under every convention but `NEWLINE_ANY` and `NEWLINE_NUL`, `.+\R` and
  `\R+.` under `NEWLINE_ANY`, and under `NEWLINE_ANYCRLF` with
  `BSR_ANYCRLF`, and `\S+\R` under `BSR_ANYCRLF`), never a NUL before
  `$` or `\Z`, and walks every branch of a group as having entered it,
  and what follows an optional group, possessive or not, as having
  entered what the walk had. Theorem AP1 proves that every comparison it
  passes shares no character, over the items the walk reaches. cg-pcre2
  never possessifies where upstream does not.
- **Why:** wrong results upstream: the documentation describes
  auto-possessification as skipping backtracking "that can never be
  successful", and these cases skip the backtracking that finds the
  match.
- **Affected consumers:** none known. Who could notice: a program that
  runs patterns its users write (grep -P, php's `preg_*`, nginx, the
  ModSecurity and Suricata rule sets) where a pattern has one of the
  repeats above. It gets a match where libpcre2 gives none, and a chain
  of such repeats under a low or the default match limit can return
  `PCRE2_ERROR_MATCHLIMIT` where libpcre2 answers (Detection).
- **Detection:** `crates/cg-pcre2/tests/analysis_possess.rs`
  (`auto_possess_keeps_matches`, `possessive_optional_group_keeps_matches`,
  `type_pairs_follow_the_table`, every
  pair under each newline convention and BSR setting);
  `pcre2test` `/B` shows `++` upstream where cg-pcre2 keeps `+`;
  the differential fuzzer reruns upstream with `PCRE2_NO_AUTO_POSSESS` where the
  two differ (`upstream_auto_possess_rerun`; in
  `pcre2_dfa_match`, which reports every match end, so that a repeat both
  libraries possessify, such as a final `\h+`, moves cg-pcre2's result
  with the option too, `upstream_auto_possess_dfa_rerun`, where both
  reruns agree and upstream reports a subset of cg-pcre2's matches:
  `\S+\h+` on `a`, U+2000 twice, `b` and a space at 32 bits is 0..5
  upstream, 0..5 and 0..3 on cg-pcre2). A repeat left unpossessed
  backtracks, so a chain of them can take more match calls than
  upstream's possessified count. Where what follows the repeat fails at
  once at each item given back, as a `\R` does at a non-space character,
  or a class such as `\S` at a one-unit character outside it, the run of
  give-backs skips the loop's dispatch. ABI-004's rule charges each
  give-back of such a run a call, but a repeat that upstream
  possessifies and cg-pcre2 does not is charged only the run's first, as
  upstream gives nothing back (`declined` in the VM's decoded repeats,
  `vm::verify::declined_at`): the repeat is greedy,
  auto-possessification is on, and the item and what follows it (the
  next item, or the item of a following repeat with a minimum of at
  least one) are character types whose pair upstream's `autoposstab`
  lists (`\S`, `\h`, `\v`, `.` and `\R` above; a class cg-pcre2's
  compiler marks as a type, not `class_op`). So `\S+\R` on 200 non-space
  units needs a match limit of 3 on cg-pcre2, 2 upstream, and 200 on
  cg-pcre2 and 201 upstream with the option; `\h+\S` on 100 spaces and
  `\v+\S` on 100 LFs need 3, upstream 2 (in earlier builds their class
  follower took the loop's dispatch, and they needed 100). A chain still
  pays for the repeats before the last, which upstream leaves
  unpossessed too: `\S+\S+\S+\S+\R` on 127 of them needs 961,376 on
  cg-pcre2 (the backtracking matcher, `CG_PCRE2_EXTRA_NO_LINEAR`),
  333,503 upstream and 10,342,628 upstream with the option, and answers
  no match under the default limits, as upstream does. A repeat the
  check misses (a `\R` after a capture group's start, a callout between
  the two, a property under UCP) pays a call for each give-back, as
  upstream with the option does. Once the pattern's auto-possess budget
  (1000 calls, `analysis::possess::run_width`) has run out, upstream
  leaves every repeat it examines after unpossessed, so cg-pcre2 then
  marks no repeat of the pattern and each pays a call for each
  give-back, as upstream's do (one examined before the budget ran out
  pays more than upstream's then, never less). cg-pcre2's walk spends
  fewer calls than upstream's where two of its paths meet: it goes on
  from there once, upstream's unmemoised walk once for each path. So
  where a path meets one walked before, cg-pcre2 counts the calls the
  first walk from there took (its own meetings included) as upstream's
  again (`Rewalk`), and the budget has run out when its calls and those
  reach 1000 (a cost not yet known, from a path still being walked,
  counts as none, so the count never passes upstream's): `a+(?:b|b|...)`
  with 1000 branches, or `x*` and ten `(?:y?)?` then `z`, followed by
  `|.+.+.+.+\R(?C1)`, hits the match limit on 1000 `e`s at once on both,
  and on 12 `e`s needs 563 and 1586 (upstream 564 and 1587;
  `declined_needs_the_possess_budget`); with two to nine `(?:y?)?` and
  `|\S+\S+\S+\S+\R(?C1)` on 127 `a` both answer no match, with ten or
  more both hit the match limit
  (`possess_budget_counts_upstreams_rewalks`; an earlier build counted
  the budget spent at the first meeting, from three). A sequence of
  pieces takes one call a repeat and never has paths that meet. Under
  the default limits, where cg-pcre2 hits the match limit and upstream
  answers, the differential fuzzer reruns upstream with the option
  and counts the case only where that rerun hits the match limit too and
  cg-pcre2 with twice the limits gives upstream's result
  (`default_limit_unpossessed`). The class cannot tell which repeat
  cg-pcre2 left unpossessed, so it also takes ABI-009's costs, and a
  possessification regression within that factor of two;
  `analysis_possess.rs` pins what cg-pcre2 possessifies.
- **Patch recipe:** none needed: cg-pcre2 returns the result the pattern
  has without auto-possessification, which is what upstream returns with
  `PCRE2_NO_AUTO_POSSESS`.

### ABI-030: match data sizes are cg-pcre2's own

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** match
- **Surface:** `pcre2_get_match_data_size` and
  `pcre2_get_match_data_heapframes_size` (all three widths; a linear-time
  match leaves the heapframes size 0 only at 8 bits, as below)
- **libpcre2 10.49:** `pcre2_get_match_data_size` is
  `offsetof(pcre2_match_data, ovector)` plus 16 bytes per ovector pair
  (`pcre2_match_data.c`, `pcre2_get_match_data_size`): 120 plus 16 per
  pair on 64-bit targets, at every width, so a block of one pair is 136
  bytes and one of 3 pairs 168. `pcre2_get_match_data_heapframes_size` is
  0 until a `pcre2_match` call allocates its frame vector
  (`pcre2_match_data.c` sets it to 0 at create), and then that vector's
  size: 10 frames, but at least 20 KiB (`START_FRAMES_SIZE`), cut to
  `heap_limit` KiB when that is smaller (`pcre2_match.c`, before the
  start-of-match optimizations), doubling as the match needs more frames.
  `abc` on `xabcx` leaves 20480. A call `pcre2_jit_match` or the JIT
  answers, and `pcre2_dfa_match`, leave it unchanged.
- **cg-pcre2:** `pcre2_get_match_data_size` is the bytes cg-pcre2
  allocates for the block: `size_of::<MatchData<U>>()`, which holds an
  ovector of up to 4 pairs, plus 16 bytes per pair for a larger ovector,
  which has a block of its own (`crates/cg-pcre2-capi/src/matching.rs`,
  `SizeField::Size`). The block's layout, and so the figure,
  depends on the build and the target: 368 on aarch64 and x86_64 at
  every width for 1 to 4 pairs, so one pair and 3 pairs are both 368
  bytes, and 368 plus 16 per pair from 5 pairs.
  `pcre2_get_match_data_heapframes_size` is 0 until a call runs the VM
  (a call the linear-time engine answers never makes the VM's state,
  ABI-013; a pattern's first 8 calls run the VM, ABI-013's window, so a
  first match makes it, as libpcre2's first `pcre2_match` makes its
  frames, unless the process's reuse score skips the window, ABI-013,
  when the linear engine answers the first match and leaves 0; a
  pattern on the fast compile tier runs the VM on every call before it
  tiers up, ABI-013, so its first match leaves the size above 0 whatever
  the score), and
  then the capacity in bytes of every vector the VM's
  state holds (`Scratch::heap_size`, `MatchState::heap_size`), the
  backtrack stack, the undo trail, the capture slots, the registers, the
  class runs and the memo table among them. That starts at tens of
  bytes, not 20 KiB (`(a)\1` on `aa` leaves 72 on 64-bit targets,
  aarch64 and x86_64 alike, at each width: two pairs of 16-byte capture
  slots and one 8-byte register, each reserved exactly, HL4), and grows
  only as the match needs it, within what `heap_limit` leaves (HL4).
  The linear-time engine is 8-bit only (design 4.9 rule 6), so the
  linear-time case differs by width: through `pcre2_match_8`, `abc` on
  `xabcx` leaves 32 on 64-bit targets (one pair of capture slots) on
  the pattern's first call, which the VM
  runs where the window is not skipped (ABI-013); after the window, when the linear engine answers, it leaves 0 on
  a match data that has never run the VM, and a match data that ran it
  in the window keeps that state, and its size (the linear engine leaves
  the VM's state as it is); through `pcre2_match_16`
  or `pcre2_match_32` every call runs the VM, and the same match leaves
  32 on 64-bit targets.
- **Why:** the match data's layout is cg-pcre2's own (design 4.3: the
  backtrack stack lives in the match data, in a VM state made by the
  first call that runs the VM), and the sizes describe that layout
  and cg-pcre2's own allocation rather than upstream's block and frame
  vector.
- **Affected consumers:** none known: no known Wolfi binary imports
  either one.
- **Detection:** the two calls return different numbers for the same
  block and pattern (one pair: 136 against 368 on aarch64; after `abc` on
  `xabcx` through `pcre2_match_8`: 20480 against 0 once the linear engine
  answers, on a match data that has never run the VM; cg-pcre2 leaves 64 on
  aarch64 after the same match through `pcre2_match_16` or
  `pcre2_match_32`).
  `tests/abi/compile_match.c` pins only
  `pcre2_get_match_data_size(md) >= 6 * sizeof(PCRE2_SIZE)` for 3 pairs
  and a fresh heapframes size of 0. cg-pcre2-capi's
  `matching::tests::match_data_round_trip` checks the size against
  `size_of::<MatchData>()`, and
  `matching::tests::heapframes_size_follows_the_vm_state` pins the
  heapframes size above 0 after a fresh `abc`'s first match on `xabcx` at
  every width, at 0 at 8 bits when the linear engine answers, and above
  0 after `(a)\1` on `aa` at every width;
  `matching::tests::heapframes_size_after_the_window_is_the_match_datas`
  pins it above 0 and unchanged on the window's match data after the
  window, and at 0 on a fresh one.
  `matching::tests::a_skipped_window_leaves_no_vm_state` pins the skipped
  case on one thread (the test builds keep the score per thread): a
  first match on a thread with no history leaves the size above 0, with
  libpcre2's bounds for `\w+` on `the cat` (0 to 4); after 100 patterns
  that each outlived their windows, the next four new patterns' first
  matches each leave 0, with the linear engine's bounds (0 to 3). The
  windows kept one first call in 32 are pinned by the Rust unit test
  `linear::tests::patterns_that_outlive_their_windows_skip_the_next_ones`.
  The process-wide score a shipped build keeps is not tested; it is the
  same code on static cells.
- **Patch recipe:** none needed: a consumer that uses either figure for
  accounting gets one that is consistent with cg-pcre2's own allocation,
  and none depends on upstream's numbers.

### ABI-031: `\C` is a compile error in UTF-8 and UTF-16 mode

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** compile
- **Surface:** `pcre2_compile_8` and `pcre2_compile_16` in UTF mode
  (`PCRE2_UTF`, a leading `(*UTF)`, or `PCRE2_MATCH_INVALID_UTF`, which
  implies UTF in both libraries), on a pattern with `\C`; error code
  `PCRE2_ERROR_BACKSLASH_C_LIBRARY_DISABLED` (185, "using \C is disabled
  in this PCRE2 library"), at the offset just after the `\C`. With
  `PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL`, the same `\C` compiles as a
  literal `C` instead.
- **libpcre2 10.49:** `\C` compiles in UTF mode (unless the caller sets
  `PCRE2_NEVER_BACKSLASH_C`, error 183, or the library is built with
  `--enable-never-backslash-C`, error 185) and matches one code unit,
  which can leave the match inside a character (testinput22). In a
  lookbehind it is error 136 at 8 and 16 bits. In the 32-bit library it
  compiles as `.` with DOTALL. Under `PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL`
  its refusals (183, 185) become a literal `C` (`ESCAPE_FAILED`,
  pcre2_compile.c), so `/a\Cb/utf,bad_escape_is_literal` matches `axb`
  in a default build and only `aCb` with `never_backslash_c`.
- **cg-pcre2:** in UTF mode `\C` is error 185 in the 8- and 16-bit
  libraries, as when the library is built with
  `--enable-never-backslash-C`, and under
  `PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL` it is a literal `C`, as in that
  build: `a\Cb` matches `aCb` and not `axb`, and `(?<=\C)X` compiles
  where libpcre2 gives error 136. In the 32-bit library `\C`
  compiles as upstream's does, `.` with DOTALL: a UTF-32 unit is a whole
  character, so it cannot leave a match inside one. A caller's
  `PCRE2_NEVER_BACKSLASH_C` keeps error 183. Outside UTF mode `\C` is
  unchanged: one code unit. `pcre2_config(PCRE2_CONFIG_NEVER_BACKSLASH_C)`
  still answers 0, since `\C` is available outside UTF mode.
- **Why:** `\C` is the only item that leaves a match inside a character.
  Without it, a match position inside a character is reachable only when
  the caller breaks the promise `PCRE2_NO_UTF_CHECK` makes: a valid
  subject and a start offset on a character boundary (pcre2api,
  "PCRE2_NO_UTF_CHECK"; `check_subject` checks both when the option is
  not given, design 5.3 rule 6). The backtracking JIT's theorems take
  that promise as their premise, so its native code needs no peek past
  `.` to agree with the interpreter. Perl removed `\C` in 5.24.
- **Affected consumers:** a user pattern with `\C` that these consumers
  compiled in UTF mode is now error 185 (8 and 16 bits). Checked in their
  sources (2026-11-02):
  - guarded, unchanged: PHP (it sets `PCRE2_NEVER_BACKSLASH_C` with the
    `/u` modifier, the only place it sets `PCRE2_UTF`), so it gets error
    183 as before; grep is known to set `PCRE2_NEVER_BACKSLASH_C`, but
    its current source was not checked;
  - exposed: glib (GRegex compiles in UTF mode by default and does not
    set `PCRE2_NEVER_BACKSLASH_C`: its test `/regex/new-fail/70` gets
    error 136 for `(?<=\C)X` from libpcre2 and 185 from cg-pcre2, listed in
    tests/consumers/glib/expected-failures.txt), Qt (qtbase
    `src/corelib/text/qregularexpression.cpp:910` adds `PCRE2_UTF` to
    every pattern, compiled with `pcre2_compile_16`, and the file never sets `PCRE2_NEVER_BACKSLASH_C`) and MariaDB
    (server `sql/item_cmpfunc.cc:6322-6324`, `PCRE2_UTF | PCRE2_UCP` for
    every non-binary charset, no `PCRE2_NEVER_BACKSLASH_C` in the file).
    Qt and MariaDB compile patterns their users write
    (`QRegularExpression`, `REGEXP`). Their test suites have no `\C`
    (`tests/auto/corelib/text/qregularexpression/tst_qregularexpression.cpp`,
    `mysql-test/main/func_regexp_pcre.test`), so their consumer runs do
    not show the change;
  - 17 known families use `PCRE2_UTF` and 8 use
    `PCRE2_MATCH_INVALID_UTF`; the others were not checked one by one.
- **Detection:** compile `\C` with `PCRE2_UTF` (or
  `PCRE2_MATCH_INVALID_UTF`) and check for error 185; grep consumer
  patterns for `\C` used with UTF. Tests:
  `compile_core::backslash_c_is_refused_in_utf_mode`; the testinput22
  blocks in tests/upstream/deviations.txt; the differential fuzzer's
  `utf_anybyte_refused`, `utf_anybyte_literal` and
  `utf_anybyte_literal_lookbehind`.
- **Patch recipe:** none needed for the guarded consumers. A pattern that
  needs a single code unit in UTF mode has no supported form; such a
  consumer would compile it without `PCRE2_UTF`.

### ABI-032: at 32 bits, a DFA single-character repeat never takes 0xffffffff as its character

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** match
- **Surface:** `pcre2_dfa_match_32` on a repeated single character (`*`,
  `?`, `*?`, and `+` or `{n,m}` past the first) or a repeated negated one
  (`[^R]*`, `[^R]+`) that is not caseless, where the subject holds the
  unit `0xffffffff`: outside UTF mode, or in UTF mode with
  `PCRE2_NO_UTF_CHECK`.
- **libpcre2 10.49:** the DFA's repeat cases compare a subject character
  with the item's character and with its other case, which is `NOTACHAR`
  (`0xffffffff`, `pcre2_internal.h`) when the item is not caseless
  (`pcre2_dfa_match.c`), so the unit `0xffffffff` counts as the
  character: `R*`, `R?`, `R*?` and `\x{100}*` match `\x{ffffffff}` at
  0..1, `\x{0}+` with `PCRE2_NO_START_OPTIMIZE` matches it, `[^R]*`
  matches it at 0..0 and `[^R]+` does not match it. `pcre2_match_32`
  gives 0..0, 0..0, no match, 0..1 and 0..1. Plain
  `R`, caseless letters, classes, `.`, `\x{ffffffff}*` and the unit
  `0xfffffffe` are not affected. The 32-bit differential fuzzer found
  it.
- **cg-pcre2:** the DFA matches `0xffffffff` only where the item says so, as
  its `pcre2_match` and libpcre2's interpreter do.
- **Why:** an upstream bug, not behaviour anyone can rely on: `NOTACHAR`
  is a sentinel, not the other case of any character (`pcre2pattern`,
  "Repetition").
- **Affected consumers:** none known: the unit only occurs in 32-bit
  subjects that are not valid UTF-32, through the DFA matcher.
- **Detection:** `crates/cg-pcre2/tests/dfa_wide.rs`
  (`dfa_repeat_never_takes_notachar_as_the_character`); the differential
  fuzzer's class `upstream_dfa_notachar_repeat`,
  which holds only where libpcre2's DFA, run again with each
  `0xffffffff` subject unit made a stand-in (`0xfffffffe`, or the
  largest unit below it that the input does not hold), gives cg-pcre2's
  result, and never on a pattern that can tell the two apart.
  With libpcre2, `R*` compiled at 32 bits matching `\x{ffffffff}` at 0..1
  through `pcre2_dfa_match_32`.
- **Patch recipe:** none needed: a consumer gets the interpreter's
  result.

### ABI-033: at 32 bits, a verb name keeps its units at or above 0x80000000 as written

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** compile
- **Surface:** `pcre2_get_mark_32` after a verb whose name holds a
  pattern unit at or above `0x80000000`: `(*MARK:...)`, `(*:...)` and
  `(*THEN:...)` were checked; `(*PRUNE:...)` and `(*SKIP:...)` names are
  copied the same way.
- **libpcre2 10.49:** the 32-bit compiler escapes a parsed literal at or
  above `META_END` (`0x80000000`) with `META_BIGVALUE` (`0x80050000`,
  `pcre2_compile.c`) and copies a verb's name from the parsed pattern with
  those escapes, so the name gains one unit before each such unit and its
  length counts them: `(*:\x{80000044})` gives the mark
  `80050000 80000044` (length 2), and `(*:\x{80000000}x\x{ffffffff})`
  gives `80050000 80000000 78 80050000 ffffffff` (length 5).
  `(*:\x{7fffffff})` gives `7fffffff`. The 32-bit differential fuzzer
  found it.
- **cg-pcre2:** the mark is the name as written (`80000044`, length 1).
- **Why:** an upstream bug: the escape is internal to the parsed pattern
  and is not part of the name (`pcre2pattern`, "Verbs that act
  immediately").
- **Affected consumers:** none known: such units are not characters, and
  few consumers link libpcre2-32.
- **Detection:** `crates/cg-pcre2/tests/regex_wide.rs`
  (`verb_names_keep_units_above_0x80000000`); the differential fuzzer's
  class `upstream_verb_name_bigvalue`. With libpcre2,
  `(*:\x{80000044})` at 32 bits giving a 2-unit mark.
- **Patch recipe:** none needed: a consumer that read the name back gets
  what it wrote.

### ABI-034: a lookbehind's compile error offset is the offset, with nothing above it

- **Status:** active
- **Since:** cg-pcre2 0.1.0 (found by fuzz-diff)
- **Area:** compile
- **Surface:** the error offset `pcre2_compile` returns for error 135
  ("lookbehind is too complicated") at a lookbehind that a recursion or
  subroutine call in a lookbehind makes upstream measure a second time,
  with a 64-bit `PCRE2_SIZE`.
- **libpcre2 10.49:** a lookbehind's offset is two parsed-pattern words,
  high then low (`PUTOFFSET`, `pcre2_compile.h`). Once
  `set_lookbehind_lengths` (`pcre2_compile.c`) has measured a lookbehind
  it stores the minimum length in the word after the lookbehind's code,
  the offset's high word: `LOOKBEHIND_MAX` (`0xffff`) for a fixed-length
  lookbehind, the minimum for a variable one. A call measures the called
  group's lookbehinds again, and that pass reads the offset back with
  the length in its high 32 bits; an error there reports it.
  `(?|()|())(?<=a((*positive_lookbehind:-2))` followed by nine
  `((?-2)(?-2))` and `a)`, under `PCRE2_EXTENDED`, fails with 135 at
  offset `0xffff00000021`; with `(?<=xy?)` as the inner lookbehind the
  offset is `0x10000000f`. pcre2test prints the offset cast to `int`
  (33) and then reads the pattern at the full offset. The 8-bit
  differential fuzzer found it.
- **cg-pcre2:** the offset is the inner lookbehind's: 33, three before the
  colon of `(*positive_lookbehind:`.
- **Why:** an upstream bug: the offset of an error is where it occurred
  in the pattern (`pcre2api`, "Compiling a pattern"), and the high word
  is a length libpcre2 keeps for its own compile phase.
- **Affected consumers:** none known: the error needs 2000 lookbehind
  branches measured, through calls in a pattern with a `(?|` group.
- **Detection:** `crates/cg-pcre2-syntax/tests/ir_lookbehind.rs`
  (`too_complicated`); the differential fuzzer's
  class `upstream_lookbehind_offset_high_word`, which takes only
  `0xffff` above cg-pcre2's offset. With libpcre2, the pattern above giving
  an offset above `0xffffffff`.
- **Patch recipe:** none needed: a consumer gets an offset inside the
  pattern.

### ABI-035: cg-pcre2 exports a serialize decoder that takes the stream's length

- **Status:** active (renamed 2026-11-14: the decoder took the
  repository's name, with no alias kept for its earlier name)
- **Since:** cg-pcre2 0.1.0
- **Area:** serialize, symbols, header
- **Surface:** `cg_pcre2_serialize_decode_n_8` in `libpcre2-8.so.0`, `_16`
  and `_32` in `libpcre2-16.so.0` and `libpcre2-32.so.0` (version node
  `CG_PCRE2_0`); its declarations and the generic name
  `cg_pcre2_serialize_decode_n` in the `cg-pcre2 additions` block of `pcre2.h`
- **libpcre2 10.49:** has no such symbol. `pcre2_serialize_decode` takes
  no length and reads as many bytes as the stream's header says; its
  manual says a stream is to come from `pcre2_serialize_encode`, and a
  forged one is the caller's risk.
- **cg-pcre2:** `int32_t cg_pcre2_serialize_decode_n(pcre2_code **codes,
  int32_t number_of_codes, const uint8_t *bytes, PCRE2_SIZE length,
  pcre2_general_context *gcontext)` is `pcre2_serialize_decode` over the
  `length` bytes at `bytes`, and reads nothing else. A buffer shorter
  than a stream header, or a header declaring more than `length` bytes,
  is `PCRE2_ERROR_BADSERIALIZEDDATA`; a `length` above `PTRDIFF_MAX` is
  `PCRE2_ERROR_BADDATA` (after the NULL and count checks, which are
  `pcre2_serialize_decode`'s). Bytes after the declared length are
  ignored. Every other result is `pcre2_serialize_decode`'s.
  `pcre2_serialize_decode` itself is unchanged.
- **Why:** `SECURITY.md` lists serialized code as attacker-chosen input,
  and without a length no decoder can stay inside a buffer whose header
  lies (theorem CR9, item 5; T8 item 7). The function is in cg-pcre2's
  own namespace, as ABI-015's are, so no upstream name changes.
- **Affected consumers:** none known: a new name in cg-pcre2's own version
  node; nothing that links against libpcre2 references it.
- **Detection:** `nm -D libpcre2-8.so.0 | grep cg_pcre2_serialize_decode_n`;
  `#ifdef cg_pcre2_serialize_decode_n` (`tests/abi/serialize.c`).
- **Patch recipe:** none needed. A consumer that decodes streams from
  outside the process may call `cg_pcre2_serialize_decode_n` under
  `#ifdef cg_pcre2_serialize_decode_n`, passing the buffer's length.

### ABI-036: a backtracking verb in a recursion fails only the call it ran in

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** match
- **Surface:** `pcre2_match` (the interpreter) on a pattern whose group
  calls itself (`(?R)`, `(?0)`, `(?n)` inside group n, or a named call
  such as `(?&g)` inside group g) with `(*PRUNE)`, `(*SKIP)` or
  `(*COMMIT)`, named or not, inside that group
- **libpcre2 10.49:** the interpreter scopes these verbs inside a
  recursion by the recursion's group number, not by the call they ran in.
  In `pcre2_match.c`, `OP_RECURSE`, a verb returning through a recursion's
  frame is taken to have happened within that recursion when
  `mb->verb_current_recurse` (the verb's `Fcurrent_recurse`) equals the
  recursion's group number. Every nested call of a group that calls
  itself has the same number, so a verb that runs in call L after call
  L+1 has returned is caught by call L+1's frame, which fails in place of
  call L. `a(?0)(*PRUNE)m|a+` and `(?<g>a(?&g)(*PRUNE)m|a+)` on
  `aaaaaa` are 5..6, `a(?0)(*COMMIT)m|a+` and `a(?0)(*SKIP)m|a+` on
  `aaa` are no match. Its JIT gives 1..6, 1..6, 0..3 and 0..3, and the
  interpreter does too when the nested calls go through
  two identical groups with distinct numbers
  (`a(?1)(*PRUNE)m|a+(?(DEFINE)(a(?2)(*PRUNE)m|a+)(a(?1)(*PRUNE)m|a+))`).
- **cg-pcre2:** the verb fails the call it ran in, as `pcre2pattern`
  ("Backtracking verbs in subroutines") says: "(*COMMIT), (*SKIP), and
  (*PRUNE) cause the subroutine match to fail". It answers as libpcre2's
  JIT: 1..6, 1..6, 0..3 and 0..3 above.
- **Why:** upstream bug (found by fuzz-diff,
  `a(?0)(*:n)(*PRUNE:m)(*SKIP:m)m|a+` on `aaaaaa`: 5..6 upstream, 1..6
  in cg-pcre2). libpcre2's own JIT and documentation agree with
  cg-pcre2, and the interpreter's answer changes with how the groups are
  numbered, not with what the pattern means. The same scoping can also
  make the interpreter answer in far fewer match calls: a palindrome
  pattern with `(*PRUNE)` in its self-calling group needs a match limit
  of 1,861 in libpcre2's interpreter, 159,381,867 in its JIT
  and 201,312,504 in cg-pcre2, and all three answer no match, so under
  the default limit libpcre2's interpreter answers where its JIT and
  cg-pcre2 stop at the limit.
- **Affected consumers:** none known. Who could notice: a program whose
  matches run through libpcre2's interpreter on patterns its users
  write, where a group that calls itself holds `(*PRUNE)`, `(*SKIP)` or
  `(*COMMIT)`: one that does not JIT-compile, one that passes
  `PCRE2_NO_JIT` (glib, modsecurity), or one whose `pcre2_jit_compile`
  failed (nginx logs and ignores that), or one that passes the
  match-time `PCRE2_ANCHORED` to `pcre2_match`, which then runs the
  interpreter even on JIT-compiled code. Its match then differs from
  libpcre2's interpreter's. A program whose matches run through
  libpcre2's JIT, such as grep -P and php with `pcre.jit` on, already
  gets this answer from libpcre2.
- **Detection:** `crates/cg-pcre2/tests/vm_verbs.rs`
  (`verbs_in_a_self_recursion_fail_only_their_own_call`); `pcre2test` on
  10.49 with and without `/jit` on the patterns above; the differential
  fuzzer runs upstream's JIT on the pattern compiled afresh where the two
  `pcre2_match` results differ and the pattern has that form
  (`upstream_recurse_verb_scope`), and where
  cg-pcre2 hits the match limit at twice the default limits while
  libpcre2's interpreter answers, upstream's JIT at the default limits,
  which must hit the match limit too (`upstream_recurse_verb_limit`).
  `pcre2_match` takes the JIT only for match options inside
  `PUBLIC_JIT_MATCH_OPTIONS` (`pcre2_match.c`), which leaves out
  `PCRE2_ANCHORED`, and `pcre2_jit_match` ignores the match-time
  `PCRE2_ANCHORED`, so libpcre2's JIT never answers a match-time
  anchored match. For an input with the match-time option the
  witness is its JIT on the pattern compiled with the compile-time
  `PCRE2_ANCHORED` and matched without the match-time one, the same
  anchoring rule (`pcre2api`). On 10.49, `a(?0)(*PRUNE)m|a+` on
  `aaaaaa` from offset 1, `(?:a(?R)(*PRUNE)x)?` on `aab` and
  `a(?0)(*COMMIT)m|a+` on `aaa` are no match through `pcre2_match` with
  the match-time `PCRE2_ANCHORED`, JIT-compiled or not, and through the
  interpreter with the compile-time option; its JIT on the code compiled
  with `PCRE2_ANCHORED` gives 1..6, 0..0 and 0..3, as cg-pcre2 does.
- **Patch recipe:** none needed: cg-pcre2 returns what libpcre2's JIT and
  documentation give; a consumer that relied on the interpreter's answer
  gets the JIT's answer from libpcre2 as well whenever it JIT-compiles
  and does not pass the match-time `PCRE2_ANCHORED`.

### ABI-037: a free function leaves a pointer without its kind's magic word alone

- **Status:** active
- **Since:** cg-pcre2 0.1.0 (`pcre2_maketables_free` added separately;
  for the four payload frees, a verified postcondition added later)
- **Area:** compile, match, serialize, jit
- **Surface:** the frees that take a block behind a header by its payload
  pointer: `pcre2_substring_free`, `pcre2_substring_list_free`,
  `pcre2_converted_pattern_free`, `pcre2_serialize_free`; the object
  frees: `pcre2_code_free`, `pcre2_match_data_free`,
  `pcre2_general_context_free`, `pcre2_compile_context_free`,
  `pcre2_match_context_free`, `pcre2_convert_context_free`,
  `pcre2_jit_stack_free`; and `pcre2_maketables_free`, whose tables carry
  no header, for its general context argument
- **libpcre2 10.49:** a non-NULL argument is trusted: the payload frees
  take the `pcre2_memctl` just before the pointer and call its `free`
  (pcre2_substring.c:238-245 and :452-459, pcre2_convert.c:1253-1260,
  pcre2_serialize.c:286-293), the object frees read the object's own
  `memctl`, and `pcre2_maketables_free` calls a non-NULL general
  context's `memctl.free` on the tables (pcre2_maketables.c:167-174). A
  foreign pointer, one of another width or kind, or one already freed is
  undefined behaviour: a call through whatever the bytes hold, or a
  double free, which glibc usually aborts on.
- **cg-pcre2:** each block and object carries a magic word naming its kind
  and width (design 5.3), overwritten before the block is freed. A
  free whose argument lacks its kind's word returns without freeing or
  calling any allocator; the block is not reused. For the four payload
  frees this is `substring::free_block`'s postcondition: it frees exactly
  when the pointer is non-NULL and its header holds the kind's word.
  cg-pcre2 still reads the word, so for an already freed block that read is
  of freed memory, which AddressSanitizer reports. NULL does nothing, as
  upstream. For `pcre2_maketables_free` the word checked is the general
  context's: given a non-NULL context without it, the tables are not
  freed and no allocator is called (`tables::free_tables_in`, which stops
  at `context::memctl_of_in`'s `ERROR_BADMAGIC`). As upstream, a NULL
  context frees the tables with libc `free`, and NULL tables still reach
  the allocator's `free`. Every call with defined behaviour upstream is
  unchanged.
- **Why:** design 5.3: undefined behaviour in the C API is refused rather
  than reproduced (a NULL or foreign object is ignored by the free
  functions), as ABI-016 does for `regfree`.
- **Affected consumers:** none known: consumers free only what they were
  handed, once.
- **Detection:** `tests/abi/convert.c` (frees of NULL and foreign
  pointers ignored), `tests/abi/wide/mixed.c` (another width's code and
  match data frees ignored), `tests/abi/maketables.c` (section 4, a
  foreign general context), `convert::tests::free_ignores_foreign_pointers`,
  `tables::tests::foreign_general_context`;
  a consumer would only notice when it passes a pointer upstream would
  crash on.
- **Patch recipe:** none needed: only calls that are undefined upstream
  behave differently.

### ABI-038: a match within a floor step of the heap limit can end with PCRE2_ERROR_HEAPLIMIT early

- **Status:** active (changed 2026-11-17: the refusal was
  `PCRE2_ERROR_NOMEMORY`, and is `PCRE2_ERROR_HEAPLIMIT`)
- **Since:** cg-pcre2 0.1.0
- **Area:** match, limits
- **Surface:** `pcre2_match` (all three widths) with a `heap_limit`
  (`pcre2_set_heap_limit`, `(*LIMIT_HEAP=n)`); the return code
  `PCRE2_ERROR_HEAPLIMIT`
- **libpcre2 10.49:** one frames vector holds the backtracking state. It
  doubles, grows only to `heap_limit` when doubling would pass it, and
  `pcre2_match` returns `PCRE2_ERROR_HEAPLIMIT` when not even one more
  frame fits (`pcre2_match.c`, frames vector growth).
- **cg-pcre2:** the VM's backtracking state is split across four vectors
  (the frame stack, the undo trail, the ext stack and the innermost
  recursions). Each grows within what `heap_limit` leaves, counted by the
  bytes in use, and every growth adds at least an eighth of the vector's
  capacity (at least one element), so a vector is reallocated a
  logarithmic number of times (theorem HL4). A growth needs room for the
  elements it adds and for at least a floor step past the vector's
  capacity. When the limit leaves less than that, the memo table and the
  class runs give way first; only if it still leaves less is the growth
  refused, and the match returns `PCRE2_ERROR_HEAPLIMIT`. So a refusal
  never depends on those tables. A match whose memory in use is within
  that floor step of the limit (at most about a ninth of it) can end
  with `PCRE2_ERROR_HEAPLIMIT` up to one floor step before upstream
  would report it or go on; there is no final growth into the room that
  is left. Example: `^(?:z|` + `(?>a` x 200 + `\K` x 54 + `\K)` x 200 +
  `)(*FAIL)` against 200 `a`s with a heap limit of 8 KiB returns
  `PCRE2_ERROR_HEAPLIMIT`, as libpcre2 10.49 does (its frames are
  larger; no match from 32 KiB); earlier cg-pcre2 builds returned no match
  (`PCRE2_ERROR_NOMATCH`). The default heap limit (20,000,000 KiB;
  128 MiB in the hardened profile) is unaffected unless a match uses
  within about a ninth of it. An allocation failure is still
  `PCRE2_ERROR_NOMEMORY`.
- **Why:** upstream's one vector has a capacity and a length limit that
  are the same thing; the port's four vectors each have a capacity, so
  without the floor step room freed an element at a time in one vector
  made another reallocate an element at a time (quadratic copying in
  `heap_limit`, found in review). VS8 states the early refusal: a
  `PCRE2_ERROR_HEAPLIMIT` has the memory in use within a ninth of the
  limit, or past it (HL4, VS8's `heap_reached`).
- **Affected consumers:** rspamd is the one known consumer that calls
  `pcre2_set_heap_limit`; a match near its limit can report
  `PCRE2_ERROR_HEAPLIMIT` slightly before libpcre2 would.
- **Detection:** a heap limit set close to what a match needs;
  `matching::tests::trail_growth_near_the_heap_limit_takes_floor_steps`
  (cg-pcre2-capi), `tests/vm_core.rs`'s `smallest_limits_are_pinned`;
  that the tables give way before a refusal:
  `vm::assert::tests::a_full_trail_growth_after_a_simple_lookahead_lets_the_tables_give_way`
  and `vm::exec::tests::a_partly_filled_innermost_growth_lets_the_tables_give_way`.
- **Patch recipe:** none needed: the code is upstream's for the same
  condition, reached up to a ninth of the limit early.

### ABI-039: a caseless 0xff first or last code unit matches its locale's other case

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** compile, match
- **Surface:** `pcre2_compile` (all three widths) outside UTF and UCP,
  with character tables from `pcre2_maketables` in which `0xff` has
  another case (`pcre2_set_character_tables`); `pcre2_match`,
  `pcre2_dfa_match` and `pcre2_jit_match` on such a pattern
- **libpcre2 10.49:** the first and last code unit tests in
  `pcre2_compile.c` look a caseless unit up in `fcc` only below 255
  (`firstcu < 255`, `reqcu < 255`), so a caseless `0xff` first or last
  code unit never gets `PCRE2_FIRSTCASELESS` or `PCRE2_LASTCASELESS`.
  The interpreter's and the DFA's start-of-match and required-unit checks
  then look only for `0xff`, and a subject that holds only its other
  case does not match. Example: under en_IE@euro (ISO 8859-15), where
  `fcc[0xff]` is `0xbe` (Ÿ), `(?i)^\xff+$` against `\xbe` gives
  `PCRE2_ERROR_NOMATCH`; its JIT matches (except for `(?i)a+\xff`).
  It is an open upstream issue.
- **cg-pcre2:** every caseless unit below 256 is looked up in `fcc`, so
  a caseless `0xff` first or last code unit keeps its caseless flag
  when the tables give it another case, and `(?i)^\xff+$` matches
  `\xbe`. Every call agrees, the first one on a code object included.
  Earlier builds of the port copied upstream's test, but its required-unit
  check is dropped after a pattern's first calls (design 9), so the
  answer depended on how many calls had been made and, through
  `pcre2_compile`'s cache of identical compiles, on calls made on
  another code object.
- **Why:** caseless matching of `0xff` follows the tables as it does for
  every other unit; reproducing upstream's answer would have meant
  keeping the gate as the one place that ignores the tables.
- **Affected consumers:** R, git (and gitaly's), grep, php and semgrep
  build tables with `pcre2_maketables`. They see the difference only
  when run under a single-byte locale where `0xff` has another case (ISO
  8859-5 and ISO 8859-15 among them), with a non-UTF caseless pattern
  whose first or last code unit is `0xff`, and then they get the match
  the tables call for.
- **Detection:** `tests/compile_tables.rs`'s
  `caseless_ff_has_its_locale_other_case` (cg-pcre2); a caseless pattern
  whose first or last code unit is `0xff`, compiled with such tables and
  matched against the other case.
- **Patch recipe:** none needed: the answer is the one caseless
  matching gives every other unit under the same tables, and upstream's
  JIT already gives it.

### ABI-040: in UTF mode without UCP, a character type follows the tables for 128-255 on every path

- **Status:** active
- **Since:** cg-pcre2 0.1.0; the 16- and 32-bit libraries recorded later
- **Area:** compile, match
- **Surface:** `pcre2_compile` in the 8-, 16- and 32-bit libraries with
  `PCRE2_UTF` and without `PCRE2_UCP`, with character tables from
  `pcre2_maketables` in which a character from 128 to 255 is a word
  character, a digit or a space (`pcre2_set_character_tables`); `\w`,
  `\W`, `\d`, `\D`, `\s` and `\S`; `pcre2_match`, `pcre2_dfa_match` and,
  in the 8-bit library only, `pcre2_pattern_info(PCRE2_INFO_FIRSTBITMAP)`
- **libpcre2 10.49:** decides such a character three ways in UTF-8, two
  in UTF-16 and UTF-32.
  - A single `\w` or `\W`, and a repeat's optional part, test the
    character against `ctypes` (`fc < 256`).
  - A repeat's minimum (`pcre2_match.c`, the `Lmin` loop of
    `OP_WORDCHAR` and `OP_NOT_WORDCHAR`, and the same for digits and
    spaces) tests the code unit (`cc < 128`) at every width: the lead
    byte in UTF-8, the character itself in UTF-16 and UTF-32. So every
    such character is `\W` there and never `\w`.
  - In UTF-8 only, the start bitmap (`pcre2_study.c` `set_type_bits`)
    adds the lead bytes of the characters 128-255 in the first `cbits`
    map, the space map, whatever the type, so `\w`'s bitmap leaves out a
    word character there, and `pcre2_dfa_match`'s start-up scan uses that
    bitmap too. At 16 and 32 bits the bitmap follows the type's own map,
    as cg-pcre2's does.
  - At 16 and 32 bits its `pcre2_dfa_match` and its JIT test the tables,
    so there only its `pcre2_match` differs from them. In UTF-8 its
    `pcre2_dfa_match` misses `\w` on `Ä` with start-up optimizations on,
    through the bitmap.
  - Under en_US (ISO 8859-1), where U+00C4 (Ä) is a word character, on
    the subject `Ä`: `^\W$` gives no match but `^\W+$` matches, and its
    DFA gives no match for both. `\w` and `^\w$` give no match, but match
    with `PCRE2_NO_START_OPTIMIZE`. The first reproducer (`\W+...` under
    `PARTIAL_HARD`) is a partial match there for that reason. It is an
    open upstream issue.
  - At 16 and 32 bits, under the same tables with U+00E9 (é) a word
    character too: `^\w$` and `^\w*$` on `Ä` and `^\w+$` on `AÄ` match, but
    `^\w+$` on `Ä`, `é` or `ÄA`, `^\w{2}$` on `ÄÄ`, `^\w+\b` on `Ä ` and
    `^\w+\s?$` on `Ä` give no match from `pcre2_match`, with start-up
    optimizations on or off. `^\W+$` on `Ä` and `^\W{2}$` on `ÄÄ` give no
    match, and match with `PCRE2_NO_START_OPTIMIZE`. Its DFA and JIT
    match every `\w` row and no `\W` row.
- **cg-pcre2:** tests the character against the tables on every path:
  under those tables `\w`, `\w+`, `^\w$` and `^\w+$` match `Ä` and every
  `\W` form does not, from `pcre2_match` and `pcre2_dfa_match`, with
  start-up optimizations on or off, and at 16 and 32 bits from
  `pcre2_jit_match` too, giving upstream's DFA's and JIT's answer. The
  8-bit start bitmap adds the lead bytes of the type's own characters
  128-255, so `PCRE2_INFO_FIRSTBITMAP` differs from upstream's where the
  type's map and the space map differ there. Earlier builds of the port
  copied upstream's bitmap, and its `pcre2_dfa_match` missed `\w` on `Ä`
  while its `pcre2_match` matched. With the default tables no character
  from 128 to 255 is of any type, so nothing changes.
- **Why:** upstream's three answers for one character under one table
  block are bugs, not a rule (pcre2pattern allows locale-specific
  matching to change the types for 128-255, but not per path).
  cg-pcre2 gives the answer the tables give. Reproducing upstream would
  make a result depend on the repeat's structure and the start-up
  optimizations.
- **Affected consumers:** R, git (and gitaly's), grep, php and semgrep
  build tables with `pcre2_maketables`. They see the difference only
  under a single-byte locale with UTF patterns and no UCP, on a subject
  character from 128 to 255 that the locale makes a word character,
  digit or space. All six are 8-bit. No 16- or 32-bit consumer (Qt, fish
  and rizin) sets character tables, so the 16- and 32-bit rows affect
  none today.
- **Detection:** `tests/abi/utf_locale_types.c` (8-bit) and
  `tests/abi/wide/utf_locale_types.c` (16 and 32 bits, whose rows pass
  against libpcre2 10.49 too under `-DUPSTREAM`, with its `pcre2_match`
  answers, and whose two `PCRE2_INFO_FIRSTBITMAP` checks hold that the
  wide start bitmap sets U+00C4's bit for `\w+` and clears it for `\W+`
  in both libraries); `pcre2test` with `#loadtables` of such a block,
  `/\w/utf` on `\x{c4}`, or `-16`/`-32` with `/^\w+$/utf` on `\x{c4}`.
- **Patch recipe:** none needed in cg-pcre2. For a single character the
  answer is the one upstream's own single-character test gives, and in
  UTF-8 the one it gives with `PCRE2_NO_START_OPTIMIZE`. For a repeat's
  minimum `PCRE2_NO_START_OPTIMIZE` does not bring upstream's
  `pcre2_match` to it (`^\w+$` on `Ä` still gives no match, and `^\W+$`
  then matches); at 16 and 32 bits upstream's `pcre2_dfa_match` and JIT
  give cg-pcre2's answer. A caller that needs one answer from both
  libraries for such a repeat uses `PCRE2_UCP`, under which both decide
  128-255 by Unicode property, or writes the type as a class (`[\w]+`
  for `\w+`, which both test against the class's bits; the `[\w]`
  rows of both tests).

### ABI-041: under tables whose `lcc` and `fcc` disagree, a caseless character matches as upstream's matcher has it, start-of-match optimizations and auto-possessification aside

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** compile, match
- **Surface:** `pcre2_compile` (all three widths) outside UTF and UCP,
  with character tables (`pcre2_set_character_tables`) in which, for a
  character from 128 to 255, the characters sharing its `lcc` are not
  just it and its `fcc`: a case flip that is not its own inverse, or a
  hand-built block whose `lcc` and `fcc` disagree even where `fcc` is
  its own inverse; a caseless character there, or a positive class of
  it and its `fcc`; `pcre2_match`, `pcre2_dfa_match` and
  `pcre2_jit_match`
- **libpcre2 10.49:** el_GR (ISO 8859-7) makes such tables: `fcc` takes
  final sigma (`0xf2`) to capital sigma (`0xd3`), but `lcc` and `fcc`
  take capital sigma to small sigma (`0xf3`). A hand-built block can
  make them too, for example the C locale's with `fcc` pairing `0xc1`
  and `0xe1` and `lcc[0xc1] = 0xe2`, where `0xe2` has no `fcc` partner.
  Upstream's matchers then read a caseless character three ways.
  - Not repeated (`OP_CHARI`; also a caseless class of it alone, and a
    class of it and its `fcc`, which `compile_branch()` turns into
    `OP_CHARI`), `pcre2_match` and `pcre2_dfa_match` take every
    character with the same `lcc` (`pcre2_match.c` `OP_CHARI`,
    `pcre2_dfa_match.c` `OP_CHARI`). So `(?i)^\xf2$`, `(?i)^[\xf2]$` and
    `^[\xf2\xd3]$` do not match `\xd3`; under the hand-built block,
    `(?i)^\xe2$` matches `\xc1`.
  - Repeated (`OP_PLUSI` and the rest, including `{n}` as `OP_EXACTI`),
    they take the character and its `fcc`, so `(?i)^\xf2+$` and
    `(?i)^\xf2{2}$` match `\xd3`s, and under the hand-built block
    `(?i)^\xe2+$` does not match `\xc1`. `{1,n}` is `OP_CHARI` then
    `OP_UPTOI`: `(?i)^\xf2{1,3}$` matches `\xf2\xd3` but not `\xd3\xf2`.
  - The start-of-match and required code unit optimizations, and the
    start bitmap, read `fcc`. Where that leaves out a character the
    matcher takes, a match is lost: `(?i)(?=\xf2).` does not match
    `\xf2` (the asserted first code unit becomes `\xd3`, caseless, so
    the scan looks for `\xd3` and `\xf3`), and `^[\xd3\xf2]$` does not
    match `\xf2`. Under the hand-built block, `(?i)\xe2` does not find
    `\xc1` (the first code unit is `\xe2`, which has no `fcc` partner),
    nor `(?i)x\xe2` find `x\xc1` (the same as the required code unit).
    Each matches with `PCRE2_NO_START_OPTIMIZE`, in `pcre2_match` and
    `pcre2_dfa_match` alike.
  - Auto-possessification reads `fcc` as well: `get_chr_property_list()`
    (`pcre2_auto_possess.c`) lists `OP_CHARI` below 256 outside UTF and
    UCP as the character and `fcc[chr]`. Where the matcher takes a
    character that list leaves out, a repeat is made possessive that
    could have given back: under the hand-built block, `(?i)\xc1+\xe2`
    does not match `\xc1\xc1`, because `\xe2`'s list is `{0xe2}`,
    disjoint from `\xc1+`'s `{0xc1, 0xe1}`. It matches with
    `PCRE2_NO_AUTO_POSSESS`, which `PCRE2_NO_START_OPTIMIZE` does not
    imply. el_GR's block cannot show this: there every character's
    `lcc` partners lie inside its `fcc` pair.
  - Its JIT reads `fcc` for `OP_CHARI` too, so `pcre2_jit_match`
    matches `(?i)^\xf2$` against `\xd3`.
  - Caseless back references compare `lcc` on both sides, as before.
  The start-of-match and JIT answers are an open upstream issue.
- **cg-pcre2:** lowers such a character as upstream's matcher reads it
  (`ir::case::locale_char`): unrepeated, to its `lcc` partners;
  repeated, to its `fcc` partner, the first of `{1,n}` kept apart as the
  unrepeated character; a positive class of it and its `fcc`, to the
  unrepeated character when its `lcc` partners are not just that `fcc`.
  `pcre2_match`, its JIT and `pcre2_dfa_match` give upstream's answer
  with `PCRE2_NO_START_OPTIMIZE` and `PCRE2_NO_AUTO_POSSESS`. The
  start-of-match facts drop a first code unit, required code unit or
  start bitmap that names a character from 128 to 255 whose `lcc` class
  is not just it and its `fcc`, or whose `fcc` does not flip back to it,
  or that character's `fcc` (`driver::unsure_units`). So `(?i)(?=\xf2).`
  and `^[\xd3\xf2]$` match `\xf2`, and under the hand-built block
  `(?i)\xe2` and `(?i)x\xe2` find `\xc1` and `x\xc1`. Tables in which
  each of those characters' `lcc` class is its `fcc` pair, and its `fcc`
  flips back to it, keep every fact, as the default tables do.
  Auto-possessification reads the lowered partners, so it makes a repeat
  possessive only where that cannot change the answer, and
  `(?i)\xc1+\xe2` matches `\xc1\xc1` under the hand-built block. In
  earlier builds, `pcre2_match` gave those start-of-match answers only
  while a pattern ran on its fast tier, which has no start-of-match
  facts. Its full compile (on a subject over 256 units, or once the
  pattern has run long enough) and `pcre2_dfa_match` used the study's
  facts, which follow upstream's, and gave upstream's answer.
  `pcre2_pattern_info` reports upstream's first and last code units.
  Earlier builds of the port read `fcc` for every caseless character, so
  `(?i)^\xf2$` matched `\xd3`.
- **Why:** the answer is the one libpcre2's interpreter gives with the
  same tables; reproducing its start-of-match and auto-possessification
  answers would mean a pattern's characters failing to match what its
  own matcher takes.
- **Not changed:** an ASCII character keeps `fcc` throughout (the
  verified subset reads ASCII through it). No locale checked (C,
  ISO 8859-1, -5, -7, -9 and -15) makes an ASCII `fcc` that is not its
  own inverse, so only a hand-built block can tell. UTF and UCP modes
  keep `fcc` below 128 and the Unicode cases above.
- **Affected consumers:** R, git (and gitaly's), grep, php and semgrep
  build tables with `pcre2_maketables`. They see the difference only
  under a locale like el_GR, with a non-UTF caseless pattern that names
  final sigma (or another character whose `fcc` is not its own inverse),
  and then they get libpcre2's interpreter's answer. A caller that
  builds or patches its own block can also make `lcc` and `fcc`
  disagree.
- **Detection:** `tests/abi/maketables.c` section 6;
  `tests/compile_tables.rs`'s
  `one_way_case_flip_follows_upstreams_matcher`,
  `one_way_case_flip_through_the_dfa` and
  `lcc_and_fcc_disagreeing_follow_upstreams_matcher` (cg-pcre2).
- **Patch recipe:** none needed for `pcre2_match` without the JIT; a
  caller that relies on upstream's JIT, start-of-match or
  auto-possessification answers sees them only under such tables, and
  can pass `PCRE2_NO_START_OPTIMIZE | PCRE2_NO_AUTO_POSSESS` to
  upstream to get cg-pcre2's.

### ABI-042: in an unchecked UTF-16 subject, a lone high surrogate is one character

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** match
- **Surface:** `pcre2_match_16`, `pcre2_dfa_match_16` and
  `pcre2_jit_match_16` in UTF mode with `PCRE2_NO_UTF_CHECK`, on a
  subject that holds a high surrogate not followed by a low one. The
  option promises the subject is valid, and pcre2api leaves the result
  undefined when it is not ("PCRE2_NO_UTF_CHECK").
- **libpcre2 10.49:** its matchers read such a unit in several ways, and
  disagree with each other. With `PCRE2_UCP`, on the subject U+D800
  `A` (and `x` U+D800 `A` for `x\b`):

  | pattern | `pcre2_match` | `pcre2_dfa_match` | `pcre2_jit_match` |
  |---|---|---|---|
  | `^\w` | [0, 2] | [0, 2] | no match |
  | `^\W` | no match | no match | [0, 2] |
  | `^.` | [0, 1] | [0, 2] | [0, 2] |
  | `^..` | [0, 2] | no match | no match |
  | `^.$` | no match | [0, 2] | [0, 2] |
  | `^[^a]`, `^\X` | [0, 2] | [0, 2] | [0, 2] |
  | `x\b` | no match | no match | [0, 1] |

  The interpreter's decoding items (`GETCHARINC`) take the high
  surrogate and the next unit as one character, U+10041 here, whatever
  the next unit is, while its `.` (`ACROSSCHAR`) steps over the high
  surrogate alone. The DFA's `.` and the JIT's take the pair.
- **cg-pcre2:** an unchecked lone high surrogate is one unit long for
  every reader and every matcher (the 16-bit unchecked form in
  `cg-pcre2-syntax`, design 4.6; the DFA decodes through the same
  `CodeUnit::unchecked_char_at`, `dfa/chars.rs`, and the JIT entry
  points run the interpreter, ABI-008). On U+D800 `A`, from
  `pcre2_match`, `pcre2_dfa_match` and `pcre2_jit_match` alike:
  - `^\w` and `^.$` give no match;
  - `^\W`, `^.`, `^[^a]` and `^\X` give `[0, 1]`;
  - `^..` gives `[0, 2]`.
  - On `x` U+D800 `A`, `x\b` gives `[0, 1]`.
- **Why:** the input is one libpcre2 leaves undefined, and upstream's
  own readers disagree on it. cg-pcre2 gives every reader one answer
  for a lone high surrogate (design 5.3 rule 6). A lone low surrogate
  after another character keeps upstream's split between its matchers,
  which this entry does not change: the VM's `.` steps over it, and the
  DFA reads it as a character of its own (design 4.5, DFA widths).
  Pairing the surrogate with any next unit would
  mean changing the 16-bit unchecked form, which every reader shares,
  to reproduce an answer that upstream's `.`
  does not give either. `\C`, which upstream lets leave a match inside a
  surrogate pair (the first reproducer, `^\C\b`), is a compile error
  in UTF-16 mode (ABI-031). So only a subject that breaks the option's
  promise reaches this.
- **Affected consumers:** a 16-bit consumer that passes
  `PCRE2_NO_UTF_CHECK` with a subject that is not valid UTF-16. Qt is
  the known 16-bit consumer in UTF mode (ABI-031); whether it can pass
  such a subject unchecked was not checked in its source.
- **Detection:** `tests/abi/wide/unchecked_surrogate.c` (`pcre2_match`
  and `pcre2_dfa_match`), which passes against libpcre2 10.49 at 32 bits
  and fails 14 of its 16 checks at 16; a 16-bit UTF match with
  `PCRE2_NO_UTF_CHECK` on a subject with a lone high surrogate before a
  unit that is not a low surrogate.
- **Patch recipe:** none needed for a caller that keeps the option's
  promise. A caller that cannot should drop `PCRE2_NO_UTF_CHECK` and get
  the UTF-16 error code for the subject instead.

### ABI-043: an optional reference back into its group does not raise the minimum length

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** compile, match
- **Surface:** `pcre2_pattern_info(PCRE2_INFO_MINLENGTH)`, and every
  match that applies the bound (`pcre2_match`, `pcre2_dfa_match` and
  `pcre2_jit_match` without `PCRE2_NO_START_OPTIMIZE`, outside partial
  matching), at every width. The cause fixed here is a pattern with a
  backreference inside the group it names, repeated with a minimum of 0
  (`\1?`, `\1*`, `\1{0,n}`, lazy or not), in a branch other than the
  group's first. The entry covers any pattern whose libpcre2 bound
  is longer than cg-pcre2's and rules out a match that libpcre2's own
  matcher finds with `PCRE2_NO_START_OPTIMIZE`, whatever the form:
  there upstream's bound is shown too long by upstream itself, and
  cg-pcre2 finds the match. It also covers a different return code or
  mark where upstream's bound is longer than cg-pcre2's and longer than
  the subject from the start offset, so upstream gives no match without
  running and cg-pcre2 runs: `PCRE2_ERROR_RECURSELOOP` against no match,
  or no match with a mark against no match without one. There both
  bounds can be correct, since no match is ruled out, and cg-pcre2
  returns what upstream itself returns with `PCRE2_NO_START_OPTIMIZE`. A
  pattern whose cg-pcre2 bound is longer than upstream's is not covered:
  Two later fixes made those they found upstream's.
- **libpcre2 10.49:** `find_minlength()` in `pcre2_study.c` marks the
  branch `had_recurse` for such a reference whatever its repeat, and a
  marked branch does not lower its group's length. But the branch can
  match without the reference, so the bound can be longer than a match:
  `/cA|((e|\1?)|1)\W/`, `/(e|\1?)\W/` and `/(aa|\1?b)/` report 2 and
  match one character (`!`, `!`, `b`), and `/(?:aa(\W{0,2}a|\1{0,2})e)/`
  reports 4 and matches `aae`. The match is missed when the subject from
  the start is shorter than the bound, in code units, so
  `/cA|((e|\1?)|1)\W/utf` matches U+2028 at 8 bits (3 units) and not at
  16 or 32 (1 unit).
- **cg-pcre2:** marks the branch only for a reference repeated at least
  once (`study.rs`, `MinLength::backref_from`), so those patterns report
  1, 1, 1 and 3 and find the match at every width. Everything else is
  upstream's: the backreference cache, the mark for a required
  reference and for recursion (`(?1)?` was never marked). Over 275,000
  generated patterns with groups, alternations, backreferences and
  recursion, the bound changed for 91, none upward; 21 of the 91 had a
  subject shorter than upstream's bound that upstream's matcher matches
  with `PCRE2_NO_START_OPTIMIZE`. In the rest the group can match
  shorter than upstream's length too, but something else keeps the
  whole match long (a later `\1` that upstream's cache counts as 0, or
  a pattern that never matches), so cg-pcre2's bound is lower than
  upstream's and still correct: `/(a\W|\W{1,3}\1?){1,3}\1/` reports 1
  where upstream reports 2. So for other forms cg-pcre2's bound can be
  below upstream's where both are correct, and in no pattern checked is
  it above a match. Bounds above upstream's were there before this
  entry. The first of those fixes gave upstream's bound to the two
  forms it found (under `(?|`, a reference to a group whose repeat
  upstream compiles as copies, and a reference to an unlimited repeated
  capture that refers to itself, which upstream compiles as an S
  bracket); over 374,000 generated patterns that left 5 above upstream's
  and moved none above it. The repeat copies that upstream measures one
  by one gave the 5, and 3 patterns below upstream's that the first fix
  uncovered; the second measures the copies as upstream does (and a
  possessive repeat of an atomic group as the S bracket upstream
  compiles), which over the same patterns leaves none above upstream's,
  moves none away from it, and lowers the count below it from 76 to 57.
- **Why:** wrong results upstream: the minimum length is documented as a
  lower bound ("the minimum length of matching subject"), and here it
  rules out subjects that match. The fix follows ABI-020, ABI-026 and
  ABI-029's precedent of returning what the pattern matches.
- **Affected consumers:** none known; the form (an optional reference
  inside its own group, after another branch) is rare outside fuzzing.
- **Detection:** `pcre2test` `/I` prints a lower `Subject length lower
  bound` than libpcre2's; `crates/cg-pcre2/tests/analysis_study.rs`
  (`optional_self_reference_sets_the_minimum`) and
  `crates/cg-pcre2/tests/regex_wide.rs`
  (`optional_self_reference_matches_one_character`). Found by the
  `regex_wide` fuzz target's cross-width property, which no longer
  tolerates the difference (`fuzz/src/wide.rs`). The differential fuzzer reruns
  both libraries with `PCRE2_NO_START_OPTIMIZE` where upstream's bound is
  the longer, and counts the case only where that rerun gives cg-pcre2's
  match and upstream's bound is longer than the subject from where the
  match's attempt started (`pcre2_get_startchar`, which `\K` can leave
  before the match's start;
  `upstream_min_length_rerun`). Where cg-pcre2 instead runs and gives no
  match with a mark, or a match-time error such as
  `PCRE2_ERROR_RECURSELOOP` that is not a partial match, the case counts
  where that rerun gives the same result, mark included, and upstream's
  bound is longer than the subject from the start offset, so upstream
  ran no attempt. The class is keyed on the symptom, not on the form:
  each match it counts is an upstream bound that upstream's own matcher
  shows to be too long, and each error or mark it counts is a result
  that upstream's own matcher gives once no bound applies. Such a case
  does not show upstream's bound to be too long: both bounds may be
  correct, and cg-pcre2's lower one lets it run where upstream does not.
  It never counts a case where upstream's bound is the shorter (none is
  known since the second fix).
- **Patch recipe:** none needed: cg-pcre2 finds the matches upstream
  finds with `PCRE2_NO_START_OPTIMIZE`, and a consumer that reads
  `PCRE2_INFO_MINLENGTH` gets a bound that is still a lower bound.

### ABI-044: fork's handlers can hang a fork from a signal handler, deadlock a fork against another library's prepare handler, hang a child on their registration, or abort on a failed allocation

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** compile, match, jit
- **Surface:** `fork()` (and anything that runs `pthread_atfork`
  handlers) from a process in which another thread is inside the
  library. `posix_spawn`, `vfork` and `system` run no handlers and are
  not affected, nor is a process that forks while no other thread is
  inside the library (Apache's prefork MPM, PHP-FPM, Postfix).
- **libpcre2 10.49:** keeps no process-wide state and builds nothing
  lazily that threads share, so it registers no handlers and a child
  never inherits a half-done build or a held lock.
- **cg-pcre2:** the first use of the library registers
  `pthread_atfork` handlers (`crates/cg-pcre2-capi/src/fork.rs`). The
  prepare handler builds nothing. It takes every lock of each width
  whose side tables are built (each registry shard's write lock and the
  `cache`, `invalid` and `compiled` mutexes), and then closes the fork
  gate of the lazily built parts (`crates/cg-pcre2/src/lazy.rs`);
  the parent and child handlers open the gate and release the locks.
  Every lazily built part (a shared `Regex`'s native code and its tiers,
  the DFA, the prefilter, the class tables in `linear::class`, a width's
  side tables and the header check's key) is built outside its
  `OnceLock` and moved in through the gate, which the prepare handler
  closes only once no move is under way. So a child finds each part
  built or empty, and builds an empty one itself, and never waits on a
  build another thread was inside at the fork. Threads that find the
  same part empty at once each build it, and the first value in is
  kept: the cost of a duplicate build, where std's `OnceLock` made them
  wait for one.
  What remains:
  - A `fork()` from a signal handler that interrupts a thread of the
    same process inside a short registry or cache visit, or inside a
    lazy part's move, hangs the parent: the prepare handler waits on the
    lock that thread holds, or for its move, where libpcre2's fork
    returns. POSIX.1-2024 no longer lists `fork` as async-signal-safe,
    and glibc's manual marks it unsafe once atfork handlers are
    registered; such a program is already outside what fork promises.
  - Before it takes any lock, the prepare handler touches the
    thread-local that keeps the guards, so that a thread's first fork
    registers that thread-local's destructor (glibc's
    `__cxa_thread_atexit_impl`, which takes the loader's `dl_load_lock`)
    with none of cg-pcre2's locks held; taking it under them could
    deadlock against a `dlopen` whose constructor calls the library.
    That registration `calloc`s and glibc aborts the process if it
    fails: the one allocation failure that can abort a fork where
    libpcre2's would not, once per forking thread, before any lock.
    Otherwise the prepare handler allocates only fallibly
    (`try_reserve_exact`): the room for the held guards (one box per
    fork, and one vector of 16 guards per built width) is reserved
    before the locks it is for are taken. If the box's room cannot be
    reserved, the handler takes no lock (a child can then wait forever
    on a lock another thread held at the fork); if one width's vector
    cannot be, that width's locks are left unheld in the same way and
    the other widths' are held.
  - A width's first use can race a fork. If the prepare handler finds
    a width's side tables not built yet, it takes none of their locks.
    Another thread can then move the new tables in before the gate
    closes and take one of their locks, and the child inherits that lock
    held: its first call of that width waits forever. This can happen
    once per width per process, at the width's first use.
  - The handlers' registration itself is a std `Once`, run once per
    process by its first call: a child forked while another thread is
    inside it, and whose own first call of a width comes later, waits
    on it.
  - A thread that holds a lock another library's prepare handler takes
    deadlocks a fork if its lazy part's move finds that fork under way.
    The thread waits at the gate for the fork's parent handler, which
    runs only after `fork` returns. `fork` first runs the other
    library's prepare handler, after cg-pcre2's (that library registered
    its handlers earlier), and that handler waits for the thread's
    lock. A compile under such a lock does the same: it
    waits for a side-table lock the prepare handler holds. Any library
    whose prepare handler takes locks has this case.
- **Why:** the handlers keep a child from inheriting a lock or a build
  under way. Building outside the cell keeps the wait in the prepare
  handler to the moves, which take no lock and call no other code. The
  prepare handler builds no
  width's tables of its own, so a width a process never uses costs its
  forks nothing.
- **Affected consumers:** none known: prefork servers fork from a
  single-threaded parent, and most other forks `exec` at once.
- **Detection:** `fork.rs`'s test
  `a_child_forked_during_another_threads_lazy_build_does_not_hang` forks
  while another thread is inside a pattern's first DFA build, and the
  child's DFA match returns; before the gate the child hung on the
  `OnceLock`. The threaded phase of `tests/robustness/fork.c` saw 5
  hung children of 1,000 with the lock handlers alone, each on a lazy build
  (`vm::bt::bt_ask`'s cell).
- **Patch recipe:** none needed for a program that forks from one
  thread, or whose child calls `exec`, or that does not fork from a
  signal handler.

### ABI-045: dlclose leaves the library mapped while a thread-local destructor it registered is pending

- **Status:** active
- **Since:** cg-pcre2 0.1.0 (recorded)
- **Area:** symbols
- **Surface:** `dlclose` of `libpcre2-8.so.0`, `libpcre2-16.so.0` or
  `libpcre2-32.so.0`
- **libpcre2 10.49:** the last `dlclose` unmaps the library.
- **cg-pcre2:** a call that used a thread-local (compile, match and most
  others) registers a destructor for that thread. The Rust standard
  library registers it with glibc's `__cxa_thread_atexit_impl`, and
  glibc keeps the library mapped while a destructor it registered is
  pending. A thread runs its destructors when it exits, except the main
  thread, whose destructors run only at process exit (a main thread that
  calls `pthread_exit` while other threads go on does not run them). A
  `dlclose` that drops the last reference while one is pending succeeds
  and leaves the library mapped; a later `dlopen` returns the same
  mapping, with the code registry, caches and process-wide state as they
  were. Once none is pending, the next `dlclose` that drops the last
  reference unmaps it.
  So a library that only other threads used is unmapped by the first
  such `dlclose` after they exit, and one the main thread used stays
  mapped until the process exits. A `dlclose` before any such call
  unmaps it, as libpcre2's does.
- **Why:** the thread-locals hold per-thread caches (design 5.3,
  `code::local`). Unloading a library whose destructors may still run
  would run them from unmapped code; glibc keeps the library loaded to
  prevent that.
- **Affected consumers:** systemd `dlopen`s `libpcre2-8.so.0`
  and keeps it loaded. None known `dlclose` it to reclaim memory.
- **Detection:** `dlopen(..., RTLD_NOLOAD)` after the `dlclose` returns
  a handle. Its own `dlclose` may be the one that unmaps the library,
  so a second probe can find it gone. `tests/robustness/dlopen.c` probes
  after each cycle while holding the probe's handle, then again after
  closing it, and fails unless the counts are its library's. After a
  cycle in a new thread that has exited, cg-pcre2 is mapped 500 times of
  500 and unmapped by the probe's `dlclose` every time; libpcre2 is
  already unmapped. After a cycle on the main thread, cg-pcre2 is mapped
  500 times of 500, the probe's `dlclose` included; libpcre2 0 times.
  The test also fails if a `dlclose` before any use (`pcre2_config`
  only) leaves either library mapped, or if the 1,000 cycles crash or
  grow the process by more than 64 MiB.
- **Patch recipe:** none needed: the library's memory is reused by the
  next `dlopen`, and nothing grows across cycles.

### ABI-046: the library's own inner calls do not go through interposed pcre2 symbols

- **Status:** active
- **Since:** cg-pcre2 0.1.0 (recorded)
- **Area:** symbols
- **Surface:** every export that another export calls inside libpcre2,
  for example `pcre2_match_8` from `pcre2_substitute_8`, when a
  program or an `LD_PRELOAD` library defines the same symbol
- **libpcre2 10.49:** inner calls of exported functions go through the
  PLT, so a definition interposed in front of the library also sees
  them: a wrapper of `pcre2_match_8` counts one call per
  `pcre2_substitute_8` match.
- **cg-pcre2:** the exports are thin wrappers over Rust functions, which
  call each other directly. An interposed `pcre2_match_8` sees the
  caller's calls only, not `pcre2_substitute_8`'s. Calls into libc
  (`malloc`, `free`) still go through the PLT, so an interposed
  allocator sees cg-pcre2's allocations (ABI-006).
- **Why:** the C ABI is a layer over the Rust API (design 5), not a set
  of C functions that call each other.
- **Affected consumers:** none known interpose a pcre2 symbol.
- **Detection:** `tests/robustness/preload.c`, whose `LD_PRELOAD`
  library wraps `pcre2_match_8`. It writes the count of the wrapper's
  calls from `pcre2_substitute_8` to stderr, and fails unless the count
  is 1 with libpcre2 and 0 with cg-pcre2.
- **Patch recipe:** a wrapper that must see every match wraps
  `pcre2_substitute_8`, `pcre2_dfa_match_8` and `pcre2_jit_match_8` as
  well as `pcre2_match_8`.

### ABI-047: a program that reads or writes libpcre2's private structures breaks on cg-pcre2

- **Status:** active
- **Since:** cg-pcre2 0.1.0 (found later)
- **Area:** symbols
- **Surface:** the layout of `pcre2_real_code`, `pcre2_real_match_data`,
  `pcre2_real_compile_context`, `pcre2_real_match_context` and
  `pcre2_real_convert_context` (`pcre2_internal.h`, `pcre2_intmodedep.h`)
  at every width. No exported function, constant or symbol version is
  involved.
- **libpcre2 10.49:** the objects are opaque in `pcre2.h`, but their
  layout is the one in upstream's internal headers. A program compiled
  with those headers can read and write the fields directly. Upstream's
  own `pcre2test` does this, and so it works only on the libpcre2 it was
  built with.
- **cg-pcre2:** the objects have their own layout and size (design 3.3).
  A program that reaches into them at libpcre2's offsets reads the wrong
  fields, or past the end of the object, and its writes corrupt
  cg-pcre2's state. The next call that uses the object can then crash.
  Wolfi's prebuilt `pcre2test` (the `pcre2` package) segfaults in
  `pcre2_match` on any pattern, at 8, 16 and 32 bits. On every pattern
  and subject line, so on a plain `/abc/` too, it makes two of its
  writes before it matches:
  - `memcpy` of a whole compile or match context at libpcre2's
    `sizeof`;
  - `match_data->oveccount = ...`, with the default ovector count
    (`ovector=0`, or a count above the current block's, makes a new
    match data block instead).

  The others happen only under a modifier:
  - `memcpy` of a whole convert context (the convert modifiers);
  - context fields at libpcre2's offsets (a context modifier, through
    its modifier table);
  - `compiled_code->flags |= PCRE2_NL_SET` (an explicit newline
    modifier);
  - a free of `match_data->heapframes` through `match_data->memctl`
    (`find_limits`, and the malloc testing's `CLEAR_HEAP_FRAMES`).
- **Why:** opaque objects with cg-pcre2's own layout are what let the
  library be written in safe Rust and its contracts be proved (design
  3.3). Copying libpcre2's private layout would tie every object to C's
  struct order, `sizeof` and padding. Only programs that ignore the
  public header's opacity can tell the difference.
- **Affected consumers:** Wolfi's `pcre2` package, through its
  `pcre2test`. Its `pcre2grep` uses only the public API and works on
  cg-pcre2. `rspamd` and `repmgr-18-iamguarded-compat` depend on the
  `pcre2` package rather than on a library, and neither is known to run
  `pcre2test`. No other Wolfi consumer is known to include
  `pcre2_internal.h`. None of the 39 in `tests/consumers/`, and none of
  the 71 origins whose package tests were run, failed this way.
- **Detection:** `printf '/abc/\n    abc\n' | pcre2test -q` with Wolfi's
  `pcre2` and cg-pcre2's libraries installed exits 139. In a consumer's
  sources, look for `#include "pcre2_internal.h"`, `pcre2_real_code` or
  `pcre2_real_match_data`.
- **Patch recipe:** for `pcre2test`,
  `tests/upstream/patches/0001-pcre2test-public-api-only.patch` (with
  `tests/upstream/cg-pcre2-shim.h`). The conformance check builds and
  runs the patched `pcre2test`. The patch turns the compile and match
  contexts into shadow structures that the modifier table writes, and
  `P3_CC()`/`P3_MC()` copy a shadow into a library context with the
  `pcre2_set_*` setters before each call that takes one. It replaces
  the convert-context copy with `pcre2_convert_context_copy`, and the
  `oveccount` store with a fresh `pcre2_match_data_create`. It keeps
  `PCRE2_NL_SET` in the shim's own record of the pattern. Where libpcre2
  has no public function, the patch calls ABI-015's
  `cg_pcre2_pattern_flags`, `cg_pcre2_get_leftchar` and
  `cg_pcre2_get_rightchar`, which libpcre2 does not export. The patch
  drops what has no replacement, so the patched `pcre2test` differs
  from upstream's:
  - `find_limits` and `-malloc` no longer free the match data's heap
    frames (`CLEAR_HEAP_FRAMES` does nothing);
  - the matched-by and copied-subject checks are gone;
  - `/B` prints "bytecode not available" in place of the bytecode;
  - `-unittest` prints SKIP;
  - `\P`, `\p` and `\X` after `#forbid_utf` are no longer refused:
    upstream prints "\P, \p, and \X are not allowed after the
    #forbid_utf command" and skips the pattern, because it reads the
    private `PCRE2_HASBKPORX` flag; the patched tool runs it.

  A cg-pcre2 tools package can ship the patched `pcre2test` in place of
  Wolfi's `pcre2`, without those five features. For any other
  program, replace each field access with the public
  function that answers it: `pcre2_pattern_info`,
  `pcre2_get_ovector_pointer`, `pcre2_get_ovector_count`, the
  `pcre2_set_*` context setters and `pcre2_match_data_create` with the
  ovector count it needs. To copy a whole context, use
  `pcre2_compile_context_copy`, `pcre2_match_context_copy` or
  `pcre2_convert_context_copy`; the setters cannot rebuild a context
  the program did not fill itself, because the public API has no
  getters. ABI-015's accessors answer the few facts that
  have no public function.

### ABI-049: the compile recursion guard is asked once per group, not once in each compile pass

- **Status:** active
- **Since:** cg-pcre2 0.1.0 (the error walk and upstream's group
  counting in both added later)
- **Area:** compile
- **Surface:** the callback set by `pcre2_set_compile_recursion_guard`,
  at every width: how many times `pcre2_compile` calls it, and so the
  result for a guard whose answer depends on its earlier calls (one
  that counts them, or keeps a budget). A guard whose answer depends
  only on the depth it is given gets the same result from both
  libraries.
- **libpcre2 10.49:** compiles in two passes, a length pass and the
  real one, and calls the guard as `compile_regex()` starts in each:
  depth 0 for the pattern, then each group at its nesting depth, in
  pattern order. A pattern that compiles, or that fails in the real
  pass, has every call twice; one that fails in the length pass has
  the calls up to the error once. Recorded depths:
  `(a)((b))(c)` 0 1 1 2 1 0 1 1 2 1 (compiles);
  `(a)(?(1)a|b|c)` 0 1 1 0 1 1, then error 127;
  `(a)((b))\9(c)` 0 1 1 2, then error 115.
- **cg-pcre2:** compiles in one pass and calls the guard once per
  group, in the same order and with the same depths: the compiler
  (`compile::Compiler::check_guard`) for a pattern that compiles, and
  the driver's walk (`engine::guard_first`) before an error lowering
  finds that upstream finds in a compile pass. Recorded: `(a)((b))(c)` 0
  1 1 2 1; `(a)(?(1)a|b|c)` 0 1 1, then 127; `(a)((b))\9(c)` 0 1 1 2,
  then 115, as upstream. Both paths count groups as upstream compiles
  them: an unquantified negative lookahead whose body upstream's parser
  leaves empty (nothing, or only option settings that change no option:
  `(?!)`, `(?!(?#c))`, `(?i)(?!(?i))`, but not `(?!(?i))`) is no group,
  an atomic script run is two, and a `{0}` item's groups are asked
  about. So each sequence is libpcre2's first pass: `((?!))` 0 1,
  `(*asr:(a))` 0 1 2 3, `((a)){0}b` 0 1 2. libpcre2 compiles a `{0}`
  group behind `OP_SKIPZERO`. cg-pcre2 compiles a `{0}` item and jumps
  over it when it holds a callout or a called group, with a guard or
  without one, so `pcre2_callout_enumerate` lists the callouts inside it
  in both cases, as libpcre2 does (`x((?C2)a){0}y` lists callout 2;
  `x(a){0}y` under `PCRE2_AUTO_CALLOUT` lists 6 points). Any other `{0}`
  item is compiled only when a guard is set, so that its groups are
  asked about. Its jumped-over code then counts toward the estimate
  `pcre2_set_max_pattern_compiled_length` is checked against (ABI-007),
  so a guarded compile of such a pattern can trip that limit where an
  unguarded one does not. `pcre2_pattern_info` answers the same with a
  guard or without one, `PCRE2_INFO_SIZE` included, because the code
  block holds no compiled program (ABI-007). So a guard that
  refuses its 4th call gives 133 at offset 0 on libpcre2 for
  `(a)(?(1)a|b|c)` and 127 at offset 3 here, and one that refuses its
  3rd call fails `(a)` with 133 on libpcre2 and compiles it here.
- **Why:** cg-pcre2 has no length pass (design 6.2: one pass into
  growable vectors), so there is no second set of calls to make;
  making them up would only repeat the first. The guard exists to stop
  deep nesting, which a depth-only answer does identically.
- **Affected consumers:** none known.
  `pcre2_set_compile_recursion_guard` is in no Wolfi binary's imports;
  pcre2test's `stackguard` modifier uses a depth-only guard.
- **Detection:** a guard that records its calls:
  `recursion_guard_records_its_calls` (crates/cg-pcre2/tests/compile_core.rs)
  and `guard_records_its_calls` (tests/abi/contexts.c), which expect
  `(a)((b))(c)` 0 1 1 2 1 here and 0 1 1 2 1 0 1 1 2 1 under
  `-DUPSTREAM`, `(a)(?(1)a|b|c)` 0 1 1 here and 0 1 1 0 1 1 there, and
  `(a)((b))\9(c)` 0 1 1 2 on both; `recursion_guard_counts_groups_as_upstream_compiles`
  for the first-pass sequences of `(?!)`, `((?!))`, `(?!)+`,
  `(*asr:(a))` and `((a)){0}b`; `recursion_guard_empty_lookahead_bodies`
  for option-setting bodies, with and without a compile-pass error;
  `tests/abi/callout.c` for the `{0}` enumeration, guarded and not.
- **Patch recipe:** none needed: no packaged consumer sets a guard. A
  program whose guard counts calls to limit work should decide from
  the depth instead, which gives the same answer on both libraries.

### ABI-050: an early match error keeps an earlier call's mark only when the same pattern set it

- **Status:** active
- **Since:** cg-pcre2 0.1.0 (`pcre2_dfa_match` added later)
- **Area:** match
- **Surface:** `pcre2_get_mark` at every width, after a `pcre2_match`
  call (interpreted or JIT code) that fails before its first attempt, on a match data whose mark an earlier call with a
  different pattern set: each UTF check error,
  `PCRE2_ERROR_BADUTFOFFSET`, `PCRE2_ERROR_BADOFFSETLIMIT`,
  `PCRE2_ERROR_BADOPTION` for partial matching with
  `PCRE2_ENDANCHORED`, and the early `PCRE2_ERROR_HEAPLIMIT`; also
  cg-pcre2's own `PCRE2_ERROR_BADMAGIC` for a match context without
  its magic word. Likewise after a `pcre2_dfa_match` call that fails
  in the DFA's checks before its first attempt: each UTF check error,
  `PCRE2_ERROR_BADUTFOFFSET`, `PCRE2_ERROR_BADOFFSETLIMIT`,
  `PCRE2_ERROR_BADOPTION` for partial matching with
  `PCRE2_ENDANCHORED`, `PCRE2_ERROR_DFA_UINVALID_UTF` for a pattern
  compiled with `PCRE2_MATCH_INVALID_UTF`, and
  `PCRE2_ERROR_DFA_BADRESTART`. Its argument checks
  (`PCRE2_ERROR_DFA_WSSIZE` for a short workspace,
  `PCRE2_ERROR_BADOFFSET`, a bad match context, and
  `PCRE2_ERROR_DFA_UINVALID_UTF` for a code object
  `pcre2_jit_compile` gave the option) leave the match data's pattern
  as well as its mark, as upstream, and are not part of this entry.
- **libpcre2 10.49:** sets neither `match_data->code` nor
  `match_data->mark` before its first attempt, so the earlier call's
  mark is kept whichever pattern set it, and points into that pattern:
  after `pcre2_code_free` of it, the pointer `pcre2_get_mark` returns
  is dangling. `pcre2_dfa_match` sets both just before its first
  attempt (the mark to NULL).
- **cg-pcre2:** keeps the earlier mark when it points into the mark
  table of the call's own pattern, which the match data holds from
  then on (the same pattern's mark is kept, as upstream). A mark into
  another pattern's table becomes NULL, whether that pattern is still
  alive or not. The check compares addresses only
  (`substitute::mark_of`, in `record_match` and `MatchCall::fail`,
  and in `dfa::run` for `pcre2_dfa_match`).
- **Why:** the match data holds only the pattern of its last call, and
  every call puts its own pattern there, so another pattern's mark
  could outlive it; cg-pcre2 keeps the invariant that the mark is NULL
  or points into the pattern the match data holds (design 4.3 and 5.3,
  `MatchData::mark`). Holding the earlier pattern as well would mean a
  second pattern per match data for a mark no consumer reads after an
  argument error.
- **Affected consumers:** none known. The consumers that read the mark
  read it after a match or a no match, which set it on both libraries.
- **Detection:** `a_kept_mark_never_outlives_its_pattern`
  (crates/cg-pcre2-capi/src/matching.rs) and
  `a_kept_dfa_mark_never_outlives_its_pattern`
  (crates/cg-pcre2-capi/src/dfa.rs), and the `early_8/16/32` and
  `dfa_8/16/32` rows of tests/abi/wide/callout_mark.c, which expect
  "old" from the same pattern on both libraries and, from another
  pattern, NULL here and "old" under `-DUPSTREAM` (`OTHERS_MARK`).
- **Patch recipe:** none needed: a program that wants a mark after an
  early error reads the one it got from the earlier call instead.

### ABI-051: a match limit of 1 lets the items before the first match call run, and JIT code meets a depth limit of 0 or 1

- **Status:** active (narrowed 2026-12-08: a depth limit of 0 or
  1 trips every attempt before its first item, as libpcre2's
  interpreter's does; before, the items before cg-pcre2's first
  backtracking frame ran, so `pcre2_get_mark` gave a mark and callouts
  were called)
- **Since:** cg-pcre2 0.1.0
- **Area:** match, limits
- **Surface:** `pcre2_set_match_limit` and `(*LIMIT_MATCH=)` with a
  limit of 1, at every width: the result of `pcre2_match` (interpreted
  or JIT code) and `pcre2_jit_match`, `pcre2_get_mark` after it, and
  the calls of the function `pcre2_set_callout` sets;
  `pcre2_set_depth_limit`, its older name `pcre2_set_recursion_limit`,
  and `(*LIMIT_DEPTH=)` with a limit of 0 or 1, through JIT code only;
  `PCRE2_ERROR_DEPTHLIMIT`, `PCRE2_ERROR_MATCHLIMIT`
- **libpcre2 10.49:** its interpreter's attempt holds two frames
  before the pattern's first item, its first and the one of the
  pattern's outer group. Each frame charges one call of the match limit
  (counted afresh at each attempt), then checks the depth. So a depth
  limit of 0 or 1 trips at every attempt with `PCRE2_ERROR_DEPTHLIMIT`
  before any item runs, and a match limit of 1 trips at every attempt
  with `PCRE2_ERROR_MATCHLIMIT`, before any item or callout, as a limit
  of 0 does. Where both apply, the one checked first wins: a match limit
  of 0 gives `PCRE2_ERROR_MATCHLIMIT`, a match limit of 1 with a depth
  limit of 0 `PCRE2_ERROR_DEPTHLIMIT`, and with a depth limit of 1
  `PCRE2_ERROR_MATCHLIMIT`. A call whose start-of-match optimizations
  make no attempt returns no match. Its JIT ignores the depth limit, so
  JIT code answers as with no limit: `(*MARK:mk)a` on `a` matches with
  `mk` at a limit of 0. Its JIT counts the match limit its own way and
  answers `a|b`, `(a)` and `(*MARK:mk)a` on `a` at a limit of 1.
- **cg-pcre2:** a depth limit of 0 or 1 gives libpcre2's interpreter's
  answer: the driver charges the attempt's two frames before its first
  item (`VmAttempt::attempt`, `run_plain`), so no item runs, no callout
  is called and `pcre2_get_mark` is then NULL, with the same precedence
  against the match limit; the linear engine sends such a call to the
  VM (`Linear::takes`). Limits of 2 and above are ABI-004's counts.

  Its match limit is counted afresh at each attempt, and the attempt
  itself costs one call (ABI-004). So under a match limit of 1 (and a
  depth limit of 2 or more) an attempt answers when it charges nothing
  more: it pushes no backtracking frame, enters no capture group (a
  group's entry costs a call) and jumps back for no loop
  iteration that pushed no frame:
  - At 16 and 32 bits, `a` on `a` matches, as do the empty pattern,
    `(?i)A`, `\Ka`, `a++b`, `a*b`, `\w+\s+\w+` and `ab` on `aab` (each
    of its two attempts costs one call). `a(?C1)b` calls the callout
    function once, and its return decides. `abc` on `ab` with
    `PCRE2_PARTIAL_HARD` gives `PCRE2_ERROR_PARTIAL`.
  - At 8 bits the same patterns answer on the VM, as `a` on `a` with
    `PCRE2_ENDANCHORED` does; with default options the linear engine
    takes them, which answers `a|b` and `(a)` too (ABI-013).
  - On the VM, `a|b` and `(a)+b` (a branch point and a group repeat
    push a frame), `(a)` (a capture group's entry), `(?:ab)+` (a loop
    iteration's jump back) and `(*MARK:mk)a` give
    `PCRE2_ERROR_MATCHLIMIT`, as upstream.
  - A match limit of 0 gives `PCRE2_ERROR_MATCHLIMIT` at the first
    attempt, and a call with no attempt no match, as upstream. Match
    limits of 2 and above are ABI-004's counts: `(a)` on `a` matches at
    2, where libpcre2 needs 3.

  pcre2_match on JIT code and `pcre2_jit_match` give the interpreter's
  answer, as every JIT call meets the interpreter's limits (ABI-008):
  the native code declines a depth limit of 0 or 1 (its credit, capped
  at the depth limit, must exceed the program's head count, which is at
  least 1). So a JIT call that libpcre2 answers at a depth limit of 0
  or 1 (where its JIT ignores the limit) gives `PCRE2_ERROR_DEPTHLIMIT`
  here: `(*MARK:mk)a` on `a` at 0. Likewise a JIT call at a match limit
  of 1 gives the interpreter's answer above: `a|b`, `(a)` and
  `(*MARK:mk)a` on `a` give `PCRE2_ERROR_MATCHLIMIT` at 16 and 32 bits,
  where libpcre2's JIT answers.
- **Why:** the match limit's part stays: charging each attempt
  the two calls libpcre2's interpreter makes before the first item
  would move, by one call per attempt, every match-limit count that
  ABI-004 already lists as differing, which needs its own check against
  the conformance and consumer expectations. The depth limit charges
  the two frames only where the limit is 0 or 1, so no other count
  moves. The JIT difference (upstream's JIT ignores the depth limit and
  counts the match limit its own way) is ABI-008's: every JIT call here
  meets the interpreter's limits.
- **Affected consumers:** none known among callers of upstream's
  interpreter. Nine known consumers call `pcre2_set_match_limit`, and
  their values are not known. A match limit of 1 fails every attempt through libpcre2's
  interpreter, so a consumer that matches through it does not set one.
  JIT callers differ: php and rspamd call both `pcre2_set_depth_limit`
  and `pcre2_jit_match`, and suricata calls `pcre2_set_recursion_limit`
  and uses JIT code; libpcre2's JIT ignores the depth
  limit. So a program that sets a depth limit of 0 or 1 (php with
  `pcre.recursion_limit=0` or `1`) and matches JIT code works on
  libpcre2 and gets `PCRE2_ERROR_DEPTHLIMIT` here (ABI-008). A JIT
  caller that sets a match limit of 1 (php with
  `pcre.backtrack_limit=1`) gets answers from libpcre2's JIT and can
  get `PCRE2_ERROR_MATCHLIMIT` here (ABI-008).
- **Detection:** the `depth_8/16/32` rows of
  tests/abi/wide/callout_mark.c, which give each library's answer and
  callout count at depth limits 0, 1 and 2 (`want` here; under
  `-DUPSTREAM`, `up` from the interpreter and `jit` from pcre2_match on
  JIT code), and `depth_limit_zero_trips_before_the_first_item`
  (crates/cg-pcre2/src/regex/tests.rs), through the linear engine's
  calls and, with `PCRE2_ENDANCHORED`, the VM. For the match limit, the
  `mlimit_8/16/32` rows of the same file, which give each library's
  interpreter's answer and callout count at match limits 0, 1 and 2
  (`want` here, `up` under `-DUPSTREAM`).
- **Patch recipe:** none needed for interpreter callers. A program that
  sets a depth limit and relies on libpcre2's JIT ignoring it (a JIT
  caller migrating to cg-pcre2) must not lower the depth limit for JIT
  calls: the package leaves `pcre2_set_depth_limit` (or
  `pcre2_set_recursion_limit`) unset, or at the default, on the match
  context it passes to `pcre2_jit_match` or to `pcre2_match` on JIT
  code (for php, a `pcre.recursion_limit` of the default or above). A
  program that relies on a match limit of 1 failing every attempt sets
  0 instead, which gives `PCRE2_ERROR_MATCHLIMIT` on both libraries'
  interpreters.

### ABI-052: under a raised parentheses nest limit, nesting that libpcre2 refuses for lack of workspace compiles

- **Status:** active
- **Since:** cg-pcre2 0.1.0 (recorded)
- **Area:** compile, limits
- **Surface:** `pcre2_set_parens_nest_limit`, `pcre2_compile`;
  `PCRE2_ERROR_QUERY_BARJX_NEST_TOO_DEEP` (184),
  `PCRE2_ERROR_PATTERN_TOO_COMPLICATED` (186)
- **libpcre2 10.49:** beside `parens_nest_limit` (default 250), its
  parser keeps fixed-size workspace for open groups. With the limit
  raised, it refuses deeper nesting with error 184 (1,000 nested `(?:`,
  at offset 1127) or 186 (10,000 nested capture groups, or 10,000 nested
  `(?>...)?`, at offset 0). Deeper still, a balanced 100,000-deep
  `(?>...)?` gets error 122, "unmatched closing parenthesis", a wrong
  error (an open upstream issue).
- **cg-pcre2:** has no such workspace. Its parser, analysis and matchers
  use heap stacks (design 6 rule 5), so nesting is bounded by
  `parens_nest_limit` alone. Those patterns compile and match. Under
  the default limit, both libraries refuse at the same place, with error
  119 at the same offset, for every kind of group `limits.c` nests
  (its nested named groups share one name, under `PCRE2_DUPNAMES`).
- **Why:** design 6 rule 2 rules out fixed-size workspaces. Emulating
  libpcre2's would refuse patterns for a limit cg-pcre2 does not have.
- **Affected consumers:** none known. No known consumer calls
  `pcre2_set_parens_nest_limit`.
- **Detection:** `tests/robustness/limits.c`, "nest limit 1000000": it
  fails if cg-pcre2 refuses one of the four patterns or does not match
  it, and prints each library's error and offset, or its match, on
  stderr.
- **Patch recipe:** none needed: a consumer that raised the limit asked
  for deeper nesting, and gets it.

### ABI-054: a callout's next item never reaches past the end of the pattern

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** compile, match
- **Surface:** `next_item_length` in the `pcre2_callout_block` a
  `pcre2_set_callout` function receives (from `pcre2_match`,
  `pcre2_dfa_match` and `pcre2_jit_match`) and in the
  `pcre2_callout_enumerate_block` of `pcre2_callout_enumerate`, at every
  width
- **libpcre2 10.49:** under `PCRE2_AUTO_CALLOUT`, a pattern that ends in
  an option setting gets a final callout at the end of the pattern whose
  `next_item_length` is still the length of that setting, so
  `pattern_position + next_item_length` is larger than the pattern's
  length. `a(?)` gives a last callout at position 4 with length 3;
  `def|d(?m)` under `PCRE2_MULTILINE` one at 9 with length 4.
- **cg-pcre2:** `next_item_length` is cut to the code units left in the
  pattern after `pattern_position`, so the next item always ends within
  the pattern: the two callouts above have length 0. A length that
  already ends within the pattern is unchanged, so every other callout
  is as upstream.
- **Why:** a callout at the end of the pattern has no next item, and a
  length that reaches past the end describes no text of the pattern.
  `next_item_within` (crates/cg-pcre2-capi/src/callout.rs), with a
  verified contract, cuts the length where the blocks are filled, so the
  rule holds for every engine and for any length the parser computes.
  The parser's cause is fixed too. libpcre2 moves an automatic callout
  past items that compile to nothing and keeps the length from its old
  position; `auto_callout` (crates/cg-pcre2-syntax/src/parse/verbs.rs)
  starts a moved callout with length 0, as a new one. A callout moved
  mid-pattern takes its length from the next item either way, and one
  moved to the end is the case the cut covers, so this changes no block
  a caller sees. `moved_automatic_callouts_start_with_length_0`
  (crates/cg-pcre2-syntax/tests/parse_verbs.rs) pins the parser's
  lengths.
- **Affected consumers:** none known. `PCRE2_AUTO_CALLOUT` appears only
  in the glib and clamav option mappings, only semgrep sets a callout
  function, and nobody calls `pcre2_callout_enumerate`.
- **Detection:** `next_item_ends_within_the_pattern`
  (crates/cg-pcre2-capi/src/callout/tests.rs): enumerate `a(?)` with
  `PCRE2_AUTO_CALLOUT`; the last callout's length is 0 here, 3 on
  libpcre2. tests/abi/callout.c traces `a(?i)` under
  `PCRE2_AUTO_CALLOUT | PCRE2_CASELESS` through `pcre2_match` (the last
  line is `+5 ... End of pattern` here; libpcre2 reports length 4) and
  enumerates it, `(?s)` and `a(?)`. The ABI fuzz harness's callout
  check (`p3_callout`, fuzz/abi/cg-pcre2-abi.h) and its enumerate check
  (`p3_enum_callout`) require the next item to end within the pattern.
  The differential fuzzer's `pcre2_callout_enumerate` comparison names
  the final callout's difference with the class
  `upstream_callout_past_end`.
- **Patch recipe:** none needed: a caller that prints the next item
  (pattern text from `pattern_position`, `next_item_length` units long)
  prints nothing for such a final callout, as it does for every other
  pattern's.

### ABI-055: a (*THEN) after a positive assertion acts on its own branch

- **Status:** active
- **Since:** cg-pcre2 0.1.0 (recorded)
- **Area:** match
- **Surface:** `pcre2_match` (the interpreter) on a pattern with a
  positive assertion (`(?=`, `(?<=`, `(*pla:`, `(*plb:`, their long
  names, and the non-atomic `(*napla:`, `(*naplb:`, `(?*`, `(?<*`)
  followed later in the same branch by `(*THEN)` or `(*THEN:NAME)`, at
  every width
- **libpcre2 10.49:** the interpreter lets the assertion catch the
  `(*THEN)`. In `pcre2_match.c`, `case OP_ASSERT` (and `OP_ASSERTBACK`,
  `OP_ASSERT_NA`, `OP_ASSERTBACK_NA`) runs each branch with
  `RMATCH(..., RM3)` and goes on to the next branch when the result is
  `MATCH_NOMATCH` or `MATCH_THEN`. Once the assertion matches, its frame
  stays the point to backtrack to, so a `MATCH_THEN` raised later in the
  branch returns to `RM3`, and the loop takes it as the failure of the
  assertion's own last branch: ordinary backtracking resumes before the
  assertion. `OP_BRA` and `OP_ONCE` first test
  `mb->verb_ecode_ptr < next_ecode` to see whether the `(*THEN)` is
  inside them; the assertion loop does not. 8 bits, no options:
  `(?:(?=1)(*THEN)x)?`, `(?:(*napla:1)(*THEN)x)?` and
  `(?:(?=1)z?(*THEN)x)?` on `1` are 0..0 (its JIT 1..1);
  `(?:(?=.)(*THEN)x)*+.` on `a` is 0..1 (its JIT no match);
  `(?:(?<=)(*THEN)x)?` on `1` is 0..0 (its JIT no match);
  `(?<!x|(?:bb)?(?=)(*THEN))` on `xxb` is no match. Without the
  assertion the interpreter answers as its JIT: `(?:(*THEN)x)?` on `1`
  is no match on both, and `(?<!x|(?:bb)?(*THEN))` and
  `(?<!x|(?:bb)?(?:)(*THEN))` on `xxb` are 3..3, the `(*THEN)` ending
  the lookbehind's branch with no shorter lookback tried. Separately,
  libpcre2's JIT never cuts a lookbehind's length retries at a
  `(*THEN)`: it gives no match on all three lookbehind patterns, where
  its interpreter gives 3..3 for the two without `(?=)`. That is a
  difference between libpcre2's own JIT and interpreter, not this
  entry's; cg-pcre2 gives 3..3 on all three.
- **cg-pcre2:** the `(*THEN)` acts on its own branch, as `pcre2pattern`
  ("Verbs that act after backtracking") says: it fails its alternative,
  and "if (*THEN) is not inside an alternation, it acts like (*PRUNE)".
  The assertion before it is atomic and no backtracking point.
  `pcre2_match` and `pcre2_jit_match` give 1..1, 1..1, 1..1, no match,
  no match and 3..3 above, and 3..3 on all three lookbehind patterns.
  That is libpcre2's interpreter's own answer with each positive
  assertion wrapped in an atomic group (`(?=1)` as `(?>(?=1))`, which
  means the same but leaves no frame to catch the verb), and its JIT's
  for the lookaheads.
- **Why:** upstream bug (found by a random differential probe of verbs,
  recursion and lookarounds, with fuzz-diff reproducers). The
  interpreter's answer depends on whether an assertion stands before the
  `(*THEN)`, which an assertion that has already matched should not
  change, and it disagrees with libpcre2's JIT and documentation. It can
  also send the interpreter back into an item it had finished: with
  `PCRE2_NOTEMPTY_ATSTART`, `((*napla:(?1))\R)*?(?=(?<!İ))((*THEN))*` in
  UTF and UCP mode on `é😀` is `PCRE2_ERROR_RECURSELOOP` upstream, and
  2..2 in cg-pcre2 and in the interpreter with `(?>(?=(?<!İ)))`.
- **Affected consumers:** none known. Who could notice: a program whose
  matches run through libpcre2's interpreter (no JIT, `PCRE2_NO_JIT`
  as in glib and modsecurity, or a failed `pcre2_jit_compile`) on
  patterns its users write that put `(*THEN)` after a positive
  assertion. A program whose matches run through libpcre2's JIT already
  gets this answer for lookaheads.
- **Detection:** `crates/cg-pcre2-capi/tests/then_after_assert.rs` pins
  the answers above through `pcre2_match` and `pcre2_jit_match`;
  `pcre2test` on 10.49 with and without `/jit`. The differential fuzzer, where
  the two `pcre2_match` results differ and a `(*THEN)` comes after a
  positive atomic assertion, compiles the pattern again on both
  libraries with each such assertion wrapped in an atomic group
  (`diff_atomic_assert_pattern` and
  `run_atomic_assert`) and excuses the case where upstream's rerun gives
  cg-pcre2's answer (`upstream_then_after_assert`). The non-atomic
  assertions have the same cause, but wrapping one in an atomic group
  would change what it means (its body could no longer be backtracked
  into), so the rerun leaves them as they are, and a divergence that
  needs one of them is reported.
- **Patch recipe:** none needed: cg-pcre2 returns what `pcre2pattern`
  describes and libpcre2's JIT gives for lookaheads; a consumer that
  relied on the interpreter's answer can write `(?>(?=X))` for `(?=X)`,
  which libpcre2's interpreter matches as cg-pcre2 does.

### ABI-056: under PCRE2_AUTO_CALLOUT an explicit (?C255) is kept

- **Status:** active
- **Since:** cg-pcre2 0.1.0 (recorded)
- **Area:** compile, match
- **Surface:** a pattern compiled with `PCRE2_AUTO_CALLOUT` that holds
  an explicit `(?C255)`: the callouts `pcre2_match`, `pcre2_jit_match`
  and `pcre2_dfa_match` make (through `pcre2_set_callout`), and the ones
  `pcre2_callout_enumerate` lists, at every width
- **libpcre2 10.49:** its parser cannot tell an explicit callout numbered
  255 from its own automatic ones (all numbered 255), so it treats an
  explicit `(?C255)` as automatic and drops it. `manage_callouts()` in
  `pcre2_compile.c` reuses the previous callout as the next automatic
  one when it is the last item parsed and its number is 255, and the
  `(?C` handler abolishes such a callout before an explicit one. 8 bits:
  `pcre2_callout_enumerate` on `(?C255)(?C1)a` lists 1 at position 12
  and 255 at 13 (the end); `pcre2_match` of `b(?C255)` on `b` makes 2
  callouts (positions 0 and 8). With `(?C1)` in place of `(?C255)` it
  makes 3. `PCRE2_NO_START_OPTIMIZE` does not change this.
- **cg-pcre2:** keeps the explicit callout. `(?C255)(?C1)a` lists 255 at
  position 7 (its next item length 0, as for any explicit callout before
  another), 1 at 12 and 255 at 13; `b(?C255)` on `b` makes 3 callouts
  (position 0, the explicit one at 8, then the automatic one at the end,
  also at 8), through each matcher. A callout function can tell the two
  at position 8 apart only by their order.
- **Why:** upstream bug. `pcre2callout` says automatic callouts are
  inserted "before each item in the pattern except for immediately
  before or after an explicit callout", and nowhere that an explicit
  callout is dropped. The parser (`parse_callout` and `auto_callout`,
  crates/cg-pcre2-syntax/src/parse/verbs.rs) keeps an explicit callout's
  kind apart from an automatic one's (`CalloutKind::Number` against
  `CalloutKind::Auto`), so a number never decides which is which.
- **Affected consumers:** none known. `PCRE2_AUTO_CALLOUT` appears only
  in the glib and clamav option mappings, only semgrep sets a callout
  function, and nobody calls `pcre2_callout_enumerate`. Who could
  notice: a program that sets `PCRE2_AUTO_CALLOUT` and a callout
  function on patterns holding `(?C255)`, and counts its calls or
  returns a value chosen by the call count, which changes the match
  result too.
- **Detection:** tests/abi/callout.c, "auto with explicit 255" (with
  `pcre2_match` and with `pcre2_dfa_match`): the trace of `b(?C255)`
  on `b` shows two callouts at +8, where libpcre2 shows one; and the
  enumeration of `(?C255)(?C1)a` is `255@7+0;1@12+1;255@13+0;`, where
  libpcre2 gives `1@12+1;255@13+0;`. `pcre2test` with `/auto_callout`
  and `/callout_info` shows the same. fuzz-diff compares no callouts,
  so it needs no exception.
- **Patch recipe:** none needed: cg-pcre2 makes the callouts
  `pcre2callout` describes. A caller that wants libpcre2's count can
  leave out an explicit `(?C255)` it does not mean as its own.

### ABI-057: a callout in a lookbehind with a zero-length branch reports a different start_match under pcre2_dfa_match

- **Status:** active
- **Since:** cg-pcre2 0.1.0 (recorded later)
- **Area:** match
- **Surface:** `start_match` in the `pcre2_callout_block` a
  `pcre2_set_callout` function receives from `pcre2_dfa_match`, for a
  callout inside a lookbehind (`(?<=`, `(?<!` and their long names)
  that has a branch of length zero, at every width. `pcre2_match` and
  `pcre2_jit_match` are not affected.
- **libpcre2 10.49:** `internal_dfa_match` starts a lookbehind by
  stepping back from the current position by the largest step back of
  its branches, and a callout in the lookbehind reports the position it
  stepped back to as `start_match`. It reads each branch's step back
  from the two code units after the branch's first opcode, where an
  `OP_REVERSE` keeps its length, without checking that the opcode is
  one. A branch of length zero has no `OP_REVERSE`, so the value is
  whatever those code units hold: for a branch that starts with a
  callout, the callout's pattern offset (its `pattern_position`); for
  an empty branch, the bracket's closing link (3 for `(?<=)`); for one
  that starts with another assertion, opcode bytes, usually a large
  number. The step stops at the start of the subject. 8 bits, subject
  `xxxxxxxxxx`: `(?<=(?C2)(?!))` calls the callout at positions 0 to 10
  with `start_match` 0, except 1 at position 10 (the step back is 9,
  the callout's `pattern_position`); `x(?<=(?C2)$)` reports 0 at every
  position (step 10); `x?x?(?<=(?C2)(?!))` steps back 13 and
  `(?<=(?C200)(?!))` 11, following the pattern offset, not the callout
  number. A callout in a fixed-length sibling branch reports the same
  start: `x(?<=xx(?C1)|)$` steps back 19 (the empty branch reads the
  bracket's closing link, the bracket's length) and
  `x(?<=xx(?C1)|(?C2))$` 18 (the second callout's offset), so on a
  subject of up to 18 characters both report 0 throughout, where
  `x(?<=xx(?C1))$` reports the position less 2.
- **cg-pcre2:** takes a step back of 3 for every zero-length branch
  (`ZERO_LENGTH_BACK`, crates/cg-pcre2/src/dfa/exec.rs), the value
  `(?<=)` reads upstream, so such a callout's `start_match` is the
  current position less the largest of 3 and the fixed-length
  branches' lengths, and at least 0: `max(0, position - 3)` for each of
  the patterns above except `x(?<=xx(?C1))$`, which has no zero-length
  branch and matches upstream. Which branches run, the match result and
  every other callout field are as upstream.
- **Why:** upstream's value is an artefact of where its compiler puts
  the bytes a zero-length branch has in place of an `OP_REVERSE`.
  Reproducing it would mean modelling libpcre2's bytecode layout for
  every opcode that can start a zero-length branch, so cg-pcre2
  approximates it with one constant (design 4.5). The step back
  also sets the internal `leftchar` and lets a partial match at the end
  report, but only whether a step back is possible shows there; libpcre2
  reads 0 only from two zero code units, which none of the branch forms
  above has, so there both libraries step back at least 1 whenever the
  position is past the start, and partial matches and `PCRE2_NOTEMPTY`
  inside the assertion agree.
- **Affected consumers:** possibly semgrep. `pcre2_dfa_match` is called
  by exim, glib, ingress-nginx-controller, openresty and semgrep, and
  only semgrep sets a callout function, through pcre2-ocaml, which
  exposes callouts to OCaml. Whether a callout set there reaches
  `pcre2_dfa_match` is not known, so semgrep may see this if it does, on
  patterns with such a lookbehind and a callout that reads
  `start_match`. Who could notice: a program that sets a callout
  function, matches with `pcre2_dfa_match`, and reads `start_match` in a
  callout inside a lookbehind that has an empty branch or one that
  starts with a callout or an assertion.
- **Detection:** tests/abi/callout.c, "dfa zero-length lookbehind":
  `x(?<=(?C2)$)`, `(?<=(?C2)(?!))` and `x(?<=xx(?C1)|)$` on `xxxxxx`
  trace `start_match` `max(0, position - 3)`, where libpcre2 traces 0
  throughout; `x(?<=xx(?C1))$` traces the position less 2 on both.
  `pcre2test` with `/dfa` shows the same in its callout lines. fuzz-diff
  compares no callouts, so it needs no exception.
- **Patch recipe:** none expected: no consumer is known to read
  `start_match` from a callout under `pcre2_dfa_match`, and upstream's
  value depends on its bytecode layout, so no caller can rely on it.
  If semgrep (above) turns out to, no package patch reproduces
  upstream's value either; a caller that needs the start of the
  lookbehind's text should compute it from `current_position` and the
  branch's own length, which is what each branch actually inspects.

### ABI-058: an unmatched (*SKIP:NAME) does not re-run the callouts before it

- **Status:** active
- **Since:** cg-pcre2 0.1.0 (recorded)
- **Area:** match
- **Surface:** the callouts `pcre2_match` and `pcre2_jit_match` make
  (through `pcre2_set_callout`) in a pattern with a `(*SKIP:NAME)` that
  finds no `(*MARK:NAME)` on the path it backtracks over, at every
  width. For a callout function that returns 0 on every call, results,
  ovectors and marks are not affected; one whose return value depends
  on earlier calls can see a different result (Affected consumers).
  `pcre2_dfa_match` is not affected: it does not support the verbs.
- **libpcre2 10.49:** its interpreter implements "if (*SKIP:NAME) finds
  no mark, the (*SKIP) is ignored" (`pcre2pattern`) by returning
  `MATCH_SKIP_ARG` to the top of `pcre2_match` and running the whole
  attempt again from the same start with `ignore_skip_arg` raised, so
  every callout on the path to the verb is called again, once per
  unmatched `(*SKIP:NAME)`. 8 bits, subject `ac`: `(?C1)a(*SKIP:A)b|ac`
  calls callout 1 at position 0 twice (`c1@0 c1@0`) and matches 0..2;
  `(?C1)a(*SKIP:A)(?C2)b|a(?C3)c` traces `c1@0 c2@1 c1@0 c2@1 c3@1`.
  `a+(*SKIP:A)(?C2)b|a(?C3)c` on `aac` makes 9 callouts, each unmatched
  `(*SKIP:A)` adding a full rerun that ignores one more. Its JIT calls
  each callout once in these cases (`c1@0`, `c1@0 c2@1 c3@1`), but not
  in all: `\d*?(?C1)(?|(\1+|\B)|(a{0,2}(*SKIP:A).*))` (compile options
  0x10220, match options 0x40008) on `aabAab ` at offset 7 calls `c1@7`
  twice in its JIT.
- **cg-pcre2:** makes the frames the rerun would retrace inert instead
  of running the attempt again (`make_inert`, docs/design-verbs.md 2.5),
  so each callout before an unmatched `(*SKIP:NAME)` is called once, as
  in libpcre2's JIT for the patterns above: `c1@0` and
  `c1@0 c2@1 c3@1`, through `pcre2_match` with and without JIT, with
  the same results; `a+(*SKIP:A)(?C2)b|a(?C3)c` on `aac` makes 5
  (`c2@2 c2@1 c3@1` from start 0, `c2@2 c3@2` from start 1). It re-runs
  the attempt, and calls those callouts again, only where an earlier
  `(*SKIP:NAME)` of the attempt found its mark and its skip was
  confined by a negative assertion or a call (`exec::rerun`,
  design-verbs.md 2.5): `(?C1)(?!(*:A)a(*SKIP:A)b|ac)a(?:c(*SKIP:A)z|c)`
  on `ac` calls `c1@0` twice, as libpcre2's interpreter does. The
  `\d*?(?C1)...` case above calls `c1@7` once.
- **Why:** the rerun is how libpcre2's interpreter implements ignoring
  the verb, not part of what `pcre2pattern` describes, and libpcre2's
  own JIT does not share it. Re-running would only reproduce that
  implementation detail.
- **Affected consumers:** possibly semgrep. Only semgrep sets a callout
  function, through pcre2-ocaml, which exposes callouts to OCaml, and it
  does not use JIT, so its matches run through the interpreter. Who
  could notice: a program that sets a callout function on patterns
  holding a `(*SKIP:NAME)` whose mark can be missing, and counts the
  calls or returns a value chosen by earlier calls, which changes the
  match result too.
- **Detection:** tests/abi/callout.c, "unmatched skip:name" (without and
  with JIT): `(?C1)a(*SKIP:A)b|ac` and `(?C1)a(*SKIP:A)(?C2)b|a(?C3)c`
  on `ac` trace `c1@0;` and `c1@0;c2@1;c3@1;`, where libpcre2's
  interpreter traces `c1@0;c1@0;` and `c1@0;c2@1;c1@0;c2@1;c3@1;` (its
  JIT passes). fuzz-diff compares no callouts, so it needs no
  exception.
- **Patch recipe:** none expected: no known caller counts callouts or
  returns a value chosen by earlier calls (Affected consumers), and for
  a callout function that returns 0 on every call results are unchanged.
  A callout that relies on the extra calls sees cg-pcre2's count under
  libpcre2's JIT only in the simple cases above (`c1@0`, `c1@0 c2@1
  c3@1`), not in general: on `aac` the `a+` pattern makes 5 callouts
  here and 4 in libpcre2's JIT, and the `\d*?(?C1)...` case calls `c1@7`
  twice there and once here. Upstream's count depends on how many
  unmatched `(*SKIP:NAME)`s an attempt meets. A caller whose callout is
  stateful should not rely on the number of calls before a
  `(*SKIP:NAME)` that can miss its mark; no package patch reproduces
  libpcre2's interpreter's count.

### ABI-059: a NULL or foreign context is refused by its setters and copies, and a never-set match data block has no mark

- **Status:** active
- **Since:** cg-pcre2 0.1.0 (recorded later)
- **Area:** compile, match
- **Surface:** every `pcre2_set_*` function that takes a general,
  compile, match or convert context, except
  `pcre2_set_recursion_memory_management`; `pcre2_general_context_copy`,
  `pcre2_compile_context_copy`, `pcre2_match_context_copy`,
  `pcre2_convert_context_copy`; `pcre2_get_mark` and
  `pcre2_get_startchar` on a match data block no match call has set;
  `PCRE2_ERROR_NULL`, `PCRE2_ERROR_BADMAGIC`, at every width
- **libpcre2 10.49:** trusts the context pointer. A setter given NULL
  dereferences it (SIGSEGV), except `pcre2_set_optimize`, which returns
  `PCRE2_ERROR_NULL`, and `pcre2_set_recursion_memory_management`,
  which ignores its arguments and returns 0; a copy of NULL dereferences
  it too. A setter given another kind of object (a match data block, say)
  writes its field at that offset into the object and returns 0. The
  setters that check their value do so first, before they touch the
  context: `pcre2_set_bsr`, `pcre2_set_newline`,
  `pcre2_set_glob_separator` and `pcre2_set_glob_escape` return
  `PCRE2_ERROR_BADDATA` for a refused value (99) whatever the context
  pointer, and `pcre2_set_optimize` returns `PCRE2_ERROR_BADOPTION` for an
  unknown directive given a non-NULL one. A fresh match data block's mark
  and start character are not initialised, and a call that fails before
  its first attempt (a start offset past the subject,
  `PCRE2_ERROR_BADOFFSET`) leaves them so: with an allocator that fills
  blocks with 0xbe, `pcre2_get_mark` and `pcre2_get_startchar` both
  return 0xbebebebebebebebe on x86-64, and reading that mark crashes.
- **cg-pcre2:** each context carries a magic word naming its kind and
  width (design 5.3). A setter given NULL returns `PCRE2_ERROR_NULL`, and
  one given a pointer without its kind's word returns
  `PCRE2_ERROR_BADMAGIC`, changing nothing; a copy of either returns
  NULL. `pcre2_set_optimize(NULL)` gives `PCRE2_ERROR_NULL` in both
  libraries, and `pcre2_set_recursion_memory_management`, as upstream's,
  reads none of its arguments and returns 0 for a NULL, foreign or valid
  context alike. The context is
  checked before the value, so a NULL or foreign
  context with a refused value gives `PCRE2_ERROR_NULL` or
  `PCRE2_ERROR_BADMAGIC` where libpcre2 gives `PCRE2_ERROR_BADDATA` or
  `PCRE2_ERROR_BADOPTION`. A match data block starts with no mark and a
  start character of 0, and keeps them until a match call sets them
  (ABI-050 covers what an early error keeps from an earlier call).
  Every call with defined behaviour upstream is unchanged, apart from
  that order of two errors for a call already wrong twice.
- **Why:** design 5.3: undefined behaviour in the C API is refused
  rather than reproduced, and an object's magic word is checked on
  entry. The setters' contracts check the context first, as every other
  entry point does; checking the value first would only reorder two
  errors for a call whose context is invalid.
- **Affected consumers:** none known: the calls pass an invalid context,
  or read values pcre2api leaves undefined before a match sets them.
- **Detection:** `pcre2_set_match_limit(NULL, 1)` returns
  `PCRE2_ERROR_NULL` and `pcre2_compile_context_copy(NULL)` NULL;
  `pcre2_set_bsr(NULL, 99)` returns `PCRE2_ERROR_NULL` where libpcre2
  returns `PCRE2_ERROR_BADDATA`; `pcre2_get_mark` on a fresh match data
  block returns NULL. `tests/abi/contexts.c` checks foreign contexts
  (`pcre2_set_bsr` on a match context, `pcre2_set_parens_nest_limit`
  on a zeroed block: `PCRE2_ERROR_BADMAGIC`).
- **Patch recipe:** none needed: only calls whose behaviour libpcre2
  leaves undefined, or whose context is already invalid, behave
  differently.

### ABI-060: under PCRE2_ANCHORED, a lookbehind that calls or refers back to a group after an inline setting has the group's length

- **Status:** active
- **Since:** cg-pcre2 0.1.0
- **Area:** compile
- **Surface:** `pcre2_compile` with `PCRE2_ANCHORED` among the compile
  options, of a pattern with an inline setting (`(?a)`, `(?r)`, `(?i)`,
  `(?a:`, `(?-i)`) whose options word reads as `META_END` or as the
  called group's `META_CAPTURE` (below), and a lookbehind that calls a group (`(?1)`, `(?&name)`) or refers back to
  one (`\1`); then `pcre2_pattern_info(PCRE2_INFO_MAXLOOKBEHIND)`, the
  compile's result, and `pcre2_match` (interpreted or JIT code),
  `pcre2_jit_match`, `pcre2_dfa_match` and `pcre2_substitute` on the
  pattern
- **libpcre2 10.49:** the parsed pattern stores an inline setting as
  `META_OPTIONS` followed by the options word and the extra options word
  (`pcre2_compile.c`, `parse_regex`). The options word is the compile
  options with the setting applied, so it holds `PCRE2_ANCHORED`
  (`0x80000000`) and can equal a meta code that stops the walk below:
  - `META_END` (`0x80000000`) when no other bit is set: `PCRE2_ANCHORED`
    the only compile option and a setting that changes only extra
    options (`(?a)`), or a setting that turns off every other option in
    force (`(?-i)` under `PCRE2_ANCHORED | PCRE2_CASELESS`);
  - `META_CAPTURE | n` (`0x80080000 | n`), where `n` is the group the
    lookbehind calls or refers back to, when `PCRE2_UTF` (`0x00080000`,
    from the compile options or `(*UTF)`) is set and the other options
    in force add up to `n`: `(?i)` makes it group 8's, so a lookbehind
    that calls group 8 is misread and one that calls group 1 is not.

  To measure a group a lookbehind calls or refers back to,
  `get_branchlength` finds the group with
  `for (gptr = cb->parsed_pattern; *gptr != META_END; gptr++)`, which
  skips no data words, so it stops at the options word and measures
  from there. The answer depends on what follows:
  - a wrong length: `(?>(?a))(?<=(?1))()` reports a MAXLOOKBEHIND of 1
    under `PCRE2_ANCHORED` and 0 without it; `(?>(?a))(?<=(?1))(ab)`,
    `(?a:)(?<=(?1))(ab)` and `(?>(?a))(?<=\1)(ab)` report 1, and
    `(?>(?i))(?<=(?8))()()()()()()()(ab)` under
    `PCRE2_ANCHORED | PCRE2_UTF` reports 1, where the group is 2;
  - a lookbehind that steps back the wrong distance:
    `(?>(?a))(?<=(?1))(ab)` on `abab` at offset 2 gives no match under
    `PCRE2_ANCHORED`, through the interpreter and JIT code, and
    2..4 without it;
  - a compile error: internal error 190 ("bad code value in
    parsed_skip()") for `(?a)(?<=(?1))(ab)`, `(?r)(?<=(?1))(ab)`,
    `(?a)(ab)(?<=\1)` and `(*UTF)(?i)(?<=(?8))()()()()()()()(ab)` under
    `PCRE2_ANCHORED`, and for `(?-i)(?<=(?1))(ab)` under
    `PCRE2_ANCHORED | PCRE2_CASELESS`; or 125 or 115 for other
    patterns;
  - no compile error where there should be one: `(?>(?a))(?<=(?1))(x+)`
    and `(?(R)(?a))(?<=(?1))(x+)` compile under `PCRE2_ANCHORED` with a
    MAXLOOKBEHIND of 1, and fail with error 125 without it, because the
    called group's length is not limited.
  Where the word reads as neither, the answers are the ones without
  `PCRE2_ANCHORED`: `(?>(?a))(?<=(?1))(ab)` under
  `PCRE2_ANCHORED | PCRE2_CASELESS` reports 2, and
  `(?>(?i))(?<=(?1))(ab)` under `PCRE2_ANCHORED | PCRE2_UTF`, whose word
  is group 8's `META_CAPTURE` and whose lookbehind calls group 1,
  reports 2.
- **cg-pcre2:** parses into a typed tree, where an options value cannot
  be read as a meta code, so the lookbehind has the group's length with
  or without `PCRE2_ANCHORED`: MAXLOOKBEHIND 0 for
  `(?>(?a))(?<=(?1))()`, 2 for the `(ab)` patterns, which compile and
  match `abab` at offset 2 at 2..4 (no match where `\1` is unset when the
  lookbehind runs, as on libpcre2 without `PCRE2_ANCHORED`). A
  lookbehind whose called group's length is not limited fails with
  error 125 with or without `PCRE2_ANCHORED`, so a pattern such as
  `(?>(?a))(?<=(?1))(x+)` that compiles on libpcre2 under
  `PCRE2_ANCHORED` does not compile on cg-pcre2.
- **Why:** an upstream bug: `PCRE2_ANCHORED` only anchors the match
  (pcre2api, "Compiling a pattern") and does not change what a
  lookbehind measures, and libpcre2 gives the group's length without
  it. Copying it would mean reading options words as meta codes.
- **Affected consumers:** none known: the difference needs
  `PCRE2_ANCHORED` among the compile options together with an inline
  setting whose word reads as `META_END` or as the called group's
  `META_CAPTURE` and a lookbehind that calls or refers back to a group. The differential fuzzer found it; no surveyed
  consumer builds such patterns.
- **Detection:** tests/abi/lookbehind_call.c, which gives each row's
  compile result, MAXLOOKBEHIND and match on both libraries (`want`
  here, `up` under `-DUPSTREAM`). The differential fuzzer excuses the
  difference under `PCRE2_ANCHORED` alone
  (`upstream_parsed_skip_anchored`, `upstream_lookbehind_length_anchored`
  and `upstream_lookbehind_match_anchored`, keyed on the misread options
  word, `(*UTF)` included); its inputs with other compile options as
  well are not excused.
- **Patch recipe:** none needed: a consumer gets the lookbehind its
  pattern describes. A program that needs libpcre2's answers on such a
  pattern has none to rely on: they change with the options in force.
