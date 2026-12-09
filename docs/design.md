# cg-pcre2 design

cg-pcre2 is a memory-safe Rust reimplementation of PCRE2 that Wolfi can ship as
a drop-in replacement for `libpcre2-8.so.0` and its siblings, behind the
same header, sonames, symbol versions, error codes and pattern language.

This document describes the design **as built**, plus the decisions that
bind future work. Section numbers are stable, and code comments cite them
("design 5.3"). If this document and the code disagree, fix one of them in
your PR.

Owner decisions are dated where they bind. The decisions of 2026-10-22 are
marked **[2026-10-22]**, and those of milestone 2 **[milestone 2]**.

---

## 1. Goals

1. **ABI-compatible replacement** for PCRE2 **10.49** (the release Wolfi
   ships) for unmodified consumers: the same `pcre2.h` and `pcre2posix.h`,
   exported names, sonames, symbol version nodes, constants, error codes
   and message texts, and the same matching results.
2. **Memory safety by construction.** No memory corruption, out-of-bounds
   read or use-after-free is reachable from a pattern, a subject or a
   serialized blob, provided the caller honours the C ABI contract. These
   root causes account for 66 of PCRE's 68 historical CVEs.
3. **Bounded resource use.** Catastrophic backtracking is impossible for
   regular patterns. Every other pattern is bounded by PCRE2's limits, and
   those limits are enforced in one place.
4. **Competitive speed without a JIT** (section 9).

Priority order of the work: the 8-bit library (`libpcre2-8`) is the MVP
**[2026-10-22]**. The 16-bit library (Qt), POSIX, DFA matching and the
32-bit library follow, in that order.

## 2. Non-goals and dropped legacy

- **No general machine-code JIT [2026-10-22, narrowed 2026-10-28 and
  2026-11-03, widened 2026-11-07].** cg-pcre2 emits executable code only on
  aarch64 and on x86-64 Linux with BMI1 (the C API's default `x86-jit`
  feature; docs/jit.md 2.5), and only for 8-bit patterns: one-pass tables, the dense DFA's forward tables and the
  VM programs the backtracking profile takes (section 4.7, JIT1, DN1);
  everything else runs the normal matcher behind the JIT API.
- **No EBCDIC, z/OS, VMS or Windows.** cg-pcre2 has no `LINK_SIZE` 3/4 builds
  and no `dllimport` variants. Upstream's EBCDIC tests (28/29) do not apply.
- **No libpcre2 serialization format.** `pcre2_serialize_*` stores the
  pattern source and options and recompiles on decode. A libpcre2 byte
  stream is rejected with `PCRE2_ERROR_BADMAGIC` **[2026-10-22]**.
- **Not a byte-for-byte clone of internals.** Compiled sizes, frame sizes,
  bytecode dumps and exact limit counts can differ. Section 3.3 lists what
  must match.
- `pcre2_pattern_convert` and the other APIs that no Wolfi consumer imports
  (32 of the 79 8-bit exports) are
  implemented too, glob conversion included.

## 3. Compatibility target and ABI policy

### 3.1 Tracked release

The tracked release is PCRE2 10.49 (2026-09-28): its header macros
(`PCRE2_MAJOR`/`MINOR`/`DATE`), its version nodes, its Unicode version
(UCD 17.0.0) and its test data. When cg-pcre2 follows a newer upstream
release, it adds that release's version node and keeps every earlier node
forever.

### 3.2 Version identity

- The header macros report 10.49 unchanged, because consumers gate
  features on `PCRE2_MINOR` at build time.
- `pcre2_config(PCRE2_CONFIG_VERSION)` returns
  `"10.49 2026-09-28 (cg)"`. The string starts with the tracked release,
  so parsers still see 10.49. It is fixed, with no crate version, and at
  22 code units with the NUL it fits the 24 units the manuals through
  10.47 told callers to provide. It never equals a real
  libpcre2 string, because libselinux decodes the precompiled regexes in
  `file_contexts.bin` only when the version string matches the one that
  wrote them. With a different string, libselinux recompiles from text
  instead of feeding a libpcre2 blob to our decoder. This is a recorded
  deviation (`docs/abi-changes.md`).
- cg-pcre2's own identity is the exported `cg_pcre2_version()`, under its own
  version node `CG_PCRE2_0`.

### 3.3 What must match exactly

These are ABI:

- types and sentinels;
- the public structs (callout blocks v2, the substitute callout block,
  `regex_t`/`regmatch_t`);
- every constant;
- **error code numeric values and message texts** (glib maps 132 codes one
  by one, and 36 of 43 families print the texts);
- `erroroffset` semantics;
- the ovector protocol;
- the name table layout (nginx, PHP and GLib walk it themselves);
- `FIRSTBITMAP`;
- the `substring_list_get` block;
- the 1088-byte character tables.

The core objects (contexts, `pcre2_code`, match data, JIT stack) are opaque,
and their layout is cg-pcre2's choice.

### 3.4 Deviations are documented in `docs/abi-changes.md`

Every deliberate observable difference from libpcre2 10.49 gets an entry in
`docs/abi-changes.md`, in the PR that introduces it. The format is fixed so
that an agent can generate a downstream package patch, or decide none is
needed, from the entry alone: what changed, who is affected (named Wolfi
consumers), how to detect it, and the patch recipe. A
behaviour difference that has no entry is a bug.

## 4. Architecture

### 4.1 Pipeline

```
pattern + compile context
  -> cg-pcre2-syntax: parse (PCRE2 grammar, start-of-pattern items, upstream error codes/offsets)
  -> AST (keeps pattern offsets) -> IR (resolved groups/names, case folding, class sets)
  -> analysis (PCRE's observable optimizations: auto-possess, start bitmap, first/required unit)
  -> backends, built lazily and cached in the code object:
       (a) linear-time engine for regular patterns
       (b) safe backtracking VM for the rest
pcre2_match -> dispatcher picks (a) or (b) per call (pattern facts + match options)
```

The IR, not the backends, is the semantic contract. A backend implements a
node exactly or refuses the whole pattern. Patterns are never split across
engines in v1.

**Parser (as built).** `cg_pcre2_syntax::parse::parse` follows upstream's
`parse_regex()` item by item, so error codes and offsets match, but it
builds a tree:

- Nodes live in one arena (`ast::Ast::nodes`) and refer to their children
  by index, so building, dropping, printing and comparing an AST never
  recurse. Each node keeps its span and the options in force.
- Open groups are frames on an explicit stack. A frame saves the options
  when its group opens and restores them at `)`, which is upstream's option
  scoping. Nesting is checked before each item against
  `parens_nest_limit`, as upstream does.
- Names, references and group numbers stay unresolved for the IR. The
  parser still counts captures as upstream does (`bracount`, rewound by
  `(?|`), because `\12` is octal or a backreference depending on it.
  With that count it makes upstream's name checks (too many names, a
  duplicate name, two names for one number) where upstream's parser does,
  after the name's terminator, so they win over later syntax errors.
  The IR checks names again, for hand-built ASTs, and builds the table.
- References keep their form: a signed number stays relative
  (`ast::Reference::Relative`), but it is range-checked against the
  capture count while parsing, as upstream does. The other errors upstream
  raises while compiling (unknown groups and names, too many branches in a
  conditional group, an oversized `(?(Rn)`) are the IR's, because a later
  syntax error must win over them.
- An assertion condition `(?(?=a)...)` is parsed as the first item of the
  conditional group's body. At the group's `)` the assertion (and any
  callout before it) moves into `ast::Condition::Assertion` and the first
  branch keeps the rest. The parser rewrites nodes in place and never moves
  them, which can leave an unreachable `Empty` leaf in the arena.
- The core is `parse/mod.rs` and `parse/escape.rs`. Classes, option
  settings and start-of-pattern items, the other groups and references,
  and verbs and callouts are in `parse/{class,options,groups,verbs}.rs`,
  each with its own state inside the parser.
- Verbs and callouts (`parse/verbs.rs`). A verb name is read in full by
  the verb parser, not by the main loop as upstream does; the results are
  the same. `(*ACCEPT:NAME)` and `(*FAIL:NAME)` are one `Verb` node with a
  name, and a quantified `(*ACCEPT)` is a `Repeat` of the verb. The IR adds
  the `(*MARK:NAME)` and the non-capturing group that upstream inserts
  while parsing. Automatic callouts are `Callout` nodes added before each
  item, as `manage_callouts()` does. Upstream moves an automatic callout
  forward past an option setting that changes nothing, because that
  setting emits nothing; here such a setting adds only a `SetOptions`
  node with the options in force, which the move allows. Comments
  and extended-mode blanks add nothing, so a run of them with such
  settings moves the callout past the whole run. In UTF mode the name
  limit (`MAX_MARK`: 255 units in the 8-bit library, 65535 in the
  others) is checked on the encoded name as well as
  the name as written: under `NO_UTF_CHECK` an invalid byte reads as the
  character of its value and encodes as two bytes, so such a name can pass
  upstream's check and still be too long (error 176, never an internal
  error).
- Classes (`parse/class.rs`) follow upstream's class loop state for
  state. Nested extended classes are frames on an explicit stack, bounded
  by upstream's `ECLASS_NEST_LIMIT` (15). Every `[...]` is a `Class`
  node; one with operators holds a single `ClassSetOp`, built with
  upstream's precedence (`!`, then intersection, then the rest, left to
  right). A Perl `(...)` has no node of its own. `\p` names stay
  unresolved in the AST, but an unknown name is rejected while parsing
  (`cg_pcre2_unicode::lookup_property`), as upstream does, so error order and
  `PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL` match. What depends on other options
  (UCP forms of POSIX classes and `\d`, caseless `\p{Lu}` in a class as `\p{L&}`) is
  the IR's, from the node's options.
- The arena grows with `try_reserve`, so allocation failure is
  `ERROR_HEAP_FAILED`. Decoding is total, valid pattern or not.
- Widths (design 4.9). `parse` is generic over `U: CodeUnit`, and
  offsets and spans are in units of the pattern's width. Syntax is matched
  on `Parser::at`, which reads a unit above 0xff as 0xff (no syntax
  character); values come from `Parser::unit` and `char_at` as `u32`, so
  a unit such as 0x128 is a literal and never a `(`. Group names and
  callout strings are the pattern's code units widened to `u32`; verb
  names stay characters, as upstream's parsed pattern keeps them (escapes
  under `ALT_VERBNAMES` make characters), and the compiler encodes them.
  The per-width rules are upstream's: outside UTF mode an escape may name
  up to `U::MAX` (error 134 past it, 177 for `\u`), `\ddd` above 0xff is
  error 151 only in 8-bit, `(*UTFn)` is `(*UTF8)`, `(*UTF16)` or
  `(*UTF32)`, a non-UTF name character is a unit below 256 that the
  tables' ctypes mark as a word character, `PCRE2_EXTRA_TURKISH_CASING`
  without UTF is error 205 only in 8-bit, and
  `PCRE2_EXTRA_ALLOW_SURROGATE_ESCAPES` in UTF-16 is error 191 (after the
  UTF check, at the end of the start items).
- Options (`parse/options.rs`): start-of-pattern items become
  `Ast::start_items` (limits as written, at most 4294967289 as upstream
  reads them; the matcher only lets them lower its limits, design 7), and
  the option bits they set join `Ast::options`. After them the parser makes
  upstream's checks in its order: `NEVER_UTF`, then the UTF check of the
  whole pattern with `U`'s validator (here, not in the caller, because
  `(*UTF)` can turn UTF on), `NEVER_UCP`, and the Turkish casing rules. Every inline setting
  gets a `SetOptions` node or a `ScopedOptions` group, even one that
  changes nothing, so the IR can find each `J` (`PCRE2_INFO_JCHANGED`) in
  the setting's span: lowering scans the letters after the setting's `(?`,
  up to its `)` or `:`, and records `Facts::jchanged`. `PCRE2_EXTRA_MATCH_LINE`/`MATCH_WORD` wrap the root
  as `^(?:...)$`/`\b(?:...)\b` with the pattern-level options. Only a
  root alternation keeps the group: a root sequence's items join the
  assertions' sequence and any other root item stands between them, so
  the leading literal run stays at the head of the root.

**IR (as built).** `cg_pcre2_syntax::ir::lower(&Ast, &LowerOptions)` builds
the IR (`ir/mod.rs`), the contract every backend implements:

- The arena layout is the AST's, with children before parents and the root
  last, so a bottom-up pass is a loop. Each node keeps its span and options.
- Two pattern-order walks with an explicit stack mirror upstream's phases.
  The first numbers groups (`(?|` rewinds per branch) and checks names
  (`ir/names.rs`), so `ERROR_TOO_MANY_CAPTURES` and the name errors win
  over later errors as upstream's parse-phase errors do. The second
  resolves every reference against the final numbering, giving forward
  references and `ERROR_BAD_SUBPATTERN_REFERENCE`, and builds the nodes.
- Error order is upstream's: parse-phase errors, then lookbehind errors
  (`check_lookbehinds()` runs between upstream's parse and compile
  phases), then the first compile-phase error (a missing group, an
  oversized `(?(Rn)`, or `\K` in an assertion without
  `EXTRA_ALLOW_LOOKAROUND_BSK`, reported at the end of the pattern even
  inside an item repeated `{0}`), then too many branches in a
  conditional group,
  which upstream only checks in its second, real compile pass. The second
  walk records the last two kinds and keeps building, so the lookbehind
  check sees the whole pattern; a reference to a missing group that the
  check measures is its error, at the reference. Too many branches is
  reported at upstream's running `compile_branch()` offset: the last
  numbered or named reference, string callout, `(?(n)` or `(?(DEFINE)`
  before it in the same branch, else 0. An assertion condition's callout
  counts as in its group's first branch, as upstream compiles it.
- Upstream reports some reference errors where its parser stood (after the
  digits of `(?2)`, two before the end of `(?(12)`). The AST does not keep
  those positions, so `LowerOptions::pattern` supplies the text to
  recompute them.
- References carry the group numbers they mean, so a duplicated name is a
  set in name-table order, and a call by name targets its first group.
  `.`, `^`, `$`, `PCRE2_UNGREEDY`, `\d`-style types and classes are
  resolved. Option settings leave no node. `(?(DEFINE)` is always DEFINE,
  as in 10.49, which never looks for a group of that name.
- `[[:<:]]` and `[[:>:]]` become upstream's rewrites, `\b(?=\w)` and
  `\b(?<=\w)`, except that under UCP the lookaround's `\w` is the
  Unicode word property whatever `EXTRA_ASCII_BSW` says, as upstream's
  is (the `\b` follows it). A quantifier after one repeats only the lookaround
  (`[[:>:]]*` is `\b(?<=\w)*`, whose `\b` is not optional), for matching
  and for the lookbehind length check.
- Classes (`ir/class.rs`) become `ClassSet`s with upstream's meaning per
  mode: UCP forms of `\d\s\w` and the POSIX classes (with the
  `EXTRA_ASCII_*` options), a caseless `\p{Lu}`/`\p{Ll}`/`\p{Lt}` as
  `\p{L&}`, and every set limited to the mode's characters. A class stays
  a union of ranges and properties where it can. Extended-class
  intersection, difference and symmetric difference resolve their
  operands to plain ranges; a property expands from a run-length list of
  property records built once per pattern, so nothing large is walked
  per character. Nested classes are evaluated with an explicit stack.
  Upstream's 8-bit library loses a positive `\p{Any}` without UTF where
  it leaves the class bitmap out; cg-pcre2 does the same.
- Compile time: each type and POSIX class set is built once per
  pattern for the option bits that change it, and the default tables'
  `\d\s\w` are constants. Class bitmaps are read a word at a time, and
  `ClassSet::bitmap_below_256` gives a set's members below 256 in one
  pass, for callers that would test each of them. Lowering reserves its
  vectors from the AST's sizes, and both walks share one stack. Without
  `(?|`, group numbers follow the order of the groups' `(`, so the first
  pass is a scan of the arena in text order. Its numbering is kept only
  if the second walk succeeds and reaches every group it numbered; a scan
  that meets an error, or any doubt, falls back to the two walks.
- `crates/cg-pcre2-syntax/tests/ir_fingerprint.rs` pins the IR (a hash of
  its `Debug` text) or the error of every pattern of testinput1, 2, 4, 5,
  10, 26 and 27, with the default and a Latin-1 tables block. A speed
  change leaves it as it is. An intended IR change regenerates it with
  `CG_PCRE2_UPDATE_IR_FINGERPRINTS=1` and says why in the PR.
- Case folding (`ir/case.rs`) follows upstream mode by mode: a caseless
  literal uses the caseless sets, Turkish casing and `CASELESS_RESTRICT`
  in UTF or UCP mode, and the tables' `fcc` below 128. A UTF class folds
  each literal and range through the Unicode tables, and a UCP class
  without UTF uses `fcc` and the other case below 256. Types, POSIX
  classes and properties never fold. Long ranges walk a list of the
  characters that have a case, built on first use.
- Widths (design 4.9). `LowerOptions::width` gives the library;
  `LowerOptions::pattern` is then one byte per code unit, a unit above
  0xff as 0xff. Without UTF the character range is the width's (0xff,
  0xffff, 0xffffffff, upstream's `GET_MAX_CHAR_VALUE`): it bounds negated
  sets, types, POSIX classes and properties, and characters above
  U+10FFFF have upstream's dummy property record (Cn). The wide libraries
  compile every class through `compile_optimize_class()`, which gives
  them their own rules: a UCP class folds through the Unicode tables as a
  UTF class does (16-bit drops partners above 0xffff), a class without
  UTF or UCP folds only below 256, a positive `\p{Any}` is a range and
  never lost, and an extended class folds to `OP_XCLASS` where UTF mode
  would (`ClassShape::FoldedXclass`), with `OP_ALLANY` only for the 8-bit
  library's full bitmap. In 32-bit mode a literal from 0x80000000 is
  upstream's `META_BIGVALUE`, which the one- and two-character class
  optimizations skip: `[\x{80000000}]` stays a class with no special form, and
  otherwise the class gets its form as any other (`[^\d\x{80000000}\W\pL]`
  is `ClassShape::Folded`, first code unit `_`). `\C`
  in a UTF-32 lookbehind is one character, not error 136. The name table
  is sorted as upstream's `memcmp` sorts it on little-endian hosts
  (`names::name_order`): in UTF-16 and UTF-32, U+10400 comes before
  U+FB01. All of this is IR only; the compiler and the study read it
  for wide programs in their own issues.
- The compile context's character tables reach the parser and lowering
  (`parse_with_tables`, `lower_with_tables`, `cg_pcre2_syntax::tables`):
  `ctypes` for extended-mode white space (verb names included), name
  characters outside UTF mode, the first letter of an alpha assertion and
  `\d\s\w` outside a class, `cbits` for them inside one and for the POSIX classes (upstream's
  `posix_class_maps`, with its VT and underscore removals), and `fcc` and
  `lcc` for caseless characters below 256. Upstream's matcher takes an
  unrepeated caseless character (`OP_CHARI`) through `lcc` and a repeated
  one through `fcc`, and its start-of-match optimizations use `fcc`. The
  two differ only where `fcc` is not its own inverse (el_GR's sigmas):
  there cg-pcre2 follows the matcher for characters from 128 to 255 and
  keeps `fcc` for ASCII (`ir::case`, ABI-041). The start-of-match
  facts every matcher reads (`driver::StartOpt::from_facts`) drop a first
  or required code unit, or a start bitmap, that names such a character
  or one it is read as (`driver::unsure_units`).
- Lookbehind lengths (`ir/lookbehind.rs`) are upstream's
  `check_lookbehinds()` run on the IR, with explicit stacks. Its quirks
  are kept, because they decide which patterns compile and which errors
  appear: `(*ACCEPT)` ends a branch, a conditional with no "no" branch
  has its "yes" length, group lengths are cached unless the pattern has
  `(?|`, and 2001 branch measurements per pattern is the most allowed.
  `[]` as written (`ALLOW_EMPTY_CLASS`) is not fixed length, and a
  backreference under `MATCH_UNSET_BACKREF`, or a numbered one in a
  pattern with `(?|`, is not fixed before its group is looked up, so 125
  comes before 115 there.
  Each lookbehind records its range and, for each branch, the lengths
  upstream's matcher tries (`Lookaround::branches`). A variable
  lookbehind tries every branch down to the shortest length of the whole
  body. `LowerOptions::max_varlookbehind` carries the context limit.

**Compile pipeline and VM compiler (as built).** `engine::compile` runs
parse (which makes the pattern's UTF check, after start items such as
`(*UTF)`), `lower`, the `Info` basics from the IR, the analysis passes
(`crates/cg-pcre2/src/analysis/`: auto-possessification, then the study),
the VM compiler, the `max_pattern_compiled_length` check
and `vm::verify::verify_compiled`. The compiler's program is well formed
by proof (T3: `compile` ensures `wf` and `pos_regs_fit`), so
`verify_compiled` runs the verifier's checks only in debug builds and
builds the side tables in every build; its only error is running out of
memory (`PCRE2_ERROR_HEAP_FAILED`).

**The compile tier (as built).** Most patterns a process compiles are
matched a few times and dropped (PHP's compile churn), and for them the
study, the literal facts and the linear engine cost more at compile than
they save. `engine::compile` is two steps: `front` (parse, lower, the
linear engine's lowering, auto-possessification) and `finish` (the study
and the literal facts, the VM compile, verification, the driver's facts,
the linear engine). A quiet 8-bit pattern (`engine::fast_ok`: no
callouts, verbs, recursions, subroutine calls, `PCRE2_AUTO_CALLOUT`,
limits or `{0}` repeats of its own; newline LF, CR or NUL; no recursion guard or compiled-size limit of
the caller's) is finished *fast*: the same VM program, with the study
run only for the start bitmap (`study::start_bitmap`, the study without
its minimum length, so the code block's `PCRE2_INFO_FIRSTBITMAP` is the
full compile's; under `PCRE2_MATCH_INVALID_UTF` the driver also takes
its start-of-line rule and anchoring, which a leading `.*`'s answer can
depend on), no literal facts and no linear engine. A fast-tier
program whose first instruction is `^` outside multiline mode or `\A`
(`engine::opens_at_start`) can match only at the subject's start, so its
driver facts are anchored, as the full compile's study makes them, and a
search tries the start offset alone. A pattern
that starts with a literal outside UTF and UCP (`study::lit_start`) has
no start bitmap on either tier with the built-in tables, so its fast
compile with them runs no study at all. One whose first item is
a class, in the 8-bit library under the same conditions, has that
class's characters as its start bitmap, which the fast compile takes
without the study (`study::class_start_of`). Its front
skips the linear engine's lowering check (`engine::front_in`), and the
fast tier keeps no front: a pattern that never tiers up pays for neither.
Its calls run that program on the VM, as a full
compile's TIER window calls do (4.4), until it **tiers up**
(`engine::tier_up`): `front` and `finish` from the pattern, without
`fast`, which makes exactly the full compile, and every later call runs
on that.
A pattern a direct emit takes has no front. There are two: the
sequence emit (`engine::compile_direct`, `crates/cg-pcre2/src/direct.rs`)
for a sequence of pieces, and, once that declines, the grouped emit
(`engine::compile_grouped`, `crates/cg-pcre2/src/direct/grp.rs`) for a
pattern of alternatives and groups; theorem DE1 states each
one's subset. A direct emit makes its VM program with no AST and no
IR, and
`finish_tail`, the tail `finish` and the direct emit share, puts it on
the fast tier with `direct_rest(bitmap, possess, grouped)`, which keeps
the start bitmap the direct emit takes from its pieces as
it reads them (`direct::compile_possess`, in its one pass), the study's,
and the repeats the direct emit made possessive, which that pass also
records (`engine::Direct`, a mask of at most 64 repeats, none past
that). The grouped emit keeps no mask: `grouped` says the tier-up reads
it off the kept program (`direct::grp_mask::mask_of`, each repeated
piece being one `RepeatOne` with its mode), so a pattern that never
tiers up pays nothing for it, and sets it on the IR's item repeats
(`analysis::possess::set_possessive_g`). Its
tier-up parses the pattern again through
`engine::front_kept`, which sets those repeats possessive from the mask
rather than deciding them again (with no mask, `front`'s pass decides
them), and runs `engine::finish_kept` on that: `finish` without `fast`
and without the VM compile, on a copy of the fast tier's verified
program. A program that cannot be copied compiles through `front` and
`finish` as before. The direct emit's program, facts, lead, start bitmap
and IR bits are the IR path's, and the tier-up's front and kept program
are the full compile's, proved (DE1 items 1 and 19;
items 22 and 23 for the grouped emit).
A pattern tiers up when its calls' work (subject units plus 6 a call)
passes a budget, and at once on a partial match, a caller's match, depth
or heap limit below PHP's defaults, a call with more than 256 units from
the start offset, a limit error (the call then runs again on the full
compile; a fast-tier call runs under a match limit of 1000 per start
position, `engine::TIER_MATCH_LIMIT`, so a call the linear engine would
answer does not backtrack long first), or `Regex::info` (`pcre2_pattern_info`'s study facts but
the start bitmap are the full compile's). The budget is 400 while a process-wide reuse score says
the process's fast-tier patterns are mostly long-lived, else 2500.
`Regex::jit_compile` on a fast-tier pattern keeps the mapper for the full
compile, so the fast tier makes no native code. The analyses the fast
tier leaves out only read the IR (`study::run_width` and
`literals::run` take `&Ir`), so the program is the full compile's by
construction; `tests/compile_tier.rs` checks every fast-tier call of the
testinput1 and 2 patterns, `leftchar` and `rightchar` included, against
the full compile's VM (CT1).

The compiler (`crates/cg-pcre2/src/compile/`, forms in its module comment):

- One pass over the IR with an explicit task stack; jumps are patched
  indices. The recursion guard is asked with the nesting depth for the
  pattern (0) and each group, as upstream's `compile_regex` does. An
  error lowering finds that upstream finds in its compile pass
  (`ir::Found`: a reference to a missing group, `(?(Rdigits)` too big,
  `\K` in an assertion, too many branches) never reaches the compiler,
  so the driver (`engine::guard_first`) first asks the guard about the
  pattern and the groups upstream compiles before that error, in pattern
  order: those starting before its offset (a reference condition's group
  at its body), before the `\K`, or all of them for an error of the real
  compile pass. That walk and the compiler's own calls count
  groups as upstream compiles them: an unquantified negative
  lookahead whose body is empty to upstream (nothing, or only option
  settings that change no option: `Ast::empty_body`, which lowering
  records as `Lookaround::empty_body` for the compiler) is no group,
  as upstream's parser makes it `(*FAIL)`, and a quantified one is one;
  an atomic script run is two, its body one level deeper; and a `{0}`
  item is compiled and jumped over, as upstream's `OP_SKIPZERO` group,
  when a guard is set (so its groups are asked about) or when it holds
  a callout or a called group (so `pcre2_callout_enumerate` lists its
  callouts with a guard or without one). The guard is
  asked once per group, where upstream asks in both its passes
  (ABI-049).
- Counted repeats are a loop on a counter register (`Repeat`), never
  copies, so the program is linear in the pattern. `?`, `*` and `+` use
  `Split`; possessive loops sit between `AtomicStart` and `AtomicEnd`.
- An unbounded loop whose body can match empty ends after an empty
  iteration (`NullCheck`), as upstream's `KETRMAX`. Upstream copies
  `x{n,}` as `n - 1` plain copies and `x+`, so the check is skipped while
  the counter is below `n`; bounded loops have none.
- The compiled size is cg-pcre2's own (ABI-007): the program
  (`compile::compiled_size`) plus what `verify` builds beside it, the
  memo plan and the class tables (`VerifiedProgram::side_size`). Jumps
  are indices, so there is no link size and no error 120 ("regular
  expression is too large"); `max_pattern_compiled_length` caps a compile
  against the program's size and again against the total, which is
  `Info::size` (`tests/compile_size.rs`).
- Compile time: the instruction vector is reserved from the IR's
  node count, a class's bitmap is filled a byte at a time, and the
  per-node tables for `(*THEN)` and called groups are built only when the
  pattern has them. `tests/compile_core.rs` pins every testinput1, 2, 4
  and 5 pattern's `Info`, compiled pattern (`Debug` text, VM and linear
  programs) and linear eligibility, or its error, in
  `tests/compile_fingerprint.txt`; a speed change leaves it as it is, an
  intended change regenerates it (`CG_PCRE2_UPDATE_COMPILE_FINGERPRINTS=1`)
  and says why in the PR.
- Backreferences, lookaround, atomic groups, recursion, conditionals,
  verbs and callouts are `compile/adv.rs` (forms in its module
  comment). A lookbehind whose branches step back different lengths
  becomes one positive lookbehind per branch inside a lookahead with the
  assertion's polarity, because upstream steps back per branch and the VM
  steps back once per `LookStart`. So does a variable one with two or
  more branches that share a range, unless the order cannot
  change its answer: an atomic assertion in a pattern with no capture
  group, verb, mark, callout, `\K` or call keeps the single step back
  (`adv::order_free`). A partial match sees the order through the
  hitend, so a partial match of such a pattern runs on its
  compile per branch (`Settings::ordered`, `engine::compile_ordered`),
  which the first one builds and the pattern keeps
  (`engine::Program::reorders`). Upstream's `(*ACCEPT)` in a branch ends
  the whole assertion, so where the outer lookahead is non-atomic or a
  condition (in a pattern with `(*ACCEPT)`), a count
  register marks a branch that `(*ACCEPT)` ended, and after its `LookEnd`
  a `Repeat` on it goes to a second `(*ACCEPT)` that ends the outer
  lookahead: no choices kept, a condition's mark put back. With
  recursion too: an `(*ACCEPT)` reached through a call ends the
  call, which returns with the caller's registers, so it leaves the
  register as it was. A called group ends with
  `GroupEnd` before its `Capture`; `(*ACCEPT)` closes the groups open at
  it up to the innermost assertion; the alternation a `(*THEN)` belongs to gets
  `ThenBranch`/`ThenGroupEnd`. Quantified assertions follow 10.49 (an
  unlimited maximum becomes the minimum plus one). Lowering refuses `\K`
  inside an assertion (error 199) unless `EXTRA_ALLOW_LOOKAROUND_BSK`;
  the compiler keeps the same check. A script run is `RegSavePos`, the body
  and `ScriptRun { reg }`; the atomic form puts its atomic group
  inside the check, as upstream nests `OP_ONCE` in `OP_SCRIPT_RUN`, so a
  failed check never backtracks into the body. A surrogate literal
  (`EXTRA_ALLOW_SURROGATE_ESCAPES`) is encoded as upstream's `ord2utf`
  does, in the three-byte `ED xx xx` form.
- Widths (design 4.9). `compile::<U>` builds `Program<U>` with the
  same instructions at every width; only text is encoded in `U`: literal
  runs and verb names (characters in the IR) as `ord2utf` writes them
  (UTF-16 pairs, one unit in UTF-32 and outside UTF mode), names and
  callout strings (the pattern's units) narrowed. A character is a
  `Char` when it is one unit, else a `Literal`. A value the width cannot
  hold is an internal error, never truncated. `compiled_size::<U>`
  counts text at `size_of::<U>()` bytes a unit.
- The pipeline per width. `engine::compile::<U>` and `engine::exec`
  are generic and run the steps above in the same order for every
  `Regex<U>`. Lowering reads a wide pattern one byte per unit (a unit
  above 0xff as 0xff) for its error offsets. The name table is
  `add_name_to_table()`'s layout for the width: the group number in two
  big-endian bytes at 8 bits and in one unit at 16 and 32 bits
  (`IMM2_SIZE`). The mark and callout string tables are in `U`'s units,
  with a mark's length in the unit before it. Only `u8` builds a linear
  program and a prefilter. `exec` also needs the subject as bytes before
  it runs the linear engine, so a wide pattern always runs on the VM
  (rule 6 of 4.9; `linear::is_linear` is false for it).

**Auto-possessification (as built).** `analysis/possess.rs` is
upstream's `pcre2_auto_possess.c` run on the IR: it sets
`Greed::Possessive` on the single-character repeats upstream would
possessify, unless `PCRE2_NO_AUTO_POSSESS`, `(*NO_AUTO_POSSESS)` or the
optimization flags turn it off.

- Each IR item is read as the opcode upstream compiles it to: a type such
  as `\d` (a class node two code units long; `[\d]` is a class), a
  property (`\d`, `\s`, `\w` under UCP), a character list (caseless sets
  too), `OP_NOT`, or a bitmap, wide or property class. The comparisons use
  upstream's tables (`autoposstab`, `propposstab`, `catposstab`) and
  `check_char_prop()`, quirks included: `\R+\s`, `\S+\v` and
  `\x{300}+\p{Xwd}` are possessified and change results as upstream's do.
  `\C` is `OP_ALLANY` outside UTF mode and in the 32-bit library, and
  upstream's `OP_ANYBYTE`, which no comparison accepts, in UTF-8 and
  UTF-16.
- The walk over what follows mirrors `compare_opcodes()` on the tree:
  callouts are skipped, `OP_KET` rules per group kind and repeat
  (`KETRMAX`, `KETRPOS`, `SBRA` for groups that may be empty, from
  upstream's `matched_char` rule), and upstream's recursive calls are
  frames on an explicit stack, in its order, within its 1000-call limit.
- Upstream possessifies each copy of a repeated group (`(a+){2}`) on its
  own; the IR has one node, so a repeat inside one is changed only when
  every copy would be. Where the IR does not say which opcode upstream
  chose (`(?i)[aA]` is `OP_CHARI`, `(?i)[^aA]` a class), the reading that
  possessifies less is used (ABI-009). So cg-pcre2 possessifies a subset of
  upstream's repeats; the tests check the choices against `pcre2test`.
- Widths. `possess::run_width` takes the library's width. The wide
  libraries compare an `OP_NCLASS` only as a class with characters above
  255, never as a bitmap (the 8-bit library without UTF does); a negated
  class whose set holds every character from 256 up (`[^\W]`, whose
  `\W` flips the negation, or a range to the top) is an `OP_CLASS` and
  compared as one in every mode. Types cover the width's
  characters, and a caseless character above 255 that lowering left
  caseful (no UTF or UCP) still lists its Unicode other case, as
  `get_chr_property_list()` does.

**Study (as built).** `analysis/study.rs` ports `pcre2_study.c` and the
first/required code unit logic of `compile_branch()`, `compile_regex()`,
`is_anchored()`, `is_startline()` and `find_firstassertedcu()` onto the IR,
quirks included, because their results are observable (`/I`, callouts,
match-limit counts). It fills `Info`: the auto-anchoring bit of
`all_options`, `match_empty`, the first and last code units and whether
each is caseless (upstream's private `PCRE2_FIRSTCASELESS` and
`PCRE2_LASTCASELESS`, which the C ABI reports through the cg-pcre2
addition `cg_pcre2_pattern_flags`), the start bitmap and the minimum length.

- Group-level facts are computed bottom up over the arena (no recursion),
  for each context they depend on (`.*` allowed or not, inside an
  assertion or not). The minimum length follows backreferences and calls
  into other groups, so it runs top down on an explicit frame stack,
  bounded by upstream's 1000-call limit. A branch with a reference back
  into a group being measured does not lower the group's length, as
  upstream's `had_recurse`, except where the reference is optional
  (`\1?`, `\1*`): a branch can match without it (ABI-043). A
  reference or call sees the group as upstream's bytecode holds it:
  under `(?|`, a group whose repeat upstream compiles as
  copies is a duplicate, counted 0, and a capture repeated without
  limit that can match empty is an S bracket, measured 0. A bracket
  repeated as copies is measured copy by copy: each later
  copy is measured in turn, until one writes nothing to the
  backreference cache, and the copies after it count as that one. There
  a reference or call to a group inside the bracket is not a recursion,
  as it goes to the group's first copy, and a backreference reads the
  cache the copy before it left. A possessive repeat of an atomic group is a plain
  bracket, so `(?>X)++` is an S bracket too. A non-capturing group whose
  only item is a recursion, `(?:(?R))` or `(?:(?1))`, is measured as the
  recursion at the level of the branch around it, copy by copy for each
  copy upstream closes with `OP_KET` (not possessive, and an unlimited
  repeat's last copy is an S bracket), as find_minlength()'s
  `once_fudge`: the recursion marks that branch. A recursion
  repeated possessively a bounded number of times, `(?R){2}+` or
  `(?1){1,3}+`, is upstream's `OP_ONCE` around its copies, measured in a
  call of its own: one more call is charged, a simple or mutual
  recursion there adds 0 and does not mark the branch around it, and the
  branch neither reads nor keeps the length the call remembers.
- Compile time: every body's branches are listed once, as ranges
  of one pool of item lists that all the passes read, and each node's
  one-character reading is computed once. A group around a sequence or
  alternation has the same branches as that node, so each pass copies
  the node's answer (call counts included) instead of recomputing it.
  Class start bits come from `ClassSet::bitmap_below_256`.
- Bytecode forms the IR lacks are reconstructed where the rules see them:
  a group repeated `n` times is `n` copies, an unlimited repeat of a group
  that can match empty is an `S` bracket and `x{0}` is omitted. Upstream's
  `req_varyopt` becomes positional: `REQ_VARY` for items after the first
  variable repeat ends. An assertion repeated with no maximum is repeated
  `min + 1` times, so a varying repeat of one leaves `OP_BRAZERO` copies,
  which are not mandatory items after a positive lookahead. A
  repeat written possessive that has no possessive opcode (a type
  repeated `{1,n}+`, any repeated assertion) is `OP_ONCE`; the
  study tells written possessive repeats from auto-possessified ones by a
  snapshot taken before that pass (`study::WrittenPossessive`).
- Upstream's `backref_map` (for anchoring) and `BACKREFMAX` also count a
  duplicated name in a `(*scs:` list that names a group the items before
  it did not: all its groups in the map, the highest as `BACKREFMAX`.
  Lowering records those bits as `Facts::scan_name_map`. A
  backreference to a duplicated name, and a condition on one (`(?(<n>)`,
  `(?(R&n)`), put all its groups in the map; a condition on one group
  puts none.
- Class opcodes come from `Ir::class_shapes` (`ir::ClassShape`),
  which lowering records from the AST: a negated class of one literal
  (`OP_NOT`), a positive class of two literals as written (`[aA]` is a
  caseless `a`, `[Aa]` a caseless `A`), a type escape outside a class
  (`OP_DIGIT` and friends, whose start bits are the tables' `cbits` as in
  `set_type_bits()`, not the `ctypes` the type matches), and whether an
  extended class survives upstream's folding (`compile_class_nested()`'s
  `op_single_type`: an operation on two `OP_XCLASS` operands stays an
  `OP_ECLASS`, and that or one operand left with property tests has no
  start bits). The fold model takes a leaf as `OP_XCLASS` when it has
  property tests or some but not all characters above 255. A class that
  folds to one `OP_XCLASS` without property tests is
  `ClassShape::FoldedXclass`, with its `XCL_NOT` (the negations pushed
  down to its leaf, toggled by folding, not the set's negation flag:
  `[^[^A\x{100}]]` is positive) and whether it has a bitmap (some leaf
  has characters below 256, is an `OP_NCLASS`, or an `OP_CLASS` with
  bits). A positive one gives the lead bytes of its characters, a
  negative one every lead byte from 0xc4, or no start bits without a
  bitmap. Where upstream uses `compile_optimize_class()` (UTF
  mode, every mode of the wide libraries), a leaf whose items other than
  property tests hold every character from 256 up (`XCLASS_HIGH_ANY`)
  drops its property tests above 255: it is an `OP_CLASS` or `OP_NCLASS`
  (`OP_ALLANY` when full), not an `OP_XCLASS`, and a class that is one
  such leaf is `ClassShape::Folded` too. Otherwise a class with
  property tests is an `OP_XCLASS` that keeps them, even where lowering
  resolved them into the set's ranges (UCP's `[:xdigit:]`, or
  `[:graph:]` beside a range to U+10FFFF), with or without UTF: such a
  class is `ClassShape::Eclass`, with no start bits. In the 8-bit library
  without UTF, a leaf whose bitmap is full after its negation is
  `OP_ALLANY`, so a negated leaf is `OP_ALLANY` only when it matches no
  character (`[^\D]` is an `OP_CLASS` of the digits). A negative
  `FoldedXclass` whose set still holds property items takes the
  characters above 255 from the gaps between its ranges.
- A class is read by what it matches where upstream reduces it: without
  property tests, every character is `OP_ALLANY` (so `[\S\s]*` anchors
  like a DOTALL `.*`) and none an empty bitmap; a `ClassShape::Folded`
  extended class with property tests is the bitmap class upstream folds
  it to. `[]` and `[^]` as written (`META_CLASS_EMPTY`,
  `ClassShape::Empty`) do not save the required code unit a zero repeat
  restores, unlike other classes, including a class whose items match
  nothing, such as `[\P{Any}]` without UTF. In UTF
  or UCP mode a caseless character with a Unicode caseless set is a
  `PT_CLIST` test; without UTF the set comes from the Unicode tables, as
  lowering drops the other cases above 255. A single item or backreference repeated `{0}` is not in
  upstream's code, so the look past a positive lookahead skips it.
- In UTF mode a class without property tests is `OP_NCLASS` when its set
  holds every character above 255 (all lead bytes from 0xc4, as for
  `[\S]`) and `OP_CLASS` when it holds none (a folded `[^[^A]]`), from
  the set rather than its negation flag. An extended class upstream keeps
  as `OP_ECLASS` has no start bits even when its set is empty or full. A
  Perl `(...)` around one operand parses as a nested class, as upstream's
  does, so `(?[(\x61)])` is a class and not the character `a`.
- `first_significant_code()` steps over an `OP_SKIPZERO` group by its
  first branch only: with two or more branches the anchoring and asserted
  first code unit scans read the second branch, so `(?:a|^b){0}c` is
  anchored. Upstream's matcher obeys those facts, so such a pattern
  (`Info::skip_zero_branch`) does not run on the linear engine, which
  matches the items alone. A possessive repeat with a limited maximum
  is wrapped in `OP_ONCE`, where `.*` does not anchor; an atomic group
  repeated `++` is a plain bracket (`OP_BRAPOS`, or `OP_SBRAPOS`, which
  the asserted first code unit scan does not enter), where it does.
  A repeat of `(?(DEFINE)...)` (or of a false version test with
  one branch) is ignored, so the scans skip the group. A
  lookbehind or negative lookahead repeated `{n}` (n at least 1, not
  possessive) is `n` copies of the assertion and no `OP_BRAZERO`, so the
  asserted first code unit scan skips it as it skips one, and a
  quantified `(?!)` is a real assertion there, not `OP_FAIL`.
  So is a negative lookahead whose body only sets options that change
  one, `(?!(?i))`: the study skips it as it skips other assertions, and
  only a body that is empty in upstream's parsed pattern
  (`Lookaround::empty_body`) is `OP_FAIL` to the study.
  The two-character class optimization reads `CASELESS_RESTRICT` where the class is written
  (`(?r)`), and the asserted first code unit refuses a caseless unit of
  0x80 or more without UTF too.
- Repeated copies of a group are charged to the call limits as copies of
  the first evaluation in the start bits. The minimum length measures
  each copy, each a call, as upstream does, until a later copy
  writes nothing to the backreference cache; the copies after it read
  the same cache, so they count as that copy, its length and its calls.
  A copy that brings the branch to 65535 is the last measured, and only
  the copies up to it are charged, as find_minlength() tests
  the branch length before each item.
- Widths. `study::run_width` takes the library's width (the
  analysis reads the IR, so the width is a parameter, not a type). Code
  units are the width's: a character's first and last units are its
  `ord2utf` encoding (in UTF-16 the surrogates of a character above
  0xffff, so a caseless one sets no first unit), the minimum-length bonus
  for a required unit skips a low surrogate after a high one (UTF-16)
  and always applies in UTF-32, a caseless unit is reported caseless
  from 128 in UTF or UCP mode by the Unicode tables, and the asserted
  first unit refuses a caseless surrogate (16-bit). In the wide start
  bitmap bit 0xff stands for 0xff and every unit above it: a unit above
  0xff, `\h`, `\v`, `\R`, every `OP_NCLASS` and `OP_XCLASS` set it, a
  class bitmap is its characters below 256, `\D`-style types are their
  map's complement, and a bitmap of one or two units cannot become a
  first unit through bit 0xff. `\C` in UTF-32 is `OP_ALLANY`. A negated
  class of every character above 255 is an `OP_CLASS` of the others at
  every width (UTF-8 included), not an `OP_XCLASS` without a bitmap.
  The literal facts (below) are 8-bit units; the wide libraries get none.

**Literals (as built).** `analysis/literals.rs` makes cg-pcre2's own
facts for its prefilters (section 9 item 1); no
`pcre2_pattern_info` key reports them. `engine::compile` makes them after
the study, into `Info::literals`, for a pattern that runs on the VM
alone. A pattern with a linear program runs on the VM only in TIER's
window, whose calls build no prefilter, and in the calls the linear
engine sends back, so it leaves `Info::literals` empty and the
prefilter's first build makes the facts from the IR the linear program
keeps (`Program::literals`; the analysed IR with the repeats
auto-possessification changed restored, which gives the same facts).
`Regex::literals()` reports them for every pattern. `prefixes` is a set
of at most 64 literals, each of one to 16 code units, one of which every
match starts with at the reported start. `required` is the longest
literal (at most 16 code units) every match contains, with the least and
greatest distance of its start from the match start (the greatest may be
unbounded). `behind` is the code units every match is preceded
by: outside UTF mode, the body of a positive lookbehind of literal
characters that is the pattern or the first item of its top-level
sequence (`status=` in `(?<=status=)5\d\d\b`), its last 16 units when
longer.

- Each node gets an over-approximation of what it matches, bottom up over
  the arena (no recursion): a set of literals, each the whole match or a
  prefix of it, or "any string"; its length range; and the literals it
  always starts with, ends with and contains. A node's summary lives in a
  pool until its parent reads it.
- Zero-width items (anchors, `\b`, lookarounds, callouts, verbs) match
  the empty string, so `(?<=Sherlock )Holmes` has the prefix `Holmes` and
  `\bfoo` has `foo`. Lookaround bodies are not read, but for `behind`. Backreferences,
  recursion, `\X` and wide classes are "any string" of their length
  range. A positive class of at most 8 characters and a caseless
  character expand to their members, from the IR's sets, so UCP, Turkish
  casing and `CASELESS_RESTRICT` follow lowering. A conditional group is
  the alternation of its branches (`DEFINE` matches empty). `(*ACCEPT)`
  is "any string" for the prefixes and drops the required literal; `\K`
  anywhere empties both facts, because it moves the reported start.
- In UTF mode a character is its whole UTF-8 sequence.
- A sequence extends its exact literals by the next item's; when the set
  would pass 64, they are cut where they are. An alternation over 64
  shortens its longest literals until it fits; a set that only fits as
  the empty string is "any string".
- Every node and every literal built costs one step of a work counter;
  past 2^20 steps the facts are empty. Distances saturate (lower bounds)
  or become unbounded (upper bounds) on overflow.
- The facts are empty under `PCRE2_NO_START_OPTIMIZE`, `(*NO_START_OPT)`
  or optimization flags without `PCRE2_OPTIM_START_OPTIMIZE`, as the
  study's are. `tests/analysis_literals.rs` checks every match of
  testinput1, 2, 4 and 5 against them.

### 4.2 Crates (as built)

| crate | role | `unsafe` |
|---|---|---|
| `cg-pcre2-unicode` | UCD 17.0.0 tables, generated by a tool and checked in (no build-time generation). Today it holds only the version string. | forbidden |
| `cg-pcre2-syntax` | parser, AST, IR, and PCRE2's error codes and texts (`error_tables.rs`, generated by `scripts/gen-errors.py` from upstream sources). Today it holds the error tables, the AST, the parser core and the IR core (4.1). | forbidden |
| `cg-pcre2` | engine and safe Rust API. Today it holds the config facts, the safe API (`Regex`, `CompileOptions`, `MatchOptions`, `MatchOutcome`, `Info`) over the compile pipeline (`engine.rs`, `analysis/`, `compile/`, 4.1), the VM (`vm/`) and the match driver, the linear-time engine (`linear/`, 4.4), the `Budget`, the default character tables and `maketables` (the tables block from a ctype oracle). | forbidden |
| `cg-pcre2-capi` | the `extern "C"` layer: `libpcre2-8.so.0`, and the POSIX wrapper `libpcre2-posix.so.3` (`src/posix.rs`, 4.8) linked from the same archive | allowed, every block documented |
| `cg-pcre2-testdata` | test-only (`publish = false`): runs upstream's testinput files against the safe API (section 8) | forbidden |

`include/pcre2.h` and `include/pcre2posix.h` are upstream's 10.49 headers,
unmodified except for a `cg-pcre2 additions` block at the end of `pcre2.h`.
`ci/header-check.sh` keeps every `PCRE2_*`/`REG_*` definition identical to
Wolfi's `pcre2-dev`. cg-pcre2 does not use cbindgen.

### 4.3 Backtracking VM

The VM runs over a typed instruction `Vec` with index jumps (never byte
offsets). The compiler's programs are well formed by proof (T3), and
`verify_compiled` turns them into a `VerifiedProgram`, running the checks
only in debug builds; hand-built programs go through `verify`'s checks.
Backtracking uses an explicit heap stack that lives in the match data. Captures use an
undo trail. Limits mean what PCRE says (section 7). Verbs, callouts
(`pcre2_callout_block` v2) and variable-length lookbehind follow
upstream.

As built (`crates/cg-pcre2/src/vm/`, `budget.rs`, `tables.rs`):

- **Program.** `Program<U>` is a `Vec<Inst>` plus side tables (classes,
  literal runs, group lists, names, callouts) referenced by `u32` index.
  `verify_compiled` (the compiler's programs) or `verify` (hand-built
  ones) turns it into a `VerifiedProgram`, the only type `exec` accepts.
  The instruction set is a contract and changes only additively.
- **Match state.** The VM's working memory (`vm::MatchState`: the stack,
  trail, slots, memo table and the rest) is boxed in the match data
  (`engine::Scratch`) and made by the first call that runs the VM. A
  match data whose calls the linear engine answers (4.4) never builds it,
  so a consumer that makes a match data per call (Varnish, HAProxy)
  neither builds nor drops it. Until it is made its heap frames size is 0,
  as a fresh state's is.
- **Characters.** `Char`, `NotChar` and `Class` match one character:
  one unit, or in UTF mode a decoded character. Single-unit characters
  never reach the decoder in `vm/unicode.rs`. `Literal` and `AnyUnit`
  match code units, so multi-unit UTF literals compile to `Literal`
  (`AnyUnit`, `\C`, only outside UTF-8 and UTF-16 mode: ABI-031). `.`
  skips continuation units without decoding, as upstream does. Every
  width runs the same code (4.9): decoding is `CodeUnit::decode`,
  with upstream's reading of what it finds invalid
  (`unchecked_char_at`), except that a lone high surrogate in UTF-16 is
  one unit, where upstream's `GETCHAR` pairs it with any next unit
  (ABI-042), and stepping over a character is upstream's
  `ACROSSCHAR`/`BACKCHAR` per width (`exec::across_char`, `back_char`):
  every continuation unit in UTF-8, at most one low surrogate in UTF-16,
  none in UTF-32, so in an unchecked subject a second low surrogate is a
  character of its own. Outside UTF mode a unit is the character of its
  value, above 255 too; the tables' ctype and word tests are false above
  255. Newline tests work on units, including NEL, LS and PS (several
  units in UTF-8, one unit in the wider widths, UTF or not). The test for a
  newline before a position (multiline `^`, the start-of-line skip) under
  `ANY` or `ANYCRLF` in UTF mode is upstream's `was_newline`: it steps
  back over continuation units and reads the character there unchecked,
  so a newline before stray continuation units counts.
- **Captures and loops.** `Save` writes one slot. `Capture` closes a group
  from a start kept in a register, so a group is set when it closes (a
  backreference inside it sees the previous iteration). Registers also
  hold counters for `Repeat` and the start positions that `NullCheck`
  uses to stop an empty iteration of an unbounded loop. Every slot,
  register, `\K` and mark write goes on the undo trail. Writes made while
  the stack is empty are not recorded, because nothing can backtrack to
  them.
- **One-character repeats**. A quantified character, class,
  property, `.` or `\C` compiles to `RepeatOne { min, max, mode }`
  followed by the item, as upstream's `OP_STAR` family. It takes the run
  in one step and pushes at most one `Frame::Repeat`, holding the run's
  current end and either the end at the minimum count (greedy) or the
  counts left (lazy). Backtracking onto it gives back one item (the
  item's fixed width, or one UTF character as upstream's `BACKCHAR`,
  never below the minimum's end) or takes one more. While counts are
  left, a greedy frame stays on the stack with its end changed in place,
  and a lazy one is popped and pushed again; with memoization on, a
  greedy one is too, so that each count's failure is recorded
  ("Memoization"). The run never costs a frame per character; each count
  tried costs one match call, a greedy one's run of give-backs whose
  follower fails at once included ("Hot path"). The other
  modules treat the frame as a
  choice point. A `\X` repeat is a `RepeatOne` in every mode: a lazy one takes one more cluster through `\X`'s step, and a
  greedy one gives back one cluster, to the boundary before the run's
  end that the forward walk found (`unicode::cluster_back`), not
  libpcre2's pairwise walk back. Verus proves that boundary in a
  valid window (GB1). A `\R` repeat is a `RepeatOne`
  in every mode, as
  upstream's `OP_ANYNL` repeats: it gives back one newline, a CRLF
  as one; it takes a CR at the end without the partial check a single
  `\R` makes there; past the minimum, a greedy run stops after such a CR
  without checking the end; and `\R{1,n}` starts with a single `\R`, as
  upstream compiles it. An item upstream compiles to `OP_ALLANY` outside
  UTF mode (`\C`, dotall `.`, `\p{Any}`, a class of every byte, or in
  the 16- and 32-bit libraries a class of every code unit, which the
  compiler emits as `.`) or to
  `OP_ANYBYTE` (`\C` in UTF mode) checks the minimum against the units
  left before taking any: too few fails at once, inspecting nothing,
  `OP_ALLANY` with the partial check at the current position and
  `OP_ANYBYTE` with none.
- **Budget.** One match call is charged for the attempt, for each frame
  pushed and for each backward jump that no frame pushed since the
  previous one has paid for, so a loop iteration costs one call, as
  upstream's. A choice point resumed since the previous backward
  jump pays for the next one too, as its push was charged: an
  alternation's last branch costs no call of its own inside a loop
  either, as upstream's `OP_BRA` tries its last branch in the same frame.
  A fixed count of a non-capturing group is such a
  loop too, so its iterations cost a call each where upstream's copies
  of a one-branch group cost none (ABI-004). A capture group's entry (a `RegSavePos` of a
  register a `Capture` reads) costs one call too, as upstream's
  `OP_CBRA` makes one `match()` call, and pays for a loop's jump back
  as a frame does; not when a recursion into the group just called it,
  as upstream's `OP_RECURSE` runs the group's branches without its
  `OP_CBRA`, nor when the group's next instruction is a `Split`, whose
  frame pays for the branch it starts (a group of alternatives then
  costs one call less than upstream's when its last branch runs,
  ABI-004). A greedy repeat of a class upstream compiles to a
  class opcode (`OP_CLASS`, `OP_NCLASS`, `OP_XCLASS`, `OP_ECLASS`:
  `Class::class_op`, from the IR's class form, but for a class of
  every code unit of the 8-bit library, upstream's `OP_ALLANY`) costs one call more, at
  its minimum count, as upstream's class loop makes one there where a
  character's or a type's goes on without one; a run whose
  give-backs already paid a call pays none for its minimum. A program that loops without consuming input
  therefore stops at `match_limit`, even if it is miscompiled. The only
  frames that cost no call are pushed at most once per frame that did
  (an assertion's restore and closed frames). A recursion's return
  frame costs one, where upstream's return costs none: a chain of returns
  is redone once per level when backtracking re-enters the innermost
  call, so it is work proportional to the depth, kept in the budget
  (ABI-004). The driver resets the count per start position, as
  upstream does. Depth is frames on the stack; a depth limit of 0 or 1
  trips at the first attempt, before its first item, after the match
  limit's check, as upstream's attempt holds two frames before it runs
  anything. Heap is the bytes in use
  for the stack, the trail, the slots and the registers, so
  `heap_limit=0` always trips. The driver checks the slots and registers
  against the limit before its search (`vm::exec::fixed_heap`, which each
  attempt's `prepare` checks again), as upstream sizes its frame vector
  before its start-of-match optimizations, so it trips even on a call
  they end with no attempt. The counts differ from upstream's (ABI-004).
- **Hot path**. The loop matches on the instruction in the program
  rather than a copy, and runs the rare instructions out of line, so the
  dispatch stays small. A step that does not move records no position,
  and the hard-partial stop is one flag set where the end is reached.
  Between attempts the slots and registers are overwritten in place. The
  heap limit is checked against a running slack (the limit minus the use
  last measured and every growth since), measured exactly only when the
  slack runs out, so it trips exactly where a check per push would. A
  trail entry is recorded inline in the writer that records it (the
  slack check, the capacity check and the store); only a full trail's
  growth is a call (`Machine::trail_grow`). A
  `RepeatOne` over a character, a class, `\h`, `\v` or `.` tests units in
  a loop instead of running the item's step, and records what it
  inspected once. A character repeat with a minimum, outside UTF mode,
  first compares the unit it stands on with the character, before it
  decodes its item, and fails there as its run would. A repeat
  of a caseless character or of a class with only a bitmap, outside UTF
  mode, reads its item, mode, `class_rep` and run index from a table
  `verify` decodes once per program (`VerifiedProgram::rep_info`)
  instead of decoding the instruction at each step and each give-back.
  That table has one 20-byte entry per instruction and counts in the
  compiled size, as the class tables below do. A program with no such
  repeat has an empty table and skips the lookup.
  Below 256 a class with ranges or properties is tested
  through a table that `verify` builds for each such class a `RepeatOne`
  repeats, evaluating each distinct property once. The tables count in
  the compiled size through `VerifiedProgram::side_size`, which is added
  to `compile::compiled_size` for `Info::size` and the second
  `max_pattern_compiled_length` check, and units of 256 and above go
  through the class itself. Each table also records whether its class's
  ranges are sorted and apart (`ClassTable::sorted`: proved for a
  compiled program, whose classes copy lowering's normalized sets,
  and checked when the table is built for a program `verify` is given); a class whose table says so, with more than
  `SEARCH_ABOVE` (6) ranges, is searched by a binary search on the
  ranges' ends (`Machine::class_search`, through
  `verify::ranges_search`: at most `log2(K) + 1` of `K` ranges read)
  instead of scanned, so each character tested costs `log K`, not `K`.
  The one-unit repeats make that choice once per item
  (`simple_item` sets `Test::Table`'s flag), so their loops test one
  flag and a small class keeps the plain scan. A class no
  `RepeatOne` repeats (a lone class, or one in a group repeat or an
  alternation) gets a table too when it has more than `SEARCH_ABOVE`
  ranges and they are sorted, only so that `Machine::class_hit` finds
  the flag and searches it. A greedy repeat gives an
  item back by changing its frame in place, charged as the pop and push
  it replaces: a match call, the depth at the frame's height and the
  frame's heap. Outside UTF mode the class loop also remembers, per
  class `RepeatOne` (numbered by `VerifiedProgram::class_runs`, so the
  table's size does not depend on where a repeat sits), where its
  furthest run in the match call stopped and why (`MatchState::runs`).
  Each entry carries its call's number and the subject the attempt saw,
  so a new call or another subject is a miss, never a reset. The driver
  starts a call for each match call and runs its attempts in it
  (`exec_attempt`); a callout, which clears the callout flags, does not
  end it; each public `vm::exec_with` call is a call of its own. The table is charged to
  the heap limit and stays off for the rest of the call once dropped at
  it. A run that reaches a unit of a recorded one ends at the same place
  without a scan. A run is not a match call, upstream's included, so
  `\S*+` scanning to the end once per count of a repeated group at each
  start position was quadratic work that `match_limit` never saw.
  The other one-unit repeats (a class in UTF mode, a character, caseless
  or not, negated or not, `.` and `\C`, each with a one-unit test) have
  entries in the same table: a run records how many items it took
  past its minimum, from where the minimum ended to where it ended, and
  says nothing of why it stopped. A repeat that has its minimum where a
  recorded run starts takes the run whole when the run's items are no
  more than the repeat still wants, and tests the item after it. It stands at the run's end, which
  counts as inspected, so the inspected range is what testing the items
  would have left. A run that starts elsewhere scans, since in UTF mode
  an item's width is not known without decoding it. So `item_run`
  (every such repeat but a character's outside UTF mode) records its
  items past the one after its minimum, from where that one ends, and
  takes a run once it has that item: one recorded from where the item
  ends, or the rest of one recorded from where its minimum ended.
  A search's next attempt, one character on, has its minimum
  where the last one's item after the minimum ended, so it takes that
  run after one test instead of scanning it again (`[^q]*+\d` over
  80,000 bytes of U+00C0: 8 s before, 3 ms after). A UTF-8 character
  above U+007F is a literal, not a one-unit item, so its repeat (`é*+`)
  still scans its run again each time.
  A lookahead whose body is one character test or literal
  run (`(?=@example)`, `(?!\d)`; atomic, not a condition, partial
  matching off) is decided in its `LookStart` step without pushing its
  frame: it charges the match call, depth and heap of the frame and trail
  entries the general path would push, and leaves the trail,
  `last_used`, the inspected range and the callout flags as that path
  does. An atomic or negative lookbehind of one length whose body is
  one such test (`(?<=status=)`, `(?<!\d)`) is decided the same way: it
  steps back the length as the frame path does (a subject too short goes
  to the frame path), runs the body once there, and holds if the body
  matches, with no check of where the body ends, as the frame path and
  upstream's `OP_REVERSE` make none for one length. A greedy `RepeatOne`
  that gives an item back looks at
  what follows it: a character, a literal run, a class at a character
  of one unit, such a positive lookahead with a character or
  literal run as its body, or a `\R` at a unit of its own that
  starts no newline under either BSR setting, that fails on the
  unit at the new end without writing the trail or pushing a frame. It
  then does here what the loop would do (the record of the position,
  that item's charges, what it inspected and counts as used, the
  `BACKTRACK` flag) and gives back the next item, so a run given back
  past a word costs no dispatch per unit. The run's first give-back is
  charged as the kept frame's push (a match call, the depth at the
  frame's height and its heap); each later one is charged a match call
  only, as the frame keeps its height, unless upstream
  possessifies the repeat and cg-pcre2 does not (ABI-029: `declined`
  in the decoded repeats, from the item, the next item and upstream's
  `autoposstab`), whose run stays one call, as upstream gives nothing
  back; none is `declined` once auto-possessification may have spent
  upstream's budget of 1000 calls (`possess::run_width`: its own count
  and the calls upstream spends again where two paths of a walk meet,
  each meeting counting what the first walk from there took, reach
  1000; `Rewalk`), after which upstream possessifies nothing. So the run
  costs a call
  per item given back, as upstream's loop makes for a repeat it leaves
  unpossessed (ABI-004), and nested greedy repeats stay within the match
  limit: when the run cost one call in all, each charged call of
  an outer repeat bought an uncharged walk of the inner one, and
  `.+.+.+%\x00(?C1)` on 400 `e` ran 9.75 s past the default limit that
  stops libpcre2 in 0.09 s. `tests/vm_core.rs` pins the smallest limits that let a set of
  patterns succeed, and checks the one-step lookaheads and lookbehinds
  and the give-back failures against the general path.
- **Memoization** (`vm/memo.rs`; Davis, Servant and Lee, "Using
  Selective Memoization to Defeat ReDoS", IEEE S&P 2021). The VM
  remembers the states `(pc, pos)` from which matching failed and never
  explores one twice, so a pattern with lookaround or atomic groups but
  no backreferences backtracks in time linear in the subject times the
  program size, but for a repeat's give-backs, which stay charged
  (*Recording*). The rules:
  - *Eligibility* is computed by the verifier (`memo::Plan`, kept in the
    `VerifiedProgram`): no backreference, recursion or subroutine call,
    condition, verb, callout (explicit or automatic), `\K`, script run,
    non-atomic assertion or `(*scan_substring:)`. The memo points are
    the `Split`s that more than one edge reaches (loop heads and joins, as
    the paper selects them) and the instruction each `RepeatOne` goes on
    to; a program with one repeat, no such split and no backward edge
    (`\b\w+(?=@)`, but not `(a+)+b`) reaches no state twice in an
    attempt and does not memoize, nor does one with no choice point:
    no `Split`, no `RepeatOne` that is greedy or lazy with `min`
    below `max`, and no counted group (`Repeat`) with `min` below `max`
    (`(\d{4})-(\d{2})-(\d{2})`, but not `(?:ab){0,2}\d{2}c`). Its
    attempts never backtrack, so its searches skip the warm-up's path. An
    instruction inside a lookbehind body is not one (the body must end
    where the assertion started, which the key does not hold), nor one
    where a loop counter (`Repeat`) is live. A state inside a nullable
    unbounded loop is used only while the position is past the start
    register its `NullCheck` will read (a backward liveness analysis
    lists those registers), so the check cannot fire on what follows.
  - *Recording.* A state fails when backtracking passes it: it pops the
    state's `Frame::Repeat`, or, for a state whose last branch runs with
    no frame (a memoized split's second branch, after its `Frame::Memo`
    is popped, and a repeat's last count), it pops below the stack length
    noted when that branch began. A cut that removes the frame or goes
    below the note (an atomic group or atomic assertion whose end the
    state reached) records nothing, which is what makes atomic groups and
    lookahead safe: a failure recorded inside one never depended on what
    follows it. A memoized split pushes a `Frame::Memo` in place of its
    choice point and the notes live in the memo memory, so the stack,
    the depth and the match calls never exceed what the search charges
    without memoization. A skipped give-back of a greedy `RepeatOne`, or
    a skipped count of a lazy one, is still charged the match call
    libpcre2 makes for it, as it is skipped (a give-back down to the
    minimum only for a class repeat) (`Machine::memo_skip` in
    `Machine::repeat_back`, and `Machine::lazy_count`);
    other skipped states only take calls away. So a repeat that gives
    back over the rest of the subject each time it is entered, at each
    of N positions (`^(?:a+)+(?=b)`, `^(\w+\s?)*(?<=x)$`, or
    `^(?=...)a*?.*[xy]`, whose lazy `a*?` re-enters `.*` at each count),
    charges about N²/2 calls and trips the match limit about where
    libpcre2's search does, where its skips alone would take quadratic
    time and never trip.
  - *Sessions.* The table (one bit per memo point and position, in
    chunks of 64 positions) lives in the `MatchState` and is kept across
    the attempts of one driver call (same program, subject, start offset,
    flags and bounds, increasing start positions, after a no-match), so a
    loop retried from every start position is linear too. The driver's
    per-call reset of the callout flags starts a new session, as does
    `NOTEMPTY` or `NOTEMPTY_ATSTART`, which makes the match test depend
    on the attempt's start. There every attempt warms up and refills a
    table as long as the subject, which would make one call quadratic
    with no attempt near the match limit, so memoization switches on at
    most 4 times in such a call (`CALL_RESTARTS`, counted across its
    per-attempt sessions); its remaining attempts run without it, each
    bounded by the match limit as on libpcre2. Chunks below the
    current start are dropped.
    A program without memo points never looks at the session; a table
    it finds in the `MatchState` gives way at its first heap check that
    would trip.
  - *When.* Never with partial matching, and never when the match or
    depth limit is below upstream's default 10,000,000 (section 7). It
    switches on once the search has charged more than 1,000 match calls
    plus the program size times the span inspected (the span is the
    furthest the search has looked), so ordinary searches never pay for
    the table, and off again for the rest of the search if two attempts
    and as many calls again later it has found no state in it. While it
    warms up, an attempt gets at most 8 KiB of heap slack, so the heap
    check it already makes when the slack runs out (about every 256
    frames) checks the warm-up too, and an attempt without memoization
    pays nothing for it; the next attempt of the same search carries over
    only the count, with a few comparisons. While it warms up, the
    program's native code may answer an attempt first, within a cap that
    does not grow with the subject: 1,000 + 16 x size match calls at the
    call's first attempt, 16 x size at a later one (BT-memo,
    section 4.7's backtracking profile); it
    charges one match call, as the attempt's start does. A memoizing program's
    attempts run out of line (`exec_memo`), in one copy of their own
    instance of the loop (`run::<true>`, whose hooks check whether
    memoization is on), so the loop of a search without memoization
    carries none of its code. Once memoization is off for the rest of a
    driver call (limits, partial matching, a dropped table, no hits,
    `NOTEMPTY`'s restarts used up), the
    call's remaining attempts skip the set-up and run that ordinary loop.
    Even so, the memoizing path's presence costs the VM workloads that
    never memoize a few percent of throughput (measured when it was added).
  - *Memory.* The table and the notes grow with `try_reserve`, are
    charged to the heap limit as matcher memory, and are capped at 32
    MiB. When they cannot grow, or another structure needs the heap they
    hold, they are dropped and the search goes on without them, so
    memoization never makes `heap_limit` trip.
  - *Observable effects* (ABI-021): limits trip later or not at all. A
    skipped state's inspected text was counted when it was explored,
    which within an attempt keeps the match's bounds (`allusedtext`)
    exact; an attempt that matches after skipping states from earlier
    attempts runs again with an empty table, which costs no more than
    without memoization, so its bounds are exact too.
    A possessive loop retried from each start position stays quadratic:
    its iterations end in the group's cut, so no state inside it is ever
    known to fail. `tests/vm_memo.rs` runs testinput1, 2, 4 and 5 with
    and without memoization (the per-thread switch
    `vm::memo::set_mode`).
- **Extensions.** `assert`, `recurse`, `verbs`, `callout` and `unicode`
  each export `step`, and the first three also export `backtrack`.
  `backtrack` handles their `Frame::Group` frames, after the trail has
  been undone to the frame's mark. They use the `Machine` helpers, which
  keep every write on the trail and every push on the budget.
- **Callouts** (`vm/callout.rs`). `Callout` builds a
  `CalloutBlock` from its `CalloutPoint` and the machine (attempt start,
  position, `capture_top` and `capture_last` from the slots, the sticky
  `nomatch_mark`, which upstream passes too) and calls the handler; with
  none it is a no-op. 0 continues, above 0 backtracks, below 0 ends the
  match with that code (the mark `pcre2_get_mark` then gives is the
  sticky one), except `PCRE2_ERROR_PARTIAL`: as in upstream's
  interpreter it ends the search, which answers the partial match
  `PCRE2_PARTIAL_SOFT` recorded before it, or no match (under
  `MATCH_INVALID_UTF` the fragment's search, and the next fragment
  follows). The handler borrows the slots read-only. The
  flags live in `MatchState`: `STARTMATCH` is set when an attempt starts,
  `BACKTRACK` on every backtrack (so it carries into the next attempt
  after a failed one), and a callout clears both. Upstream also sets
  `BACKTRACK` when an assertion succeeds (ABI-012). String callouts are
  laid out per pattern as upstream's code stores them (delimiter, text,
  NUL; `callout::string_table`). The C layer (`cg-pcre2-capi/src/callout.rs`)
  builds the `pcre2_callout_block` per call, with `offset_vector` in a
  scratch ovector refilled from the slots each time (pair 0 and pairs from
  `capture_top` on unset), so a callout's writes never reach the engine;
  the same trampoline serves `pcre2_dfa_match` and the matches of
  `pcre2_substitute`.
- **Driver** (`driver.rs`). `driver::run` is `pcre2_match` around the VM,
  generic over the code unit (`Pattern<U>`):
  upstream's argument checks, the UTF subject check (`CodeUnit::validate`,
  from `max_lookbehind` characters before the start offset by
  `CodeUnit::back_chars`; a start offset on a low surrogate is
  `BADUTFOFFSET`, or `UTF16_ERR3` at offset 0), the start-position loop
  (anchoring, offset limit, `FIRSTLINE`, the UTF and CRLF advances, the
  `Skip`/`Commit`/`Prune` outcomes) and the ovector. It reads the pattern
  options from `Program::compile_options` and the rest from
  `PatternFacts`. With `MATCH_INVALID_UTF` it matches each valid fragment
  in turn, with `NOTEOL` before an invalid sequence and `NOTBOL` after
  one, as upstream does; a no-match or partial match (even after
  `(*COMMIT)`) in one fragment goes on to the next. Upstream's interpreter
  validates the rest of the subject on every call to find the first
  fragment's end, which makes a loop of calls over a long subject
  quadratic. The engine's path (`run_with_prefilter`) instead finds
  it as the search reads (`driver::Horizon`), when nothing can observe a
  search running twice and the end matters only where the search reads:
  no callouts, no partial matching, no `ENDANCHORED`, no `FIRSTLINE`. The
  search then runs over the whole subject, where the VM finds no
  character in an invalid sequence, and before each attempt validates
  what the attempts before read (the furthest unit inspected or stood at,
  or counted as used for the recursion loop check) and what the
  start-of-match optimizations compared with the end (the attempt
  position, the minimum length, the required unit the scan found, or its
  scan limit). A scan that finds nothing in the rest finds nothing in the
  fragment either. If the fragment ends within that, or the search ends
  without a match in a subject with an invalid sequence after the start,
  the call runs again with the end known (`FirstEnd::Known`), so it gives
  what the check gives. A search that ended where the first code unit,
  the start bitmap, the required unit, the minimum length, the offset
  limit or the prefilter ruled out the rest of the subject needs no later
  fragment, and does not validate the rest (`SearchResult::exhausted`);
  after the prefilter, a later fragment's first attempt, which would
  fail, is not made (ABI-004). The offset limit rules out by position,
  and the step past a failed attempt may have skipped continuation units
  over the unknown end, which the search on the fragment would have
  tried, so a search it stopped validates up to the limit and runs again
  if the fragment ends within it. An attempt that has read up to
  the fragment's end is run again however it ends, so the VM stops it at
  the first backtrack after it reads there (`exec::LAZY_END`) rather
  than letting it backtrack to its match limit, a memoizing
  attempt as any other. The restart is its own result
  (`driver::Ran`), not an error code, since a callout's error can be any
  negative `int`. The check, the fragment and the restart are proved to
  be the eager check's (LZ1); the search loop and the VM's loop inlined into it
  stay one copy. `driver.rs` tests this against the eager check over
  random patterns, subjects, offsets and options at every width. The VM gets the whole
  subject plus `vm::Bounds`: characters stop at the fragment's end
  (`end_subject`) while `\z` and `\Z` test the subject's end
  (`true_end_subject`), and lookbehind, `\b` and `\X` stop at a floor
  (`check_subject`): the fragment's start, or for the first fragment
  where the UTF check started (`max_lookbehind` characters back, or after
  continuation units skipped at the start or an invalid sequence in the
  lookbehind region). Every UTF-checked match has that floor; without a
  check it is 0. `Info::max_lookbehind` is upstream's: the longest
  lookbehind branch, at least 1 with `\b`, `\B` or `\A` (`engine.rs`).
  Before each attempt it runs upstream's start-of-match optimizations
  from the study's facts in `PatternFacts`: the
  first code unit or start bitmap (or the start-of-line rule), the
  required code unit within `REQ_CU_MAX`, the minimum length, the
  anchored first-unit check and the `FIRSTLINE` scan limit; their facts in
  code units (`StartOpt`) are made once per code object, in
  `engine::Program`. A full compile of a pattern with no callouts,
  verbs or limits of its own, not in UTF mode, whose study has no first
  code unit or start bitmap, also makes facts from its program
  (`StartOpt::from_program`, SO1 route B'), each checked over it:
  the start bitmap and first unit `vm::starts` derives, the gate's
  minimum length and the study's required unit and start-of-line rule.
  It keeps them only where they skip every start the study's skip
  (`StartOpt::dominates`, a type invariant of `engine::Program`): the
  minimum length is the study's (`min_dist` charges a back reference
  nothing, so where it is lower they are not made), and the study's
  required unit and start-of-line rule are kept. A call takes them
  (`Program::start_opt_for`) when it keeps the default match, depth and
  heap limits and does not match partially; any other call takes the
  study's. So those calls skip a superset of upstream's starts, never
  fewer: an attempt upstream makes that reaches the default limit can be
  skipped, which ABI-004's counts cover. The unit
  scans use `memchr`: `memchr2` for both cases of a caseless unit
  (so upstream's per-case "found at" memory is unneeded, as the earlier
  of the two is the same position), and `memchr`/`2`/`3` for a start
  bitmap of at most three units. A larger bitmap whose units are all
  ASCII and form one or two runs (`[0-9]`, `[0-9a-f]`) is scanned eight
  units at a time (`driver::find_in_ranges`: a word's bytes tested
  against both runs' bounds at once, the last units under eight against
  the bitmap itself); any other larger bitmap is a byte loop. The
  16- and 32-bit libraries scan with loops, as upstream does: a unit above
  255 tests bit 255 of the start bitmap, `REQ_CU_MAX` is 2000 units
  rather than 5000, and a caseless unit's other case comes from Unicode
  above 127 in UTF or UCP mode (8-bit: UCP without UTF only), from the
  tables below 256, and is the unit itself above 255 otherwise. The
  generic scans reach `memchr` and the prefilter for `u8` through
  `driver::as_bytes`, which views `&[U]` as `&[u8]` without `unsafe`
  (`Any` on a `'static` function-pointer type; the test is a constant), so
  the 8-bit instantiation runs what it ran before. The study
  leaves those facts empty when start optimization is off, so the driver
  needs no flag of its own. The study's anchoring (`PCRE2_ANCHORED` in
  `Info::all_options`) anchors the search even then, as upstream. Caseless
  units get their other case from the program's tables, or from Unicode
  above 127 in UCP without UTF, truncated to a code unit as upstream's
  cast does.
  After them comes cg-pcre2's own literal prefilter (`prefilter.rs`,
  design 9 item 1), built on first use from the literal facts
  (`Program::literals`: `Info::literals`, or for a pattern with a linear
  program the facts made then from its IR; `Regex::literals()`) and kept in
  `engine::Program` (`OnceLock`): `memchr::memmem` for one prefix,
  a verified pair scan for a set of more than eight whose first two units
  each fold to at most four values (`Prefixes::Pair`: a candidate where
  both units match, then the literals compared there), `aho-corasick`'s
  packed Teddy searcher (leftmost-first; its automaton where Teddy is
  unavailable) for any other set, `memmem` for the required
  literal, whose distance range bounds where a match can start, and
  `memmem` for the units before the match (`behind`) followed by the
  prefix when there is only one (which then needs no searcher of its
  own), searched from that many units before the position (into the
  subject before the start offset, as a lookbehind reads). Single-unit
  prefixes where the study found a first unit or bitmap, a single-unit
  required literal at an unbounded distance, and a required literal at the
  match start that the prefixes imply build nothing. The code object has
  a prefilter only without callout points and verbs (`(*FAIL)` too), and
  without recursion or subroutine calls: a call can come back to
  the same position, which upstream reports as `PCRE2_ERROR_RECURSELOOP`
  (or, with `PCRE2_DISABLE_RECURSELOOP_CHECK`, a limit) in an attempt it
  makes because its required code unit is present, where the whole
  required literal is not (`(?R)THEmmm` on `mmmmmm`). The rule is the IR's
  `has_recursion`, wider than the calls that can loop, as the price of
  keeping it simple; the start-of-match optimizations themselves are
  upstream's and skip only what upstream skips, but for the facts made
  from the program above, which a call with the default limits takes and
  which skip a superset of upstream's starts. And
  a search uses it only when matching neither partially nor anchored,
  without `FIRSTLINE`, and with no match, depth or heap limit below the
  build's default (from the match context or the pattern), as a skipped
  attempt could have reached it (upstream's testinput15 tests exactly
  that); with start optimization off the facts are empty. Where a first
  code unit, a start bitmap or the start-of-line rule already picks the
  positions, it starts after the call's first failed attempt, so that
  attempt and any limit it reaches are as without it. Those scans often
  stop where a prefix starts, so up to eight prefixes are compared there
  before any search. When it proves that no
  match starts before a later position, the loop moves there as if every attempt before it had failed: past
  continuation units, and for the LF of a CRLF that the CRLF advance
  steps over, to the CR, where it fails without an attempt; upstream's
  optimizations then run again. The attempts are those made without it,
  less the ones it proved fail (`driver.rs` tests this over random
  facts). Not finding a candidate ends the search. Each
  `MATCH_INVALID_UTF` fragment is searched on its own. Under the default
  limits, a limit an attempt at a skipped position would reach becomes a
  no-match (ABI-004). The facts count a UTF-mode `.` or `\N` as at most
  four units, but on a `NO_UTF_CHECK` subject the VM's dot also takes any
  stray continuation units (design 6 rule 6), so there, in a pattern with
  such a dot (or an item the VM runs as one), the required
  literal's distance bounds the start only when it is fixed;
  without one it bounds it as on a checked subject
  (`Required::max_unchecked`). The
  facts are UTF-8, so the prefilter is 8-bit only; the
  wider widths will run without one (4.9 rule 4).
  `prefilter::without_prefilter` turns it off on one thread, for the
  differential test (`tests/prefilter.rs`).
  A program that starts with a tables `\b` or `\B` fails at once
  wherever the units on either side decide the boundary against it (each
  a character of its own: below 128 in UTF mode), after one match call
  and no frame. Once an attempt in the fragment has failed (so the
  limits, the same in each such attempt, cannot trip), the loop steps
  over those positions a unit at a time, without the VM, stopping where
  a failed attempt would not go on to the next unit (the CRLF advance
  after a CR, continuation units), as the optimizations never apply the
  CRLF advance to a position they pass over. It does so when that is
  unobservable: no callout points or verbs (the prefilter's
  condition, less its recursion rule), no memoization (each attempt counts toward its warm-up), no
  partial matching, not anchored and not `FIRSTLINE`. It does so before
  the optimizations when their scans would stop at every unit of a word
  (no first code unit, start-of-line rule, prefilter or memchr bitmap),
  so they run once per word, and otherwise at the positions they find.
  `driver::without_boundary_skip` turns it off on one thread, for
  `tests/driver_boundary.rs`, which compares every width with and
  without it. Upstream runs those attempts, so this is cg-pcre2's own, like
  the prefilter; in `\b\w+...` scans of text it removes most attempts.
- **Partial matching** (`pcre2partial`). Upstream's
  `SCHECK_PARTIAL` is `Machine::end_reached`, which `char_at` calls at
  the end of the characters, so every character test (and `\b`, `\X`,
  `\R`, backreferences) gets it; `.`, `\C`, literal runs and the anchors
  call it themselves, and so does a reference to an unset group at the
  end (one repeated from zero is skipped when its group is unset, as
  upstream's, so it never checks). It counts when the position is past the leftmost
  unit inspected, or when the pattern has a lookbehind or can match an
  empty string (`allowemptypartial`); `\z`, `\Z`, `$` at the end and a
  CR that could start a CRLF newline always count. The machine tracks the
  leftmost and rightmost units inspected after every step (a position
  before the attempt's start comes from a lookbehind) and in `char_at`
  and `char_before`; a literal run that fails counts the text up to and
  including the first unit that differs, as upstream's `OP_CHAR` items
  move past each unit they compare. The C ABI reports these bounds
  through the cg-pcre2 additions `cg_pcre2_get_leftchar` and
  `cg_pcre2_get_rightchar` (`pcre2test`'s `allusedtext`). Hard partial matching ends the attempt after the
  step that reached the end (`Outcome::Partial`); soft reports
  `Inspected::hit_end` and the driver keeps the first such attempt,
  returning it only if nothing matches.
- **Recursion** (`vm/recurse.rs`). A call pushes a record on the ext
  stack (return address, call position, enclosing record, return list,
  `capture_last`, and a copy of every slot and register), then a call
  frame. The record's words are charged to the heap limit and given
  room at once (`Machine::reserve_ext`), then written with no
  check each: the 8-word header and the registers in one copy each
  (`Machine::extend_ext_within`, `extend_ext_regs_within`), the slots
  one encoded word at a time. `MatchState::recursion` names the innermost record. `GroupEnd`
  for that record's group pushes a return frame and restores the caller's
  slots (except the 10.47 return list), registers and `capture_last`
  through the trail. Recursion is not atomic: popping the return frame
  re-enters the call, and popping the call frame drops the record. The
  loop check compares the subject position and upstream's `last_used_ptr`
  (`MatchState::last_used`: the furthest position a failure, an
  assertion's end or a `\b` look-ahead reached) with those of the
  innermost active recursion into the called group. A failing
  one-character item counts the character it tested, as upstream's items
  move past it before testing it (`OP_CHAR` one code unit; not a caseless
  character below 128 or `.` at a newline, which test in place).
  Upstream compiles every character written caselessly to `OP_CHARI`,
  even one with no other case, so the compiler makes such a character
  a `CharCaseless` of its own, never part of a `Literal` run (`(?i)1`
  and `(?i)12`). Outside UTF mode, and below 128 in it, its
  failure tests in place, and above 127 in UTF mode it counts the whole
  character, as `OP_CHARI` decodes it.
  A greedy repeat that stops at a character does not count it, as
  upstream's. One that fails in its minimum or a lazy step counts it as
  upstream's loop for the item does (`Machine::note_repeat_failed`): a character (one unit), a negated character, a class, a
  property, `\h`, `\v` and `\R` count it; a caseless character, a
  longer character, `.` and, outside UTF mode, a caseless negated
  character do not. A class records where its upstream opcode tests in
  place (`Class::in_place`, from the IR's `ClassShape`): `\d`, `\s` and
  `\w` (`OP_DIGIT` and friends, not under UCP) do so in the minimum but
  not in a lazy step, except `\D` in UTF mode; `[aA]` (`OP_CHARI`) and,
  outside UTF mode, `(?i)[^a]` (`OP_NOTI`) do so in both. A repeated
  character written caselessly is the item upstream's opcode implies:
  `CharCaseless` (`OP_CHARI`, even `(?i)1` with both cases equal), or in
  UTF or UCP mode a `CaselessSet` for one with a caseless set
  (`PT_CLIST`), matching the same characters.
  Four more places follow upstream's frame returns. A
  lookbehind too near the start fails inside its own frame, so outside
  UTF mode its position counts (`split::behind_short`; in UTF mode the
  walk back stops at the floor, below what counts already). A
  `(*scan_substring:)`'s end is no return and counts nothing
  (`look_end`). In a program with a call, two kinds of loop carry a
  used marker, a `Repeat` whose exit is the next instruction
  (`compile::used_marker`, so either way it goes on there), reading
  the loop's counter or, in a star or plus loop, its empty check's
  register. A possessive group repeated without limit (upstream's
  `OP_BRAPOS`, whose iterations end with an `OP_KETRPOS` return), when
  its body can match empty, ends each iteration from the `max(min, 1)`th
  on with a greedy one, which counts the position (`Machine::counted`);
  a body that cannot ends each iteration on what it matched, which
  counts already. A greedy or possessive repeated
  backreference with a range (upstream's `OP_REF` repeat, which stops
  in place past its minimum) has a lazy one before the reference,
  whose failure past the minimum then counts nothing
  (`Machine::quiet_fail`); such a loop is counted, so that the marker
  has a counter, unless it is a star.
  `MatchState::innermost` names that recursion for each group and each
  record keeps the one it replaced, so the check is one lookup, not a
  walk up the chain of calls; it was charged one match call per record
  walked, which made `(?3)` inside a chain of `(?1)` calls cost the
  chain's length.
- **Assertions and atomic groups** (`assert.rs`, frame layout in its
  module doc). `AtomicEnd` and an atomic `LookEnd` cut the stack back
  to the open frame: the choices go, the captures stay. A standalone
  negative assertion whose body matched also undoes the trail to its
  open frame. A condition whose body matched (positive or negative)
  keeps the captures and the mark but puts back the match start (`\K`),
  and an assertion ended by `(*ACCEPT)` puts back the start and, if it
  is a condition, the mark, as upstream copies only those out of the
  assertion's frame; the values to put back are two no-op trail
  entries written right after the open frame. A non-atomic assertion (`(*napla:...)`,
  `(*scan_substring:)`) pushes a closed marker instead and keeps its
  choices, unless `(*ACCEPT)` ended it (a lookbehind compiled
  per branch ends its outer lookahead with a second `(*ACCEPT)`,
  compiler bullet above). Conditions are always
  atomic, as upstream. Lookbehind steps back up to `max`
  characters (upstream's `BACKCHAR`, never before offset 0) and tries
  each length from longest to shortest; a variable-length body must end
  where the assertion started. A fixed-length body is not checked, as
  upstream's `OP_REVERSE` is not: a conditional group without a "no"
  branch measures as its "yes" branch but may match nothing.
  `(*scan_substring:)` makes the machine's subject
  end where the group ends and clears `NOTEOL` while its body runs; a
  frame restores both, and once it has succeeded another frame below its
  closed marker sets them again when backtracking re-enters the body.
  As upstream's `OP_KET`, a body that ends normally puts back
  the subject's end but leaves `NOTEOL` cleared until backtracking
  passes back over the assertion; `(*ACCEPT)` puts it back at once.
  `Machine::in_scs`, not `NOTEOL`, decides whether `\z` and `\Z` see
  the scanned group's end or the true end of an invalid-UTF fragment.
  A match whose start is after its end or before the start offset (a
  `\K` reached inside a lookaround through a subroutine call) is
  `PCRE2_ERROR_BAD_BACKSLASH_K` without
  `PCRE2_EXTRA_ALLOW_LOOKAROUND_BSK`, as upstream checks it.
  An atomic assertion's end finds its open frame by a scan from the top,
  which the cut that follows pays for; when the frames it walks over stay
  on the stack (a lookbehind body that ended at the wrong place), each is
  charged as a match call. A non-atomic assertion's end reads its open
  frame's index from `MatchState::open_look`, which its start sets and the
  trail restores, so re-entering a large body does no scan. As
  upstream calls `match()` once for a non-atomic body and, for
  `(*scan_substring:)`, once more at its end, the closed marker costs a
  match call only for `(*scan_substring:)`, and its restore frames none;
  they cost depth and heap (ABI-004). Backreferences read the capture
  from the whole subject; caseless comparison is `unicode::caseless_backref`
  (the tables' `lcc`, or per character through the caseless sets in UTF
  and UCP modes). A caseless reference written under an inline `(?r)`
  that the pattern-level options do not match compiles to
  `BackrefCaseless`/`BackrefListCaseless`, which carry the extra case
  bits in force, as upstream's `OP_REFI` flags do.
- **Verbs** (`vm/verbs.rs`, whose module comment has the details). Each
  verb except `(*ACCEPT)` pushes a verb frame. Backtracking onto
  `(*COMMIT)`, `(*PRUNE)`, `(*SKIP)` or `(*THEN)` drops the frames above
  the verb's boundary, which is an open recursion, an enclosing lookaround
  (for `(*THEN)` any, for the others a negative one or a condition) or,
  for `(*THEN)`, the innermost `ThenBranch` frame. The boundary's owner
  then decides what the failure means. The owners of the dropped frames
  are called too, so they can restore state kept outside the trail, but
  their decisions are ignored. With no boundary the attempt ends
  with `Outcome::Commit`, `Prune` or `Skip`. The compiler brackets the
  alternatives of a group that directly contains `(*THEN)` with
  `Verb::ThenBranch` and `Verb::ThenGroupEnd`, and closes open captures
  before `(*ACCEPT)`. Verbs recognise the other modules' frames by the
  instruction at their `pc`. `(*ACCEPT)` in a recursion cuts the frames
  pushed since the call, keeping the call frame for the return to pair
  with. `(*ACCEPT)` finds its lookaround or call by walking the
  stack down, uncharged; with no recursion open (the VM's recursion
  register, as upstream's `OP_ACCEPT` reads `Fcurrent_recurse`) and
  no lookaround around the verb it stops the walk once it has read as
  many frames as the program has instructions, reading the program
  below the verb instead, so a refused empty `(*ACCEPT)` in a loop
  under `NOTEMPTY` stays linear. A `Look` frame points at its `LookStart`,
  and the one kept while the body runs has `aux` 0. A `Recurse` frame
  points at its `Recurse` (a call) or at the `GroupEnd` it returned
  through. `(*SKIP:NAME)` with no matching mark makes it and
  the earlier `(*SKIP:NAME)` frames inert. Upstream re-runs the attempt
  instead, which gives the same result within the attempt unless an
  earlier `(*SKIP:NAME)` acted (found its mark or an open call) and the
  attempt went on, its skip confined by a negative assertion or the call:
  then the run ends with no match and `exec_attempt` runs the attempt
  again at the same start, as upstream (`MatchState::skip_end`,
  `exec::rerun`). Upstream also
  carries the ignore count over a forward `(*SKIP)` into the next attempt,
  so cg-pcre2 counts the `(*SKIP:NAME)`s each attempt runs
  (`MatchState::skip_count`) and keeps the count to ignore
  (`MatchState::skip_ignore`) after a forward `Outcome::Skip`, clearing it
  after any other outcome and once per match call. Upstream never
  re-runs an anchored attempt, or a `FIRSTLINE` one at a newline; there
  (`MatchState::no_rerun`, set by the driver) a `(*SKIP:NAME)` with no
  mark ends the attempt with no match, and the count carries into the
  next `MATCH_INVALID_UTF` fragment. A `(*SKIP:NAME)` finds
  its mark by the names up to their first NUL, as upstream's
  `PRIV(strcmp)` compares them: `n\0x` names the mark `n`. It does
  not find a mark set in a finished iteration of a `*+`, `++` or `{n,}+`
  group (from the `n`th iteration on):
  in a pattern with a `(*SKIP:NAME)` each iteration ends with an unnamed
  `(*MARK)` that makes the iteration's mark frames inert, as upstream's
  `OP_KETRPOS` drops them (design-verbs.md item 4). The mark on the
  matching path is
  trailed. `MatchState::nomatch_mark` keeps the last name seen, through
  backtracking and across attempts. The driver clears it once per match
  call and reports it for a no-match. A call the VM ends with an error (a
  callout's negative return, `PCRE2_ERROR_NOMATCH` included, or a limit)
  leaves it in the match state (`MatchState::error_mark`), and the C API
  gives it to `pcre2_get_mark`, as upstream sets the match data's mark
  from its `nomatch_mark` for every result but a match. An error
  before the first attempt (a UTF check, `PCRE2_ERROR_BADUTFOFFSET`, the
  offset limit, partial matching with `PCRE2_ENDANCHORED`, the early heap
  limit) leaves the match data's mark as an earlier call left it, as
  upstream's does, but only while it points into the call's own pattern,
  which the match data then holds; another pattern's mark becomes NULL
  (ABI-050). That test runs before any engine does, too
  (`matching::before_engine`), which also sets the match data's
  return code to `PCRE2_ERROR_INTERNAL`: a call that returns sets both
  again, and one the engine's panic ends (`guard`'s
  `PCRE2_ERROR_INTERNAL`) leaves no mark into a pattern the call already
  dropped and no earlier call's return code. `pcre2_dfa_match` and
  `pcre2_substitute`'s matches run the same step.

### 4.4 Linear-time engine

Patterns made only of regular constructs run on a linear-time engine by
default, with identical leftmost-first results, and an opt-out exists
**[2026-10-22]**. Captures, classes, anchors and single-unit look-assertions
are eligible. Backreferences, general lookaround, atomic groups, recursion,
conditionals, verbs, callouts, `\X`, `\R` and partial matching go to the VM.
`regex-automata` is acceptable as a vetted dependency where its look-set
maps exactly. PCRE-specific assertions are handled in cg-pcre2's own code.

As built (`crates/cg-pcre2/src/linear/`):

- **Lowering.** The IR is lowered to a `regex-syntax` `Hir` as it was
  before auto-possessification (`lower.rs`, whose module comment lists
  what maps), and the pattern runs on `regex-automata`'s meta engine
  (pinned `=0.4.18`, `regex-syntax =0.8.11` without its parser or
  tables). Classes are the IR's own sets as ranges (`class.rs`), so they
  are exact; in UTF mode the surrogates in a set become their `ED xx xx`
  byte forms, so an unchecked subject's encoded surrogate matches as it
  does in the VM (4.6). One node that does not map sends the whole pattern to the
  VM. Under a newline convention of more than one unit (CRLF, ANY,
  ANYCRLF) so does anything that reads the newline (`.` without DOTALL,
  `\N`, `$`, `\Z`, the multiline anchors, `PCRE2_FIRSTLINE`); the CRLF
  advance skips only the LF of a CRLF after a failed attempt at the CR,
  so a match the linear engine finds there goes to the VM, and any other
  is the VM's. So do nesting deeper than 64 (the `Hir`
  compiler recurses), patterns over 100,000 expanded items, and patterns
  whose PikeVM search state (two slot tables of every capture slot for
  every NFA state, `linear::pikevm_term`) would pass 256 MiB: that state
  grows with the NFA's states times its capture slots, not with the
  subject, and under the default heap limit nothing else caps it. A run of
  characters in a sequence is lowered as one literal, which is what
  `Hir::concat` makes of single characters, and a class without UTF is
  read from the set's bitmap below 256.
- **The `Hir` is built on first use.** regex-syntax allocates
  per node, so building and dropping the `Hir` was about a quarter of
  `pcre2_compile` for an eligible pattern, and many compiled patterns
  never reach this engine. The lowering is generic over what it builds
  (`lower::Build`): `engine::compile` runs it building nothing
  (`lower::check`), which decides eligibility and the facts the
  dispatcher reads, and the code object keeps the IR (each repeat
  auto-possessification changed given back its written greed) and the
  tables. The first linear match lowers the same IR again, building the
  `Hir`, with the automaton, in the one `OnceLock` (`Linear::regex`),
  which takes the worst-case state count from it. The automaton does
  not keep the `Hir`: the builds that wait for their first use (the
  meta engine, the one-pass table, the dense DFA) lower it again
  (`Linear::hir_again`), as the kept `Hir`s were a third of what
  ModSecurity's CRS patterns hold. No decision reads what was built,
  so both runs take the same path, which a debug assertion on the facts checks. The check counts
  the bytes each node it would build takes (`lower::Dry`: a node, its
  literal bytes, a class's ranges, each surrogate byte form; a counted
  repeat's child once per copy the NFA compiles of it, `max` for
  `{min,max}` and `min` for `{min,}`), and a call
  whose heap limit is below that sum goes to the VM without lowering
  (`Linear::lower_fits`, which the lean routes test too), built
  or not, so the first linear match's lowering answers to the heap
  limit as the search state does. A sum above `LOWER_KIB_CAP` (32 MiB)
  gives no linear program at all (`Pending::new`), so the default
  limit builds nothing for it either; the largest sum among the
  testinput files and the real-world corpora is 3,662 KiB. Eligibility,
  `Linear::accepts` and every result are as before; `every_group_set`,
  `peeks_back` and `peeks_ahead`, which read the `Hir`, are made with
  the automaton. A `Linear`'s `Debug` shows the `Hir` and facts the
  first use builds, so `tests/compile_core.rs`'s fingerprints pin it.
- **UTF-mode `.` and `\N`.** The VM runs them as upstream does, as
  one unit and then every continuation unit after it, so on an unchecked
  invalid subject they match bytes no class of characters does. They are
  lowered the same way, as units: a first unit (not the newline unit),
  then `[\x80-\xBF]*`. regex-automata would give the continuation units
  back to what follows when that makes a match, and the VM never does.
  Only a dot can start on a continuation unit, so the first unit of a dot
  that only ever follows a dot or a match start excludes continuation
  units. A dot right after a character keeps them, as a stray one may
  follow the character. A repeated dot's first iteration is lowered apart
  from the others. A dot that can follow both (`.a?.`), or a `\b` after a
  dot that the match can end on, keeps `.` as a class of characters. Such
  a pattern runs on the VM under `PCRE2_NO_UTF_CHECK` (`Facts::utf_dot`),
  and so on every `pcre2_jit_match` call, which adds that option (4.7).
  `exec` sends the VM two calls that only an invalid subject makes: a
  start offset on a continuation unit, and a match that starts on one
  past the start offset. It also sends a match that starts away from a
  line start when the driver tries only line starts (a leading `.*`),
  because the driver skips a line that starts with a continuation unit.
- **`PCRE2_MATCH_INVALID_UTF`.** The VM matches each valid fragment
  (4.3); the linear engine searches the whole subject without checking
  it. Its dots are classes of characters, never units, and its classes
  leave out the surrogates' byte forms, so every item matches only valid
  UTF-8: no match takes a unit of an invalid sequence or starts on one (a
  continuation unit starts no character, and an invalid sequence starts
  with no valid one). An invalid unit is not an ASCII word character, so
  `\b` and `\B` hold at a fragment's edge as the VM's do at the subject's;
  `^`, `$`, `\A`, `\z` and `\Z` hold where they would on the whole
  subject, as upstream's do. What differs goes to the VM: a pattern that
  can match empty (the VM finds an empty match only at a character start,
  so from a start offset inside a character or an invalid sequence it
  goes on to the next one, where regex-automata matches at the offset),
  an anchored search (`PCRE2_ANCHORED` or a leading `\G`), which
  upstream's interpreter and the VM try again at each later fragment's
  start (`a` anchored on `_\xffa` matches at 2; the JIT does not),
  `PCRE2_FIRSTLINE`, which they apply again from each fragment's start
  (`a` with FIRSTLINE on `\n\xffa` matches at 2), and a match away from a
  line start when the study gives a start of line (a leading `.*`): the
  VM tries only the start offset and line starts, in every fragment, so
  `.*a` on `\xffba` does not match, where regex-automata matches at 1.
  Compile-time `PCRE2_ENDANCHORED` does not lower there: upstream's
  interpreter and the VM end the subject at each fragment's end (`a` with
  ENDANCHORED on `a\xffb` matches at 0).
  `PCRE2_NO_UTF_CHECK` changes nothing there, as in the VM.
- **PCRE assertions in cg-pcre2 code.** A `$` or `\Z` that nothing can follow
  becomes `(?:\z|(\n)\z)` with a synthetic group past the pattern's own;
  the engine moves the match end back to that group's start. A multiline
  `^` (which upstream does not match after a final newline) is eligible
  only when what follows it in the pattern, through the enclosing groups
  to the end, must consume a character (CRS's
  `(?:^(?:json\.|\x5c)?|...)` followed by a command), and `\G` only
  as the first item, as start anchoring. `\b` maps only without UCP and
  with ASCII word characters in the tables, or with UCP:
  regex-automata's Unicode word test is regex's `\w`, not upstream's UCP
  one (L, N, Mn, Pc), so it maps as ASCII's, which is upstream's on ASCII
  characters, and `exec` lets the VM answer when the units it was decided
  from are not all ASCII (`Facts::ascii_only`). As the pattern's first
  item it is decided only at match starts, so those are the units around
  each position from the start offset to the match's start (or to the
  end). Elsewhere it is decided wherever a path of the search went, and
  a path stops at the first unit no item consumes, so they are the units
  up to the match's end and on to the first ASCII unit outside the
  pattern's consumable set (`Facts::ascii_reach`). That scan reads at
  most twice what the search read from the start offset to the match's
  end, plus 16, and never more than 4096 units (`reach_limit`), before the
  VM answers, so it adds a constant factor to the call and a global-match
  loop stays linear: over 1 MB of space-separated identifiers under
  UTF|UCP, `\w+\b|\s+` (whose items consume both words and spaces, so the
  VM answers every call) costs 1.19G instructions against 18.3G with a flat
  4096-unit cap and 0.80G on the VM alone; `\w+_unlock\b` costs 127M against
  1.63G on the VM. A pattern whose items
  consume every ASCII unit stays on the VM. Without a match, every unit
  from the start offset on. git grep in a UTF-8 locale sets UCP:
  `\bEXPORT_SYMBOL...`, `\bstruct\s+...` and `\b\w+_operations\b` are
  this form.
- **Empty iterations.** PCRE ends an unlimited loop after an iteration that
  matched empty and keeps its captures; regex-automata drops that path
  instead, which changes captures (`(a|)*b`) and even spans (`(?:b||a)*`).
  Such a loop is rewritten as its body's consuming paths repeated, then
  its empty paths once; that keeps PCRE's order when every consuming path
  of the body comes before every empty one, and other bodies go to the VM.
- **Alternation order.** `Hir::alternation` factors a common
  prefix out of its branches (`PX|PY` into `P(?:X|Y)`), which keeps
  leftmost-first's order only when `P` matches in one way: `\S+b|\S+c`
  on "abac" is 0..2, `\S+(?:b|c)` 0..4. The lowering checks the prefix
  regex-syntax would factor; when an item of it has more than one length
  or a group inside, the first branch gets an empty optional item
  (`(?:)?`) in front, so nothing past it is factored. Fixed-length
  prefixes (CRS's caseless word lists) are still factored.
- **Auto-possessification.** Upstream's possessification tables are not
  exact (`\S+\v` cannot match "a\x85"), and cg-pcre2 keeps upstream's results
  (ABI-009). For each repeat the pass changed, `possess.rs` compares the
  repeat's characters with exact sets of what can follow it; any overlap
  sends the pattern to the VM.
- **Dispatch.** The automaton is built on first use after TIER's window
  (below) and kept in the code object (`OnceLock`, so the code stays
  immutable and `Sync`); a build failure means the VM. One thread at a time
  builds a pattern's parts on the search path (the automaton, its dense
  DFA and meta engine, and the one-pass entry's ask), under the
  pattern's build claim (`Linear::claim_builds`); the dense DFA's
  native code has its own flag (`NativeCells::dense_busy`), with which a
  search leaves weighing or making it to a later one. A search that finds another thread holding it runs on the VM
  under TIER's backstop (`engine::backstop_vm`, as a window call, TI1),
  and when the backstop does not apply or its run reaches a limit, waits
  for the build and takes the linear engine's answer, so the call answers
  as with no other thread. A call under the caller's limits alone could
  return a limit error the linear engine does not. Suricata
  starts 16 worker threads on the same 4,040 patterns at once, and they
  queued behind each other's builds, about 1/4 of their context switches. `engine::exec` asks per call: partial matching,
  match-time `ENDANCHORED`, `NOTBOL` with a `^`, `NOTEOL` with a `$`, and
  the `NOTEMPTY` options (or items) on a pattern that can match empty go
  to the VM. So does `PCRE2_NO_UTF_CHECK` on a UTF pattern whose `.` or
  `\N` could not be lowered as units. `\p{Any}` and a class
  of every character count as a dotall `.` there: upstream compiles them
  to `OP_ALLANY`, and the VM runs them as `.`, which also takes stray
  continuation units. So does an unanchored search of a pattern
  with a `$` under a newline other than LF: regex-automata's reverse DFA,
  which finds an unanchored match's start, takes a `\n` after the match
  for a line end under any line terminator, so a multiline `$` can give
  it a start before the VM's (`x*cb$|cb` on `xxcb\n` under
  `PCRE2_NEWLINE_CR`: 0, where the VM and libpcre2 give 2). A search the
  dense DFA runs (DN1) stays on the linear engine: its reverse start
  follows the newline. The engine repeats
  the driver's UTF check, offset limit and `FIRSTLINE` rules and fills the
  ovector as the driver does. In UTF mode the VM tries the start offset and then
  every unit that is not a continuation unit, so `exec` drops an empty
  match on a continuation unit past the start and searches on from the
  next unit. regex-automata's own rule (`utf8_empty`, off) drops any
  match that ends on a continuation unit, which differs on an unchecked
  invalid subject: a non-empty match before an invalid sequence, an empty
  one at a start offset on a continuation unit. Its search caches live in
  the code object, in a pool with one cache per thread that uses the
  code at once (regex-automata's `Pool`, as its meta engine uses
  internally). Earlier, the match data held one cache, tagged with the
  code. PHP and nginx use one match data for every pattern, so that cache
  was rebuilt on every call, at about 2 us each. A code object now keeps
  its pool's caches until it is freed. The pool costs a thread-local
  lookup and two atomic accesses per call, so the pattern a match data
  runs twice in a row also gets a cache of its own in the match data,
  once the match data has made 64 calls (`OWN_AFTER`): one made
  per subject and run a few times on it (GLib's) uses the pool's warm
  cache instead of building a cold one per subject. So does a pattern's first search (`Linear::first`) on a match
  data that has made a call before: a pattern searched again on that
  match data keeps it, and its pool makes no
  second cache, which saves the second build (27 to 39 allocations) and
  warming a second set of lazy DFAs, as under PHP's compile churn. Only
  the first search takes this path, so patterns run in turn past the
  eight do not each make one on every call. A match data made per call
  (Varnish's, HAProxy's before 3.4) takes the pool's at its first call,
  as one it would make goes with it and the next call would make the
  pool's too. The match data keeps the caches of the eight such patterns it
  ran last (`OWN_SLOTS`), each a few KiB when new. BD1 bounds every
  state (`memory_bound`, verified over one premise per engine), so a match data keeps at most eight states, each
  within its pattern's bound. On top of that, every 64th take of a state
  from the list (`OWN_CHECK`, a call whose pattern is not the last call's)
  measures all eight with `memory_usage` and drops any past 256 KiB
  (`ENTRY_BYTES`); the state of a pattern run in a row is not measured
  while it keeps running. PHP runs a Markdown
  renderer's six `preg_replace`s in turn on one match data, and when it
  kept one cache, each switch rebuilt one, about a third of that
  workload's time (`tests/capture_workloads.rs`). Only
  the pattern's first thread to ask its pool (after its first search)
  uses the pool, whose owner it is
  and which it takes without a lock; on every other thread the pool takes
  a mutex on each get and put. Those threads use `linear::local` instead:
  a cache of their own per pattern from their first call, up to 4 MiB of
  caches per thread (256 KiB each), so threads sharing a pattern take no
  lock and write no line in common. A freed pattern's cache stays in a
  thread until a pattern new to its set comes, the set replaces it, or
  the thread exits.
- **Tiering (TIER, TI1).** A pattern's first calls run on the VM, and
  the automaton waits: it is built on the first call after the pattern's
  first `ENTRY_WINDOW` (8) calls (`Linear::waits`, `engine::wait_on_vm`),
  as the one-pass entry decides on its eighth ask. The automaton (two
  Thompson NFAs, a prefilter, the hybrid DFA) costs about 550K
  instructions for `(?:item|entry)-N-(\d+)(?:-[a-z]+)?` against a VM call
  of about 3K, and a `\p{Lu}` class's about 260M (its UTF-8 lowering), so a
  pattern used a few times (PHP's compile churn, a one-shot `\p{..}`
  class) never pays for it, and one used more pays for it once. Which
  engine answers is not observable (JS3), so the window moves only cost.
  - The backstop: a window call runs the VM under a match limit at the
    linear engine's own worst case on its subject (`Linear::wait_limit`:
    positions times the expanded size), below the caller's, counted over
    the whole call rather than per start position (the driver's
    `window`; under `PCRE2_MATCH_INVALID_UTF` the driver may run a call
    twice, `Ran::Again`, each run on a budget of its own, so each gets
    half, and each stays below memoization's threshold, whose restarts
    would reset the count, `Linear::wait_run_limit`); a call where it would not be below
    goes to the linear engine. So does a call whose rest of the subject passes
    `engine::WAIT_REST` (256 units): one match call can read the whole
    rest (a repeat's run), so the limit bounds the call's work only on a
    short rest. A call the linear engine turns away before its automaton
    (`Linear::takes`) never waits: it is the VM's. A call whose VM run
    returns a limit error (that match limit: the call is pathological for
    the VM; or the caller's depth or heap limit) ends the wait, and the
    linear engine answers it with the ovector and its cache as the call
    passed them, so exactly as with no window. No window call returns a
    limit error (TI1). The VM run takes no
    callout handler: a pattern with callouts has no linear program, and
    `wait_on_vm` checks again. The driver decides its prefilter by the
    run's own limits, as for any VM run (the build's defaults or above),
    and the run's match limit is the backstop's, which reaches the
    default only for an expanded size of about 38.9K or more (and then
    only under a caller's match limit above it): in practice a window run
    takes no prefilter. That is never wrong: an attempt the prefilter
    would skip finds no match, so it changes an answer only by a limit
    error, and a limit error hands the call on. Forcing the prefilter on
    would be wrong: a call the linear engine turns away after its
    automaton is the VM's under the caller's limits, where an attempt the
    prefilter skipped could have returned a limit error.
    It takes no native attempts (`PCRE2_NO_JIT` for `vm::bt`, which makes
    its code once a pattern's VM calls have done `vm::bt::MAKE_WORK`
    units of work): the linear engine takes the
    calls after the window, so that code would never run.
  - Native code waits too. The entry's first `ENTRY_WINDOW` asks decide
    as before (`decide`); a Build decided while the automaton waits is
    deferred (`BUILD_DUE`) for `ENTRY_WINDOW` more asks, or until the
    automaton is built, so a pattern asked eight times makes no native
    code. GateOnly and Nothing take effect at once, so a pattern whose
    calls the gate rules out still opens the gate-only entry on its
    eighth ask.
  - The counts are `TierCell`'s vstd atomics, relaxed: calls racing the
    window's may each wait or build. A count that finds the window
    closed is not taken, so it never wraps back into it. No contract
    reads them.
  - What the window shows: its calls report the VM's inspected bounds,
    libpcre2's, and the calls after it the linear engine's (ABI-013);
    the first match makes the VM's state, so the heap frames size is
    above 0 after it, as libpcre2's (ABI-030). A window the reuse score
    skips (below) shows neither: the linear engine answers the first
    call, with its bounds, and leaves the size at 0, so what a pattern's
    first calls show depends on the patterns used earlier in the process.
  - Where the process's patterns outlive their windows, the windows are
    skipped. A pattern's call after its window adds 16 to a
    process-wide score and a window that starts takes 15, so the score
    rises only while more than 15/16 of the windows are outlived (the
    automaton's build is 15 to 25 times a window's excess over the
    linear engine's calls, so skipping pays above about 0.94 to 0.96). At 64 a
    pattern's first call skips its window and builds, as with no
    window, except one first call in 32, which keeps its window so that
    the score follows a process whose patterns turn to churn; the score
    stops at 128, so a few kept windows not outlived bring the windows
    back (`window_skipped`, `window_outlived`; verified, TI1). A skipped
    window is neither charged nor credited. A window that started and
    then ended before its pattern's ninth call reached `Linear::waits`
    is charged its 15 and never credited: one a limit error ended
    (`end_wait`), and one whose later call went to the linear engine
    before counting (a rest past `WAIT_REST`, a backstop not below the
    caller's match limit, options the linear engine turns away), which
    builds the automaton. The bias is meant: the score is a
    conservative hint, so a process with many such calls keeps its
    windows, which costs what TIER cost before the score (the K = 64
    row above), never more. The score is per thread in test builds.
  - Cost: without the score, a pattern called 64 times or more paid the
    window's eight VM calls, 1% to 4% of its total on the box
    (keep-churn3 K=64 to 512); with it, about a thirtieth of that. A
    pattern called 9 to about 20 times in a process whose patterns all
    outlive their windows loses the window's saving (keep-churn3 K=9:
    4% of its total); steady-state rows move by under 0.5%.
- **Capture strategy.** The meta engine's capture search runs
  its lazy DFA forward and reverse, then a capture engine (one-pass,
  bounded backtracker or PikeVM) on the span only. When the caller needs
  only group 0 (an ovector of one pair, or a pattern without groups),
  `exec` runs the match-only search (`search_with`) and skips the capture
  engine, if the capture count it must return is known without it: every
  group is set in every match, so the count is `capture_count + 1` (and
  `pcre2_match` returns 0 when that exceeds the pairs). `every_group_set`
  decides it once per pattern from the `Hir`, when the automaton is
  built: regex-syntax's static
  capture count (the capture nodes every match passes through) equals the
  number of capture nodes, so every node is on every path, and each group
  has exactly one node. Both counts alone are not enough: the lowering
  copies a group (a nullable loop, `(?|`) and drops one (`(a){0}`), and a
  copy can stand in for the dropped group, as in `(){2,}(a){0}b`. Optional
  groups take the capture search, and so does a synthetic group (whose
  start is the match end) unless the dense DFA runs the call. Both
  searches give the same match, `startchar` and
  `allusedtext` bounds, and the same `match_limit` charge. A call
  whose cache bound passes `heap_limit` runs on the VM before the search
  (Limits, below); a search the dense DFA runs takes no heap check after
  it.
- **One-pass matcher (OP1).** An anchored capture search (a start
  position's try, `PCRE2_ANCHORED`, `\G`, or a pattern every match of
  which starts with `^` or `\A`) of a one-pass pattern with at most sixteen
  groups runs cg-pcre2's own one-pass table (`linear/onepass.rs`) instead of
  the meta engine. For a pattern with groups and without UTF the table
  route (`linear::table_route`) builds the table on the first capture
  search (an ovector of two pairs or more, or an anchored one of one
  pair when a group may be unset, so the return code needs the groups)
  and answers it with no search
  state: anchored, at the start, and unanchored, tried at each start of a
  rest of up to `WAIT_REST` (256) units (`table_tries`), a longer rest
  going on to the meta engine. The meta engine of a pattern whose forward
  NFA builds, of an expanded size up to `LAZY_META_SIZE`, waits for the
  first search that takes a search state (`meta_ready`), so under PHP's
  compile churn a pattern whose searches the table answers never builds
  it. The route turns off for a pattern whose calls it mostly turns away
  (`ROUTE_DECLINES`; an unanchored answer whose tries ran over
  `ROUTE_TRIES` positions counts, an anchored miss, which tried the start
  alone, does not). A pattern the route is off for (groups from the
  match's span, a multiline `$` under a newline other than LF, or turned
  off) runs the meta engine up to its eighth capture search
  (`ENTRY_WINDOW`), which builds the table (`onepass_of`; a call asks
  once, and a match-only search does not ask), because the build costs
  more than the searches it saves at first. The table is regex-automata's one-pass construction
  over the NFA read from the VM's own program (`linear/vm_nodes.rs`),
  or where that does not map, the one the meta engine builds from the
  same `Hir`, so it answers
  as regex-automata's one-pass DFA (a test holds the two equal on
  upstream's test patterns); construction and the executor are verified:
  the construction (`build_table`) proves every table it returns answers
  as the NFA's leftmost-first walk, and `validate`, which checks the
  same, runs only in the tests (`linear/onepass/tests.rs`), as the
  oracle for that proof (OP1). The executor
  writes the groups straight into a fixed array of the table's width,
  with no input, strategy or captures layers: 16 slots for a table of at
  most eight groups (`linear::exec`), 32 for nine to sixteen
  (`exec_wide`, which runs once the 16-slot search declines). It runs a
  state that loops on a set of units with no side effect as one scan
  (`\S+`, `[^"]*`): at 16 slots with the driver's start scan
  (`memchr`, or a word at a time), at 32 a unit at a time against the
  run's exit set (`run_end_scan`), which keeps the driver's scan inlined
  in the 16-slot search. Its operations are a fixed set, one per future
  JIT stencil.
  PHP's access-log parse took 1.8 times fewer instructions with it than
  with the meta engine's one-pass DFA on the same tries.
- **Dense DFA (DN1).** A search that needs only group 0 (one ovector
  pair, or no groups but a tail `$`'s synthetic one), whose capture
  count is known without the capture search, runs cg-pcre2's own dense DFA
  (`linear/dense.rs`) when the pattern has one: two tables, forward for
  the match's end and reverse for its start, built on the pattern's first
  such search by regex-automata's determinizer over the meta engine's
  NFAs, at most 512 states, 64K entries (256 KiB) and 128K steps of work
  (`FUEL`), well formed by
  construction: a release build relies on `finish`'s proof that each table
  it lays out is, and a debug build also runs `Table::check` on both
  tables as the proof's oracle (DN1). The build steps
  a state with no looks to resolve on each class from one pass over its
  threads' ranges (the classes are runs of units), and a class whose
  threads step to the same threads as an earlier class's, with the same
  newline and word tests, takes that class's state without the closures
  (a per-state memo; each entry is proved to be the successor the
  determinizer's step names, DN1). The reverse NFA is built with
  regex-automata's `shrink`, which the meta engine leaves off for it;
  the trust in regex-automata (DN1, S-dn1-1) now includes that the
  shrink keeps the reversed language. On a
  Unicode property (`\p{Lu}+x`) most of a state's 96 classes step to
  the same threads, and the build went from about 258M instructions to
  about 26M (arm64 Mac);
  PHP's one-shot `\p{Lu}+x` row took 89% fewer instructions on the box.
  The work budget was once 4M steps: ModSecurity's CRS rules built
  their DFAs on their first searches, and 30 of the 119 rules a request
  set used ran into the state limit after up to 20 ms of work each, while
  the larger tables that did finish saved less than they cost over 3,000
  requests (about 185 ms of builds against 750 ms of matching, local
  x86_64). Past 128K steps a build costs more than its walk saves, so
  such a pattern keeps the meta engine; `\p{Lu}+x` is one of them now.
  At 64K steps Suricata's pcap case lost three rules' tables and ran 2%
  to 5% slower, its subjects long enough for the walk to pay.
  The search takes no search state: no pool, no thread cache and no heap
  measure after it, which is what a match data
  made per call (HAProxy's, Varnish's) paid on every call. A state that
  loops on all but three units or fewer is skipped with `memchr`, and one
  that loops on every ASCII unit is skipped 32 units at a time to the
  next unit at or above 0x80 (`Exit::High`: git grep's
  `[^\x00-\x7f]+` with one `pcre2_jit_match` per 16 KiB of 57 MB of
  kernel driver sources, as git calls it, went from 108 ms to 3.5 ms,
  against 64 ms for libpcre2's JIT; local x86_64 container, 2026-11-18).
  In UTF mode the same pattern's class has no ASCII member and one range,
  so it is not taken for a wide class (`class::leads_wide`) and its build
  goes on to this run (git grep's calls over the Linux 6.12 tree
  under `PCRE2_UTF | PCRE2_MATCH_INVALID_UTF`, 2.63 s to 0.077 s, against
  0.94 s for libpcre2's JIT; local x86_64 container, 2026-11-19).
  A walk with no restart that enters an unanchored start state that is
  no run steps over the units that take it back to itself with the
  state's row read once, so each unit's read does not wait on the entry
  before it, and a table whose six start kinds share one start entry
  reads no start kind (PHP's `preg_split` on
  `\s*[,;]\s*|\s+` crosses each word that way). An
  unanchored search runs here when its start is such a state or the
  pattern has a VM literal prefilter that can skip (a prefix, or a
  required literal at a bounded distance), which the walk restarts at
  wherever it is back in a fresh search's start state with no match, as
  the meta engine's lazy DFA does with its own; one with neither keeps
  the meta engine (its lazy DFA's unrolled loop and reverse-inner literal
  scans beat a walk a unit at a time: `(\w+)=(\d+)` over 4 KB with one
  match 20 times, local). So does one whose prefilter cannot skip, with
  no prefix and a required literal at an unbounded distance: the walk
  would cross the subject a unit at a time up to the literal, where the
  meta engine searches back from it (reverse suffix or reverse inner).
  `\w+@\w+\.com` on 100 KB with one address at the end took 62% fewer
  instructions than the walk (0.05x pcre2's JIT, from 0.72x). Under a
  `$` and a newline other than LF such a search keeps the walk, as the
  meta engine would hand it to the VM; otherwise a first such search
  builds no DFA (DN1 statement 5). A pattern with no groups whose dense
  route is open (4.7, kind 7) builds the whole DFA and walks it on a
  rest of up to `DENSE_SHORT_REST` (64) units too, where the walk costs
  no more than the meta engine's search state and reverse pass
  **[2026-11-18]**; after `pcre2_jit_compile` such a pattern's
  first `ENTRY_WINDOW` unanchored group-0 searches before the window
  decides build no DFA (`Linear::dense_waits`), after which the DFA is
  built as without the route, so a caller that never asks
  (`pcre2_substitute`) waits at most that long. A search whose cache
  bound passes the heap limit does not wait: the meta engine would hand
  it to the VM under the caller's limits, so waiting would make its
  answer depend on the call count. (A prefilter that cannot skip
  answers the position it is given while its literal is ahead, so a walk
  that keeps one restarts only past the last start the literal it found
  can belong to.) `(?i)(bot|crawler|spider)` on a User-Agent
  string took 1.4 times less time than on the meta engine. A start that
  is a run is skipped with `memchr` inside the walk and never restarts: a
  restart and a prefilter call at each exit of a frequent unit cost more
  (`(a\w*)=(\d+)` over 4 KB of text went from 0.75x to 1.2x). The
  exception is a prefilter whose prefixes are each at least two units
  (`Prefilter::long_prefixes`): a candidate is then two units that
  match, where the run's `memchr` stops at one. grep's `timed
  out|refused|unreachable|reset by peer` exits on `t`, `r` and `u`, and
  Teddy took the 256 MiB log from 0.63 s to 0.18 s. A set with a
  single-unit prefix keeps the `memchr`: with the prefilter, `a|bcd` took
  97 ms against 80 ms and `(?:a\w*=|bc)` 74 ms against 57 ms over a 32
  MiB log, where `ab|cd` went from 29 ms to 1.8 ms and `the|and` from 53
  ms to 19 ms (local x86_64 container, 2026-11-19, `pcre2_match` with one
  pair). A search
  that needs groups keeps the meta engine and, for a one-pass pattern,
  its table (OP1). Running the DFA for the match and then the table at
  its start (verified, in `exec_dense`, but not routed to) took 30% and
  25% more instructions than that on PHP's Markdown and template
  workloads (`capture_workloads`), though it was faster on short
  subjects dense with matches. The
  synthetic group is a tag on the threads that pass it, so a match that
  took the final newline is known by its state and ends before it. Its
  reverse start follows the pattern's newline, where the meta engine's
  takes any `\n` for a line end (DN1, "Differences").
- **Groups from the span (CAP1).** In `\*\*(.+?)\*\*` group 1 is two
  units after the match's start and two before its end, in every match.
  When every group of a pattern is a fixed distance from the match's ends
  (`linear/affine.rs`: the group not optional, not in a branch or in a
  repeat other than `{1}`, and each of its ends past only items of one
  width on one side), a search that wants groups needs only the span: it
  runs as a group-0 search on pair 0 (the dense DFA or the meta engine's
  match-only search, as above) and the groups are arithmetic on the span
  (`affine::fill`). An end may also be a fixed distance from a separator:
  a literal whose first unit, ASCII, nothing since the last
  known place can match, so every path of a match puts it at the first
  such unit, which a scan of the match finds (`affine::marks_at`). In
  GLib's `(\w+)=("[^"]*"|\S+)` group 1 ends at the first `=` and group 2
  starts after it; without that, the meta engine ran its backtracker over
  each match for the groups (35% of the pattern's time). A pattern whose
  matches all start at a line start takes no separators (`cap_new`):
  there CAP keeps the one-pass entry closed, which was measured only for
  groups a fixed distance from the ends. The analysis runs once, when the automaton is built;
  that its places are the capture engine's is a seam (S-cap-1), held by
  a differential over upstream's testinput1, 2, 4 and 5 and generated
  subjects (`affine_tests`), and the arithmetic is verified to write the
  capture path's pairs given it (`lemma_cap_pairs`). The route is
  rent-or-buy: until the meta engine's match-only searches have cost
  what the dense DFA would cost to build (52K instructions per NFA
  state), nothing is built, so a pattern matched a few times (PHP's
  compile churn) never builds the DFA (`dense_first` holds it back, and a
  group-0 search pays toward it too); after it, a pattern with a one-pass
  table keeps the table unless its matches all start at a line start,
  where the dense DFA's walk to the next line costs less than a try per
  line. A pattern left with its table (bench.php's tokenize, whose group
  is the whole match) is declined once and never asked again. Only the
  engine's entry reads a per-pattern flag (`Linear::cap`); `exec` is the
  same code with or without CAP, and the groups are written after the
  call (`Regex::match_deferred`): by the C API after it records the call,
  where nothing else is live, and by `Regex::match_with_callout` for the
  Rust API. Putting CAP's work inside `exec`, inlined into the C API's
  matcher, cost a pattern CAP does not serve 0.7% to 2% more
  instructions without JIT. Box, instructions: bench.php's markdown 28%
  fewer, `\*\*(.+?)\*\*` half, the lazy compile churn at 64 to 512 calls a
  pattern 23% to 37% fewer.
- **Start positions.** An unanchored search first tries the start
  positions the VM would (`find`): the driver's start-of-match
  optimizations (`StartScan::optimize`: the first code unit, the start of
  a line, the start bitmap, the minimum length and the required code
  unit) and its literal prefilter pick them, and each of the first four
  gets an anchored search. That runs the one-pass DFA, or the lazy DFA
  forward and a capture engine on the span, without the reverse pass the
  unanchored capture search needs to find the start. No match starts
  anywhere else, so the first that matches is the leftmost match, and
  running out of positions is no match, as in the VM. After four
  failures the unanchored search goes on from the next position, so a
  call does at most four searches more than before and stays linear. As
  in the VM's loop, the prefilter starts after the first failed position
  where the scans already pick them (a try often matches at the first).
  A pattern whose every match starts with a multiline `^` (regex-syntax's
  `look_set_prefix`, `Facts::line_start`) is not tried away from a line
  start, where the VM still tries the start offset: a `preg_match_all`
  call starts there, at the previous match's end.
  PHP's capture calls (`preg_match_all` over an access log with a `/m`
  `^` pattern, `preg_replace` on Markdown, `preg_split` into tokens)
  take 1.3 to 2 times less time (`tests/capture_workloads.rs`). Where
  the tries seldom find the match, as in a WAF rule set's scans of
  ordinary requests (libmodsecurity, a fresh match data per call), they
  cost more than they save, so they back off: the search state (kept in
  the pattern's pool, so it outlives a match data) counts the searches in
  a row whose tries found no match, and after `n` of them the next
  `2^n - 1` searches (at most 1,023) skip them; a search whose tries find
  the match ends the count. A rest of the subject under 64 units (a line
  of `git grep`, a header) skips them too, as the reverse pass costs less
  there than a failed try. A pattern whose expanded size is over 64
  (`Facts::size`; CRS's large alternations) tries them only on a profile
  (`Linear::tries_big`): such a pattern's start positions are often
  common and seldom start a match, and a failed round over its automaton
  costs thousands of instructions (with the backoff alone the tries still
  ran on one call in sixteen of an attack-like request through the CRS
  rules, at about 2,600 instructions each, 3.5% of the whole; the lazy
  DFA's cache was not the cause: no clears, 6% more bytes). But a large
  pattern whose start positions do start its matches (rebar's
  UnicodeData parse-line, 15 groups over a multiline `^...$`, one match
  per line) pays for a reverse search per match without them. So the
  pattern's first `ENTRY_WINDOW` (8) rounds of tries count those that
  found the match (`Linear::note_try`), and the window's last round
  decides, once per compiled pattern: the tries stay when they found the
  match in most rounds (5 of 8), and stop otherwise (`try_decision`).
  The decision never reopens: a pattern whose traffic changes later
  keeps what its first rounds showed, which costs time bounded by the
  backoff, never an answer. A pattern the study anchors, an anchored
  search, `PCRE2_FIRSTLINE`, a pattern whose dots may start on a
  continuation unit, and one whose start of line is picked under
  `PCRE2_MATCH_INVALID_UTF` search as before: there the tries would skip
  a match away from a line start that the search hands to the VM, so
  the answer would follow the backoff, that is earlier calls. Whether a pattern under the size
  bound tries is decided once (`Linear::tries`), and the prefilter is
  fetched only when a try has failed.
- **Limits (design 7, ABI-013).** `match_limit` is charged one call per
  subject position, the least libpcre2 charges a start position, where it
  resets its count. The search is linear whatever the limit, so a limit
  of 1 or more never trips, and a limit of 0 sends the call to the VM,
  which trips it, or answers when no start position is tried, as
  libpcre2 does. An earlier charge, the most choices one position could
  open on the expanded pattern, was a worst case for the whole pattern: a
  CRS alternation of 1,000 words reached it before reading any input,
  where libpcre2 tries only the branches the subject can start, and
  ModSecurity's `SecPcreMatchLimit 1000` then failed every request.
  Running such calls on the VM instead still lost detections to
  its different counts (ABI-004). A call the meta engine
  would search whose cache bound (BD1, `memory_bound`) passes `heap_limit`
  runs on the VM before the search, whose heap accounting decides: the
  cache's size depends on what earlier calls on the match data searched,
  so a check of it would make the answer depend on them. A search the dense DFA
  runs (group 0 only: anchored, a start that is a run, or a prefilter)
  takes no heap check after it. `depth_limit` does not apply, but a
  limit of 0 or 1 sends the call to the VM, whose first attempt trips
  it.
- **The search's worst case.** One call per position does not
  bound the search itself. When the lazy DFA gives up, the meta engine
  falls back to the PikeVM, which visits up to every NFA state at each
  position and copies the tracked capture slots on each visit, and whose
  search state holds every slot for every state. Counted repeats expand in
  the NFA, so `(?:.{1,100}){100}x` has 20,000 states and took 0.4 s on a
  3 KB subject; 668 empty groups made a 2.4 GB slot table. `exec` checks
  the worst case before the search (`cost_in`), in state visits: the
  states times one plus the tracked pairs over 16 (measured: a visit with
  19 pairs costs twice one with a single pair, with 663 pairs 26 times),
  per position. A call whose whole worst case is within the build's
  default match limit (what libpcre2 lets one start position cost) runs.
  Past that, a call whose worst case at one position is within the match
  limit, which libpcre2 also counts per start position, runs; from 1,024
  visits per position it first checks the subject for the VM's required
  code unit, so a missing one answers at once, as on the VM (below that
  the meta engine's own literal scans find it about as fast, and a call
  that finds a match would pay for both). Otherwise the VM runs the
  call, and its own counts answer to the limit. The VM also runs every
  call on an automaton whose copying of all its slots passes 2^17 visits
  per position (the states times every pair over 16, past the states
  themselves). The fallback copies every slot even for a
  match-only search, and the lazy DFA gives up on such an unanchored
  automaton, whose state sets grow with the subject: 3,900 sequential
  groups took 48 s there and take 4 ms on the VM, 2,000 `(a*)` groups
  5.4 s and 2 ms. About 1,000 groups pass the bound; 16 groups would
  need 131,072 states. The build folds this
  into the pattern's per-position work (`work_of`), so a call pays nothing
  for it. The same holds for a pattern that is one literal overlapping
  itself: the lazy DFA's state after `j` units of the literal
  holds a state for each of their borders, so `a` or `ab` repeated makes
  states that grow with the subject, its cache clears and it gives up,
  and the PikeVM walks every live state at each position (`a` x4,000
  took 47 ms; the VM 0.9 us). Counted repeats, classes and caseless
  literals grow the same way (`a{1,10000}<` on 8,000 `a`s took
  354 ms, `a{4000}` and `[ab]{4000}` 47 ms; the VM 4 us to 9 us). The
  build lays out the top-level sequence as code units, each the set of
  values it matches (`push_seq`: a literal's bytes, a class's values
  below 0x80, a bounded repeat of either to its most copies, a group's
  contents looked through; anything else an empty set that meets
  nothing, so a pattern led by `\A` or `^` finds no shift). After a
  text whose last `j` units match the first `j`, the lazy
  DFA's state holds at most one more state for each shift `d < j` at
  which the first `j - d` units each share a value with the units `d`
  places on; `overlap_total` sums that bound over `j` (for a literal,
  the sum of its prefixes' borders) and past 2^20 states folds the
  same unbounded work into the pattern's cost. A sequence with no overlap makes
  one state per unit and stays on the linear engine. The build also
  measures the forms that bound leaves out (`overlap_past`): a group
  around the pattern or a piece (`(a{4000})` took 86 ms, `(a){4000}` 173 ms);
  leading bounded pieces that may repeat zero times, which the search
  can start after (`x?a{4000}` 68 ms; `skippable`), the sequence also
  measured from the first such piece, which may carry the overlap
  itself, as on main (`a{0,10000}<`, `(?:ab){0,2000}c`); a leading
  alternation, each branch laid out with the rest
  after it and their figures summed, as the state holds each branch's
  (`(?:a{4000}|b)` 82 ms); and a UTF class past ASCII, as its values
  below 0x80, which an ASCII text meets one unit each (`.{4000}` under
  UTF 201 ms). The VM runs each in 7 us to 72 us. Known differences:
  a pattern led by a piece that must match and is not laid
  out (`a+b{2000}`, which makes no growing state either), a pattern
  holding an unbounded repeat anywhere in a piece (`holds_unbounded`,
  bar UTF's `.` tail `[\x80-\xBF]*` on valid UTF-8, whose runs are at
  most 3 long, `continuation_run`:
  the piece is the empty unit, as on main: `x*a{4000}`, `y?x*a{4000}`,
  `(?:x*|[ab])a{4000}`, `[ax]x*a{4000}`, `a{1000}x*a{1000}`; 250 ms on a subject it does not
  match: past `x*` the VM has no unit to scan for and walks a run of
  `x` from every start, 13.9 s on 100,000 `x`s then 3,999 `a`s where
  the DFA takes 214 ms and libpcre2 3.5 s; a run before the piece
  still counts, as on main:
  `a{0,10000}x*<` goes to the VM), an
  alternation after the first piece, or a group or alternation nested
  more than one level inside a sequence is not measured, and a UTF
  text past ASCII is measured only through the classes' ASCII values.
  The measure's work is capped (`WORK_MAX`, 2^22 steps: each piece,
  repeat copy, branch, class range and literal unit visited is one), as
  branches times the pieces after them (`(?:q0|..|q9999)x*..x*`) would
  otherwise walk 10^8 pieces where `x*` lays out no unit; past the cap
  nothing more is laid out and what was is measured, as past
  `UNITS_MAX`, so such a pattern keeps the DFA, as on main. The VM
  also runs a call whose
  PikeVM search state (16 bytes per state and slot) would pass the heap
  limit, before anything is allocated: the VM's heap accounting follows
  upstream's frames, so 60 groups under testinput15's
  `(*LIMIT_HEAP=21)` fail there and 20 groups on a short subject under
  50 KiB answer, as on libpcre2 (regex-automata allocates the PikeVM's
  cache only when the PikeVM runs, so failing the call here would add a
  limit error that neither main nor libpcre2 returns). A heap limit of 0
  is `PCRE2_ERROR_HEAPLIMIT` before the search, as upstream, which sizes
  its frames against the limit before it reads the subject, returns
  whatever the subject; the check after the search gives no error of its
  own. The automaton's bytes over a state's size bound the
  states, which settles nearly every call; when it does not, the states
  are counted once per pattern from an NFA compiled from the same `Hir`.
  regex-automata compiles an alternation of literals as a trie, so
  the CRS alternation's 1,000 caseless words have 210 states and answer
  under a limit of 1,000 at any subject length. With one branch
  that is not a literal, `(?:(x+x+)+y|word0|...|word999)` has 6,904, so
  under that limit a subject of more than about 1,450 bytes (145 in the
  hardened profile, whose default limit is 1,000,000) goes to the VM,
  which trips the limit as libpcre2 does. Of the 294 OWASP CRS 4.30.0
  `@rx` patterns that run here (`DOTALL|MULTILINE`), 23 have more than
  1,000 states, the largest 6,268.
- **Opt-out.** `CG_PCRE2_EXTRA_NO_LINEAR` (`0x40000000`), cg-pcre2's own extra
  compile option in the `cg-pcre2 additions` block of `pcre2.h`, compiles
  for the VM only. It is a compile option, not an environment variable or
  a global, so a pattern behaves the same in every process; a consumer
  that needs libpcre2's limit errors sets it under `#ifdef`.
- **Tests.** `crates/cg-pcre2/tests/linear.rs` runs every eligible pattern of
  testinput1, 2, 4 and 5 on both engines at every offset of short
  subjects, with every ovector size from none to every group, and
  requires identical return codes, ovectors and `startchar`, and the
  same linear `allusedtext` bounds at every size.

### 4.5 Other entry points

`pcre2_dfa_match` is an NFA simulation over the IR with budgeted workspace.
It is used by exim, glib, openresty, ingress-nginx and semgrep.
`pcre2_substitute` and `pcre2_next_match` live in the engine crate.

**Substitute (as built).** `cg_pcre2::substitute` follows upstream's
`pcre2_substitute.c` step for step, over a `Matcher` trait that the C layer
implements with the match data, so each match is a `pcre2_match` recorded
in the caller's block (or a private one, on Rust's allocator, ABI-006).
Decisions:

- The output is a slice of exactly `*outlengthptr` units; the writer stops
  at its end and only counts after that, so no short buffer is written
  past, and `PCRE2_SUBSTITUTE_OVERFLOW_LENGTH` gets the exact length. A
  NULL buffer is a buffer of no units.
- Replacement escapes are read by the module's own copy of `check_escape`
  for replacements (no compile block), because only the error offset
  matters and every error is `PCRE2_ERROR_BADREPESCAPE`.
- Default case forcing uses the tables below 256 (below 128 in UTF or UCP
  mode) and `cg_pcre2_unicode::case::substitute_case` above, upstream's
  "other case" rule; a non-UTF UCP result above 0xff is truncated to one
  unit, as upstream does.
- Case forcing reads invalid UTF (from `PCRE2_MATCH_INVALID_UTF`) with a
  lead unit taking its followers where they lie inside the copied text
  and decode to at most 0x10ffff; otherwise the lead unit is a character
  on its own (`case_char_at`, ABI-025).
- The case callout sees the same overlapping input and output buffers as
  upstream (its documented contract), so callouts that do not buffer
  their input behave identically too. The substitute callout gets a copy
  of the ovector.
- Bug-compatible details kept: `\Q` carries over to the next global
  substitution, and `\l\U` and `\u\L` combine only when a character
  follows.
- Generic over `U: CodeUnit` (4.9): the subject, replacement,
  output and both callouts' buffers are units, and every length and
  offset (`OVERFLOW_LENGTH`, error offsets, callout offsets) counts
  units. The per-width rules are upstream's: `\x{}` and `\o{}` reach
  0x10ffff in UTF mode, else the width's largest unit (a 32-bit value
  that would overflow is an error); octal above 0xff is an error only in
  the 8-bit library outside UTF mode (or with `PYTHON_OCTAL`); `\c`
  reads one unit; the tables apply below 256 only; a non-UTF result is
  truncated to the width's unit; and a UTF-16 surrogate pair is one
  character for case forcing, `\u`'s copied-out first character and
  `FORWARDCHARTEST`. The `u8` defaults keep the 8-bit signatures.
  `tests/substitute_wide.rs` runs the substitute blocks of testinput2
  and 5 at all three widths as pcre2test does, plus per-width cases
  checked against `pcre2test -16` and `-32`.
- Verified against Wolfi's libpcre2-8 10.49: a differential run of
  random replacements, options, buffer sizes and callouts showed no
  differences in about 300,000 cases, and the substitute blocks of
  testinput2 and 5 that cg-pcre2 compiles give pcre2test output identical to
  libpcre2's.
  `tests/abi/substitute.c` holds upstream's results and passes against
  both libraries (`-DUPSTREAM`).

**Convert (as built).** `cg_pcre2::convert` is upstream's
`pcre2_convert.c` for globs and POSIX basic and extended patterns, and
`cg-pcre2-capi`'s `convert.rs` is the C entry point.
Decisions:

- The converter reads code units widened to `u32` and writes `u32`
  units, with a `Width` for the UTF rules, so the 16- and 32-bit
  libraries reuse it; the C layer widens and narrows (conversion is
  cold).
- Output goes into a `Vec` bounded by the caller's buffer, if any (its
  length minus the terminating zero), checked where upstream checks: a
  short buffer fails with `PCRE2_ERROR_NOMEMORY` at the same unit, and
  the C layer writes what upstream would have written by then through
  `OutBuf`, never past `*blength`. The length query and the allocating
  mode run unbounded, once; the allocating mode copies the result into
  a block from the convert context's allocator behind a private header
  (the substring blocks' scheme, 5.3), so
  `pcre2_converted_pattern_free` ignores NULL and foreign pointers.
  The block size is checked arithmetic (CVE-2026-89157).
- Quirks kept: every POSIX error reports the pattern's end as its
  offset; a NUL is escaped (upstream's `strchr` finds the terminator);
  a bracket expression does not reset the "last special" character, so
  `a*[b]*` drops the second `*`. With `PCRE2_CONVERT_NO_UTF_CHECK` and
  invalid UTF a character is cut at the end of the pattern instead of
  read past it.
- Globs (`convert/glob.rs`) follow `convert_glob()` step for step on
  code units, decoding characters only inside a bracket expression, as
  upstream does. Upstream counts output past a short buffer and reports
  `PCRE2_ERROR_NOMEMORY` (at the pattern's end) only after the whole
  scan, so a later syntax error wins; the converter likewise stops
  storing, not scanning. It stores at most `*blength - 1` units, where
  upstream also fills the last one before failing: the buffer's contents
  after an error differ in that unit only. Quirk kept: with
  `PCRE2_CONVERT_GLOB_NO_WILD_SEPARATOR` a negated bracket gains the
  third unit of the last fragment upstream staged in its `out_str`
  buffer (`[!a]` at the start is `[^sa]`, from `(?s)`). Output is at
  most 21 units per pattern unit and every scan moves forward, so
  conversion is linear (`tests/convert_glob.rs`).
- Refused where upstream's behaviour is undefined: a foreign convert
  context (`PCRE2_ERROR_BADMAGIC`) and a length above `isize::MAX`
  (error 188, as `pcre2_compile`), both at offset 0.
- Verified against libpcre2-8 10.49: about 180,000 random POSIX patterns
  with random buffer sizes gave the same code, offset or length, and
  buffer contents; `tests/abi/convert.c` passes against both
  (`-DUPSTREAM`). About 1,200,000 random globs (every glob option,
  separator, escape and UTF mode, random buffer sizes) gave the same
  code, offset or length, and converted pattern.

**DFA matching (as built, `crates/cg-pcre2/src/dfa/`).** Upstream's results
(which matches, callout order, when the workspace is full) follow the
structure of its compiled code, so the DFA does not run the VM program:

- `dfa::prog` compiles the IR into upstream's bracket layout: `Bra`,
  alternatives, `Ket`; group repeats copied as upstream copies them
  (optional copies nested, `x{0}` kept behind `SkipZero` for calls,
  possessive repeats as `Pos` brackets or inside `Once`), and one `Item`
  with counts per repeated character. The copies are capped at 2^20 ops
  (ABI-011). Unsupported constructs compile to ops that fail with
  upstream's `PCRE2_ERROR_DFA_U*` code when a state reaches them. A
  call repeated with a minimum (but not `{1,}`) is `min` bare calls,
  then the rest as a repeated group around the call, as upstream
  replicates `OP_RECURSE`: bare calls add their states before a
  bracket's would, which orders the callouts and makes a recursion loop
  fail the match before a later unsupported item. A
  repeated backreference or UTF `\C` is one such op, not a group,
  because upstream's is one op with a quantifier, failing before an
  earlier empty branch records its match. `(?!)` not repeated
  is `Fail`, and as a condition always false, as upstream compiles it to
  `OP_FAIL`: as an assertion it would hold under `PCRE2_NOTEMPTY`, which
  upstream's DFA applies to nested matches too.
- `dfa::exec` is upstream's `internal_dfa_match`, state for state,
  including its quirks (the possessive-repeat and partial-newline cases).
  One more: a lookbehind branch of length zero has no `OP_REVERSE`, and
  upstream reads its step back from the bytes that follow anyway, so it
  steps back (and inspects text) before the branch. cg-pcre2 steps back 3,
  the value `(?<=)` reads. Whether it can step back is visible (partial
  matches at the end, `PCRE2_NOTEMPTY` inside the assertion), and so is
  how far: a callout in any branch of the lookbehind reports the stepped
  back position as its `start_match`, which for other zero-length
  branches differs from upstream's (ABI-057). Beyond that, only the
  internal `leftchar` differs. In a variable-length lookbehind, a
  branch whose length is not the body's shortest starts with
  `OP_VREVERSE` in upstream's code: its DFA starts that branch where the
  lookbehind is, without stepping back, and fails with
  `PCRE2_ERROR_DFA_UITEM` when the state is reached, so the other
  branches run (and call their callouts) until then. Here such a branch
  starts with an `Unsupported` op and steps back none
  (`prog::VARIABLE_BACK`).
  States live in the caller's workspace in upstream's layout, so
  `PCRE2_DFA_RESTART` works from it; restored states are validated.
  Nested matches (assertions, atomic groups, possessive group repeats,
  conditions, recursion) are frames on an explicit stack, each with
  upstream's 1000-word workspace, charged to `match_limit`,
  `depth_limit` and, the way upstream's recursion workspace grows, to
  `heap_limit`.
- `dfa::DfaPattern` re-parses and re-lowers the pattern and runs the
  analysis passes: auto-possessification changes DFA results, and the
  study gives the anchoring, `MATCH_EMPTY` and start-of-match facts.
  Outside UTF mode `\C` is `.` with DOTALL in this IR, as upstream
  compiles both to `OP_ALLANY`, so `\C?` at the end is possessive and
  has one match. Upstream copies a group repeated a bounded
  number of times before it auto-possessifies, so each copy is judged
  on its own: in `(?:a?){2}` only the last copy's `a?` becomes
  `a?+`, and the DFA drops the empty-empty path. The IR has one node
  for all copies, so `dfa::copy_levels` re-runs auto-possessification
  with copied repeats cut to one copy, level by level (a copied group's
  height is how many copied groups nest down to its deepest item), and
  the builder makes an item possessive where the cut groups are exactly
  the innermost copies open around it that are their repeat's last
  (`prog::Compiler::last_copy`). It runs no level with
  auto-possessification off, and at most `dfa::LEVELS_MAX` (21) levels,
  each a pass over the arena: a nest of 21 copied groups writes out more
  than `prog::MAX_OPS` ops, which the build refuses. It
  is built once per `Regex`, by the first `pcre2_dfa_match`, into a
  `OnceLock` in the `Regex`, so the code object stays immutable
  and `Sync`: threads racing on the first match build it once, and a
  build failure is kept and returned on every call. Copies that share
  the `Regex` (section 5.3) share it; the copy cache's byte bound counts
  only the code block, not this program. Before each attempt the DFA runs
  the VM driver's start-of-match optimizations (`driver::StartScan`, the
  same code for both, as upstream's two loops are the same), except with
  `PCRE2_DFA_RESTART`. After them `dfa_match` asks the code object's
  literal prefilter (4.3 "Driver"), under the driver's conditions
  (8-bit, no callout points or verbs, not partial, not anchored, no
  `FIRSTLINE`, no lowered limit), on a program with no item the DFA
  cannot run and no recursion (an attempt that reaches one raises
  `DFA_UITEM`, `DFA_UCOND`, `DFA_RECURSE` or `RECURSELOOP`, which the
  literal facts cannot see), and with a workspace of at least
  pcre2test's 1000 `int`s (`dfa::PREFILTER_WORKSPACE`), as a smaller one
  is a limit the caller chose. It moves the start position as the driver
  does (`Search::restart`, the CRLF rule), and starts after the first
  failed attempt where a first code unit, a bitmap or the start-of-line
  rule picks the positions. A full workspace an attempt at a skipped
  position would reach becomes a no-match, as a limit does (ABI-004).
  `tests/prefilter.rs` compares it with and without the prefilter over
  testinput6 and 7. `DfaPattern::dfa_match` on its own has no code object
  and runs without one.
- Widths (4.9): `DfaPattern<U>` compiles the pattern with the
  width's lowering and analysis, and the matcher reads the subject
  through `chars::Text<U>`, decoding with the VM's decoder
  (`vm::unicode::decode`, `decode_before`: an unchecked lone surrogate
  is its own character, 4.6) and moving over characters with
  upstream's per-width `ACROSSCHAR` (`vm::exec::across_char`: at most
  one low surrogate in UTF-16), in the bumpalong, lookbehind step-back
  and `\b`. Each character is read as upstream's DFA reads it
  (`GETCHARLENTEST`, which pairs only a high surrogate), except a lone
  high surrogate, which `GETCHARLENTEST` pairs with any next unit and
  cg-pcre2 reads as one unit (ABI-042). So under
  `PCRE2_NO_UTF_CHECK` a lone low surrogate after another character is
  a character of its own, where the VM's `.` steps over it as
  `pcre2_match`'s `ACROSSCHAR` does: `^..` on UTF-16 `62 DFFF` matches in
  the DFA and not in the VM, as upstream's two matchers differ. Callout
  strings are in the pattern's units
  (`DfaCalloutBlock<U>`). The 32-bit library compiles `\C` to
  `OP_ALLANY` in UTF mode too, so it is `.` with DOTALL there; in UTF-8
  and UTF-16 it stays unsupported. The workspace, its restart layout and
  checks count ints at every width, so the workspace runs out at the
  same point for the same pattern and ASCII subject.
- After `pcre2_dfa_match` the match data is marked as the DFA's
  (upstream's `matchedby`): the ovector holds alternative matches, not
  groups, so the by-name substring functions and
  `PCRE2_SUBSTITUTE_MATCHED` return `PCRE2_ERROR_DFA_UFUNC`, and the
  by-number ones index the matches (unset at and above the return code).
- `pcre2_get_mark` after `pcre2_dfa_match` is NULL, since the DFA runs
  no verbs, except after an error in the DFA's checks before its first
  attempt (a UTF check, `PCRE2_ERROR_BADUTFOFFSET`, the offset limit,
  partial matching with `PCRE2_ENDANCHORED`,
  `PCRE2_ERROR_DFA_UINVALID_UTF`, `PCRE2_ERROR_DFA_BADRESTART`), which
  leaves an earlier call's mark as upstream does while it points into
  the call's own pattern (ABI-050), as in 4.3. A callout's
  return of one of those codes comes from an attempt; the C layer tells
  it apart by whether its trampoline ran a callout
  (`Trampoline::dfa_ran`), since an attempt raises none of them itself.
- A match, partial match or no match records the call's start offset
  in the match data, which `pcre2_next_match` reads; an error leaves
  the one an earlier call recorded, as upstream does.

### 4.6 Unicode

The Unicode tables are cg-pcre2's own, generated from UCD 17.0.0 and checked in.
Lookups are two-stage and range-safe. Case folding includes PCRE's caseless
sets and Turkish casing. cg-pcre2 does not use regex-syntax's tables.

**Case data** (`cg_pcre2_unicode::case`, `scripts/ucdgen`):

- "Other case" and the caseless sets are computed as upstream's
  `maint/GenerateUcd.py` does, so they equal 10.49's `ucd_caseless_sets`
  set for set. The non-ASCII members of the two sets that start with an
  ASCII letter (U+017F, U+212A) have no other case, so `CASELESS_RESTRICT`
  only has to ignore sets whose first member is ASCII.
- Turkish casing is a fixed rule on the four I characters (`i`/U+0130,
  `I`/U+0131), not table data.
- `to_upper`/`to_lower`/`to_title` are the simple UnicodeData.txt mappings.
  Upstream's `pcre2_substitute` does not use them: in UTF or UCP mode it
  turns a letter that is not already Lu (or Ll) into its other case, so
  `\U` of U+00DF gives U+1E9E. `substitute_case` reproduces that, and is
  what substitute must use to match upstream's output.

**Property data** (`cg_pcre2_unicode::props`, `scripts/ucdgen`):

- The tables are derived the way upstream's `maint/Generate*.py` do, so
  every enum value equals PCRE2's `ucp_*` value and the `\p{...}` name
  table equals upstream's `utt` table. The generator's `--check-upstream`
  mode compares every code point and name with a PCRE2 10.49 tree.
- Name resolution follows upstream's `get_ucp`, quirks included: only
  `sc=`, `scx=` and `bc=` (and their long forms) may precede a value
  (`gc=` is an unknown property), `bc=` just prefixes `bidi`, and a name
  has at most 48 significant characters.
- Code points above U+10FFFF get upstream's dummy record.
- The generated enums have `from_u8`, so the VM's `Property` operand
  (kind plus `ucp_*` number) converts back to a `props::Property`; an
  out-of-range number is `PCRE2_ERROR_INTERNAL`.
- Lowering needs two lists over all of Unicode: the characters that have
  a case (`case::cased_chars`, to fold a long caseless range) and the runs
  of code points that share a property record (`props::record_runs`, to
  expand a property in extended-class operations). Both walk the
  two-stage tables block by block, and a block that repeats the one
  before it costs one look when it has no case data (or holds a single
  record), so the cost follows the table's few hundred distinct blocks,
  not its 0x110000 code points.

**In the VM** (`vm/unicode.rs`):

- UTF characters are decoded by `cg_pcre2_syntax::utf`. An invalid sequence
  is "no character": no instruction matches it, negated ones (`\P`, `\H`,
  `[^...]`) included, and it is not a word character for `\b`. That gives
  `MATCH_INVALID_UTF` its semantics and makes `NO_UTF_CHECK` safe.
  The one exception is an encoded surrogate (`ED A0..BF xx`), which only
  an unchecked subject can hold: upstream's decoder reads it as its code
  point, so a surrogate literal or `\p{Cs}` matches it, and the VM and
  the DFA decode it the same way (`utf::surrogate_at`). Under
  `MATCH_INVALID_UTF` a lookbehind never steps back over an invalid
  sequence (surrogates included), as upstream's `check_subject` never
  lets it.
- UTF-16 and UTF-32 (`cg_pcre2_syntax::utf16`, `utf32`) follow the
  same rules through `CodeUnit` (4.9). `validate` returns upstream's
  `UTF16_ERR1..3` and `UTF32_ERR1..2` with its offsets (ERR2's is the high
  surrogate's), and `back_chars` is upstream's rule: back one unit, then
  over every low surrogate in UTF-16; one unit per character in UTF-32.
  In UTF-16 a valid pair is one character and any other surrogate is one
  `Invalid` unit. In an unchecked subject (`CodeUnit::unchecked_char_at`)
  a lone surrogate reads as its own code point, one unit long. For a lone
  low surrogate that is what upstream does; for a lone high one upstream
  pairs it with whatever unit follows, reading past the end when there is
  none, so cg-pcre2 reads it alone. In UTF-32 a surrogate or a unit above
  U+10FFFF is `Invalid`, and unchecked it reads as its value, as upstream
  reads it: a surrogate is Cs, and anything above U+10FFFF gets the dummy
  record (`props::DEFAULT_RECORD`).
- Script runs (`vm/script_run.rs`) are upstream's
  `PRIV(script_run)`: Script_Extensions bitmaps (`Record::script_extension_bits`),
  the Han with Hiragana/Katakana, Bopomofo or Hangul states, Common and
  Inherited without extensions going with anything, and one set of ten
  for all decimal digits (upstream's `ucd_digit_sets`, checked against
  the tables by a unit test). Outside UTF mode each unit is a Latin-1
  character, as upstream checks it. Each character the check reads
  costs one match call (ABI-004), so the work stays within
  `match_limit`, and the attempt's table of what earlier checks found
  (an entry per start: the furthest end known to pass with its state,
  and an end known to fail; `Runs::table`, SC1)
  answers a check that a backtrack shrank without reading, and one that
  grew by reading only past the furthest end known to pass. It is a
  cache: a start takes the slot of its distance past the attempt's
  start (modulo the length where the table does not reach it), and an
  entry names its start. It grows within max(16, 4 × (F + 1)) entries,
  F the starts the attempt recorded, so its size follows the starts
  checked, each a match call,
  not how far apart they are or the subject (ABI-004 gives the worst
  case). The table is charged to the heap limit and gives way to it
  with the class runs, freeing its buffer, so it never trips the limit,
  and a failed allocation leaves it as it was; without it each check
  reads its run again. Each attempt makes its entries stale with a new
  stamp, without touching them.
- `\X` is 10.49's `extuni` exactly: the `ucp_gbtable` pairs, the
  Extended_Pictographic ZWJ rule and Regional_Indicator pairing (no GB9c
  Indic conjunct rule, as 10.49 has none). Like upstream, the
  Regional_Indicator count walks back over the run before the cluster,
  but it stops at the run the match call's last count read (the VM's
  `MatchState::ri_run`; the DFA's `Ctx::ri`), so a `\X`
  repeat or a search through a long run reads each character a bounded
  number of times.
- `caseless_backref` is the caseless backreference comparison:
  per character through other case and the caseless sets in UTF or UCP
  mode (the two lengths may differ), with Turkish casing and
  `CASELESS_RESTRICT`; per unit through the tables' `lcc` otherwise.

### 4.7 JIT emulation [2026-10-22]

- `pcre2_config(PCRE2_CONFIG_JIT)` returns **1**. `JITTARGET` returns
  `"cg-pcre2 aarch64 (native code)"` where the C API maps native code
  (aarch64, with the `jit` feature, outside Miri) **[2026-11-03]**,
  `"cg-pcre2 x86-64 (native code)"` where it maps x86-64 code (x86-64 Linux,
  with the `x86-jit` feature, outside Miri; a processor without BMI1 gets
  none mapped), and `"cg-pcre2 (no machine code)"` elsewhere.
- `pcre2_jit_compile` returns 0 for valid options and
  `PCRE2_ERROR_JIT_BADOPTION` for invalid bits. haproxy treats any other
  JIT error as fatal, and 24 families call it.
- `pcre2_jit_match` runs the normal matcher with its argument checks but
  the UTF check, which upstream's JIT does not make either (pcre2jit(3),
  "JIT fast path API"): it adds `PCRE2_NO_UTF_CHECK`, so a caller that
  walks the matches of one long subject pays per call for the match, not
  for the rest of the subject. A code JIT-compiled with
  `PCRE2_JIT_INVALID_UTF` has `PCRE2_MATCH_INVALID_UTF`, which
  matches fragment by fragment whatever the option says. The added option
  also picks the engine as it does for `pcre2_match`: a UTF pattern whose
  dot the linear lowering keeps as a class of characters (`.a?.`, a `\b`
  after a dot; 4.4) runs on the VM, with the same answers. 8
  families call it directly. After the checks, it and `pcre2_match` first
  try the one-pass entry (JIT1 statement 7) for a pattern with checked
  native code, unless `PCRE2_NO_JIT` is set (upstream runs the
  interpreter then): one whose matches all start at the start offset, or
  one with checked native code for its unanchored search (JF1, below). The entry
  answers as the matcher does, or hands the call to it.
- `pcre2_jit_stack_create/assign/free` are accepted but their stacks are
  never read (12 families use them): `assign`'s callback is called once per
  JIT match, as upstream's is, and `jit_free_unused_memory` is a no-op.
- As built (`crates/cg-pcre2-capi/src/jit.rs`): `jit_compile` records the
  modes in an atomic word on the code object (a copy starts with none, as
  upstream; a `(*NO_JIT)` pattern gets none), and `jit_match` returns `PCRE2_ERROR_JIT_BADOPTION` for a mode
  that was not recorded, drops the option bits upstream's JIT ignores
  (`ANCHORED`, `NO_JIT`, ...), then calls `pcre2_match`'s `match_entry`.
  `PCRE2_INFO_JITSIZE` is 0 until a mode is recorded, then 4 (the mode
  word; `jit::jit_size`), so PHP keeps its `jit_match` path. A JIT stack
  is a magic-word block that nothing reads; `jit_stack_assign` stores the
  callback and its data in the match context, and a JIT match calls the
  callback once, as upstream's does, and uses no stack it returns
  (`matching::jit_stack_call`). Differences: ABI-008.
- Every width has the same emulation: the `_16` and `_32`
  functions record modes in their own code objects, and `JITSIZE` is 4
  once one is recorded.

Reporting JIT as available keeps consumers on their common, best-tested
path.

Native code for one-pass tables [2026-10-28] (JIT1;
the native code's design, both profiles: `docs/jit.md`):
- After `pcre2_jit_compile` with `PCRE2_JIT_COMPLETE` on an 8-bit pattern
  with a one-pass table (OP1), the C API call that decides the entry
  (see below) or the eighth search that runs the table lowers it to a
  program (`linear::native::lower`), encodes it for aarch64
  (`native::emit`), and has `cg-pcre2-capi` map it on the emitter's proof
  (an `Encoded`, with no check at runtime **[2026-10-31]**): memory safe,
  returning within linear steps, and answering as the program, which
  answers as the table (JS1 to JS4; `exec.rs`:
  read-write, copy, cache maintenance, then read-execute; never both).
  `linear::run_table` then runs it instead of the table's executor, from
  `pcre2_match` and `pcre2_jit_match` alike. Results are the executor's
  (JS3, JS4).
- The code is a leaf that uses no stack: nothing is set up per call
  (pcre2's JIT clears a 32 KiB stack block per call without a JIT stack).
- Each pattern's code is its own mapping, so it costs at least a page
  (4, 16 or 64 KiB, by the kernel's page size). Not yet measured
  against upstream, which packs functions into shared executable chunks
  (sljit's allocator). A shared executable arena is the follow-up, and
  `JITSIZE` stays 4 until it can report the mapped size.
- `pcre2_jit_compile` builds nothing: it records the mapper
  (`Linear::jit`), and the automaton, the one-pass table (on the first
  capture search where the table route takes the pattern, and otherwise
  on the eighth, OP1) and the table's code wait for the searches that
  need them, as without a JIT. The one-pass entry's code (the table's,
  and for an unanchored pattern its search's, JF1) is decided by the
  eighth C API match call after `jit_compile` that the entry did not
  take (`Linear::ask_entry`, from `run_begun` where the matcher runs),
  or made by the table's eighth run if that comes first
  (`table_code_due`). The route's tries each run the table, so an
  unanchored pattern's searches on short rests (up to `WAIT_REST` units,
  `table_tries`) reach it as well, and one search's tries can make the
  code, the unanchored search's with it, before the asks decide the
  entry. The entry then opens (`Linear::set_entry`), and the calls it
  takes ask nothing, so it stays undecided by the asks (the window tests
  in `crates/cg-pcre2-capi/src/jit.rs` read an open entry with code as
  decided). The eight calls are counted with the gate's rejects among them (S3). When
  at least 90% of them (all eight) were rejects, an anchored pattern's
  entry opens with no code: its gate answers the rejects, and it gives
  back the first call past the gate (`Linear::built`), whose ask
  makes the automaton, the table and the code, or closes the entry when
  it makes no code; an unanchored pattern gets nothing. Otherwise the
  eighth call makes them, and a pattern with no groups to capture gets
  nothing. A router whose 60 patterns see mostly other routes' paths
  makes code only for the routes that are taken. Building them all at
  `jit_compile` cost about 2.4M instructions and 40 KiB of heap per
  pattern with a table (arm64 Mac, PHP's router patterns), and about
  150 us for CRS's rules, nearly all of it their automata; PHP's compile
  row, whose patterns are matched once, paid it for every pattern.
- No native code (another architecture, a table the lowering refuses, a
  host that refuses executable memory) is silent: `jit_compile` still
  returns 0 and the table runs. The `jit` feature of `cg-pcre2-capi` (on by
  default) builds it in.
- The dense DFA's forward tables (DN1) for a search from 0, unanchored
  and anchored, are lowered too (`native::lower_dense`, whose program
  answers as the table's walk from any start in that search's start
  entry: JS4, `refine::lemma_dense_search`), where the start state is
  not a run (the walk's `memchr` is faster there). The code serves every
  search that starts in that entry: every search from 0, and every
  unanchored search of a table whose unanchored starts are one entry,
  from any offset (PHP's `preg_split` calls each start where the
  last match ended). After `pcre2_jit_compile`, such searches that need
  no restart walk the table until its code has paid for itself: each
  counts the units its walk read past the first 4 (what the code's call
  costs in time: about 45 instructions, but the walk's per-unit branches
  mispredict and the code's scan does not), and the
  search that brings them to the code's bytes times 1,700 (its build,
  aarch64) over what the code saves a unit encodes and maps the table as
  above; `run_dense` runs the code for every such search after. What the
  code saves is weighed once, from the code `a64::encode` would emit
  against the walk's 12.1 instructions a unit, and a program that saves
  nothing (the e-mail check's, 35 KB of code 5 instructions a unit
  slower than the walk) or that the walk crosses with `memchr` is never
  made (DN1). A pattern searched only for
  groups builds neither the dense DFA nor its code. One whose prefilter
  can skip builds the DFA, which the exec gate walks with restarts, but no
  unanchored code; an anchored search from 0 still makes the anchored
  program.
- A one-pass pattern whose matches need not start at the start offset,
  and that is not UTF or `firstline` and has no `$` under a newline
  other than LF (`Linear::dollar_to_vm`: `exec` sends such a pattern's
  calls without `PCRE2_ANCHORED` to the VM, and every route leaves them
  there, so the match limit answers as without native code; a
  start-anchored one of them gets entry kind 2, which takes only
  `PCRE2_ANCHORED` calls, and no entry at all, not kind 4, after a
  window of gate rejects), also gets a find program
  (`emit::encode_find`, JIT1 statement 9): a start scan, then at most
  `FIND_TRIES` (15) anchored searches of the table's program, in one
  native call. It is made with the table's code (above) and mapped with
  no check (its proof is `EncodedFind`'s invariant), and the entry then takes the
  pattern's unanchored calls (`Linear::native_entry` 3) whose cost is
  `Cost::Run`. The code answers with the leftmost match, no match, or
  the first position it did not try; that last sends the call to the
  matcher, which searches again from the start offset. Find code the
  host refuses to map leaves the entry as it was without it.
- The fast route **[2026-11-01]**: a call to a pattern whose entry
  is open, with no option but `PCRE2_NO_UTF_CHECK` and no offset limit,
  goes from `run_begun`, once the native-ready word sends it there
  (`NativeWord::fast`: the word of an entry of kind 5 or 6 whose route is
  on has a bit in its wanted half that no options word has, so
  `NativeWord::takes` turns its calls away and a call to any other entry
  pays no test for the route), to `linear::fast_find` before the entry's
  layers
  (`try_native`, `exec_native`, `record_match`): the checks of
  `exec_native` that depend on the call, then the find code (an
  unanchored pattern, `Linear::native_entry` 5) or the table's search at
  the start offset (a pattern whose matches all start there, 6), with the
  ovector written as the C API records a match. It answers as
  `exec_native` (`fast_find`'s contract), or gives the call back to the
  entry. A call it gives back for the call's own reasons (the cost under
  the context's limits or the subject's length, the required unit on a
  short rest) leaves the route on, in both kinds; an unanchored pattern
  whose search the find code gave back leaves the route for good
  (`FAST_OFF`). The find code is called through the trait object's
  `NativeFind::find_ends`, which answers in two registers (the end and
  path slot 0) where `find` returns a `Found`; the C API's code calls it
  through the verified `Code::find_at`, so `pages_call` gets its token
  and `callable` premise from `Code`'s type invariant, as on every other
  native call. UTF, `firstline` and wide (more than 8 groups)
  patterns stay on the entry.
- The gate first **[2026-11-19]**: once the window has
  decided a pattern's entry, or opened it with no code (kind 4, whose
  rejects the gate answers here, `Linear::gate_decided`), `run_begun` asks the whole gate and then the
  required unit before any route (`Regex::native_ready_at`,
  `engine::gate_rejects`): a call either rules out is no match, recorded
  as the fast route records one, and the routes no longer ask them. The
  required unit is the linear engine's (`linear::required_lacks`), with
  `exec_in`'s profile. Before, the entry and the fast route asked only an
  anchored pattern's lead and left its start units, its minimum length
  and the required unit to the native code, whose layers cost more than
  the checks. Once a call has found the entry decided
  (`Program::gate_first`), the gate comes before the entry's word, which
  lives with the linear program in its own allocation, so a call the gate
  rules out reads the code object, its match data cache entry and the
  pattern's first lines only (the program's layout; `gate_first`
  sits with its first fields, and `Linear` is `repr(C)` with its ready
  word first). PHP's router (50 anchored routes per
  path, most ruled out by their lead) went from about 377 to 307
  instructions a call, and its validators (`bench.php match`) from about
  663 to 549 (x86-64 machines, a C loop making PHP's calls).
- The gate's copy in the match data's cache **[2026-11-24]**:
  once a pattern's program is final and its entry decided
  (`Regex::quick_gate`), the match data's cache entry for it keeps a
  compact copy of its gate's reject test (`driver::QuickGate`: the
  minimum length and the anchored lead's first two 8-unit chunks), made
  by the first call the gate rules out (`code::md_note_quick`). The entry
  is one 64-byte line with the key the swap reads, and the swap copies
  the entry's state to the cache's first line (`code::md_state`), so
  `run_begun` tests one byte, and a call the copy rules out
  (`QuickGate::rejects`, proved to rule out only what every gate it copies
  rules out) reads the code object's header, the match data and its
  cache, and none of the pattern's own lines. PHP's router reads 50
  patterns in turn; their `Regex`, program and gate lines did not stay in
  the L1 cache, so most rejected calls missed on each. On an x86-64
  machine the router's L1d misses went from about 53M to 26M a run.
- The lean routes **[2026-11-20]**: the facts a fast-route call
  would test of its pattern, which never change once the program is made
  (the linear facts `fast_find` and `fast_dense` refuse: ASCII-only,
  UTF, `firstline`, `PCRE2_MATCH_INVALID_UTF`, a synthetic group, the
  table's width, the facts' refused options; and a match or heap limit
  of the pattern's own, or a `(*NOTEMPTY)` item on a pattern that can
  match empty), are folded into one record when the program is made
  (`linear::FastFacts`, `Program::fast`, next to the gate's fields),
  which `Program`'s type invariant ties to them (`linear::fast_spec`).
  `engine::fast_native` reads it first, and a pattern it lets through
  takes a lean route with `fast_find`'s contract: `linear::lean_dense`
  (no groups: the dense DFA, already built, walked once from the start
  offset on a rest of at most `DENSE_SHORT_REST` units, with no
  prefilter) or `linear::lean_find` (an unanchored pattern's find
  code, kind 5). Each tests only what depends on the call (its options
  against the record's, its offset limit, its match and heap limits
  against the pattern's thresholds, its rest's length) and the
  automaton's structure, and gives any other call to `fast_find`, which
  answers it as before. An anchored pattern with groups (kind 6) keeps
  `fast_find`'s path: a lean entry there saved no measurable work, as
  its call's cost is the table's search and the C API's layers. A C loop making PHP's calls (x86-64
  machine) went from about 794 to 662 instructions a `preg_split` call
  and from about 835 to 786 a `preg_replace_callback` call.
- The dense route **[2026-11-18]**: a pattern with no groups
  (and no synthetic one, not ASCII-only, UTF or `firstline`, and no `$`
  that sends its calls to the VM, `Linear::dollar_to_vm`:
  `Linear::dense_routes`) has no one-pass entry, and its searches are
  group-0 searches, which the dense DFA or the meta engine answers. The
  window's last ask opens kind 7 for it instead of nothing, and its
  word sends the calls with no option but `PCRE2_NO_UTF_CHECK` to the
  fast route and no call to the entry (`NativeWord::dense`; after
  `FAST_OFF` the word is `NOT_READY`), whose dense arm (`linear::fast_dense`) runs `exec_dense`
  as `exec` would take the call: the DFA (built on the route's first
  call), on an anchored search, a run start, a skipping prefilter or a
  rest of at most `DENSE_SHORT_REST` units. Any other call (a cost other
  than `Cost::Run`, a longer rest) goes to the full path; a DFA the
  build refused turns the route off. Once a long rest was given back
  because the DFA is never walked there (no run start, no skipping
  prefilter: `LONG_OFF`), `run_begun` sends long rests to the matcher
  before the route (`Regex::dense_declines`), and `exec` skips the DFA's
  tests for them. PHP's `preg_split` on
  `\s*[,;]\s*|\s+` (8 start units, so no run) took about 1,300
  instructions a call through the matcher and the meta engine's lazy
  DFA, forward and reverse, and about 790 on the route (x86-64, local).

Native code for VM programs [2026-10-31] (the backtracking JIT, layer 1;
JIT1 statements 11 to 19 and 22):
- `pcre2_jit_compile` also records the mapper on the VM program
  (`vm::bt::BtCell`), and builds nothing. A later match call that
  reaches the VM, once the program's VM calls have done
  `vm::bt::MAKE_WORK` units of work (docs/jit.md 3.7), emits the
  program's code (`native::btemit`, one
  template per instruction from the builders `btvalidate` proves). The
  emitter's postcondition proves the code certified (JS1, JS2), the
  program's templates (JS3') and carrying no value of the pattern's but
  class indices, site ids, statuses, the constant 0x80 of `.`'s peek
  (JS7, `btsim::peek_insns`) and `templates::cmp_const`'s other
  constants, a wide caseless item's member units (below) and a
  lookbehind's length, below 0x1000, in
  its `sub x15, x2, #len` (`btlowered::lemma_look1`). The length is the
  one pattern value outside a `cmp` or `movz` immediate, the only ones
  JS7's `templates::from_program_bt` constrains, so a pattern sets at
  most 12 bits of that one word. The one pattern value among the `cmp`
  immediates (BT-wide, JIT-UTF-wide) is a wide
  caseless item's member units: `btwide::chk_insns` compares each unit
  of each member's UTF-8 encoding with a `cmp w9` of its own
  (`templates::cmp_const`'s `wide_unit`), so the pattern chooses that
  immediate, one byte from 0x80 to 0xFF, never below 0x80. An item has
  one to four members of two to four units each (`btwide::lalt_units_ok`,
  `btwide::enc_all`), so at most 16 such immediates, each in a word of
  its own and at least six words apart. A wide caseless backreference
  (BT-refu-wide, JIT-UTF-refw statement 8,
  `btrefw::lemma_refw_body_lowered`) adds the units of its table's keys
  and of their classes' encodings, under the same `wide_unit` bound
  (`btrefw::lemma_refw_lowered`; a key and each class member is at or
  above U+0080, so every unit of its encoding is): a key's units in
  `btrefw::kchk_insns`, one `cmp w9` each, seven or eight words apart;
  a class's units in the trie's dispatch (`btrefw::dsp_insns`), one
  `cmp w9, #u; b.eq` pair per candidate at a node, so there such
  compares are two words apart, in runs as long as the node's
  candidates. A table holds at most 64 keys (`btwide::REFW_KEYS`) and
  each key's trie fits `btrefw::REFW_CAP` words. A wide property item
  (BT-propw, JIT-UTF-propw statement 8,
  `btpropw::lemma_pw_lowered`) adds units that come from the selected
  property's ranges, with no caseless item or backreference (`(a)\pL`):
  its trie over the UTF-8 encodings of the property's code points at or
  above U+0080 (`btpropw::ncode`, `btpropw::ivs`) compares the unit at
  each node with the node's least unit (`nlo`), then with each unit
  where membership changes, a `cmp w9, #u` and a `b.lo`, `b.hi` or
  `b.ls`, so such compares are two words apart in runs as long as the
  node's boundaries; its tails compare continuation units with 0x80 and
  0xBF. Each is a unit of such an encoding, a byte from 0x80 to 0xF4.
  The pattern names the property; the Unicode tables choose the
  immediates. An item's code fits `btpropw::pw_ok`'s bound
  (`pw_len + 2 <= 0x10000` words). JS7 bounds each
  immediate to a byte from 0x80 to 0xFF, not how far apart they are.
  On x86-64 each is the low byte of a `cmp ebx, imm32` whose other
  three bytes are zero.
  `cg-pcre2-capi` maps the
  `btcall::BtEncoded` that carries that proof, with no check at runtime
  (JS5). `check_bt_program` runs only in tests, as an oracle. Only an
  8-bit program that `bt::bt_covered` covers gets
  code (with memo points or not, since BT-memo, below): local items, `Split`, `Jump`, `Fail`, `Match`, repeats of a
  single-unit item (and, since BT-rep-lit, greedy and possessive
  repeats of a wide literal of two to four units in UTF mode,
  JIT-UTF-replit), state items, one-step lookarounds
  (`spec::look1_at`: atomic or negative, ahead or behind by one length,
  a body of one local item; `vm::bt::bt_covered` takes them under
  `specified_cl`; in UTF mode those `vm::bt::utf_looks` admits, with the
  bail class and a lookbehind's guard on the unit before the position,
  VS-look-U), groups outside UTF mode (BT-group: atomic groups
  and the lookarounds `spec::look_g_at` runs as groups, atomic or
  negative, ahead or behind by one length, with a longer body;
  `bt_covered` takes them under `specified_cg`; in UTF mode, with the
  bail class: the lookarounds `look_g_at` runs since BT-lbu-a,
  in a program of the plain route, `spec_nl::plain_nl`, and since
  BT-look-cond-u S1, also beside counted groups, conditions,
  empty-iteration checks and verbs they do not enclose, in a program
  with no recursion; atomic groups since BT-atomic-u, on that
  route, and since BT-atomic-u-cv, also beside counted groups,
  conditions and empty-iteration checks, in a program with no
  recursion, both admitted by `vm::bt::utf_looks`), a program with at least
  one state item, one-step lookaround or group, case-sensitive
  backreferences, anchors and word boundaries; since BT-stateless
 also a program with none of those, whose every instruction a
  `spec::specified` program has (`btstateless::stateless`), with no memo
  points: its code serves only the native searches, whose answers carry
  no `inspected` clause, and its attempts stay the VM's (`Bt::stateless`);
  any other runs on the VM.
  A one-step lookaround needs no state item: its template moves a cursor
  of its own (x15), never the position, and pushes no frame, so its step
  is one of fuel. A group's start pushes a mark (a frame of the group's
  own site, the layout's last sites), and its end pops frames down to
  the topmost mark, keeping the variables, as the VM's cut does
  (docs/jit.md section 3.5); a negative lookaround's mark resumes past
  its `LookEnd` when its body fails.
  The unnamed verbs (BT-verbs) have native code proved against
  `spec::vm_run_cs` (a verb pushes an ordinary frame; its resume
  template backtracks on, scans down to its scope's frame and backtracks
  onto it, or ends the attempt with status 0 and its code in `B_AT`;
  docs/jit.md sections 3.2 and 3.5). `bt_covered` takes their programs
  outside UTF mode where the program has a context map
  (`btscope::ctx_map`), under `specified_cv`, and since BT-verbs-u
 in UTF mode too, with the bail class (`btutf::verbs_u`: no
  recursion, mark or named verb, and since BT-accept-u, an
  unnamed `(*ACCEPT)` beside them; a lookaround group
  may stand beside a verb since BT-look-cond-u S1, and enclose
  one, as may a lookahead condition's assertion, since S3), so
  that a cutting verb's backtrack ends the attempt alike in both modes
  where it has no boundary, and otherwise goes on below its boundary in
  both: a `(*THEN)`'s alternative's marker, or a lookaround's
  or condition's mark (S3). The read set's every cut is guarded by the
  agreement of the code's static boundary and the bridge's dynamic one
  under every context map (`btutf_ctx::cut_static`, which
  `btutf_ctx::lemma_ca_cut` establishes from the contexts).
  Caseless backreferences outside UTF and UCP mode (BT-ref-i)
  run the case-sensitive loop with both units read through a fold table,
  the tables' `lcc` map, which the C API puts past the class map (x5 +
  320; docs/jit.md section 3.5); `bt_scan` takes their programs under
  `specified_cv`, and they take the driver's attempts, as lookarounds do.
  Under UCP outside UTF mode (BT-ref-iu) the same loop reads a
  fold table of Unicode caseless equality instead, one entry per class
  of units below 256, which its builder's postcondition proves to
  decide every pair
  (JIT-UTF-foldu).
  In a UTF program outside UCP mode (BT-ref-iU) the same loop
  bails to the VM at a group's unit at or above 0x80, or at `K`, `k`,
  `S` or `s` against a subject's unit at or above it; any other ASCII
  unit against one is a mismatch the fold table decides. The
  read-set bridge carries its answers to the Unicode compare (no
  Turkish casing or `CASELESS_RESTRICT`, the tables' ASCII lower case;
  docs/jit.md section 3.5). Under Turkish casing a UTF program's
  caseless `Backref` gets code only through the wide view (BT-ref-tk, JIT-UTF-reftk): the view's `BackrefWide`
  compare sends a group's `I` or `i` to its keys, whose Turkish classes
  hold U+0131 and U+0130 (`cmp w9, #0x49` and `#0x69`, two more
  `templates::cmp_const` constants).
  Conditional groups on the capture state outside UTF mode (BT-cond) test each group's two slots in turn and branch to the "yes" or
  the "no" head, as `spec::vm_run_cs`'s `Cond` arm says; their programs
  are laid out as verb programs (a context map that follows both
  branches, answers over `vm_run_cv`), under `specified_cv`, and take
  the driver's attempts. Since BT-u-cv they and the counted
  groups below get code in UTF mode too, with the bail class, in
  programs with no verb, `(*ACCEPT)`, group lookaround or assertion
  condition; since BT-atomic-u-cv such a program may hold atomic
  groups, unless it also recurses, since BT-verbs-u the
  unnamed verbs `btutf::verbs_u` admits, since BT-look-cond-u S1
 lookaround groups, unless it also recurses, and since its S2a
 lookahead assertion conditions, unless it also recurses. The recursion conditions (`(?(R)`,
  `(?(Rn)`, `(?(R&name)`) get code in a program with recursion
  (BT-cond-R; in UTF mode too, with the bail class, since
  BT-condR-u): since BT-link S4 they load the innermost
  open call's frame from the call link in one load, as a called group's
  end does (S3), compare its site with the sites of the calls
  into the condition's group and branch, as `spec::cond_next_r` says,
  with no scan and no repush.
  Counted group repeats' tests (`Repeat`) and empty-iteration checks
  (`NullCheck`) outside UTF mode (BT-count) compare the count
  with the minimum and the maximum (data words) and the position with
  the saved one, a `Repeat` between its bounds pushing its choice point
  as a `Split` does, as `spec::vm_run_cs`'s arm says; `RegIncr` gets its
  template, bailing before a count reaches `2^63`. Their programs are
  laid out as verb programs, under `specified_cv`, and take the driver's
  attempts.
  A memo-planned program (BT-memo) takes native attempts while
  memoization warms up: `exec::attempt_warm` and `attempt_memo`'s
  `Status::Warm` arm run `vm::bt::native_memo` before the memoizing
  loop, and its answer ends the attempt as the loop's would. Its credit
  is capped (`vm::bt::memo_cap`): at the driver call's first attempt by
  1,000 + 16 x size match calls, at every later one by 16 x size, and a
  bail under that cap turns the call's native attempts off. Neither cap
  grows with the subject, so a find-all loop of driver calls pays at
  most 1,000 + 16 x size per call and 16 x size per later attempt, and
  memoization's linear bound (section 4.3, "When") stands. Neither native
  search nor the lean entry takes such a program.
  Calls (`Recurse`) and called groups' ends (`GroupEnd`), in programs
  with no verb (BT-recurse, outside UTF mode; in UTF mode too since
  BT-u-rec, BT-u-cv's second slice, below; beside atomic groups
  and group lookarounds since BT-recurse-cut; beside `(*COMMIT)`,
  `(*PRUNE)` and `(*SKIP)` outside negative lookarounds and assertion
  conditions since BT-recurse-v, whose resume template scans for
  the open call's mark as a `GroupEnd` did and backtracks onto it, the
  call failing, and beside `(*THEN)` outside every lookaround in programs
  with no `ThenBranch` marker since its second slice, with the same
  template; and outside UTF mode beside a scoped `(*THEN)` in a program
  `spec_rt::rt_ok` takes since BT-recurse-then, whose verb frames
  carry the call link in their word 2 and whose scoped resume reloads
  it from the frame it backtracks onto), push the caller's state as a
  mark; a `GroupEnd` reads the innermost open call (`spec::rec_open`)
  in one load of the call link, the block word every call and return
  keeps (BT-link S2 and S3), and on a call into its
  group pushes the return's mark, restores the caller's variables but
  the return list's slots and puts the link back from the call's frame,
  as `spec::vm_run_cs`'s arms say (docs/jit.md section 3.5). `bt_scan`
  takes those programs under `specified_cv` with a chain map it builds
  and checks (`btchain`, `spec::rec_ready`), and only where no group can
  call itself back at the position it was entered at, so that the VM's
  recursion loop check, which the state model does not take, never
  fires (`btchain::rec_loop_free`, which also refuses a call inside a
  lookbehind, where the position goes back, unless the called group's
  call makes no further call, BT-recurse-lb). A called group's end
  and a recursion condition read the innermost open call from the
  call link in one load (BT-link S3, and S4), so neither
  is refused where the run or backtracking reaches it again in its own
  call level (`btchain::rec_end_once`, `condr_reentry_free` and
  `end_reentry_free`, which kept the old scan's quadratic cases on the
  VM, are gone). They are laid out as verb programs
  and take the driver's attempts. A `\K` a call inside a lookaround reaches can give a match
  whose start is past its end or before the start offset, which the
  VM answers `PCRE2_ERROR_BAD_BACKSLASH_K` for without
  `PCRE2_EXTRA_ALLOW_LOOKAROUND_BSK`: a native attempt with such a
  match bails, and the VM answers it (`vm::bt::copy_match_cold`,
  BT-recurse-bsk). Under the option both report the match.
  In UTF mode (BT-u-rec) such a program's code has the bail class, as a
  condition's and a counted group's do: neither a call nor a `GroupEnd`
  reads a unit, so the read-set bridge carries its runs to the UTF
  program (`btutf_rec`). Since BT-condR-u recursion conditions take the same bridge (`btutf_rec::lemma_cond_next_r_mode`: a condition reads no unit and takes the same branch in either mode); verbs
  beside a call were refused in UTF mode until BT-verbs-ur (below), and
  so was an `(*ACCEPT)` but where every verb is an unnamed `(*ACCEPT)`
  outside every lookaround group (BT-accept-u S2,
  `btutf::acc_only`).
  Since BT-grp-ur atomic groups and lookaround groups
  (`spec::look_g_at`) beside a call take the same bridge too
  (`btutf_rec::cv_okr` takes `btutfg::anchors_okg`,
  `lemma_grp_view_cvr`): a group's step reads no unit but a lookbehind's
  walk back, which the code bails on at a unit at or above 0x80
  (BT-lbu-c, `btutfg::grp_back`), and is then the same in either mode
  over any stack, recursion's marks included; assertion
  conditions and script runs beside a call stay refused in UTF mode.
  Since BT-verbs-ur the unnamed cutting verbs beside a call
  that the recursion checks take (`spec::rv_verbs`) take it too,
  beside unnamed `(*ACCEPT)`s or not (`btutf::verbs_rv`,
  `btutf_rec::lemma_verb_view_cvr`, `lemma_verb_back_cvr`): a verb
  reads no unit, and its boundary, none or the open call's mark, is the
  same in either mode and is its static one under every context map
  (`btutf_ctx::lemma_cut_static_rv`), so the bridge needs no contexts.
  Assertion conditions outside UTF mode, in programs with no verb and no
  recursion (BT-look-cond), run as the group lookarounds' code
  with their own targets: a matched body puts back the match start its
  mark snapshotted and goes on past the `LookEnd` (positive) or at the
  "no" branch (negative), a failed body the other way, as
  `spec::vm_run_cs`'s `cond_step` and `mark_cond` arms say (docs/jit.md
  section 3.5). Their programs are laid out as verb programs (answers
  over `vm_run_cv`), under `specified_cv`, and take the driver's
  attempts. Since BT-look-cond-u S2a the lookahead ones get the
  same code in UTF mode too, with the bail class, in a program with no
  recursion: a lookahead condition's step reads no unit, and the read-set
  bridge over `vm_run_cv` carries it (`btutf::lemma_cond_same`).
  An unnamed `(*ACCEPT)` outside UTF mode, in programs with no
  recursion (BT-accept; beside verbs too, BT-accept-b), runs the match test at the top level
  (a match short of the end under `ENDANCHORED` empties the frame
  region and takes the next start, BT-accept-end) and,
  inside a lookaround, its `LookEnd`'s code with the match start put
  back, as `spec::vm_run_cs`'s `(*ACCEPT)` arm says (docs/jit.md section
  3.5); its programs are laid out as verb programs, under
  `specified_cv`, and take the driver's attempts. Outside every
  lookaround it is taken beside recursion too (BT-accept-rec):
  it scans for the open call's mark as a called group's end does,
  returns through the call's group's end when there is one, and runs
  the match test when there is none. In UTF mode (BT-accept-u)
  it gets the same code with the bail class in a program of
  `btutf::verbs_u` (no recursion): its step reads no unit, and the
  read-set bridge over `vm_run_cv` follows it to its landing
  (`btutf::reads_accept`, `lemma_accept_view_cv`); since S2
  beside recursion too, where every verb is one (`btutf::acc_only`):
  it returns through the open call's group's end in either mode
  (`btutf_rec::lemma_accept_view_cvr`).
  A script run's check outside UTF mode, in programs with no recursion
  (BT-sr), goes on at the position, since every run of 8-bit
  units passes, after one charged call for each unit from the run's
  start to the position, bailing to the VM when the calls run out, as
  `spec::vm_run_cs`'s ScriptRun arm says; its programs are not
  `spec::plain`, are laid out as verb programs, under `specified_cv`,
  and take the driver's attempts. In UTF mode (BT-sr-u) the
  same check walks the units from the run's start to the position, one
  charged call a unit, and bails to the VM at any unit at or above
  0x80, since a run of ASCII units passes in any mode; UTF native code
  is proved against the program outside UTF mode and carried over by
  the read-set bridge (JIT-UTF-sr).
- A call that asked for it (not `PCRE2_NO_JIT`, not partial) runs the
  bumpalong's attempts in one native search when it searches the whole
  subject with no offset limit (BT-F, skipping the starts the first unit
  test rejects), and otherwise each attempt in front of the VM
  (`exec_inner`, past `prepare` and the attempt's match call), with a
  credit of the state model's steps the call's match, depth and heap
  limits leave room for. An attempt at a unit the code's skip rejects
  is the VM's: the code's entry would scan from it to the next unit the
  skip takes, bounded by the subject's end and not by the one start
  (`vm::bt::skip_rejects`). Its answer is the VM's (statements 14 and
  19); any limit, a full frame region or a call the code cannot take
  bails, and the VM runs from the state and budget it was handed, so
  every limit error is the VM's. A program with a lookaround or a
  group (`vm::bt::Bt::looks`) never takes BT-F and runs one native attempt a
  start (`exec_inner`'s `specified_cl` clause): `native_search`'s answer
  is proved only for `specified_c` programs, whose facts SO1's start
  optimizations take. A program with an unnamed verb is `Bt::looks`
  too (BT-verbs): it runs one native attempt a start, never the
  lean entry, and `vm::bt::native_attempt` turns an attempt a verb ended
  into the VM's `Outcome::Commit`, `Prune` or `Skip`, the state model's
  answer with verbs (`attempt_ran_cv`), which the driver acts on as on
  the VM's. A UTF program with the bail class in its class
  map (every unit at or above 0x80) runs natively in both the
  search and the attempts, over any subject: the code bails at the
  first such unit it reads. In the search (BT-U) the VM takes that
  start and the search goes native again from the start after it
  (`Ranged::Resume`), each attempt with the budget the VM hands it; in
  an attempt (`vm::bt::native_attempt`) the VM takes that
  attempt. Without the bail class a UTF program runs natively only in
  the search, and only over a subject whose units from the start on are
  below 0x80 and at most 4096 (checked once a call,
  `vm::bt::search_may_of`); any other subject is the VM's, so such a
  call reads at most 4096 units to check it, however long the subject.
- `pcre2_jit_match` takes a lean entry (BT-E, `matching::try_bt_lean`,
  `engine::exec_bt_lean`, `driver::run_lean`; verified, JIT1 statement
  19) on a pattern with no linear program once its VM program's code is
  made: the gate, the first start, `run_inner`'s heap check of an
  attempt's slots and registers, and the one native search over every
  start (`vm::exec::exec_lean_range`), with no `run_with_callout`,
  `exec_in`, driver loop or `bt_ask`. The pattern's refusals, its own
  limits and its slots' and registers' bytes are made at compile
  (`driver::LeanWords`). For a program that is not UTF and whose code
  has a skip, the code finds the first start itself: its entry runs the
  next start's skip from the call's start (16 units a step when the
  units it takes are one range or two), in place of the start scans; on
  a rest of at least 64 units one `memchr` looks for the pattern's
  first code unit first, answering no match without it and starting the
  search at it otherwise. Any other program takes the start scans. The
  entry keeps its block between calls, tagged with its code's id
  (`vm::bt::LeanBuf`, `fresh_id`), and a call on the same code writes
  only the call's words. A call whose credit does not cover more calls
  than the program has instructions (`btcall::calls_ok`) goes to the
  matcher, as it does on every native path. A match it answers is a path of
  the automaton from `startchar`, as `run_vm` ensures of the driver's
  (`run_lean`'s witness clause). `pcre2_match` never takes it
  (`run_begun`'s `jit`). It takes only the calls the bumpalong would hand
  the whole search: options at most `PCRE2_NOTBOL`, `PCRE2_NOTEOL`,
  `PCRE2_NO_UTF_CHECK` (a UTF call only with it, so the subject is never
  checked here) and `PCRE2_DISABLE_RECURSELOOP_CHECK` (a program the lean
  entry takes has no recursion: `has_look` keeps recursion's programs off
  it), no offset limit, an unanchored pattern without
  `PCRE2_FIRSTLINE`, `PCRE2_ENDANCHORED` or `PCRE2_MATCH_INVALID_UTF`, and
  no CRLF advance. Any other call, an error before the search, or a bail
  runs the matcher from the start, so every answer and error is the
  matcher's. The match options and the offset limit are refused before
  the gate (`driver::lean_options`), as `match_in` checks its arguments
  before `exec_in`'s gate, so a call the matcher refuses with an error
  never takes the gate's no match. A UTF pattern's first 64 lean calls
  are profiled (`vm::bt::note_lean_utf`): when most bail (a rest with a unit at or
  above 0x80 or longer than 4096 units), the entry is off for that
  pattern for good, and its calls go to the matcher. A pattern with a
  lookaround never takes the lean entry (`driver::LeanWords::new`
  refuses it at compile, so a call skips the start scan; its search,
  `native_search_ov`, refuses `Bt::looks` too): that search has no
  literal prefilter: the prefilter-foo-lookahead bench ran about 4600
  MB/s with the refusal and 168 MB/s without it. Its calls go to
  the matcher, whose native attempts take it.
- Still to improve: the lean entry's ASCII check (the matcher's search
  resumes past a bail of the bail class, the lean entry does not), and
  its UTF profile, which turns the entry off for a pattern for good
  after 64 calls and never looks again.
- The frame region is native scratch in the match data, 64 KiB grown 16x
  up to 16 MiB after a bail that may have filled it (3 MiB for frames of
  more than 20 words), but no larger than the heap-limit credit's frames
  (to the next multiple of 64 KiB), and is not counted against
  the heap limit; there is no JIT stack error. At 16 MiB a deep stack of small frames
  (`(?:(a)|b)*(?1)` over 64K units, 10 MiB) answers natively from its
  third call, where a 4 MiB cap made every call bail and rerun on the VM.
- A native match's `leftchar` and `rightchar` are the attempt's start and
  the match's end (upstream's JIT keeps neither; ABI-015).

### 4.8 POSIX

`libpcre2-posix.so.3` exports `pcre2_regcomp`, `pcre2_regexec`,
`pcre2_regerror` and `pcre2_regfree` (`PCRE2_10.47`). Its users are frr,
the mariadb tools, tig and xterm.

As built [2026-10-23]:

- **Where the code lives.** The wrapper is `crates/cg-pcre2-capi/src/posix.rs`,
  not a crate of its own, so `unsafe` stays in one crate (section 6
  rule 1). It follows upstream's `pcre2posix.c` call for call: the `REG_*`
  flag mapping, the `eint1`/`eint2` compile error tables, the match error
  mapping, `regerror`'s texts and truncation, and the match data kept in
  `regex_t` (`regex_t`/`regmatch_t` are ABI, 3.3).
- **Upstream's structure: a client of `libpcre2-8.so.0`.** The wrapper calls
  the public `pcre2_*_8` functions through imports whose link names are
  `pcre2_*_8@PCRE2_10.47`, the ELF spelling of a versioned reference.
  `scripts/link-so.sh` links `libpcre2-posix.so.3.0.9` (libtool 3:9:0)
  from the `cg-pcre2-capi` archive with `maps/libpcre2-posix.map`, `-u` for
  the four functions (no `--whole-archive`) and `-lpcre2-8`. The versioned
  references can only bind to the shared library's versioned symbols, so
  the result has `DT_NEEDED libpcre2-8.so.0` and `PCRE2_10.47` imports, and
  `--gc-sections` drops the engine copy the archive also holds (about
  210 KB of text on arm64: the wrapper and the Rust runtime it needs; the
  archive's debug sections stay until packaging strips them). Inside `libpcre2-8.so.0`
  the same references bind to its own definitions, and its map keeps the
  `pcre2_reg*` names local. Unit tests (`cfg(test)`) use the plain names.
  `ci/abi.sh` checks the SONAME, the nodes, the exports, the `DT_NEEDED`
  and the import versions, and runs `tests/abi/posix/*.c`.
- **What upstream leaves undefined is refused** (5.3, ABI-016): a NULL
  `preg` (`REG_INVARG`, or a no-op for `regfree`), a `REG_PEND` end before
  the pattern, `REG_STARTEND` bounds with `rm_so < 0` or `rm_eo < rm_so`,
  a subject longer than `INT_MAX` (its offsets do not fit `regoff_t`), an
  `nmatch` whose array would exceed `isize::MAX` bytes, and a NULL
  `errbuf` (treated as size 0). `regfree` clears the two pointers it
  frees, so `regexec` on a freed `regex_t` (like a zeroed one) returns
  `REG_INVARG` and a second `regfree` does nothing. A panic returns
  `REG_ASSERT` (`regerror`: 0).
- An `nmatch` larger than the caller's array cannot be detected; as
  upstream, `pmatch[0..nmatch]` is the caller's contract.

### 4.9 Code-unit widths [milestone 2]

The 16- and 32-bit libraries run on the same engine as the
8-bit one. This section is the contract the code of every width builds
against.

1. **One engine, monomorphized.** Everything that reads or writes code
   units is generic over `U: CodeUnit` and instantiated for `u8`, `u16`
   and `u32`: subjects (VM, driver, DFA, substitute), compiled literal
   runs and program side tables, start-of-match unit facts, and the
   pattern as the parser reads it. No hot path checks the width at run
   time. Width-specific behaviour sits behind `#[inline]` trait methods,
   so the `u8` instantiation compiles to what ran before. Subjects are
   never widened or copied.
2. **`CodeUnit` lives in `cg_pcre2_syntax::units`**, because the parser
   needs it and `cg-pcre2-syntax` already owns UTF-8. `cg_pcre2::vm::CodeUnit`
   re-exports it. The trait grows only additively: `WIDTH: Width` (as
   built), `MAX`, UTF validation with upstream's error codes and
   offsets, total forward and backward decoding, `back_chars`, encoding a
   character into units, and a `find_unit` search hook for prefilters
   (memchr for `u8`, a loop elsewhere). All three widths implement it
   (as built; `find_unit` is a loop for now, even for `u8`).
3. **AST, IR and analysis stay non-generic.** Characters are `u32` code
   points. Pattern text they keep (group names, verb names, callout
   strings) is held as code units widened to `u32` (`Box<[u32]>`) and
   narrowed to `U` where the program, name table or callout block is
   built. Lowering takes the width in `LowerOptions` for the per-width
   rules: the non-UTF character range (0xff, 0xffff, 0xffffffff), class
   sets bounded by it, and case folding above 255.
4. **The VM instruction set is unchanged** and width-agnostic (characters
   are `u32`). `Program<U>` and `VerifiedProgram<U>` stay the VM
   contract. Rule for every backend: a new backend, prefilter
 or DFA change is generic over `U: CodeUnit`, or
   is an explicitly `u8`-only fast path chosen by `U::WIDTH` with the
   generic path as its fallback. No new `&[u8]`-only signatures go into
   `vm/`, `compile/`, `driver.rs` or `dfa/`.
5. **Safe API.** `Regex<U: CodeUnit = u8>`, built by
   `Regex::new(&[U], &CompileOptions)`. The default parameter keeps every
   existing `Regex` user compiling, so this is an additive contract
   change. `CompileOptions`, `MatchOptions` and `Info` stay non-generic.
6. **The linear engine is 8-bit only** (answers Q8, section 11). `u16`
   and `u32` patterns always run on the VM, whose limits behave as
   libpcre2's, so no `abi-changes.md` entry is needed. A wide linear path
   would be future performance work and is not part of this plan.
7. **C ABI: one archive, three links** (5.1). `cg-pcre2-capi` stays one
   staticlib holding all three widths. Each entry point's logic is a
   generic Rust function over `U`; each export is a thin top-level
   `#[unsafe(no_mangle)] pub extern "C"` wrapper per width
   (`pcre2_compile_8`, `_16`, `_32`), produced by a `macro_rules!` that is
   given all three full names, so no proc-macro dependency is needed.
   Objects carry a per-width magic word, so an `_8` object passed to a
   `_16` function is `PCRE2_ERROR_BADMAGIC`, never misread. The
   exception is a code object given to a function where libpcre2 checks
   the width after the magic number (`pcre2_match`, `pcre2_dfa_match`,
   `pcre2_pattern_info`, `pcre2_callout_enumerate`): there, another
   width's code magic word is `PCRE2_ERROR_BADMODE`, as upstream.
8. **Conformance per width.** The tests run at `-16` and `-32` as
   upstream's `RunTest` does. Block names carry the width
   (`testinput2-16:<line>`), and the deviations rules of section 8 apply
   to each width.

## 5. C ABI layer (`cg-pcre2-capi`)

### 5.1 One archive, three links [milestone 2]

The 16- and 32-bit libraries come
from the same `cg-pcre2-capi` staticlib, which holds all three widths (4.9):
generic entry-point logic, and thin `_8`, `_16` and `_32` export wrappers
generated per width. As built: `width::exports!` generates
the wrappers for all 79 functions and cg-pcre2's own accessors, and
`scripts/link-so.sh` links `libpcre2-8.so.0`,
`libpcre2-16.so.0` and `libpcre2-32.so.0` from that one archive with the
same flags, each with
its own soname and its own map (upstream's `libpcre2-{8,16,32}.sym.in`,
plus `CG_PCRE2_0` with `cg_pcre2_version` and the width's `cg_pcre2_*` accessors),
so `local: *` and `--gc-sections` drop the other widths' code.
`cg_pcre2_version` is in all three, so a program linking several binds the
first. `PCRE2_CONFIG_COMPILED_WIDTHS` is 7 from every library, as Wolfi's
libpcre2 reports: it names the shipped set, not the library asked.
A code object of another width is `PCRE2_ERROR_BADMODE`, as libpcre2
says, from `pcre2_match`, `pcre2_dfa_match`, `pcre2_pattern_info` and
`pcre2_callout_enumerate` (`code::mode_in`), and from cg-pcre2's
`pcre2_jit_match` and `pcre2_substitute`, which inherit the check from
`pcre2_match`'s path; elsewhere it is `PCRE2_ERROR_BADMAGIC`. In
`pcre2_substitute` and `pcre2_dfa_match` the refusal comes before
checks upstream runs first (ABI-022). One cargo
build serves all three libraries, which keeps CI time flat. This replaces
the earlier plan of building the crate once per width.

### 5.2 Linking, SONAME, symbol versions (as built)

Every Wolfi binary linked against PCRE2 10.47 or later needs the version
node `PCRE2_10.47` on each `pcre2_*` import (104 binaries). Without it the
binary fails to load. Binaries linked earlier (clamav-1.4, mariadb-10.6)
import unversioned names and bind to the default version.

- `crates/cg-pcre2-capi/maps/libpcre2-8.map` is upstream's
  `libpcre2-8.sym.in` (`libpcre2-16.map` and `libpcre2-32.map` likewise,
  with their width's names). All 79 functions are in `PCRE2_10.47`, the
  `PCRE2_10.48` and `PCRE2_10.49` nodes are empty and chained, and
  `local: *` hides everything else. cg-pcre2's own exports are in a
  separate node, `CG_PCRE2_0`: `cg_pcre2_version`, and the accessors for facts
  libpcre2 keeps private (`cg_pcre2_pattern_flags_8`, `cg_pcre2_get_leftchar_8`,
  `cg_pcre2_get_rightchar_8`, ABI-015; `_16` and `_32` in the wide libraries,
  declared for all three widths in `pcre2.h`'s cg-pcre2 block).
- **The cdylib route does not work (spike, 2026-10-22).** rustc passes the
  linker its own anonymous version script, and GNU ld refuses to combine it
  with named nodes ("anonymous version tag cannot be combined with other
  version tags").
- **As built:** the crate is a `staticlib`, and `scripts/link-so.sh` links
  `libpcre2-8.so.0.16.1` itself:
  `cc -shared -Wl,-soname,libpcre2-8.so.0 -Wl,--version-script=... -Wl,--whole-archive libcg_pcre2_capi.a`,
  plus `--gc-sections` and the std link libraries. It also creates the
  `libpcre2-8.so.0` and `libpcre2-8.so` symlinks, and links
  `libpcre2-16.so.0.16.1` and `libpcre2-32.so.0.16.1` the same way (5.1).
- `ci/abi.sh` verifies the result for each width: the SONAME, the exact
  version definitions, that the export set equals the map (so no other
  width's names), and that each `pcre2_*` export carries `PCRE2_10.47`. It
  then runs the C tests (`tests/abi/wide/*.c` once per wide width, and a
  width-0 program linking all three), and loads the library under Wolfi's
  own `grep` with `LD_BIND_NOW=1`. That `grep` was linked against the real
  libpcre2-8, so this proves the version binding. Where pcre2-dev is
  installed (the development environment), a program built against Wolfi's
  `libpcre2-16`/`-32` loads and binds cg-pcre2's the same way; the test check
  has no pcre2-dev, so there it skips.
- All 79 exports exist and are implemented. The convert API
  (`src/convert.rs`) converts globs and POSIX patterns (4.5).
  The skeleton's "not implemented" codes are gone (ABI-003, removed).

### 5.3 Rules for every entry point

1. **No unwinding across FFI [2026-10-22].** Every body runs under
   `guard()` (`catch_unwind`), and a panic returns `PCRE2_ERROR_INTERNAL`
   (-44) or NULL. The release profile keeps `panic = "unwind"` for this.
   An object touched by a panic will be marked poisoned. A foreign unwind
   does not get through either [2026-10-24]. The pointers to the
   caller's code (callouts, the recursion guard, the enumerate callback,
   a general context's `malloc`/`free`) are `extern "C-unwind"`, so an
   unwind out of one (`pthread_exit`, a C++ exception, a cancel the
   callback re-enabled itself) is defined behaviour: it runs Rust's
   destructors up to `guard()`, whose `catch_unwind` cannot rethrow it,
   and the process aborts instead of unwinding into the caller. libpcre2
   lets such an unwind pass through its C frames (ABI-019).
2. NULL arguments are checked the way upstream checks them
   (`PCRE2_ERROR_NULL`, `NULL_ERROROFFSET`, `NULL_PATTERN`).
3. (pointer, length) pairs become slices only after those checks, with the
   `PCRE2_ZERO_TERMINATED` rule applied.
4. Objects start with a magic word, which is validated on entry. This
   catches type confusion and some use-after-free cheaply.
5. Every `unsafe` block has a `SAFETY:` comment naming the caller contract
   it relies on (clippy `undocumented_unsafe_blocks` is denied). Keep one
   unsafe operation per block outside tests.
6. `PCRE2_NO_UTF_CHECK` is the caller's promise, as upstream documents
   it: the subject is valid UTF and the start offset is on a character
   boundary. Without the option, `check_subject` checks both. With it and
   the promise kept, no match position is inside a character in UTF-8 or
   UTF-16 mode, since `\C`, the only item that leaves one there, is a
   compile error (ABI-031; a UTF-32 unit is a whole character).
   When the promise is broken, cg-pcre2 stays memory-safe: decoding is total
   and bounded by the slice, so no read leaves the subject. The answers
   are then unspecified, as libpcre2's are. The backtracking JIT's native
   code answers as the interpreter on any subject, a broken promise's
   included (`btcall::bt_searched`, which needs only the bail class
   and a floor at most the start): on a UTF subject it reads only units
   below 0x80, bailing to the VM at the first unit at or above it (the
   bail class), `.` reading the unit after the one it takes as well
   (`btsim::peek_insns`), but for a caseless backreference's compare,
   which may read one against an ASCII group unit outside `K`, `k`, `S`
   and `s` as a mismatch, or runs only where every unit it can read is
   below 0x80 (`vm::bt::search_may_of`), and its literals and
   backreferences compare bytes as the VM does
   (`jit::tests::unchecked_ill_formed_subjects_answer_as_no_jit`,
   `jit::tests::utf_invalid_subjects_answer_as_no_jit`). The
   interpreter's answer there is what
   its total decoding gives: `cg_pcre2_syntax::utf` decodes each malformed
   sequence as one `Invalid` byte, so every non-continuation byte is a
   decode position and backward stepping is the exact inverse of forward
   stepping on any input. Subject checks back up over the lookbehind with
   `back_chars`, which repeats upstream's byte rule so UTF error offsets
   match. `PCRE2_MATCH_INVALID_UTF` is not a promise: an invalid subject
   is accepted, and its valid fragments are matched one at a time (4.3).
7. Input-sized allocations use `try_reserve`, and failure returns
   `PCRE2_ERROR_NOMEMORY`.
8. **The general context allocator (Q5) [2026-10-23].** The user's
   `malloc`/`free` from a general context allocate and free the outer
   block of every object handed to C: contexts, code and match data. As
   upstream, a context made from a general context keeps its allocator,
   copies use the original's, `pcre2_compile` uses the compile context's,
   and `pcre2_match_data_create_from_pattern` without a general context
   uses the code's. Without one, blocks come from libc `malloc`/`free`.
   Everything an object owns (the compiled `Regex`, an ovector of more
   than four pairs, match state, the copied subject) is on Rust's global
   allocator; an ovector of up to four pairs is in the match data's own
   block: threading
   the user's allocator through every engine collection costs too much
   (ABI-006). A block not aligned for the object (8
   bytes) is returned and counts as allocation failure.
9. **No cancellation points [2026-10-24].** glibc acts on a pending
   `pthread_cancel` only at a cancellation point, by unwinding the thread.
   libpcre2 makes no such call, so a thread cancelled inside it is unwound
   after the call returns (VTest2 cancels its syslog threads that way). In cg-pcre2 the unwind would hit `guard()`'s `catch_unwind`, which
   cannot rethrow a foreign exception, and glibc aborts the process. So no
   entry point makes a system call that is a cancellation point. cg-pcre2
   made two, both lazily (`cancel.rs`):
   - `getrandom`, for the first `RandomState` of each thread (`code.rs`'s
     keyed check, regex-automata's maps). It is a system call where the
     kernel has no vDSO `getrandom` (before Linux 6.11) and in musl.
     `guard()` now makes that first one with cancellation disabled, which
     costs a thread-local flag check per call. Disabling cancellation
     around every call would cost two atomic updates instead, about 16 ns
     a call on arm64. `pcre2_match` and `pcre2_jit_match` run under
     `guard_unprepared()` and make the check only before a registry
     lookup or the matcher (and the ask for the native entry's code after
     `pcre2_jit_compile`, which may build the automaton), so a call
     answered from the match data's pattern by its native code makes
     none. The registry's epoch, which
     every such call reads, sits in tables that make two `RandomState`s
     when they are built; their one builder (`width.rs`'s `tables_init`)
     makes the check itself, so the epoch read makes none on any path.
     `pcre2_get_ovector_pointer` also runs under `guard_unprepared()`
     and never makes the check: it tests the match data for NULL, reads
     its magic word and returns the ovector's pointer (for up to 4 pairs
     the address of the units inside the block, `inline_ptr`, else the
     box's pointer), and none of that makes a `RandomState`. Nor does `pcre2_match_data_create`, which
     reads its general context and allocates.
   - `available_parallelism` (an `open`), for the default cache pool size
     of a regex-automata `meta::Regex`. The linear engine now sets the
     size; it never uses that pool.

   New code and dependency updates must keep I/O, sleeping, thread joins
   and the like out of the entry points. `tests/abi/cancel.c` calls them
   with a cancel pending, and defines a `getrandom` that is a cancellation
   point, whatever the kernel.

   The caller's own code can still reach one: a callout, the recursion
   guard or a general context's allocator that writes a log line, say.
   libpcre2 lets glibc unwind the thread from there through its frames,
   leaking what the call had allocated. cg-pcre2 makes every such call
   through `cancel::call_back`, with cancellation disabled, and restores
   the caller's state after it. The callback's cancellation points
   return, the entry point finishes normally, and the pending cancel acts
   at the caller's next cancellation point (ABI-019). The libc default
   allocator is called directly: `malloc` and `free` are no cancellation
   points. This costs two `pthread_setcancelstate` calls per callback
   call, and nothing without a callback. Letting the unwind through
   instead would need `guard()` to pass a foreign unwind on, which
   `catch_unwind` cannot. `tests/abi/cancel_callback.c` cancels a thread
   inside each kind of callback.

As built (`object.rs`, `code.rs`, `matching.rs`):

- Objects are `#[repr(C)]` structs whose first field is the magic word,
  in a block from their own allocator (rule 8). The magic word's last
  byte names the width (0, 16 or 32; `width::magic`), so an object of
  one width is `PCRE2_ERROR_BADMAGIC` to another width's functions (NULL
  from a copy or constructor, ignored by a free). Each width has its own
  context, code and match data types, and its own code side table and
  copy cache below. Lengths and offsets are in code units of the width;
  `PCRE2_ZERO_TERMINATED` stops at the first zero unit; and the wrappers
  of every width call one generic body, so the checks below are written
  once. A callout block (`callout.rs`) carries the subject, mark and
  callout string as `PCRE2_SPTR`s of its width; a serialized stream is
  bytes at every width and names its width in the header, so another
  width's decoder refuses it with upstream's `PCRE2_ERROR_BADMODE`. The
  blocks a free function takes by its payload pointer (serialized
  streams, converted patterns) carry a magic word of their width too, so
  another width's free ignores them. They are borrowed only
  through one checked accessor and freed only through one function that
  overwrites the magic first. A NULL or foreign object (match data and
  contexts included, which upstream never checks) returns
  `PCRE2_ERROR_NULL` / `PCRE2_ERROR_BADMAGIC`; the free and copy functions
  ignore it (a copy gives NULL).
- Contexts (`context.rs`) hold upstream's fields. `pcre2_compile` and
  `pcre2_match` turn them into `CompileOptions` / `MatchOptions` (NULL
  means the defaults); the character tables are copied at compile time,
  and the compile recursion guard travels as
  `CompileOptions::recursion_guard`. The callouts stay in the match
  context; each match entry point wraps the match callout in
  `callout.rs`'s trampoline (section 4.3).
- **A code object is one self-contained block [2026-10-23].**
  varnish copies a `pcre2_code` byte by byte (`PCRE2_INFO_SIZE` bytes,
  `memcpy`, then `pcre2_code_free` of the original), matches the copy
  and frees it with plain `free()`. So the block holds no pointer a copy
  needs. It is a fixed header (magic word, the allocator, the JIT modes,
  the section lengths, a keyed hash of the tail and a keyed hash of the
  header), then the name
  table (code units of the width, in native byte order and aligned for
  them), the first code unit bitmap and the pattern in cg-pcre2's serialized
  form (section 6 rule 10). `PCRE2_INFO_SIZE` is the block's length
  (ABI-007). `NAMETABLE`, `FIRSTBITMAP` and `pcre2_substring_nametable_scan`
  point into the block itself, so they live as long as the block or copy.
  The compiled `Arc<cg_pcre2::Regex>` lives out of band, and every entry
  point gets it through one accessor (`code::resolve`):
  - The original is registered in a side table keyed by its address,
    holding (tail hash, `Arc<Regex>`); `pcre2_code_free` removes the
    entry. A block whose address is registered with its own tail hash is
    the original, or a copy of the same pattern, which shares its `Regex`.
    The header records neither its own address nor a compile id, so two
    compiles of the same pattern give identical bytes, as upstream's do:
    varnish drops a duplicate ban by `memcmp` of the copies (`c00019`). A
    recorded address would not have been safe as the test anyway: a copy
    of a copy can land where the freed original was, which is varnish's
    exact pattern, so a pointer field trusted on the address alone would
    be a use after free. The table is sharded, so a lookup costs one read
    lock and one `Arc` clone. A match call skips even that when its
    match data's last call resolved the same block (address and tail
    hash) through the table and the table has not changed since: every
    removal, and every insert that replaces an entry, bumps a per-width
    epoch (an insert at a free address changes no answer a cache holds,
    since caches hold only patterns found), which the match data
    keeps with the address, the tail hash and its pattern
    (`code::resolve_cached`). A call whose match data holds no
    such pattern (one made per call, as HAProxy's and Varnish's are)
    asks its thread's cache first: 256 slots per width, each the table's answer
    for an address and tail hash at one epoch, whose pattern is lent to
    the call and given back when the match data is freed or moves to
    another pattern, so repeated matches from one thread take no lock
    and change no reference count (`code::local`). A match data used
    with several patterns in turn (PHP keeps one for every call) also
    keeps its own cache of them, made when its pattern first changes:
    entries made as patterns come, in the order they were first
    parked, each naming the
    one taken after it last time, with an index of 128 sets of 4 by tail
    hash, which grows to four times the sets when a set is
    full once a quarter of the index's ways are in use, up to 2,048 sets
    (libselinux 3.12 cycles thousands of patterns on one), so a caller that cycles its patterns in order (Apache's one
    match data a thread) reads its entries one after another;
    filled at one epoch and given back whole to
    the thread's cache at its next lookup once the epoch moves, and which
    never evicts, so a pattern whose set is full
    stays with the thread's cache (`code::MdCache`). The cache is the
    match data's last field, and `rc` and the DFA flag share `options`'s
    word, so the match data is no larger. A match data made from
    a pattern keeps the pattern its creation borrowed for its first
    call. A slot of an older
    epoch is never used, so a block freed and compiled again at the same
    address gets its new pattern. The header's magic check runs either
    way. `pcre2_jit_match` reads the recorded JIT modes from the header
    and resolves the block only when the mode is not recorded.
  - Any other block with the magic word is a bytewise copy. Its header
    must pass the keyed check (a random per-process SipHash key), and the
    lengths must add up. Its tail must have the keyed hash the header
    names. Its `Regex` then comes from a process-wide LRU cache keyed by
    the tail's bytes, bounded at 256 patterns and 16 MiB per width, because a copy
    freed with `free()` never says so. On a miss the pattern is recompiled
    from the tail's stream, and re-encoding it must reproduce the tail.
    Anything else is `PCRE2_ERROR_BADDATA` (no magic word:
    `PCRE2_ERROR_BADMAGIC`), and `pcre2_code_free` ignores a corrupt copy
    instead of calling the allocator its header names. A copy freed with
    `pcre2_code_free` goes to that allocator, as upstream's does. A code
    pointer not aligned to 8 bytes is `PCRE2_ERROR_BADMAGIC`.
  - The `Regex` is immutable and `Sync`, so copies share it, and match
    data keeps the pattern of its last match alive. `pcre2_code_copy`
    makes a new registered original that shares the `Regex`, whatever the
    source. `pcre2_code_copy_with_tables` equals `pcre2_code_copy`: the
    tables are an owned, immutable copy inside the `Regex`.
  - The side tables' locks survive `fork` (`fork.rs`): the first
    use of the library registers `pthread_atfork` handlers. The prepare
    handler builds nothing; it takes every registry shard's write lock
    and the three cache mutexes of each width whose tables are built,
    in one fixed order (no other path holds one of them while it takes
    another), and then closes the lazy parts' fork gate; the parent and
    child handlers open it and release the locks. A pattern's lazy parts
    (native code, the DFA, the prefilter), the class tables, a width's
    tables and the keyed check's key are built outside their `OnceLock`
    and moved in through that gate (`cg_pcre2::lazy::get_or_init`), so
    a child finds each built or empty and never inherits a build under
    way; threads that find a part empty at once each build it, and the
    first value in is kept (ABI-044).
- One `begin` function runs the match argument checks in upstream's order
  (match data, NULLs, option bits against the entry point's mask, the
  zero-terminated length, `start_offset`, then the code's magic) for
  `pcre2_match`, `pcre2_jit_match` and `pcre2_dfa_match`. A failure is
  recorded in the match data and never touches the ovector.
- A length whose units span more than `isize::MAX` bytes describes no
  real buffer; it is refused (compile error 188, match
  `PCRE2_ERROR_BADDATA`) instead of read.
- The match outcome reports the highest set group whatever the ovector's
  size; the C layer turns it into upstream's return code (0 when the
  ovector is too small) and sets trailing group pairs to `PCRE2_UNSET`.
- Caller buffers are written through `OutBuf` or through a slice of the
  caller's stated length (section 6 rule 11; T7 lists which).
- The substring functions (`substring.rs`) follow `pcre2_substring.c`
  check for check. What upstream leaves undefined is refused: NULL or
  foreign objects and NULL out-pointers (`PCRE2_ERROR_NULL` /
  `PCRE2_ERROR_BADMAGIC`), a match data block with no match call yet
  (`PCRE2_ERROR_NOSUBSTRING`), and an ovector the caller edited to point
  outside the subject (`PCRE2_ERROR_INVALIDOFFSET` from every function,
  where upstream checks only one and `pcre2_substring_list_get` reads out
  of bounds). The copy functions check the length before writing, so a
  short buffer is left untouched, as upstream. The blocks they hand out
  come from the match data's allocator behind a private header (magic
  word and allocator, 32 bytes where upstream's is 24), so each free
  function ignores the other's blocks; the list block is upstream's
  layout from the list pointer on (section 3.3).
- `pcre2_maketables` (`tables.rs`) asks libc's `<ctype.h>` in the current
  locale through the `cg_pcre2::maketables::Ctype` oracle, which lays the
  block out as upstream's `pcre2_maketables.c` (section 3.3), and returns
  it in a raw block from the general context's allocator, as upstream.
  The engine only ever holds a copy of a caller's tables.
- A panic inside `pcre2_compile` is reported as error code
  `PCRE2_ERROR_INTERNAL` with a NULL result.
- `pcre2_pattern_info` (`info.rs`) follows upstream's argument order: a
  NULL `where` with a known key returns the answer's size without reading
  the code pointer; then NULL code, the magic word and unknown keys
  (`BADOPTION`) are checked. `NAMETABLE` points at the code block's copy
  of the name table (built at compile time in upstream's layout, section
  3.3), or at a static byte when there are no names, and `FIRSTBITMAP` at
  the block's copy of the bitmap; both live as long as the code block. cg-pcre2's own sizes (section 2):
  `SIZE` is the code block's length (above), `FRAMESIZE` the size
  of one backtracking frame (captures go on the undo trail, section 4.3),
  and `JITSIZE` 0 until `pcre2_jit_compile` records a mode, then 4
  (`jit::jit_size`, section 4.7).

### 5.4 Install layout and packaging (as built)

`make install DESTDIR=... PREFIX=/usr` builds, links and runs
`scripts/install.sh`, which writes Wolfi's file set for the three
libraries and the POSIX wrapper: `libpcre2-{8,16,32}.so.0.16.1` with
their `.so.0` and `.so` links, `libpcre2-posix.so.3.0.9` with the
`libpcre2-posix.so.3` and `libpcre2-posix.so` links (all to the real
file, as Wolfi's are), `pcre2.h`, `pcre2posix.h`,
`lib/pkgconfig/libpcre2-{8,16,32,posix}.pc` and
`bin/pcre2-config`. No static archives are installed.

- `pkgconfig/libpcre2-{8,16,32,posix}.pc.in` and
  `scripts/pcre2-config.in` are upstream's, configured as Wolfi configures
  them (`libpcre2-posix.pc`: `Libs: -lpcre2-posix`, `Cflags:
  -DPCRE2POSIX_SHARED`, `Requires.private: libpcre2-8`). `pkg-config
  --libs --cflags`, `--static` and `pcre2-config --libs8 --libs16
  --libs32 --libs-posix --version --cflags --cflags-posix --prefix` print
  what pcre2-dev's print. `Version` is the tracked release,
  read from `include/pcre2.h` (3.2).
- Each `.pc` file's `Description` names cg-pcre2 and its `License` is
  `Apache-2.0 AND BSD-3-Clause WITH PCRE2-exception AND Unicode-3.0` (the
  library is ours, the headers and error texts are PCRE2's, and the
  `cg-pcre2-unicode` tables compiled into it derive from the UCD, `NOTICE`).
  `cg-pcre2-unicode`'s crate licence is `Apache-2.0 AND Unicode-3.0` for the
  same reason; the other crates keep the workspace's `Apache-2.0`.
- `contrib/wolfi/cg-pcre2.yaml` is the melange package recipe, the
  packaging source: `cg-pcre2-libpcre2-8-0`, `cg-pcre2-libpcre2-16-0` and
  `cg-pcre2-libpcre2-32-0` have libpcre2-8-0's, libpcre2-16-0's and
  libpcre2-32-0's files, `cg-pcre2-libpcre2-posix-3` libpcre2-posix-3's (it
  depends on this build's `cg-pcre2-libpcre2-8-0`, its `DT_NEEDED`), and
  `cg-pcre2-dev` pcre2-dev's without the static archives. Its tests check the SONAMEs, version nodes
  and the wrapper's `DT_NEEDED libpcre2-8.so.0`, the pkg-config and
  `pcre2-config` output, and build programs with pkg-config's flags that
  load cg-pcre2 and call `regcomp`/`regexec`.
  Each library package provides its Wolfi name (`libpcre2-8-0` and so
  on) at `0.<version>` and replaces it, and `cg-pcre2-dev` does the same
  for `pcre2-dev`, with `pc:` and `cmd:pcre2-config` at the tracked
  release. Every package sets `provider-priority: 200`, so where both
  repositories are configured, a fresh install of a consumer (grep, git)
  gets cg-pcre2's libraries. The `pc:` and `cmd:` names still resolve to
  Wolfi's `pcre2-dev`, whose `10.49-rN` sorts above `10.49` (apk compares
  provided versions before the priority), and `pcre2-dev` pins Wolfi's
  libraries. A system that already has Wolfi's packages keeps them through
  `apk upgrade`, with or without `pcre2-dev`. `apk add` of the cg-pcre2
  packages swaps them in one transaction, and `apk del` brings Wolfi's
  back, again with or without `pcre2-dev` (`tests/packaging/swap.sh`).

## 6. Security rules

These are binding, and they come from the study of PCRE's past CVEs
**[2026-10-22]**:

1. `unsafe` exists only in `cg-pcre2-capi`. Every other cg-pcre2 crate is
   `#![forbid(unsafe_code)]` (checked by `ci/lint-unsafe.sh`); a crate
   Verus checks forbids it in every ordinary build and only denies it
   while Verus runs. Vetted dependencies with internal
   `unsafe` (memchr, aho-corasick, regex-automata if used) are acceptable;
   pin them and review updates.
2. Compile in a single pass into growable `Vec`s. There is no length
   pre-pass and no fixed workspace. Size limits are explicit budget checks
   that return the PCRE2 error code. Two exceptions, the verified native
   emitters: `linear::native::emit` lays out its code before writing it
   (`emit::layout`, then `emit::emit_blocks`), and so does the
   backtracking JIT's `linear::native::btemit` (`btemit::emit_layout`,
   then `emit_insns`). Each lays out from template lengths Verus proves
   equal to the templates it writes (`btvalidate`'s closed-form lengths
   for the backtracking templates). The words still go into a growable
   `Vec` (the layout's size is a capacity hint only), and each emitter
   ensures its code is what the layout places (`emit_blocks` that the
   code's length is the layout's end, `btemit::emit_insns` each template
   at its place and the code's length the last resume's end), so a
   layout that disagrees with the code does not verify. Nothing else lays
   out before it emits. **[2026-10-31]**
3. The compiled program is typed bytecode with index jumps. It is verified
   before a code object is returned, and interpreters use checked access.
   In a release build that holds by proof: `compile` ensures the program
   is well formed (`wf`, T3), and `vm::verify::verify_compiled` builds
   its `VerifiedProgram`, running the verifier's checks only in debug
   builds. Hand-built programs go through `vm::verify`'s checks in every
   build.
   A miscompile is then a wrong answer or `PCRE2_ERROR_INTERNAL`, never
   memory corruption.
4. Machine code only for one-pass tables, the dense DFA's forward
   tables and the VM programs the backtracking JIT covers (section 4.7).
   Code comes only from `cg_pcre2::linear::native`, and only words proved
   correct (in tests, checked) become executable, never writable and
   executable at once (section 4.7, JIT1 JS5). Anchored
   code (one-pass and dense) is mapped on `emit::encode`'s proof, as an
   `Encoded`, find code on `emit::encode_find`'s, as an `EncodedFind`,
   and the backtracking JIT's code on `btemit::emit`'s, as a
   `btcall::BtEncoded` (JS1, JS2, JS3' and JS7 of its words), each with
   no check at runtime. The checkers `check_program`,
   `check_find_program` and `check_bt_program` run only in tests.
   **[2026-10-31]**
5. No unbounded native recursion. Parser, analysis and matchers use
   explicit heap stacks. Nesting is bounded by `parens_nest_limit`. Pattern
   recursion is frames on the budgeted backtrack stack.
6. Checked arithmetic for sizes. `overflow-checks = true` in release, which
   turns an overflow into a caught panic. Numbers are bounded at the lexer.
   A 32-bit target runs the safe crates' tests in CI (the `test32`
   check, `ci/test-32.sh`), so a size that overflows only where `usize` is
   32 bits trips there. The target is `i686-unknown-linux-musl`, built with
   the official 1.99.1 toolchain from a pinned `rustup` (installer and
   channel manifest SHA-256 checked; Wolfi's rust has only the host's std)
   and linked by `rust-lld` against the target's bundled musl, so no 32-bit
   libc is needed. It runs natively on the x86_64 runner and under
   `qemu-i386` on aarch64. The spike rejected `wasm32-wasip1` (under
   `wasmtime`): it has no threads and aborts on panic, so the five test
   binaries with a thread test died at that test and lost every test after
   it, where i686 unwinds and runs everything as the 64-bit hosts do. A
   test that fails only on 32 bits is a bug with its own issue, ignored on
   32 bits only at a `TODO(#n)`.
7. Subjects and patterns are slices, and UTF decoding is total in both
   directions. `NO_UTF_CHECK` is never undefined behaviour. `\C` is
   rejected in UTF modes.
8. One `Budget` charges all matcher memory and steps against `match_limit`,
   `depth_limit` and `heap_limit` (section 7).
9. A linear-time engine is the default for regular patterns (section 4.4).
10. Serialization re-compiles from the stored pattern, and libpcre2 blobs
    are rejected. As built (`cg_pcre2::serialize`, ABI-002): a little-endian
    header (magic, format version, code unit width, code count, total
    length), one tables block for all codes, then each code's pattern and
    compile settings. `pcre2_serialize_decode` has no length argument, so
    it reads the magic, then the header, then exactly the total length
    the header declares; every record is checked against that slice, and
    a code count is checked against the bytes left before anything is
    allocated. The width field is `U`'s unit size (1, 2 or 4, as
    upstream's `sizeof(PCRE2_UCHAR)`), and pattern lengths are in units,
    each stored little-endian at that width. Each library decodes only its
    own width (`serialize::decode_as::<U>`) and recompiles at it. A stream
    of another width is `PCRE2_ERROR_BADMODE`, as upstream. That total
    length is the stream's word, so `pcre2_serialize_decode` trusts the
    caller that the stream is whole, as libpcre2's does.
    `cg_pcre2_serialize_decode_n` (ABI-035) takes the caller's length as
    well, reads only that slice (`serialize::stream_within_as`), and
    refuses a header that declares more (`PCRE2_ERROR_BADSERIALIZEDDATA`):
    the decoder for a stream from outside the process.
    `pcre2_serialize_encode` writes format version 2: the same records,
    then the writing build's id (`serialize::build_id`, a hash of the
    compile's sources from `crates/cg-pcre2/build.rs`) and each code's
    facts (capture count, name table, first code unit bitmap). A code
    object's tail keeps a version 1 stream of its one code. A version 2
    stream from this build decodes lazily (LD1):
    `pcre2_serialize_decode` makes each code object block from the record
    and its facts, with no compile, after checking every record's capture
    count against its pattern (no more than half its length in bytes,
    nor than 65535; `code::captures_fit`), and refuses the stream with
    `PCRE2_ERROR_BADSERIALIZEDDATA` if one is above it; its header holds
    its own address and the stream's capture count, under the header's
    keyed check, so
    a bytewise copy (at another address) is not taken for it. Until its
    first use, `pcre2_match_data_create_from_pattern` sizes a match data
    from that count. The first use that needs the
    pattern compiles it from the tail's stream, checks that it gives back
    the whole tail and the count (`code::first_use`), and registers it as
    the original's; a stream that fails is `PCRE2_ERROR_BADSERIALIZEDDATA`
    on that use. So nothing read from a stream is trusted before the
    pattern's own compile agrees with it. A stream of version 1, or from
    another build, is recompiled on decode, as before.
11. Caller buffers are written through one capacity-checked writer
    (`OutBuf`), or through a bounds-checked slice of the caller's stated
    length: the substitute output, `regexec`'s `pmatch`, the serialized
    codes and the DFA workspace (T7 lists each and
    what bounds it).
12. Security-relevant behaviour gets negative tests: truncation, NULLs,
    bad magic, limits that must trip, invalid UTF.
13. Miri runs over cg-pcre2-capi's tests. The `miri` check (`ci/miri.sh`,
    every pull request) runs every unit and integration test of the one
    crate with `unsafe` but the known ones (below) under Stacked Borrows,
    then the tests that start threads again over a few scheduler seeds;
    the on-request `miri-tree` check (label `ci/run:miri-tree`) runs the
    same tests under Tree Borrows, which takes twice as long as both.
    Each runs in parallel shards, each Miri process running its tests one
    at a time and printing each name as it starts; a pass still running
    `MIRI_SHARD_TIMEOUT` seconds (900) after it started, or `MIRI_TIMEOUT`
    seconds after the script started (each check sets it under its own
    timeout), is killed with every process below it, and the script fails
    naming the test it was in. A known test killed so fails: it has
    not failed the way its row says. The script finds the test binaries
    itself (the unit tests and each file under `tests/`, less those
    `nomiri` names, none today) and fails if one cannot list its tests or
    lists none. The thread tests are the `#[test]` functions whose bodies
    call `thread::spawn` or `thread::scope`, or carry a `miri: threads`
    comment (threads started through a helper); a `miri: no-seeds`
    comment, with its reason, leaves one out, and one the Miri build
    leaves out (`cfg(not(miri))`) is skipped with a message, since it has
    nothing to run. Wolfi has no nightly, so the script installs a dated nightly
    with Miri from a pinned `rustup`, both SHA-256 checked as rule 6's
    toolchain is. Under `cfg(miri)` cancellation is a no-op and
    `pcre2_maketables` reads the C locale (Miri calls neither
    `pthread_setcancelstate` nor `<ctype.h>`), the stress tests run fewer
    rounds, and a test that needs files or processes is ignored with its
    reason. A Miri report in library code is a bug with its own issue.
    The one way to skip its test is a row in `ci/miri-known.txt` (the
    test's full name, `#n`, what Miri flags), not a `cfg(miri)` or
    `TODO(#n)` at the test: the test stays as it is, and the Stacked
    Borrows pass runs it alone and requires it to still fail with
    undefined behaviour, so the fix that makes it pass deletes the row.
    A report only Tree Borrows makes has a `tree-borrows` row: its test
    runs under Stacked Borrows like any other, is left out of the
    `miri-tree` pass, and must still fail there, so that check stays
    green, and its other tests run, until the fix. The list is empty
    today, so the check's first step, `ci/miri-selftest.sh`, runs those
    paths against a stub cargo.

## 7. Limits and DoS posture

- PCRE2's API, the `(*LIMIT_MATCH=)`/`(*LIMIT_DEPTH=)`/`(*LIMIT_HEAP=)`
  syntax (which can only lower limits), the error codes and the defaults
  are kept unchanged: match 10,000,000; depth = match; heap 20,000,000 KiB;
  parens 250; varlookbehind 255.
- All matcher memory goes through one `Budget`, so a small limit can only
  produce the documented error, never a short buffer. CVE-2026-86145 was
  exactly that kind of short buffer.
- The linear engine still charges `heap_limit` for its state and
  `match_limit` one call per position, so only a limit of 0 trips it (on
  the VM). A limit error that libpcre2 returns can become a real result on
  cg-pcre2. That is deliberate (ABI-013, as built in 4.4): the engine's time
  is linear in the subject for any limit, which is what a small limit
  protects against. The constant is the automaton's size, so the search's
  worst case answers to the limits before it runs (4.4): past the
  build's default match limit for the whole call, a worst case per
  position past `match_limit` sends the call to the VM, and so does a
  search state past `heap_limit`.
- The backtracking VM memoizes failed states for patterns with
  lookaround or atomic groups but no backreferences (4.3 "Memoization"),
  so such a pattern that tripped `match_limit` can also return a result
  (ABI-021). The rule that keeps libpcre2's limit behaviour where a
  caller asks for it: memoization is off when the match or depth limit
  is below upstream's default 10,000,000, whether the caller, the
  pattern (`(*LIMIT_MATCH=)`, `(*LIMIT_DEPTH=)`) or the hardened profile's
  defaults lowered it, so php (`pcre.backtrack_limit`), modsecurity and
  the conformance blocks that expect a limit error keep getting it. A
  lowered heap limit keeps memoization, whose table gives way before the
  limit trips.
- Defaults never change silently. The **hardened profile** is a
  separate build with lower match-time defaults: match 1,000,000; depth =
  match; heap 131,072 KiB (128 MiB); parens and varlookbehind unchanged.
  - It is a build-time Cargo feature, `hardened` on `cg-pcre2`, forwarded as
    `cg-pcre2-capi/hardened`, mirroring upstream's `configure
    --with-match-limit=1000000 --with-heap-limit=131072`. A hardened
    `libpcre2-8.so.0` has an ABI some libpcre2 build could have, and
    `pcre2_config` reports its values. It is not a runtime switch such as
    an environment variable: limits that depend on the caller's
    environment surprise setuid and daemon consumers, and upstream has none.
  - Only `cg_pcre2::defaults` reads the feature; the values flow from there
    through the contexts, the `Budget` and `pcre2_config`. `(*LIMIT_*=)`
    still only lowers a limit, and the context setters can still raise it.
  - Build: `cargo build --release --features cg-pcre2-capi/hardened && sh
    scripts/link-so.sh release`. `CG_PCRE2_CARGO_FEATURES=cg-pcre2-capi/hardened`
    does the same for `ci/abi.sh` (`tests/abi/hardened.c`) and
    `ci/consumers.sh`. The `hardened` check runs cg-pcre2's and
    cg-pcre2-capi's tests with the feature on x86_64, one package per
    instance (`crates/cg-pcre2/tests/hardened.rs`).
  - Measured on the arm64 builder (hardened build): every testinput block gives
    the same result as on the default build, and so do the grep, git, glib,
    nginx and php consumer tests. `(a+)+b` on the VM trips the match limit
    in 52 ms instead of 517 ms. A match that needs 520 MiB of undo trail
    stops at 128 MiB in 100 ms. 1,000,000 is also PHP's own
    `pcre.backtrack_limit`.
  - The depth limit follows the match limit, as upstream's configure
    default does, rather than a separate 100,000. Frames never outnumber
    match calls, and the heap limit already bounds their memory. With
    100,000, glib's `/regex/match-simple/165` and
    `/regex/compiled-regex-after-jit-failure` fail with
    `PCRE2_ERROR_DEPTHLIMIT`, as on Wolfi's libpcre2 with that limit. Both
    match a group repeated over a 200,000-character line in 8 MiB.

## 8. Testing

| layer | what | where |
|---|---|---|
| unit | Rust tests per crate, negative cases for every security-relevant rule | `cargo test --workspace` |
| Miri | cg-pcre2-capi's unit and integration tests under Miri, but `ci/miri-known.txt`'s, which must still fail: Stacked Borrows and the thread tests over several seeds; Tree Borrows on request (6 rule 13) | `ci/miri.sh` (`make miri`, all three; the `miri` check; the on-request `miri-tree` check) |
| 32-bit | the unit tests of `cg-pcre2-syntax`, `cg-pcre2-unicode`, `cg-pcre2` and `cg-pcre2-testdata` on `i686-unknown-linux-musl`, where `usize` is 32 bits (6 rule 6) | `ci/test-32.sh` (the `test32` check) |
| C ABI | SONAME, version nodes, export set vs map, the C smoke test against `include/pcre2.h`, Wolfi grep loading the library | `ci/abi.sh` (`make smoke`) |
| header | `PCRE2_*`/`REG_*` definitions identical to Wolfi pcre2-dev | `ci/header-check.sh` |
| conformance | upstream 10.49 `testdata/` (public domain) through upstream's `pcre2test`, patched to use only the public API, against our `.so`s at 8, 16 and 32 bits; normalized, compared per pattern block; the failing blocks of every width must be exactly the reasoned deviations in `tests/upstream/deviations.txt`. Differential mode: the same inputs and any pcre2test file (the corpora) on cg-pcre2 and on Wolfi's installed libpcre2-8, -16 and -32, at each width, plain and with `-jit`, against the advisory deviation list `tests/upstream/differential.txt` | `ci/conformance.sh testdata` (`make conformance`; a blocking check since the MVP); `ci/conformance.sh differential --jit` (the on-request `differential` check, all three widths; corpora on the GCE builders) |
| testdata runner | upstream testinput 1, 2, 4 and 5 parsed in Rust and run against `cg_pcre2::Regex`, printing `testinputN: P/T` (informational, no deviation list yet) | `cargo test -p cg-pcre2-testdata` |
| fuzz | libFuzzer on `cg_pcre2::Regex` (the `regex` target) and on `Regex<u16>` and `Regex<u32>` (`regex_wide`): arbitrary pattern, options, limits and subject; no panic, no internal error, the ovector contract, limits respected; seeded from the testinput patterns | `ci/fuzz.sh` (`make fuzz`; the on-request `fuzz` check) |
| differential | the linear engine vs the VM on every eligible testinput 1, 2, 4 and 5 pattern (4.4) | `crates/cg-pcre2/tests/linear.rs` |
| corpora | real-world patterns (OWASP CRS, Suricata ET Open, Symfony and Laravel routing, nginx and ingress-nginx locations, rebar) with their consumers' compile options, in pcre2test input with generated subjects; the patterns Wolfi's libpcre2 refuses go to `-errors` files; read by the differential mode and the fuzzers | `ci/corpora.sh` (`--check`; `tests/corpora/README.md`) |
| differential fuzz | libFuzzer at the C ABI: Wolfi's libpcre2-8 (interpreter, and its JIT as a third voice) vs cg-pcre2's `libpcre2-8.so.0`, both `dlopen`ed into one C driver; compile results, pattern info, `pcre2_callout_enumerate`'s callout points, `pcre2_pattern_convert`'s output (and the glob setters' return codes) under a header bit, match, DFA and substitute results compared, divergences an ABI entry or an open issue explains tolerated | the on-request `fuzz-diff` check |
| ABI fuzz | upstream's OSS-Fuzz harness `pcre2_fuzzsupport.c`, patched to the public API, under ASan and UBSan, linked against cg-pcre2's `libpcre2-8.so.0`, `-16` and `-32` in turn; caller-buffer guard bytes, a tracking general context, callout block and mark checks, `pcre2_callout_enumerate` block checks and `pcre2_pattern_convert` buffer and output checks, and an abort on `PCRE2_ERROR_INTERNAL` from any call | `ci/fuzz-abi.sh` (the on-request `fuzz-abi` check) |
| consumers | grep, git, glib, nginx and php built from their pinned upstream sources against Wolfi pcre2-dev, their regex tests run with cg-pcre2's library, plus a selftest on Wolfi's `grep -P`; the later consumers are listed in `tests/consumers/README.md`, among them qt (16-bit), fish (32-bit), tig (POSIX) and rizin (all three widths at once) | `ci/consumers.sh` (`make consumers NAME=<name>`; the on-request `consumers` check) |

**Conformance harness (as built).** `tests/upstream/README.md` has the
details. The decisions behind it:

- `pcre2test` keeps its modifier parsing, but its compile and match contexts
  are shadow structures. They are copied into real contexts through the
  `pcre2_set_*` functions before each call, so the run exercises the
  setters, and cg-pcre2's context layout stays its own (3.3).
- A failure is counted per pattern block (`testinputN:<line>`), not per
  file, so the list shrinks one block at a time.
- The MVP gate is the deviations list, checked strictly both ways: a
  failing block that is not listed, a listed block that passes or is gone,
  and a line without a reason all fail the check. Each line's one-line
  reason starts with the active `docs/abi-changes.md` entry for the
  difference, so a deviation is deliberate and documented (3.4), never an
  unexplained failure. A non-deliberate failure is a bug to fix, with an
  issue, not a line to add. At the MVP the list was testinput15:12 and 15
  (ABI-004) and testinput24 and 25's glob blocks (ABI-014, since
  removed).
- The `-jit` passes run as RunTest runs them **[2026-11-03]**:
  tests 1-5, 9-12, 21, 22, 26 and 27 run again with `-jit` against the
  same expected output, as `testinputN[-<bits>]-jit:<line>` blocks. On
  aarch64, and on x86-64 Linux in the default build (the `x86-jit`
  feature, a processor with BMI1) **[2026-11-07]**, that pass runs cg-pcre2's
  native code wherever a pattern gets it (4.7); elsewhere it runs the
  matcher the plain pass runs. So the check
  runs on both architectures as separate checks: `pcre2-testdata` and
  `differential` pinned to amd64 (`medium-amd64`), and
  `pcre2-testdata-arm64` and `differential-arm64` on arm64. A pattern's
  code is made from its eighth match call after `pcre2_jit_compile`, and
  few testdata patterns have that many subjects: when the passes were added,
  the arm64 run mapped 40 programs, all at 8 bits. Its deviations are the plain pass's (testinput22's ABI-031
  blocks at 8 and 16 bits). Tests 16 and 17 (libpcre2's JIT itself), 8
  (bytecode), and the EBCDIC and heap tests are skipped, each with its
  reason printed.
- Every width runs, as RunTest runs them: one `pcre2test` built
  with 8-, 16- and 32-bit support runs each test with `-8`, `-16` and
  `-32` against that width's expected output, adding 11-13 and leaving
  out the 8-bit-only 9, 10, 18 and 19 at 16 and 32 bits. The widths run
  in parallel. A `pcre2test` without a width, or a width that does not
  load cg-pcre2's library, fails the run rather than skipping. The shim's
  width-specific helpers are defined per width by including the shim
  once per width, so the patch stays one patch.
- The wide blocks (`testinputN-16:<line>`, `testinputN-32:<line>`) are
  listed in `deviations.txt` under the 8-bit rules: one deviation list, every
  reason an active `ABI-nnn` entry. The first wide runs used a
  separate list that allowed `TODO` reasons naming an issue, so
  untriaged failures could land; its only lines were testinput15's blocks 12 and 15 at both
  widths, the 8-bit ABI-004 deviations, so no wide-only deviation
  exists.
- Tests 18 and 19 link `pcre2test` against cg-pcre2's
  `libpcre2-posix.so.3`, so they run the shipped wrapper (4.8).
  testinput18:165, `(*LIMIT_HEAP=0)xx`, returns REG_ESPACE as libpcre2
  does: the literal's states are counted, so under a heap limit of 0 the
  linear engine's cost check sends the call to the VM, which trips it.
- The differential mode compares with Wolfi's libpcre2-8, -16 and
  -32 themselves, through upstream's unpatched `pcre2test` (built
  with `SUPPORT_JIT`, the layout of Wolfi's match context, and
  `CG_PCRE2_PCRE2TEST_WIDE`, as the cg-pcre2 side is), so it needs no recorded
  output and covers the corpora, the real JIT (`-jit`, testinput17) and
  Wolfi's build configuration. Each width runs the inputs the testdata
  mode runs at that width, and its keys carry the width as
  `deviations.txt`'s do (`testinput2-16:12`). Its deviation list may list bugs (`#n`, open, `kind/bug`) as
  well as `ABI-nnn` entries, because it collects findings rather than
  gating; it is checked only for the files, widths and passes a run
  covered, so CI, without corpora, still checks the testdata lines. On the testdata
  the plain pass differs in exactly the testdata deviations; the -jit pass
  adds testinput17's JIT stack and match-limit blocks
  (ABI-008, ABI-013; at 16 and 32 bits, which have no linear engine, the
  one match-limit block that still differs is ABI-021's memoization).
  `JIT compilation was not successful` lines are normalized away
  in this mode only, so the testdata mode's results do not move.

**Testdata runner (as built).** `crates/cg-pcre2-testdata` is the fast,
C-free companion to the pcre2test route, which stays the source of truth:

- pcre2test echoes every input line, so each line's expected results are
  the testoutput lines between its echo and the next one's. The parser
  follows pcre2test's main loop and refuses exactly what pcre2test refused
  with a `** ` line; anything else it cannot follow is a parse error, and
  the test fails on one.
- A case is a pattern (its compile result: code, offset and text, not the
  `here:` line) or a subject line pcre2test ran. The runner renders the
  result as pcre2test prints it (`/g` and `altglobal` included) and
  compares lines. `/I` and `/B` output is not compared.
- Cases needing what the runner does not model (substitution, callouts,
  copy/get, POSIX, locale tables, ...) are skipped with the reason, and are
  skipped the same way whatever the engine does, so totals stay stable.

**Fuzz harness (as built).** `fuzz/` is its own Cargo workspace, so
`cargo test --workspace` never builds libFuzzer. The decisions behind it:

- It builds on the stable toolchain with `libfuzzer-sys`: `ci/fuzz.sh`
  passes the SanitizerCoverage flags cargo-fuzz uses, which are stable
  `-C` options, and no sanitizer, since the engine is safe Rust. A finding
  is a panic (overflow checks and debug assertions are on, and
  `check_compile_error` asserts that no compile error is an internal
  error), a libFuzzer timeout or an OOM.
- The input is a fixed header (option words, newline, limits, start
  offset, ovector size), then pattern and subject, so a seed is a
  testinput pattern with its option modifiers and one subject line.
- Limits come from small tables (match and depth down to 1, heap down to
  0 KiB). Two properties check them: the matcher holds at most twice the
  heap limit plus 64 KiB, and a result reached under the small limits is
  the same under the default ones. For a pattern the linear engine
  takes, the limits can pick the engine, so `leftchar` and
  `rightchar`, which each engine reports its own way (ABI-013), are left
  out.
- `match_limit` counts per start position, so the check caps it at
  1,000,000 over the start positions, weighted by one more per 64 capture
  groups (each call saves and restores capture slots). Without the cap a
  4 KiB subject, or a thousand groups, ran a match for seconds under
  instrumentation and tripped libFuzzer's timeout with no engine bug.
- When a match runs on the linear-time engine, the check compiles the
  pattern again with `CG_PCRE2_EXTRA_NO_LINEAR` and requires the VM's return
  code, ovector, `startchar` and mark under the same limits. A VM limit
  error skips the comparison, and so does a linear `PCRE2_ERROR_HEAPLIMIT`,
  which the linear engine returns only for a heap limit of 0, as upstream
  does whatever the subject; a search state or a cache bound past a
  larger limit sends the call to the VM.
- The mutator (`fuzz/src/grammar.rs`) parses the pattern into a loose
  tree (atoms, groups, alternatives, quantified items) that writes back
  byte for byte, malformed patterns included, and mutates it with the
  PCRE2 10.49 grammar written as tables: insert, delete, replace or copy a
  node, wrap nodes in any group form or a quantifier, edit a class, add a
  start-of-pattern item. It refers only to groups and names the pattern
  has, so most mutations compile. Crossover splices a node of one input's
  pattern into another's. 20% of mutations go to libFuzzer's byte
  mutator over the whole input and 10% over the subject alone, so
  malformed patterns, the header and subjects stay covered. Mutations keep
  the header layout (only the pattern length changes) and drop anything
  nesting deeper than the default `parens_nest_limit`; the tree is built
  and walked with explicit stacks. `fuzz/pcre.dict` gives the byte
  mutator PCRE tokens.
- Seeds are upstream's testinput files plus, when it exists, every
  `testinput-*` file in `target/corpora` (`CG_PCRE2_CORPORA`), read through
  `cg-pcre2-testdata` against itself since corpora have no testoutput.
- Known engine bugs are tolerated narrowly, each at a `TODO(#n)` in
  `fuzz/src/lib.rs`, rather than skipped by pattern.
- Presubmit's `lint / clippy` (and `make lint`) runs clippy over `fuzz/`
  as a plain build, without the SanitizerCoverage flags, so the harness
  compiles on every PR; only fuzzing itself is on request.
- A second target, `regex_wide` (`fuzz/src/wide.rs`), covers the
  16- and 32-bit paths (4.9): a width byte, then the `regex` target's
  input with its pattern and subject bytes read as little-endian units (a
  partial last unit dropped; the pattern length counts bytes, the start
  offset units). It checks the same properties with the width's UTF
  error codes and texts, and asserts that a wide pattern never runs on the
  linear engine (4.9 rule 6) in place of the linear property. A
  cross-width property checks results against the 8-bit path. It
  is advisory in the fuzz binary, on only with `CG_PCRE2_CROSS_WIDTH=1`
  (`make fuzz` passes it through), because random runs keep finding new
  disagreements, mostly upstream's own. The fuzz crate's `--lib` tests run
  it over the seeds and the regression inputs on every PR that runs the
  `fuzz` check (`ci/run:fuzz`). No CI leg runs it on random input; random
  campaigns are manual (`CG_PCRE2_CROSS_WIDTH=1 make fuzz`),
  and new disagreements are recorded in an issue. The property works
  like this: when the pattern and the subject are all Unicode scalar values, the same text
  is compiled and matched at u8, u16 and u32 in UTF mode (start offset and
  offset limit taken in scalars), and the compile error and offset, or the
  capture count, match status or error, ovector, start of the match and
  mark must agree, offsets mapped to scalar positions. It skips what
  legitimately differs by width: a pattern not compiled in UTF mode (the
  code-unit range), `\C`, `(*UTF16)` and its kind, a pattern whose study
  read a later branch of a group repeated `{0}` (`Info::skip_zero_branch`:
  upstream, and cg-pcre2 with it, takes a first code unit from it),
  `PCRE2_EXTRA_ALLOW_SURROGATE_ESCAPES` (an error in UTF-16 mode), invalid
  text, and a limit error at any width (the 8-bit pattern may run on the
  linear engine, ABI-013). It also lets through what upstream gives
  differently per width. Representative inputs of each kind were checked
  with pcre2test 10.49 at `-8`, `-16` and `-32`. The kinds are name lengths
  and some error offsets, which are counted in code units, and
  start-of-match optimizations, which work on code units and so skip
  different starts at each width. The widths must agree once rerun with
  `PCRE2_NO_START_OPTIMIZE`. Without a match, the optimizations can change
  a no-match's mark, a `PCRE2_ERROR_RECURSELOOP` or a partial match. They
  change a match only where another width stopped first, at a start the
  matching widths skipped: a recursion error, a `(*COMMIT)`, a `(*SKIP)`,
  or a `PCRE2_PARTIAL_HARD` partial match (hard partial matching returns
  the first partial found, and the starts tried differ per width). In
  that case the rerun must not match. Its mutator
  transcodes the pattern to UTF-8, runs the grammar mutator and transcodes
  back, so wide patterns are mutated structurally; a pattern that does not
  transcode (a lone surrogate, a value above U+10FFFF) goes to the byte
  mutator, and the 8-bit dictionary is not used. Since the grammar writes
  only ASCII escapes, 15% of mutations write one edge unit (a surrogate,
  a pair, a noncharacter, U+10FFFF, values past it) into the pattern or
  the subject. Seeds are testinput11
  and testinput12 converted to each width as pcre2test does. `ci/fuzz.sh`
  gives each target half of `FUZZ_SECONDS`, one after the other, with
  separate corpora; the wide target's findings are named `regex_wide-*`.

**Differential fuzzer (as built).** A C driver, built with Wolfi's
clang-21 and `-fsanitize=fuzzer,undefined`, loads Wolfi's libpcre2 and
cg-pcre2's library side by side and compares their answers at the C ABI:
compile results, pattern info, callout points, pattern conversion, and
match, DFA and substitute results, with upstream's JIT as a third voice.
It runs at 8, 16 and 32 bits on both architectures, shares the engine
fuzzer's input header and seeds, and fails on any divergence that
neither a `docs/abi-changes.md` entry nor an open issue explains. Timeouts and OOMs are not findings
there; the engine fuzzer owns cg-pcre2's.

**ABI fuzz harness (as built).** `fuzz/abi/README.md` has the checks and
the provenance. The decisions behind it:

- `pcre2_fuzzsupport.c` is vendored unmodified; `fuzz/abi/patches/`
  replaces the include of `pcre2_internal.h` with `fuzz/abi/cg-pcre2-abi.h`
  and the JIT gate's `code->blocksize` with `PCRE2_INFO_SIZE`, and adds
  two hooks (start, end of input). Everything else lives in the header,
  which redefines the `pcre2_*` names the harness calls as checking
  wrappers, so the harness's own code stays upstream's.
- The harness is width-generic upstream, and the header and the
  serialize target are too: `pcre2.h`'s unsuffixed names,
  `PCRE2_UCHAR` buffers, sizes in code units and guards in bytes. So
  `ci/fuzz-abi.sh` builds both at 8, 16 and 32 bits against
  `libpcre2-8`, `-16` and `-32.so.0`, and the self-test fails a row that
  passes only at some of its widths; the POSIX target stays at 8 bits, the
  wrapper's only width.
- cg-pcre2's Rust code has no ASan instrumentation (Rust's ASan needs
  nightly), so ASan sees the harness, the checks and every
  `malloc`/`free`/`memcpy` through libc, but not the library's own stores.
  Writes into caller memory are therefore checked with guard bytes after
  each buffer (substring copies, `pcre2_substitute`, a heap DFA workspace)
  and a buffer one unit short that must stay untouched. The self-test
  plants a fault for each detector and requires its report: ASan on a
  C-side overrun, the guard bytes on the library's own terminator written
  past a buffer it was told is one unit longer, and likewise for the
  allocator, DFA workspace, callout and `PCRE2_ERROR_INTERNAL` checks.
- Contexts and match data come from a general context whose allocator
  tags its blocks: a free of a foreign block or with the wrong
  `memory_data` is a finding, and every block must be freed by the end of
  the input (5.3 rule 8). Double frees reach ASan's `free`. LeakSanitizer
  sees the library's own leaks, since Rust allocates through libc: a
  `leak-*` artifact is a finding like a `crash-*` one, judged from the
  artifacts because fork mode exits with only the last job's status.
- The harness links with `-lpcre2-8` and no rpath, so the library comes
  from `LD_LIBRARY_PATH`. The harness checks `(cg)` in
  `PCRE2_CONFIG_VERSION` at start-up and exits otherwise; the self-test
  runs it without `LD_LIBRARY_PATH`, where it meets Wolfi's libpcre2-8,
  and requires the refusal. Only the harness gets the variable: the
  instrumented library would break other tools that load libpcre2-8.
- The library is built with coverage and debug assertions, so a failed
  assertion is `PCRE2_ERROR_INTERNAL`, which the wrappers abort on. `SUPPORT_JIT` is on, so `pcre2_jit_compile` and the
  JIT dispatch of `pcre2_match` run (4.7); `SUPPORT_DIFF_FUZZ` is off,
  since it would compare cg-pcre2's matcher with itself.
- Seeds are the engine fuzzer's (`fuzz/src/bin/seed.rs`) and the past
  findings and CVE reproducers in `fuzz/seeds/`, converted by
  `fuzz/abi/seeds.c` to the harness's format: the options as one
  `uint64_t`, then the pattern, which the harness also uses as the
  subject. A `fuzz/seeds/` file loses its ovector size and start offset.
  `ci/fuzz-abi.sh` stops unless every `fuzz/seeds/` file is converted.
- The serialize target (`fuzz/abi/serialize.c`) is a second
  binary with the same build, header and checks. libselinux decodes the
  streams in `file_contexts.bin` on every `selabel_open`, so the stream
  is input read from a file. The target sends arbitrary bytes to
  `pcre2_serialize_decode` only when they meet its contract (the length
  the header declares is readable), and to `cg_pcre2_serialize_decode_n`
  always; the two must agree. Its seeds come from the fuzzed library's
  own encoder, so they carry its build id and reach the lazy decode.
- The POSIX target (`fuzz/abi/posix.c`) is a third binary with the
  same build and header. frr, mariadb's tools, tig and xterm hand
  patterns from users and configuration files to the POSIX wrapper. The
  target runs each input through cg-pcre2's `libpcre2-posix.so.3` and
  through upstream's (Wolfi's, loaded with `dlopen`), and checks at
  start-up that both wrappers bind the one cg-pcre2 engine, so a
  difference is the wrapper's: option mapping, `nmatch` and
  `REG_STARTEND` handling, `re_nsub`, `re_erroffset` and the `regerror`
  texts. Guard entries after `pmatch` and guard bytes after the
  `regerror` buffer catch writes past the caller's memory, since the
  library is not ASan-instrumented. The calls ABI-016 lists as undefined
  upstream are never made.

**Consumer harness (as built).** `tests/consumers/README.md` has the
convention. The decisions behind it:

- A consumer is compiled against Wolfi's `pcre2-dev` headers, not ours,
  and run with `LD_LIBRARY_PATH` pointing at a directory holding only
  cg-pcre2's libraries, every `libpcre2-*.so*` it builds: that is how a Wolfi
  binary would meet cg-pcre2, and a consumer of a new library needs no
  harness change.
- The swap is proved, not assumed: the harness checks
  `PCRE2_CONFIG_VERSION` names cg-pcre2, and each `run.sh` must run a
  program under `LD_DEBUG=libs` showing the loader initialized
  `libpcre2-8.so.0` (and any other soname it names, such as
  `libpcre2-posix.so.3`) from that directory only (`ci/consumers.sh
  loaded`). A library missing from the directory makes the check fail,
  not fall back to the system's.
- Sources are fetched by URL and SHA-256 into a cache that is re-verified
  on every use. A consumer's extra build dependencies are Wolfi packages
  listed in its own directory and installed with apk, so a consumer lands
  without touching the shared check file.
- Failing test ids are compared with the consumer's
  `expected-failures.txt` the way the conformance deviation list works: a new
  failure fails, a listed id that passes prints a `NOTICE`, except a
  pinned one: an id carrying both libraries' answers
  (`ID:SYSTEM>CG-PCRE2`, as rspamd's limits differential records them)
  that does not appear fails, since its answers changed or the
  documented difference went away (`ci/consumers-compare.sh`).
  The differentials that compare the two libraries' answers themselves
  pin them too (systemd's and postfix's outputs as CRCs, modsecurity's
  CRS ids as stage counts with a CRC of the stages), and a
  consumer test that checks libpcre2's answer itself pins the answer it
  wants and the one it got on cg-pcre2, read from what it prints (a
  token or a CRC, `ID:WANT>GOT`); only an ordinary assertion
  failure is paired, and a crash, a timeout, a missing result or a
  failure the extraction does not recognize keeps an id no pinned line
  matches.
- A consumer's own test driver (php's `run-tests.php`) runs on the
  system libpcre2-8 when it uses regexes itself; only the program under
  test gets cg-pcre2's, so an engine gap fails tests, not the harness. The
  suite also runs on the system library first, so a test that fails
  there too shows in the log.

CI is the checks `ci/README.md` lists. It stays lean:
there is no cargo cache, so keep the number of checks low and keep slow
tools out of the default path.

## 9. Performance without JIT [2026-10-22]

**CPU floor.** cg-pcre2 ships one binary per architecture, with no build-time
`target-cpu` floor. SIMD paths (AVX2, AVX-512, NEON) are picked at run time,
as challoc does. Peak performance may require a modern CPU, but every host
in the baseline gets correct, reasonable speed. SIMD code stays inside the
vetted dependencies (memchr, aho-corasick). It is not written in cg-pcre2.

**Plan, in priority order:**

1. **Required-literal prefilters:** memchr, memmem and Teddy, driven by the
   analysis pass. They are used only where they are unobservable: no
   callouts, no verbs, no partial matching, not `NO_START_OPTIMIZE`.
2. **Lazy DFA, forward and reverse, for regular patterns.** Find the match
   bounds first, then compute captures only within the matched span.
3. **Skip capture tracking** when the ovector needs only group 0 or the
   caller only wants match or no match. Validate UTF-8 with SIMD.
4. **A backtracker compiled to closures**, not a bytecode interpreter loop
   (measured and not taken; see below). Memoize `(insn, pos)` in a
   bitset for the patterns that need backtracking (selective memoization;
   off whenever it would change callout, verb or limit behaviour).

**Known gap.** The JIT wins on backtracking-heavy patterns, so benchmark
that gap explicitly and never hide it. "Faster" claims must name the
comparison (PCRE2 interpreter, PCRE2 JIT, or rust/regex).

**Benchmarks.** cg-pcre2 adds an engine to rebar. Consumer workloads (git grep
-P, GNU grep -P, nginx locations, PHP `preg_*`, ModSecurity CRS,
haproxy) run in the Wolfi container. Compile throughput is measured too,
because PHP and nginx compile per request or per worker.

As built: `bench/cg-pcre2-bench.c` is one C program built against
Wolfi's pcre2-dev. `ci/bench.sh` (`make bench`) runs it on libpcre2-8
with `pcre2_match` and with the JIT, and on cg-pcre2 through `LD_LIBRARY_PATH`
with `pcre2_match` and `pcre2_jit_match`. The workloads cover throughput on
generated texts, per-call overhead, backtracking, compile time, the DFA
and catastrophic patterns. Every workload's match count must agree across
the four runs, or the run fails with `MISMATCH`. The one exception is the
catastrophic workloads, whose return codes may differ. Numbers come only
from `make bench-vm`. `bench/README.md` gives the format perf PRs report
in, and `bench/baseline.md` holds the first baseline. rebar and the
consumer workloads are suites under `bench/` (`NAME=<suite>`).

As built, item 3's UTF-8 check: `utf::validate` runs the standard
library's `core::str::from_utf8`, which accepts exactly what upstream's
`valid_utf` accepts and is vectorised. Only when it fails does the
byte-at-a-time classifying validator run, from `valid_up_to` (a character
boundary of the valid prefix), so the code and offset stay upstream's.
`cg-pcre2-syntax/tests/utf_fast.rs` proves the equivalence (all strings of
up to 4 bytes, plus random strings with errors at chunk boundaries).
The accept decision is now `utf::is_valid`, a shift DFA in safe
Rust (no SIMD): one `u64` row per byte value, the states 6-bit offsets
into it, so a step is a load and a shift. Two streams, over the halves of
the subject split at a non-continuation byte, run in lockstep so their
dependency chains overlap, and 64-byte all-ASCII blocks at a character
boundary are skipped. Only a rejected subject goes on to `from_utf8` and
the classifying validator for the code and offset. A vetted SIMD
dependency (`simdutf8`) was the alternative; caching validated ranges
across calls was not taken, as the caller may change the subject between
calls.

As built, item 1: the VM driver's literal prefilter (4.3
"Driver"), from the analysis's literal facts. It applies only
where cg-pcre2's own accelerations cannot be observed (no callouts, no
verbs, no partial matching, not `NO_START_OPTIMIZE`), plus not anchored
and not `FIRSTLINE`, not with a lowered limit and not with a recursion or
subroutine call; the linear engine has
regex-automata's own prefilters, and
`pcre2_dfa_match` uses it in its start loop as the driver does (4.5).

As measured, item 4's closures: **not taken**. The experiment
(branch `issue-193-closure-backend`) turned each core instruction of a
`VerifiedProgram` (characters, classes, literals, `RepeatOne`, `Split`,
`Jump`, registers, saves and captures, anchors, `Match`, `Fail`) into a
closure with its operands decoded, built by a loop from the last
instruction to the first. A closure called the next one directly when
both were in the same block of N instructions, so calls nested at most N
deep, and otherwise returned the next step to a driving loop.
Backtracking, the trail and the `Budget` stayed the interpreter's,
through the same `Machine` helpers. It matched the interpreter on
testinput1, 2, 4 and 5 at every start offset (limits and inspected
bounds included) and on the whole `cg-pcre2` test suite. Speed-up over the
interpreter, with memoization off (a match limit below the
default), on 16 vCPU machines (Neoverse-V3 and Xeon 6975P-C),
medians of 9:

| on the VM | arm64 N=1 | arm64 N=16 | amd64 N=1 | amd64 N=16 |
|---|---|---|---|---|
| `(\w+\s?)*\d$` (`backtrack`'s call) | 0.80x | 0.94x | 1.04x | 1.07x |
| `(x+x+)+y` | 0.83x | 0.92x | 1.02x | 1.04x |
| `^(a\|b\|ab)*c` | 0.80x | 0.98x | 1.10x | 1.18x |
| `^(?:a{1,3}?b?)*c` | 0.92x | 1.04x | 1.12x | 1.13x |
| `^(\d+)-(\d+)$`, one short call | 0.67x | 0.73x | 0.75x | 0.77x |
| three scans of 1 MiB of text | 0.71-0.83x | 0.77-0.93x | 0.77-0.98x | 0.80-1.02x |

The bar was 1.5x on the backtracking workloads on both builders,
so the backend was not merged. The VM's hot loop already runs the hot
instructions inline with their operands in the instruction, and keeps
the machine's fields in registers, which an indirect call per closure
cannot; a backtracking search spends its time in what both backends
share (`RepeatOne` runs, frames, the trail, the limit checks), not in
dispatch. `make bench`'s own backtracking workloads never reach such a
backend: `backtrack` runs on the linear engine (4.4), and `cata-*` need
lookaround or atomic groups and memoize. Its tables were unchanged within
noise, apart from a small loss on the VM scans from the experiment's
lookup of the closures per call. The gap that remains is in those shared
helpers: `backtrack`'s call on the VM without memoization takes 110 ms
(arm64) and 121 ms (amd64), against 37.6 and 41.0 ms for libpcre2's
interpreter and 5.2 and 5.7 ms for its JIT. An earlier attempt (branch
`issue-193-closure-experiment`: a closure per instruction or per
straight-line run, the other instructions through the interpreter's
step) measured 0.6-1.0x on VM scans and, in noisier runs, 0.75-1.4x on
backtracking calls, with one unexplained 2x on a 9 us call.

As built: on `make bench`'s `\b`-led VM scans (`repeated-word`,
`lookahead-example`, 0.6x of libpcre2's interpreter) the time went to
the attempts a leading `\b` fails inside each word and to the loop
round each item a greedy `\w+` gives back, more than to dispatch. The
driver now steps over the first and the repeat runs the second in place
(4.3 "Driver" and "Hot path"), with the same results and charges. Both
scans went from 0.6x to about 1.1x (arm64) and 1.15x (amd64) of
libpcre2's interpreter; libpcre2's JIT is still 4-6x faster on them.

**The required code unit before either engine.** Upstream's
`pcre2_match` looks for the study's required code unit before its first
attempt, and a subject without it is no match. The VM's search makes that
check, but the linear engine runs first and walks the subject.
`Gate::check_required` (`driver.rs`) makes the check once in
`engine::exec_in`, before either engine, under the conditions in which the
search's first start-of-match check makes it: no partial matching, a heap
limit at the default or above, and a rest of the subject shorter than
upstream's `REQ_CU_MAX` bound for the call's anchoring (at compile even
under `PCRE2_MATCH_INVALID_UTF`, where the gate is not anchored). A UTF
subject without the unit is checked first, as upstream checks it before
any start-of-match check, and a call whose check fails goes to the
engines, which report the error. Where the
unit is missing, the search would stop before any attempt, so no callout,
limit or mark can show. A call whose subject has the unit pays a scan to
it, so a profile decides (`Program::req_profile`): the first 64 calls the
check applies to make it and count, and it stays when 6 or more lacked the
unit (the costs even out at about 7%). The one-pass entry
(`linear::exec_native`) makes the check only where the profile kept it,
on a rest shorter than the anchored `REQ_CU_MAX` bound, and its own calls do not count: it answers a miss with the lead or with
an anchored walk that stops where the subject stops extending a match.
The proofs' side is SO1 ("The required unit before either engine") and
LE1.

## 10. Consumers

- **43 consumer families** in Wolfi: 42 have a `DT_NEEDED` entry and the
  43rd is systemd, which uses dlopen.
- By width:
  - **8-bit:** 39 families.
  - **16-bit:** only qt5, qt6 and rizin.
  - **32-bit:** only fish and rizin.
  - rizin is the only family that needs all three widths (`librz_util`);
    the `rizin` consumer runs them together.
  - **POSIX:** only frr, the mariadb tools, tig and xterm.
- systemd `dlsym`s seven `_8` symbols:
  - `compile`, `match`, `match_data_create` and `match_data_free`;
  - `code_free`;
  - `get_error_message` and `get_ovector_pointer`.
- Every binary built against 10.47 or later needs the `PCRE2_10.47` node
  (section 5.2).
- **47 of the 79** 8-bit exports are used. The 32 unused ones may stay
  error-returning stubs.
- `pcre2_jit_compile` is called by 24 families and `pcre2_jit_match` by 8.
  haproxy treats any JIT error other than `BADOPTION` as fatal.
- Error code values are ABI (glib maps 132 codes).
- libselinux uses serialization but checks the version string first
  (section 3.2).
- The API is the small part. The real surface is the pattern language,
  because php, grep -P, nginx, haproxy, GLib, Qt and others accept arbitrary
  user patterns.

## 11. Open questions

These are the questions still open after 2026-10-22:

- how exactly to port PCRE's optimizations (Q7);
- the dependency trust definition and cargo-vet (Q9);
- the public Rust API (Q11);
- the Suricata corpus licence (Q12).

Q1 (version scripts) is answered in 5.2, Q2 (JIT) in 4.7, Q3
(serialization) in 3.2, Q5 (gcontext allocators) in 5.3 rule 8, Q6
(panics) in 5.3, and Q8 (a 16/32-bit linear path: none, the wide
libraries run on the VM) in 4.9.
