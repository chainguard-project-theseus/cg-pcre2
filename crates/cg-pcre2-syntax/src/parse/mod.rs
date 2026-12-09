//! The single-pass pattern parser (design 4.1, design 6).
//!
//! [`parse`] turns a pattern into an [`Ast`]. It follows `parse_regex()` in
//! upstream's `pcre2_compile.c`, so the error codes and offsets match
//! PCRE2 10.49, but it builds a tree instead of a flat "parsed pattern":
//!
//! - There is one pass and no size pre-pass. Nodes go into a growable arena,
//!   and open groups live on an explicit stack of frames. Nothing
//!   recurses, so nesting is bounded only by `parens_nest_limit`.
//! - The pattern is read through a cursor over the slice. "End of pattern"
//!   is always a bounds check, never a read past the end (cves.md PAR).
//! - Numbers are bounded as they are read, with checked arithmetic.
//! - The parser is generic over the pattern's code unit (`u8`, `u16` or
//!   `u32`, design 4.9). Offsets are in code units of that width. Syntax is
//!   matched through [`Parser::at`], which reads a unit as a byte; values
//!   come from [`Parser::unit`] and [`Parser::char_at`], as `u32`.
//!
//! This module holds the main loop, the core constructs (literals, `.`,
//! anchors, alternation, capturing and non-capturing groups, quantifiers)
//! and the shared readers (numbers, quantifier counts, names). Escapes are
//! in `escape`. Classes, option settings, the other group kinds, verbs and
//! callouts are dispatched to `class`, `options`, `groups` and `verbs`.

// Verus does not support `while let` or let chains, so the verified code
// here writes them as `loop` with `let`-`else` and as nested `if`s.
#![allow(clippy::while_let_loop, clippy::collapsible_if)]

use alloc::boxed::Box;
use alloc::vec::Vec;

use crate::ast::{
    Assertion, Ast, CharType, Greed, Group, GroupKind, Name, Node, NodeId, NodeKind, OptionBits,
    Reference, Repeat, Span, StartItem,
};
use crate::codes;
use crate::ir::names::NameCollector;
use crate::tables::{CTYPE_LCLETTER, CTYPE_WORD, Tables};
use crate::units::{CodeUnit, units_len};
use crate::utf::Decoded;
use cg_pcre2_unicode::props::GeneralCategory;
use escape::Escape;
use vstd::prelude::*;

pub mod class;
mod escape;
pub mod groups;
pub mod options;
pub mod verbs;

pub use options::{BSR_UNICODE, NEWLINE_LF};

/// `PCRE2_*` compile option bits (`pcre2.h`).
pub mod opt {
    use vstd::prelude::*;

    verus! {

    /// `PCRE2_ALLOW_EMPTY_CLASS`
    pub const ALLOW_EMPTY_CLASS: u32 = 0x0000_0001;
    /// `PCRE2_ALT_BSUX`
    pub const ALT_BSUX: u32 = 0x0000_0002;
    /// `PCRE2_AUTO_CALLOUT`
    pub const AUTO_CALLOUT: u32 = 0x0000_0004;
    /// `PCRE2_CASELESS`
    pub const CASELESS: u32 = 0x0000_0008;
    /// `PCRE2_DOLLAR_ENDONLY`
    pub const DOLLAR_ENDONLY: u32 = 0x0000_0010;
    /// `PCRE2_DOTALL`
    pub const DOTALL: u32 = 0x0000_0020;
    /// `PCRE2_DUPNAMES`
    pub const DUPNAMES: u32 = 0x0000_0040;
    /// `PCRE2_EXTENDED`
    pub const EXTENDED: u32 = 0x0000_0080;
    /// `PCRE2_FIRSTLINE`
    pub const FIRSTLINE: u32 = 0x0000_0100;
    /// `PCRE2_MATCH_UNSET_BACKREF`
    pub const MATCH_UNSET_BACKREF: u32 = 0x0000_0200;
    /// `PCRE2_MULTILINE`
    pub const MULTILINE: u32 = 0x0000_0400;
    /// `PCRE2_NEVER_UCP`
    pub const NEVER_UCP: u32 = 0x0000_0800;
    /// `PCRE2_NEVER_UTF`
    pub const NEVER_UTF: u32 = 0x0000_1000;
    /// `PCRE2_NO_AUTO_CAPTURE`
    pub const NO_AUTO_CAPTURE: u32 = 0x0000_2000;
    /// `PCRE2_NO_AUTO_POSSESS`
    pub const NO_AUTO_POSSESS: u32 = 0x0000_4000;
    /// `PCRE2_NO_DOTSTAR_ANCHOR`
    pub const NO_DOTSTAR_ANCHOR: u32 = 0x0000_8000;
    /// `PCRE2_NO_START_OPTIMIZE`
    pub const NO_START_OPTIMIZE: u32 = 0x0001_0000;
    /// `PCRE2_UCP`
    pub const UCP: u32 = 0x0002_0000;
    /// `PCRE2_UNGREEDY`
    pub const UNGREEDY: u32 = 0x0004_0000;
    /// `PCRE2_UTF`
    pub const UTF: u32 = 0x0008_0000;
    /// `PCRE2_NEVER_BACKSLASH_C`
    pub const NEVER_BACKSLASH_C: u32 = 0x0010_0000;
    /// `PCRE2_ALT_CIRCUMFLEX`
    pub const ALT_CIRCUMFLEX: u32 = 0x0020_0000;
    /// `PCRE2_ALT_VERBNAMES`
    pub const ALT_VERBNAMES: u32 = 0x0040_0000;
    /// `PCRE2_USE_OFFSET_LIMIT`
    pub const USE_OFFSET_LIMIT: u32 = 0x0080_0000;
    /// `PCRE2_EXTENDED_MORE`
    pub const EXTENDED_MORE: u32 = 0x0100_0000;
    /// `PCRE2_LITERAL`
    pub const LITERAL: u32 = 0x0200_0000;
    /// `PCRE2_MATCH_INVALID_UTF`
    pub const MATCH_INVALID_UTF: u32 = 0x0400_0000;
    /// `PCRE2_ALT_EXTENDED_CLASS`
    pub const ALT_EXTENDED_CLASS: u32 = 0x0800_0000;
    /// `PCRE2_ENDANCHORED`
    pub const ENDANCHORED: u32 = 0x2000_0000;
    /// `PCRE2_NO_UTF_CHECK`
    pub const NO_UTF_CHECK: u32 = 0x4000_0000;
    /// `PCRE2_ANCHORED`
    pub const ANCHORED: u32 = 0x8000_0000;

    /// Upstream's `PUBLIC_LITERAL_COMPILE_OPTIONS`: the options allowed
    /// with [`LITERAL`].
    pub const PUBLIC_LITERAL: u32 = ANCHORED
        | AUTO_CALLOUT
        | CASELESS
        | ENDANCHORED
        | FIRSTLINE
        | LITERAL
        | MATCH_INVALID_UTF
        | NO_START_OPTIMIZE
        | NO_UTF_CHECK
        | USE_OFFSET_LIMIT
        | UTF;

    /// Upstream's `PUBLIC_COMPILE_OPTIONS`: every defined compile option.
    pub const PUBLIC: u32 = PUBLIC_LITERAL
        | ALLOW_EMPTY_CLASS
        | ALT_BSUX
        | ALT_CIRCUMFLEX
        | ALT_VERBNAMES
        | DOLLAR_ENDONLY
        | DOTALL
        | DUPNAMES
        | EXTENDED
        | EXTENDED_MORE
        | MATCH_UNSET_BACKREF
        | MULTILINE
        | NEVER_BACKSLASH_C
        | NEVER_UCP
        | NEVER_UTF
        | NO_AUTO_CAPTURE
        | NO_AUTO_POSSESS
        | NO_DOTSTAR_ANCHOR
        | UCP
        | UNGREEDY
        | ALT_EXTENDED_CLASS;

    } // verus!
}

/// `PCRE2_EXTRA_*` option bits (`pcre2.h`).
pub mod xopt {
    use vstd::prelude::*;

    verus! {

    /// `PCRE2_EXTRA_ALLOW_SURROGATE_ESCAPES`
    pub const ALLOW_SURROGATE_ESCAPES: u32 = 0x0000_0001;
    /// `PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL`
    pub const BAD_ESCAPE_IS_LITERAL: u32 = 0x0000_0002;
    /// `PCRE2_EXTRA_MATCH_WORD`
    pub const MATCH_WORD: u32 = 0x0000_0004;
    /// `PCRE2_EXTRA_MATCH_LINE`
    pub const MATCH_LINE: u32 = 0x0000_0008;
    /// `PCRE2_EXTRA_ESCAPED_CR_IS_LF`
    pub const ESCAPED_CR_IS_LF: u32 = 0x0000_0010;
    /// `PCRE2_EXTRA_ALT_BSUX`
    pub const ALT_BSUX: u32 = 0x0000_0020;
    /// `PCRE2_EXTRA_ALLOW_LOOKAROUND_BSK`
    pub const ALLOW_LOOKAROUND_BSK: u32 = 0x0000_0040;
    /// `PCRE2_EXTRA_CASELESS_RESTRICT`
    pub const CASELESS_RESTRICT: u32 = 0x0000_0080;
    /// `PCRE2_EXTRA_ASCII_BSD`
    pub const ASCII_BSD: u32 = 0x0000_0100;
    /// `PCRE2_EXTRA_ASCII_BSS`
    pub const ASCII_BSS: u32 = 0x0000_0200;
    /// `PCRE2_EXTRA_ASCII_BSW`
    pub const ASCII_BSW: u32 = 0x0000_0400;
    /// `PCRE2_EXTRA_ASCII_POSIX`
    pub const ASCII_POSIX: u32 = 0x0000_0800;
    /// `PCRE2_EXTRA_ASCII_DIGIT`
    pub const ASCII_DIGIT: u32 = 0x0000_1000;
    /// `PCRE2_EXTRA_PYTHON_OCTAL`
    pub const PYTHON_OCTAL: u32 = 0x0000_2000;
    /// `PCRE2_EXTRA_NO_BS0`
    pub const NO_BS0: u32 = 0x0000_4000;
    /// `PCRE2_EXTRA_NEVER_CALLOUT`
    pub const NEVER_CALLOUT: u32 = 0x0000_8000;
    /// `PCRE2_EXTRA_TURKISH_CASING`
    pub const TURKISH_CASING: u32 = 0x0001_0000;

    /// Upstream's `PUBLIC_LITERAL_COMPILE_EXTRA_OPTIONS`.
    pub const PUBLIC_LITERAL: u32 = MATCH_LINE | MATCH_WORD | CASELESS_RESTRICT | TURKISH_CASING;

    /// Upstream's `PUBLIC_COMPILE_EXTRA_OPTIONS`: every defined extra option.
    pub const PUBLIC: u32 = PUBLIC_LITERAL
        | ALLOW_SURROGATE_ESCAPES
        | BAD_ESCAPE_IS_LITERAL
        | ESCAPED_CR_IS_LF
        | ALT_BSUX
        | ALLOW_LOOKAROUND_BSK
        | ASCII_BSD
        | ASCII_BSS
        | ASCII_BSW
        | ASCII_POSIX
        | ASCII_DIGIT
        | PYTHON_OCTAL
        | NO_BS0
        | NEVER_CALLOUT;

    } // verus!
}

verus! {

/// The largest repeat count (`MAX_REPEAT_COUNT`).
pub const MAX_REPEAT_COUNT: u32 = 65535;
/// The largest group number (`MAX_GROUP_NUMBER`).
pub const MAX_GROUP_NUMBER: u32 = 65535;
/// The longest group name, in code units of any width (`MAX_NAME_SIZE`).
pub const MAX_NAME_SIZE: usize = 128;
/// The most nodes the parser reserves room for before it starts.
const NODES_HINT: usize = 4096;

/// The default `parens_nest_limit` (`PARENS_NEST_LIMIT`).
pub const DEFAULT_PARENS_NEST_LIMIT: u32 = 250;

/// The compile settings that affect parsing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParseOptions {
    /// `PCRE2_*` compile options ([`opt`]).
    pub options: u32,
    /// `PCRE2_EXTRA_*` options from the compile context ([`xopt`]).
    pub extra_options: u32,
    /// The compile context's `parens_nest_limit`.
    pub parens_nest_limit: u32,
    /// The compile context's `max_pattern_length`, in code units.
    pub max_pattern_length: usize,
    /// The compile context's newline convention (`PCRE2_NEWLINE_*`).
    pub newline: u32,
    /// The compile context's `\R` convention (`PCRE2_BSR_*`).
    pub bsr: u32,
}

impl Default for ParseOptions {
    /// Upstream's default compile context, with no options set.
    fn default() -> ParseOptions {
        ParseOptions {
            options: 0,
            extra_options: 0,
            parens_nest_limit: DEFAULT_PARENS_NEST_LIMIT,
            max_pattern_length: usize::MAX,
            newline: NEWLINE_LF,
            bsr: BSR_UNICODE,
        }
    }
}

/// A parse failure: a compile error code from [`codes`] (`ERROR_*`) and the
/// code-unit offset upstream reports with it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParseError {
    /// The error code.
    pub code: i32,
    /// The offset into the pattern, at most its length.
    pub offset: usize,
}

/// Parses `pattern`, in code units of the library width `U` (design 4.9).
///
/// In UTF mode the parser checks the pattern with `U`'s validator after the
/// start-of-pattern items, unless `PCRE2_NO_UTF_CHECK`. Decoding is total
/// anyway, so an unvalidated pattern gives some result or error, never a
/// fault.
pub fn parse<U: CodeUnit>(pattern: &[U], opts: &ParseOptions) -> Result<Ast, ParseError> {
    parse_with_tables(pattern, opts, None)
}

/// [`parse`] with the character tables in force: a 1088-byte block in
/// upstream's layout, or `None` for the built-in C-locale tables. The
/// parser reads their `ctypes` for extended-mode white space.
pub fn parse_with_tables<U: CodeUnit>(
    pattern: &[U],
    opts: &ParseOptions,
    tables: Option<&[u8]>,
) -> (r: Result<Ast, ParseError>)
    ensures
        r matches Ok(a) ==> (crate::subset::rseq_pattern(pattern@) && crate::subset::seq_options(
            crate::subset::pre_opts(pattern@, opts.options),
            opts.extra_options,
        ) && crate::subset::case_ok(pattern@, crate::subset::pre_opts(pattern@, opts.options)) ==> {
            &&& crate::subset::ast_is_rseq(&a)
            &&& crate::subset::ast_rseq_toks(&a) == crate::subset::pat_otoks(pattern@, opts.options)
            &&& a.options == (OptionBits { compile: opts.options, extra: opts.extra_options })
            &&& forall|k: int| 0 <= k < a.nodes@.len() ==> (#[trigger] a.nodes@[k]).options == (OptionBits {
                compile: crate::subset::pre_opts(pattern@, opts.options),
                extra: opts.extra_options,
            })
            &&& (crate::subset::ast_pre(&a) == 1) == crate::subset::opt_pre(pattern@)
            &&& crate::subset::ast_pre(&a) == 1 ==> a.nodes@[0].span.start == 0
        }),
        r matches Ok(a) ==> (crate::subset::seq_pattern(pattern@) && crate::subset::seq_options(opts.options, opts.extra_options) && crate::subset::case_ok(pattern@, opts.options)
            ==> {
            &&& crate::subset::ast_is_seq(&a)
            &&& crate::subset::ast_seq_toks(&a) == crate::subset::pat_toks(pattern@, 0, opts.options)
            &&& a.options == (OptionBits { compile: opts.options, extra: opts.extra_options })
        }),
        crate::subset::rseq_pattern(pattern@) && crate::subset::seq_options(crate::subset::pre_opts(pattern@, opts.options), opts.extra_options)
            && crate::subset::case_ok(pattern@, crate::subset::pre_opts(pattern@, opts.options))
            && crate::subset::seq_checks(opts.options, opts.extra_options, opts.newline)
            && pattern@.len() <= opts.max_pattern_length ==> crate::subset::heap_only(r),
        crate::subset::seq_pattern(pattern@) && crate::subset::seq_options(opts.options, opts.extra_options) && crate::subset::case_ok(pattern@, opts.options)
            && crate::subset::seq_checks(opts.options, opts.extra_options, opts.newline)
            && pattern@.len() <= opts.max_pattern_length ==> crate::subset::heap_only(r),
        r matches Ok(a) ==> (crate::subset::gpattern(pattern@, opts.parens_nest_limit as int) && !crate::subset::rseq_pattern(pattern@)
            && crate::subset::seq_options(opts.options, opts.extra_options) && crate::subset::case_ok(pattern@, opts.options)
            && crate::subset::gcap_fit(pattern@, opts.options) ==> {
            &&& crate::subset::ast_is_gseq(&a)
            &&& crate::subset::ast_gtoks(&a) == crate::subset::pat_gtoks(pattern@, 0, opts.options)
            &&& a.options == (OptionBits { compile: opts.options, extra: opts.extra_options })
            &&& forall|k: int| 0 <= k < a.nodes@.len() ==> (#[trigger] a.nodes@[k]).options == (OptionBits {
                compile: opts.options,
                extra: opts.extra_options,
            })
            &&& crate::subset::gcaps_ok(&a, MAX_GROUP_NUMBER as int)
        }),
        crate::subset::gpattern(pattern@, opts.parens_nest_limit as int) && !crate::subset::rseq_pattern(pattern@)
            && crate::subset::seq_options(opts.options, opts.extra_options) && crate::subset::case_ok(pattern@, opts.options)
            && crate::subset::gcap_fit(pattern@, opts.options)
            && crate::subset::seq_checks(opts.options, opts.extra_options, opts.newline)
            && pattern@.len() <= opts.max_pattern_length ==> crate::subset::heap_only(r),
{
    proof {
        if crate::subset::seq_pattern(pattern@) {
            crate::subset::lemma_seq_rseq_pat(pattern@, 0, opts.options);
            crate::subset::lemma_no_pre(pattern@);
        }
        if crate::subset::seq_options(crate::subset::pre_opts(pattern@, opts.options), opts.extra_options) {
            crate::subset::lemma_pre_options(pattern@, opts.options, opts.extra_options);
        }
    }
    let ghost run = crate::subset::rseq_pattern(pattern@) && crate::subset::seq_options(
        crate::subset::pre_opts(pattern@, opts.options),
        opts.extra_options,
    ) && crate::subset::case_ok(pattern@, crate::subset::pre_opts(pattern@, opts.options));
    let ghost grun = crate::subset::gpattern(pattern@, opts.parens_nest_limit as int) && !crate::subset::rseq_pattern(pattern@)
        && crate::subset::seq_options(opts.options, opts.extra_options) && crate::subset::case_ok(pattern@, opts.options)
        && crate::subset::gcap_fit(pattern@, opts.options);
    let mut options = opts.options;
    // PCRE2_MATCH_INVALID_UTF implies PCRE2_UTF.
    if options & opt::MATCH_INVALID_UTF != 0 {
        options |= opt::UTF;
    }
    // The argument checks of pcre2_compile(), in its order, all at offset 0.
    if options & !opt::PUBLIC != 0 || opts.extra_options & !xopt::PUBLIC != 0 {
        return Err(ParseError {
            code: codes::ERROR_BAD_OPTIONS,
            offset: 0,
        });
    }
    if options & opt::LITERAL != 0
        && (options & !opt::PUBLIC_LITERAL != 0 || opts.extra_options & !xopt::PUBLIC_LITERAL != 0)
    {
        return Err(ParseError {
            code: codes::ERROR_BAD_LITERAL_OPTIONS,
            offset: 0,
        });
    }
    if pattern.len() > opts.max_pattern_length {
        return Err(ParseError {
            code: codes::ERROR_PATTERN_STRING_TOO_LONG,
            offset: 0,
        });
    }

    let mut p = Parser::new(pattern, opts, options);
    p.tables = Tables::new(tables);
    // A pattern has about one node per code unit or fewer, so this saves
    // the arena's first few regrowths. It is only a hint: if it fails, the
    // arena grows as it goes and reports a failure where it did.
    let _ = p
        .nodes
        .try_reserve(pattern.len().min(NODES_HINT).saturating_add(8));
    // The open branches hold at most every node: the same kind of hint.
    let _ = p.items.try_reserve(pattern.len().min(NODES_HINT).saturating_add(8));
    proof {
        if run {
            assert(p.seq_begin());
            if crate::subset::seq_checks(opts.options, opts.extra_options, opts.newline) {
                assert(options::checks_pass(p));
            }
        }
        if grun {
            assert(p.gseq_begin());
            if crate::subset::seq_checks(opts.options, opts.extra_options, opts.newline) {
                assert(options::checks_pass(p));
            }
        }
    }
    let ghost p_run = p;
    let r = p.run();
    // PW1: the POSIX look-ahead did linear work over the whole parse,
    // failed or not.
    proof {
        class::lemma_posix_work(p.class.scans@, p.bytes());
        assert(p.bytes().len() == pattern@.len());
        assert(p.class.scans@.work <= 3 * pattern@.len());
        // PW2: so did the quantifier look-ahead.
        lemma_repeat_work(p.class.scans@.repeats, p.bytes());
        assert(p.class.scans@.repeats.work() <= 9 * pattern@.len());
        // PW3: and so did the escapes' readers.
        lemma_escape_work(p.class.scans@.repeats, p.bytes());
        assert(p.class.scans@.repeats.reads.work <= 3 * pattern@.len());
        // PW3: and so did the property names' loop.
        lemma_prop_work(p.class.scans@.repeats, p.bytes());
        assert(p.class.scans@.repeats.props.work <= 3 * pattern@.len());
        // PW4: and so did the reference readers.
        lemma_name_work(p.class.scans@.repeats.names, p.bytes());
        assert(p.class.scans@.repeats.names.work <= 689 * pattern@.len());
    }
    let root = r?;
    let mut pattern_options = p.pattern_options;
    // The PCRE2_EXTENDED that PCRE2_EXTENDED_MORE implies is the parser's
    // own (upstream sets it in `parse_regex` only), so PCRE2_INFO_ALLOPTIONS
    // does not report it.
    if options & opt::EXTENDED == 0 {
        pattern_options.compile &= !opt::EXTENDED;
    }
    proof {
        if run {
            let o = opts.options;
            assert(o & !0x80u32 == o) by (bit_vector)
                requires
                    o & 0x80u32 == 0;
            assert(p_run.options.compile == opts.options);
            lemma_parsed_ast(p_run, p, root, pattern_options);
            if crate::subset::seq_pattern(pattern@) {
                let a = Ast { nodes: p.nodes, root, options: pattern_options, start_items: p.start_items };
                crate::subset::lemma_rseq_ast_seq(&a);
            }
        }
        if grun {
            let o = opts.options;
            assert(o & !0x80u32 == o) by (bit_vector)
                requires
                    o & 0x80u32 == 0;
            assert(p_run.options.compile == opts.options);
            let a = Ast { nodes: p.nodes, root, options: pattern_options, start_items: p.start_items };
            crate::subset::lemma_gcaps_ok(&a, MAX_GROUP_NUMBER as int);
        }
    }
    Ok(Ast {
        nodes: p.nodes,
        root,
        options: pattern_options,
        start_items: p.start_items,
    })
}

/// An ASCII decimal digit.
pub(crate) open spec fn byte_is_digit(b: u8) -> bool {
    0x30 <= b <= 0x39
}

/// A space or a tab.
pub(crate) open spec fn byte_is_space(b: u8) -> bool {
    b == 0x20 || b == 0x09
}

/// Is `b` an ASCII decimal digit?
pub(crate) fn is_digit(b: u8) -> (r: bool)
    ensures
        r == byte_is_digit(b),
{
    b.is_ascii_digit()
}

/// An ASCII hex digit.
pub(crate) open spec fn byte_is_hex(b: u8) -> bool {
    byte_is_digit(b) || (0x41 <= b <= 0x46) || (0x61 <= b <= 0x66)
}

/// The value of hex digit `b`, if it is one: `char::to_digit(16)`, in its
/// shape (a letter's case bit set, then one range check).
pub(crate) fn hex_value(b: u8) -> (r: Option<u32>)
    ensures
        r matches Some(d) ==> d < 16 && d == crate::subset::hex_of(b as u32),
        r is Some <==> byte_is_hex(b),
        byte_is_hex(b) <==> crate::subset::hex_unit(b as u32),
{
    let digit = b.wrapping_sub(b'0');
    if digit < 10 {
        return Some(u32::from(digit));
    }
    let lower = b | 0x20;
    proof {
        assert(0x61 <= lower <= 0x66 <==> (0x41 <= b <= 0x46 || 0x61 <= b <= 0x66)) by (bit_vector)
            requires
                lower == b | 0x20u8,
        ;
        assert(0x41 <= b <= 0x46 ==> lower == b + 0x20) by (bit_vector)
            requires
                lower == b | 0x20u8,
        ;
        assert(0x61 <= b <= 0x66 ==> lower == b) by (bit_vector)
            requires
                lower == b | 0x20u8,
        ;
    }
    let letter = lower.wrapping_sub(b'a');
    if letter < 6 {
        Some(u32::from(letter) + 10)
    } else {
        None
    }
}

/// Is `b` a space or a tab (the white space upstream allows inside braces)?
pub(crate) fn is_space_or_tab(b: u8) -> (r: bool)
    ensures
        r == byte_is_space(b),
{
    b == b' ' || b == b'\t'
}

/// [`syntax_byte`] as a spec.
pub(crate) open spec fn spec_syntax_byte(v: u32) -> u8 {
    if v <= 0xff {
        v as u8
    } else {
        0xff
    }
}

/// A code unit as a byte, for matching syntax characters: units above
/// 0xff read as 0xff, which is no syntax character (the syntax is ASCII).
/// In the 8-bit library this is the unit itself.
pub(crate) fn syntax_byte(v: u32) -> (r: u8)
    ensures
        r == spec_syntax_byte(v),
{
    u8::try_from(v).unwrap_or(u8::MAX)
}

/// Does `units` spell the ASCII `text`? (A `zip` and `all`.)
pub(crate) fn eq_ascii(units: &[u32], text: &[u8]) -> (r: bool)
    ensures
        r <==> (units@.len() == text@.len() && forall|k: int|
            0 <= k < units@.len() ==> units@[k] == text@[k] as u32),
{
    if units.len() != text.len() {
        return false;
    }
    let mut k: usize = 0;
    // Both bounds in the guard, so that neither index needs a check.
    while k < units.len() && k < text.len()
        invariant
            units@.len() == text@.len(),
            k <= units@.len(),
            forall|j: int| 0 <= j < k ==> units@[j] == text@[j] as u32,
        decreases units@.len() - k,
    {
        if units[k] != u32::from(text[k]) {
            return false;
        }
        k += 1;
    }
    true
}

/// `<[T]>::to_vec`: "Copies `self` into a new `Vec`." Here, not in
/// `cg-pcre2-unicode`'s vspec.rs: that crate does not link `alloc`.
#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification<T: Clone>[ <[T]>::to_vec ](s: &[T]) -> (v: Vec<T>)
    ensures
        v@.len() == s@.len(),
        forall|i: int| 0 <= i < s@.len() ==> cloned(#[trigger] s@[i], v@[i]),
;

/// `v` as a boxed slice (`Vec::into_boxed_slice`).
///
/// Trusted (S-pa5). A wrapper, not an `assume_specification`: that needs
/// `Vec`'s unstable allocator parameter. Public so the VM can reuse this
/// one seam.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
pub fn into_boxed<T>(v: Vec<T>) -> (b: alloc::boxed::Box<[T]>)
    ensures
        b@ == v@,
{
    v.into_boxed_slice()
}

/// Pushes onto an input-sized `Vec`, turning allocation failure into
/// `ERROR_HEAP_FAILED` instead of an abort (design 5.3, rule 7). The push
/// goes into room `reserve_one` made, so it cannot abort on an allocation
/// failure (verus/theorems/HL5.md).
#[inline]
pub(crate) fn try_push<T>(v: &mut Vec<T>, value: T, offset: usize) -> (r: Result<(), ParseError>)
    ensures
        r is Ok ==> final(v)@ == old(v)@.push(value),
        r is Err ==> final(v)@ == old(v)@,
        r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED && e.offset == offset,
{
    if crate::room::reserve_one(v).is_err() {
        return Err(ParseError {
            code: codes::ERROR_HEAP_FAILED,
            offset,
        });
    }
    crate::room::push_within(v, value);
    Ok(())
}

/// A copy of `s` in a new vector (`to_vec`), turning allocation failure
/// into `ERROR_HEAP_FAILED` where `to_vec` and `clone` would abort.
pub(crate) fn try_copy<T: Copy>(s: &[T], offset: usize) -> (r: Result<Vec<T>, ParseError>)
    ensures
        r matches Ok(v) ==> v@ == s@,
        r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED && e.offset == offset,
{
    let mut v = Vec::new();
    if crate::room::try_reserve_exact(&mut v, s.len()).is_err() {
        return Err(ParseError {
            code: codes::ERROR_HEAP_FAILED,
            offset,
        });
    }
    crate::room::extend_within(&mut v, s);
    proof {
        assert(v@ =~= s@);
    }
    Ok(v)
}

/// A vector of the one element `value` (`vec![value]`, capacity 1),
/// turning allocation failure into `ERROR_HEAP_FAILED` where `vec!` would
/// abort.
pub(crate) fn try_one<T>(value: T, offset: usize) -> (r: Result<Vec<T>, ParseError>)
    ensures
        r matches Ok(v) ==> v@ == seq![value],
        r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED && e.offset == offset,
{
    let mut v = Vec::new();
    if crate::room::try_reserve_exact(&mut v, 1).is_err() {
        return Err(ParseError {
            code: codes::ERROR_HEAP_FAILED,
            offset,
        });
    }
    crate::room::push_within(&mut v, value);
    proof {
        assert(v@ =~= seq![value]);
    }
    Ok(v)
}

/// A vector of `a` then `b` (`vec![a, b]`), turning allocation failure
/// into `ERROR_HEAP_FAILED` where `vec!` would abort.
pub(crate) fn try_two<T>(a: T, b: T, offset: usize) -> (r: Result<Vec<T>, ParseError>)
    ensures
        r matches Ok(v) ==> v@ == seq![a, b],
        r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED && e.offset == offset,
{
    let mut v = Vec::new();
    if crate::room::try_reserve_exact(&mut v, 2).is_err() {
        return Err(ParseError {
            code: codes::ERROR_HEAP_FAILED,
            offset,
        });
    }
    crate::room::push_within(&mut v, a);
    crate::room::push_within(&mut v, b);
    proof {
        assert(v@ =~= seq![a, b]);
    }
    Ok(v)
}

/// Moves `v[start..]` into a `Vec` of exactly that length and truncates
/// `v` to `start`, turning allocation failure into `ERROR_HEAP_FAILED`
/// (design 5.3, rule 7). Not `Vec::split_off`, whose new vector is
/// allocated infallibly: the tail is copied into room reserved first.
pub(crate) fn take_tail<T: Copy>(v: &mut Vec<T>, start: usize, offset: usize) -> (r: Result<Vec<T>, ParseError>)
    requires
        start <= old(v)@.len(),
    ensures
        r matches Ok(t) ==> t@ == old(v)@.subrange(start as int, old(v)@.len() as int)
            && final(v)@ == old(v)@.subrange(0, start as int),
        r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED && e.offset == offset,
{
    let mut out: Vec<T> = Vec::new();
    if crate::room::try_reserve_exact(&mut out, v.len() - start).is_err() {
        return Err(ParseError {
            code: codes::ERROR_HEAP_FAILED,
            offset,
        });
    }
    crate::room::extend_within(&mut out, vstd::slice::slice_subrange(v.as_slice(), start, v.len()));
    v.truncate(start);
    proof {
        assert(v@ =~= old(v)@.subrange(0, start as int));
        assert(out@ =~= old(v)@.subrange(start as int, old(v)@.len() as int));
    }
    Ok(out)
}

/// The outcome of [`Parser::read_number`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Number {
    /// No digits there.
    Missing,
    /// A number, made absolute if it was signed.
    Value(u32),
    /// An error code (0 when the caller passed 0 as `max_error`).
    Error(i32),
}

/// A quantifier's counts, as [`Parser::read_repeat_counts`] reads them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RepeatCounts {
    /// Not a quantifier: `{` is a literal.
    NotQuantifier,
    /// `{n}`, `{n,}`, `{n,m}` or `{,m}`. `None` means unlimited.
    Counts(u32, Option<u32>),
    /// A syntactically valid quantifier with a bad number (`ERROR_*`).
    Error(i32),
}

/// One caller's ledger of [`Parser::read_repeat_counts`] scans over a
/// parse (PW2). Each scan begins from an opener (the `{`, or the `\` of
/// `\N{`), reads only spaces, tabs, digits and commas up to the unit it
/// stops at, and so never passes the next opener: the scans for one
/// caller cover disjoint stretches, and `work` stays at most three times
/// where the latest one stopped.
// Read only by the proof; the plain build erases the reads.
#[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
pub(crate) struct Brace {
    /// The opener the latest scan began from, -1 before the first.
    pub(crate) last: int,
    /// Calls plus the steps of the loops they run, over the parse.
    pub(crate) work: int,
    /// The offset the latest scan stopped at (0 before the first).
    pub(crate) end: int,
}

/// The ledgers of the three callers of [`Parser::read_repeat_counts`]
/// (PW2), which can scan the same `{` once each: `item`, the `{` arm of
/// `step_unit`; `peek`, `is_quantifier_start`; `escape`, `\N{` read by
/// `check_escape` (from the `\`). `reads` (slot 3) is the ledger of
/// `check_escape`'s own readers (PW3), which also scan from a `\`, and
/// `names` that of the reference readers (PW4). `props` (slot 4) is the
/// ledger of `parse_property`'s name loop (PW3), whose openers are the
/// `{`s after `\p` and `\P`; its `last` may be up to one unit ahead of
/// the cursor, after `PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL` moves the cursor
/// back to the letter.
// Read only by the proof; the plain build erases the reads.
#[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
pub(crate) struct Repeats {
    pub(crate) item: Brace,
    pub(crate) peek: Brace,
    pub(crate) escape: Brace,
    pub(crate) reads: Brace,
    pub(crate) names: Names,
    pub(crate) props: Brace,
}

/// The ledger of the reference scans (`\g`, `\k`, read by
/// `groups::scan_reference`) over a parse (PW4). A scan begins from its
/// `\` and reads no `\` before `front`, except inside the name it reads,
/// which can hold `\` when the character tables make it a word
/// character. The name is at most `MAX_NAME_SIZE` units (a scan stops
/// one unit past that when its error is taken literally), so a later
/// scan that begins inside it rereads at most that many units of it, and
/// the spaces after it (`\k{name  `). Those spaces are the group's tail,
/// from `tail` to `end`: `count` scans have read it, each from a `\` in
/// the name of the first, which began at `start`. A scan that reads a
/// name too long where the error is not taken literally reads to the end
/// of its run, for the error's offset; that error ends the parse, so it
/// closes the ledger ([`Names::closed`]), its front the pattern's end.
// Read only by the proof; the plain build erases the reads.
#[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
pub(crate) struct Names {
    /// The `\` the latest scan began from, -1 before the first.
    pub(crate) last: int,
    /// No scan can begin after `last` and before this.
    pub(crate) front: int,
    /// Where the name of the tail group's first scan began.
    pub(crate) start: int,
    /// Where that name ended and its tail begins.
    pub(crate) tail: int,
    /// Where the tail's spaces and tabs end.
    pub(crate) end: int,
    /// The scans that have read the tail (0 before the first group).
    pub(crate) count: int,
    /// Calls plus the steps of the loops they run, over the parse.
    pub(crate) work: int,
}

/// The spaces and tabs from `i` to `r` in `s`, with `r` the end of `s` or
/// not one.
pub(crate) open spec fn space_run(s: Seq<u8>, i: int, r: int) -> bool {
    &&& 0 <= i <= r <= s.len()
    &&& forall|j: int| i <= j < r ==> byte_is_space(#[trigger] s[j])
    &&& r < s.len() ==> !byte_is_space(s[r])
}

/// Two runs of spaces that overlap, or meet, end at the same unit.
proof fn lemma_space_run_end(s: Seq<u8>, a: int, x: int, b: int, y: int)
    requires
        space_run(s, a, x),
        space_run(s, b, y),
        a <= b <= x,
    ensures
        x == y,
{
    if y < x {
        assert(byte_is_space(s[y]));
    }
    if x < y {
        assert(byte_is_space(s[x]));
    }
}

/// The most a reference scan costs beyond three times the units from its
/// `\` to its front and the spaces it reads after a name (PW4).
pub(crate) open spec fn name_slack() -> int {
    300
}

/// A name and the offset after it, or an error, and, ghost, what
/// [`Parser::scan_name`] read.
pub(crate) type NameScanned = (Result<(Name, usize), ParseError>, Ghost<(int, int, int, bool, int)>);

impl Names {
    /// No scans yet.
    pub(crate) open spec fn none() -> Names {
        Names { last: -1, front: 0, start: 0, tail: 0, end: 0, count: 0, work: 0 }
    }

    /// The ledger is sound for the pattern bytes `s`: no scan can begin
    /// between `last` and `front`, the tail group is a run of spaces after
    /// a name of at most `MAX_NAME_SIZE` units, and the work is within
    /// what the front, the tail and the scans of the tail account for.
    pub(crate) closed spec fn wf(self, s: Seq<u8>) -> bool {
        &&& -1 <= self.last < self.front <= s.len()
        &&& forall|j: int| self.last < j < self.front ==> #[trigger] s[j] != 0x5c
        &&& 0 <= self.start <= self.front
        &&& 0 <= self.count <= 129
        &&& self.count <= 1 || self.count <= self.last - self.start + 2
        &&& self.count == 0 ==> self.tail == 0 && self.end == 0
        &&& self.count > 0 ==> {
            &&& self.start < self.tail <= self.start + 128
            &&& space_run(s, self.tail, self.end)
        }
        &&& 0 <= self.tail <= self.end <= s.len()
        &&& self.work <= (3 + name_slack() + 128) * self.front + 129 * self.tail + self.count * (self.end
            - self.tail)
    }

    /// The ledger after a scan from the `\` at `k` whose front is `f`,
    /// which cost `cost` and, if `tail`, read the spaces from `t` to `e`
    /// after a name.
    pub(crate) open spec fn charged(self, k: int, f: int, tail: bool, t: int, e: int, cost: int) -> Names {
        if tail && (self.count == 0 || self.end <= t) {
            Names { last: k, front: f, start: f, tail: t, end: e, count: 1, work: self.work + cost }
        } else if tail && e == self.end {
            Names { last: k, front: f, count: self.count + 1, work: self.work + cost, ..self }
        } else {
            Names { last: k, front: f, work: self.work + cost, ..self }
        }
    }

    /// The ledger after a scan that read a name too long outside
    /// `PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL` and cost `cost`, in a pattern
    /// of `n` units: an error that ends the parse, with the cursor moved
    /// to the end, so its front is the end and no scan can follow it.
    pub(crate) open spec fn closed(self, n: int, cost: int) -> Names {
        Names { last: n - 1, front: n, work: self.work + cost, ..self }
    }
}

/// PW4: the reference scans' work over a whole parse is at most 689 times
/// the pattern's length.
pub(crate) proof fn lemma_name_work(b: Names, s: Seq<u8>)
    requires
        b.wf(s),
    ensures
        b.work <= 689 * s.len(),
{
    reveal(Names::wf);
    let n = s.len() as int;
    assert(b.count * (b.end - b.tail) <= 129 * n) by (nonlinear_arith)
        requires
            0 <= b.count <= 129,
            0 <= b.end - b.tail <= n,
    ;
    assert(name_slack() == 300);
    assert(b.work <= 431 * b.front + 129 * b.tail + 129 * n);
}

/// A ledger with no scans yet is sound for any pattern.
pub(crate) proof fn lemma_names_none(s: Seq<u8>)
    ensures
        Names::none().wf(s),
{
    reveal(Names::wf);
}

/// A reference scan from the `\` at `k`, past `last`, that met no other
/// `\` before its front `f`, and whose name, if it read spaces after it,
/// ended at `t`, at most `MAX_NAME_SIZE` units after `f`, keeps the ledger
/// sound. A scan that begins inside the tail group's name and reads to
/// the same spaces is one more read of that tail; one that ends inside
/// that name reads at most its length of spaces.
proof fn lemma_names_charge(b: Names, s: Seq<u8>, k: int, f: int, tail: bool, t: int, e: int, cost: int)
    requires
        b.wf(s),
        b.last < k,
        0 <= k < s.len(),
        s[k] == 0x5c,
        k < f <= s.len(),
        forall|j: int| k < j < f ==> #[trigger] s[j] != 0x5c,
        tail ==> f < t <= f + 128 && space_run(s, t, e),
        cost <= 3 * (f - k) + name_slack() + (if tail {
            e - t
        } else {
            0
        }),
    ensures
        b.charged(k, f, tail, t, e, cost).wf(s),
{
    reveal(Names::wf);
    let a = 3 + name_slack() + 128;
    let nb = b.charged(k, f, tail, t, e, cost);
    // `k` is a `\`, so it is at or past the front.
    assert(b.front <= k) by {
        if k < b.front {
            assert(s[k] != 0x5c);
        }
    }
    assert(a * b.front + a * (f - b.front) == a * f) by (nonlinear_arith);
    assert(a * (f - b.front) >= 3 * (f - k) + name_slack() + 128) by (nonlinear_arith)
        requires
            f - b.front >= f - k >= 1,
            a == 3 + name_slack() + 128,
    ;
    if tail && (b.count == 0 || b.end <= t) {
        assert(b.count * (b.end - b.tail) <= 129 * (b.end - b.tail)) by (nonlinear_arith)
            requires
                0 <= b.count <= 129,
                0 <= b.end - b.tail,
        ;
        assert(1 * (e - t) == e - t);
    } else if tail {
        // An older group: the scan began inside its name.
        assert(b.count > 0);
        assert(k < b.tail) by {
            if b.tail <= k {
                assert(k < b.end);
                assert(byte_is_space(s[k]));
            }
        }
        if e == b.end {
            assert(nb.count <= 129);
            assert(t - b.start > 0);
            assert(e - t <= (b.end - b.tail) + 128) by {
                if t < b.tail {
                    assert(b.tail - t <= 128);
                }
            }
            assert((b.count + 1) * (b.end - b.tail) == b.count * (b.end - b.tail) + (b.end - b.tail))
                by (nonlinear_arith);
        } else {
            // Spaces that end elsewhere lie inside the group's name.
            if b.tail <= t {
                lemma_space_run_end(s, b.tail, b.end, t, e);
            }
            assert(t < b.tail);
            if b.tail <= e {
                lemma_space_run_end(s, t, e, b.tail, b.end);
            }
            assert(e < b.tail);
        }
    }
}

/// A reference scan from the `\` at `k`, past `last`, that read a name
/// too long outside `PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL` to the end of
/// its run, at most three times the units from `k` to the end of the
/// pattern plus `name_slack`, keeps the ledger sound once it is closed:
/// the front moves to the end, which pays for the scan.
proof fn lemma_names_close(b: Names, s: Seq<u8>, k: int, cost: int)
    requires
        b.wf(s),
        b.last < k,
        0 <= k < s.len(),
        s[k] == 0x5c,
        cost <= 3 * (s.len() - k) + name_slack(),
    ensures
        b.closed(s.len() as int, cost).wf(s),
{
    reveal(Names::wf);
    let a = 3 + name_slack() + 128;
    let n = s.len() as int;
    // `k` is a `\`, so it is at or past the front.
    assert(b.front <= k) by {
        if k < b.front {
            assert(s[k] != 0x5c);
        }
    }
    assert(a * b.front + a * (n - b.front) == a * n) by (nonlinear_arith);
    assert(a * (n - b.front) >= 3 * (n - k) + name_slack()) by (nonlinear_arith)
        requires
            n - b.front >= n - k >= 1,
            a == 3 + name_slack() + 128,
    ;
}

/// The opener of a scan for the ledger `slot`: a `\` at `j` for escapes
/// (slots 2 and 3), else a `{`. For the escapes' readers (slot 3) the
/// `\` is followed by an ASCII unit: after any other unit, or at the end,
/// the escape runs no loop (PW3).
pub(crate) open spec fn brace_open(s: Seq<u8>, slot: int, j: int) -> bool {
    &&& 0 <= j < s.len()
    &&& s[j] == (if slot == 2 || slot == 3 {
        0x5cu8
    } else {
        0x7bu8
    })
    &&& slot == 3 ==> j + 1 < s.len() && s[j + 1] < 0x80
}

/// A unit a quantifier's counts may hold before its `}`: a space, a tab,
/// a digit or a comma.
pub(crate) open spec fn count_byte(b: u8) -> bool {
    byte_is_space(b) || byte_is_digit(b) || b == 0x2c
}

impl Brace {
    /// The ledger is sound for the pattern bytes `s`: the work is within
    /// three times the stop, the stop is in the pattern, and no scan can
    /// begin after `last` and before the stop.
    pub(crate) closed spec fn wf(self, s: Seq<u8>, slot: int) -> bool {
        &&& self.work <= 3 * self.end
        &&& 0 <= self.end <= s.len()
        &&& self.last >= -1
        &&& forall|j: int| self.last < j && #[trigger] brace_open(s, slot, j) ==> self.end <= j
    }

    /// The ledger after a scan from the opener at `k` that stopped at
    /// `stop` and cost `cost`.
    pub(crate) open spec fn charged(self, k: int, stop: int, cost: int) -> Brace {
        Brace { last: k, work: self.work + cost, end: stop }
    }
}

impl Repeats {
    /// The ledger of the caller `slot`.
    pub(crate) open spec fn get(self, slot: int) -> Brace {
        if slot == 0 {
            self.item
        } else if slot == 1 {
            self.peek
        } else if slot == 2 {
            self.escape
        } else {
            self.reads
        }
    }

    /// `self` with the ledger of the caller `slot` replaced by `b`.
    pub(crate) open spec fn with(self, slot: int, b: Brace) -> Repeats {
        if slot == 0 {
            Repeats { item: b, ..self }
        } else if slot == 1 {
            Repeats { peek: b, ..self }
        } else if slot == 2 {
            Repeats { escape: b, ..self }
        } else {
            Repeats { reads: b, ..self }
        }
    }

    /// Every ledger is sound for the pattern bytes `s`.
    pub(crate) open spec fn wf(self, s: Seq<u8>) -> bool {
        &&& self.item.wf(s, 0)
        &&& self.peek.wf(s, 1)
        &&& self.escape.wf(s, 2)
        &&& self.reads.wf(s, 3)
        &&& self.names.wf(s)
        &&& self.props.wf(s, 4)
    }

    /// Every ledger's latest scan began before `pos`, the property
    /// names' (whose opener is the `{` after `\p`) before `pos + 2`.
    pub(crate) open spec fn behind(self, pos: int) -> bool {
        &&& self.item.last < pos
        &&& self.peek.last < pos
        &&& self.escape.last < pos
        &&& self.reads.last < pos
        &&& self.names.last < pos
        &&& self.props.last < pos + 2
    }

    /// The work of all three callers' scans.
    pub(crate) open spec fn work(self) -> int {
        self.item.work + self.peek.work + self.escape.work
    }
}

/// PW2: the quantifier look-ahead's work over a whole parse is at most
/// nine times the pattern's length.
pub(crate) proof fn lemma_repeat_work(r: Repeats, s: Seq<u8>)
    requires
        r.wf(s),
    ensures
        r.work() <= 9 * s.len(),
{
    reveal(Brace::wf);
}

/// PW3: the work of the escapes' readers over a whole parse is at most
/// three times the pattern's length.
pub(crate) proof fn lemma_escape_work(r: Repeats, s: Seq<u8>)
    requires
        r.wf(s),
    ensures
        r.reads.work <= 3 * s.len(),
{
    reveal(Brace::wf);
}

/// PW3: the steps of `parse_property`'s name loop over a whole parse,
/// with one for each call that runs it, are at most three times the
/// pattern's length.
pub(crate) proof fn lemma_prop_work(r: Repeats, s: Seq<u8>)
    requires
        r.wf(s),
    ensures
        r.props.work <= 3 * s.len(),
{
    reveal(Brace::wf);
}

/// A ledger with no scans yet is sound for any pattern.
pub(crate) proof fn lemma_brace_none(s: Seq<u8>, slot: int)
    ensures
        (Brace { last: -1, work: 0, end: 0 }).wf(s, slot),
{
    reveal(Brace::wf);
}

/// A scan from the opener at `k`, past `last`, that met no other opener
/// before `stop` and cost at most three times `stop - k`, keeps the
/// ledger sound.
proof fn lemma_brace_charge(b: Brace, s: Seq<u8>, slot: int, k: int, stop: int, cost: int)
    requires
        b.wf(s, slot),
        b.last < k,
        brace_open(s, slot, k),
        k < stop <= s.len(),
        cost <= 3 * (stop - k),
        forall|j: int| k < j < stop ==> !#[trigger] brace_open(s, slot, j),
    ensures
        b.charged(k, stop, cost).wf(s, slot),
{
    reveal(Brace::wf);
    assert(b.end <= k);
}

/// The whole pattern, or one open group on the parser's stack.
#[derive(Debug)]
pub(crate) struct Frame {
    /// The group kind (unused for the whole pattern).
    pub(crate) kind: GroupKind,
    /// Offset of the opening `(`.
    pub(crate) start: usize,
    /// Offset where the group's body starts (after its header).
    pub(crate) body_start: usize,
    /// The options in force before the group, restored at its `)`.
    pub(crate) saved_options: OptionBits,
    /// Where the group's finished branches start in [`Parser::branches`].
    pub(crate) branches_start: usize,
    /// Where the current branch's items start in [`Parser::items`].
    pub(crate) items_start: usize,
    /// Offset where the current branch starts.
    pub(crate) branch_start: usize,
    /// For `(?|`: the capture count at the group start and the highest count
    /// reached by any branch so far.
    pub(crate) reset: Option<(u32, u32)>,
    /// False for an assertion that is a condition: `(?(?=a)b)+` is invalid.
    pub(crate) quantifiable: bool,
}

impl Frame {
    fn new(
        kind: GroupKind,
        start: usize,
        body_start: usize,
        saved: OptionBits,
        branches_start: usize,
        items_start: usize,
    ) -> (f: Frame)
        ensures
            f == (Frame {
                kind,
                start,
                body_start,
                saved_options: saved,
                branches_start,
                items_start,
                branch_start: body_start,
                reset: None,
                quantifiable: true,
            }),
    {
        Frame {
            kind,
            start,
            body_start,
            saved_options: saved,
            branches_start,
            items_start,
            branch_start: body_start,
            reset: None,
            quantifiable: true,
        }
    }
}

/// The parser state. The submodules use it through the `pub(crate)` fields
/// and methods; each also keeps its own state in its `State` type.
pub(crate) struct Parser<'p, U: CodeUnit> {
    /// The pattern.
    pub(crate) pattern: &'p [U],
    /// The cursor: the offset of the next code unit to read.
    pub(crate) pos: usize,
    /// The caller's settings.
    pub(crate) opts: &'p ParseOptions,
    /// The options in force at the cursor. Group-scoped: each group restores
    /// its starting value at its `)`.
    pub(crate) options: OptionBits,
    /// The pattern-level options (the caller's plus start-of-pattern items),
    /// reported as [`Ast::options`].
    pub(crate) pattern_options: OptionBits,
    /// The start-of-pattern items read so far.
    pub(crate) start_items: Vec<StartItem>,
    /// Capturing groups opened so far, as upstream counts them (`bracount`):
    /// `(?|` rewinds it for each branch. Decides `\12` (backreference or
    /// octal) and resolves relative references.
    pub(crate) capture_count: u32,
    /// The named groups met so far, checked as upstream's parser checks
    /// them (`ir::names`), so a name error comes before any later error.
    pub(crate) names: NameCollector,
    /// Upstream's `expect_cond_assert`: 2 just after `(?(` when an assertion
    /// must follow, decremented by a callout; checked at the next item.
    pub(crate) expect_cond_assert: i32,
    /// The value of `expect_cond_assert` for the item being parsed.
    pub(crate) prev_expect_cond_assert: i32,
    /// Per-module state.
    pub(crate) class: class::State,
    /// Per-module state.
    pub(crate) options_state: options::State,
    /// Per-module state.
    pub(crate) groups: groups::State,
    /// Per-module state.
    pub(crate) verbs: verbs::State,
    /// The character tables in force.
    pub(crate) tables: Tables<'p>,
    pub(crate) nodes: Vec<Node>,
    /// The frame of the whole pattern.
    pub(crate) root: Frame,
    /// The items of every open branch, outermost first: each frame's
    /// current branch is the tail from its `items_start`. One stack for
    /// all branches, so a branch costs one exact allocation when it
    /// closes, and none when it has fewer than two items.
    pub(crate) items: Vec<NodeId>,
    /// The finished branches of every open group, kept as
    /// [`Parser::items`] keeps items.
    pub(crate) branches: Vec<NodeId>,
    /// The open groups, innermost last.
    pub(crate) stack: Vec<Frame>,
    /// May the next item be a quantifier (upstream's `okquantifier`)?
    pub(crate) ok_quantifier: bool,
    /// The repeat node just built, which a following `?` or `+` modifies.
    pub(crate) last_repeat: Option<NodeId>,
    /// Inside `\Q...\E`.
    pub(crate) in_quote: bool,
}

/// The decimal value of the digits `s[i..j]`.
pub(crate) open spec fn decimal(s: Seq<u8>, i: int, j: int) -> int
    decreases j - i,
{
    if j <= i {
        0
    } else {
        decimal(s, i, j - 1) * 10 + (s[j - 1] - 0x30)
    }
}

/// The node the parser makes of the item at `i`, with options that keep
/// a sequence one, spanning the item, is an AST item whose token is the
/// item's.
proof fn lemma_item_tok<U: CodeUnit>(node: Node, p: Seq<U>, i: int)
    requires
        crate::subset::gitem_at(p, i),
        crate::subset::item_node(node.kind, p, i),
        crate::subset::seq_options(node.options.compile, node.options.extra),
        crate::subset::case_ok(p, node.options.compile),
        node.span.start == i,
        node.span.end == i + crate::subset::tok_len(p, i),
    ensures
        crate::subset::ast_gitem(&node),
        !crate::subset::dig_at(p, i) && !crate::subset::not_at(p, i) ==> crate::subset::ast_sitem(&node),
        crate::subset::dig_at(p, i) ==> crate::subset::ast_dig(&node),
        crate::subset::not_at(p, i) ==> crate::subset::ast_not(&node),
        crate::subset::ast_item_tok(&node) == crate::subset::pat_tok(p, i, node.options.compile),
{
    if node.options.compile & opt::CASELESS != 0 && crate::subset::kls_at(p, i) {
        // A caseless pattern has no `[`.
        assert(p[i].spec_value() == 0x5b);
    }
    crate::subset::lemma_ast_dig(&node);
    crate::subset::lemma_ast_not(&node);
    if crate::subset::not_at(p, i) {
        crate::subset::lemma_not_at(p, i);
        reveal(crate::subset::cls_meta);
        crate::subset::lemma_cls_char(p[i + 2].spec_value());
    }
    if (node.options.compile & opt::CASELESS != 0 || node.options.compile & opt::UCP != 0) && crate::subset::dig_at(p, i) {
        // Nor a `\d`, nor one under UCP.
        assert(!crate::subset::dig_at(p, i));
    }
    if crate::subset::cls_at(p, i) {
        crate::subset::lemma_cls_run(p, crate::subset::cls_from(p, i));
        if let NodeKind::Class(c) = node.kind {
            assert(crate::subset::cls_good(c.items@, c.negated));
            assert(!crate::subset::not_class(c));
        }
    } else if crate::subset::not_at(p, i) {
        crate::subset::lemma_not_at(p, i);
        if let NodeKind::Class(c) = node.kind {
            assert(c.items@ == seq![crate::ast::ClassItem::Literal(p[i + 2].spec_value())]);
            assert(crate::subset::not_class(c));
            assert(crate::subset::cls_char(crate::subset::item_char(c.items@[0])));
        }
        assert(node.span.end - node.span.start == 4);
        assert(node.options.compile & opt::CASELESS == 0);
        assert(node.options.compile & opt::UTF == 0);
        assert(crate::subset::ast_not(&node));
    } else if crate::subset::esc_at(p, i) {
        crate::subset::lemma_esc_val(p, i);
        assert(node.kind == NodeKind::Literal(crate::subset::esc_val(p, i)));
    } else if crate::subset::dig_at(p, i) {
        assert(node.kind == NodeKind::CharType(crate::ast::CharType::Digit));
    } else {
        assert(crate::subset::seq_unit(p[i].spec_value()));
    }
}

/// An item that starts with a `\` (an escaped character or `\d`), which
/// [`Parser::escape`] pushes from `mid` (`o` with its `\` read and its
/// quantification state cleared), is the item `o`'s cursor is at.
proof fn lemma_bs_stepped<'p, U: CodeUnit>(
    o: Parser<'p, U>,
    mid: Parser<'p, U>,
    s: Parser<'p, U>,
    r: Result<(), ParseError>,
    start: usize,
)
    requires
        o.inv(),
        o.seq_ready_q(),
        crate::subset::gitem_at(o.pattern@, o.pos as int),
        o.pattern@[o.pos as int].spec_value() == 0x5c,
        start == o.pos,
        mid.pos == o.pos + 1,
        mid.stack == o.stack && mid.nodes == o.nodes && mid.items == o.items && mid.pattern == o.pattern && mid.opts == o.opts,
        mid.options == o.options && mid.pattern_options == o.pattern_options && mid.root == o.root && mid.branches == o.branches,
        mid.start_items == o.start_items && mid.capture_count == o.capture_count,
        !mid.in_quote && mid.expect_cond_assert == 0 && mid.last_repeat is None && mid.verbs.quiet(),
        Parser::escaped(mid, s, r, start),
    ensures
        crate::subset::heap_only(r),
        r is Ok ==> Parser::stepped_item(o, s),
{
    reveal(Parser::escaped);
    if r is Err {
        return;
    }
    let pat = o.pattern@;
    let i = o.pos as int;
    assert(!crate::subset::cls_at(pat, i));
    if crate::subset::esc_at(pat, i) {
        assert(!crate::subset::dig_at(pat, i));
        assert(s.pos == o.pos + crate::subset::esc_len(pat, i));
        assert(s.nodes@.last().kind == NodeKind::Literal(crate::subset::esc_val(pat, i)));
    } else {
        assert(crate::subset::tok_len(pat, i) == 2);
        assert(s.pos == o.pos + 2);
        assert(!crate::subset::esc_at(pat, i));
        assert(s.nodes@.last().kind == NodeKind::CharType(CharType::Digit));
    }
    assert(crate::subset::item_node(s.nodes@.last().kind, pat, i));
    assert(s.seq_ready());
}

/// An anchor's assertion, which [`Parser::push_item`] pushes from `o` with
/// its unit read and its quantification state cleared, is the anchor
/// `o`'s cursor is at.
proof fn lemma_anc_stepped<'p, U: CodeUnit>(o: Parser<'p, U>, s: Parser<'p, U>, id: NodeId)
    requires
        o.inv(),
        o.pos < o.pattern@.len(),
        o.seq_ready_q(),
        crate::subset::anc_at(o.pattern@, o.pos as int),
        s.nodes@ == o.nodes@.push(
            Node {
                kind: NodeKind::Assertion(
                    if o.pattern@[o.pos as int].spec_value() == 0x5e {
                        Assertion::StartLine
                    } else {
                        Assertion::EndLine
                    },
                ),
                span: Span { start: o.pos, end: (o.pos + 1) as usize },
                options: o.options,
            },
        ),
        s.items@ == o.items@.push(id),
        id.spec_index() == o.nodes@.len(),
        s == (Parser { nodes: s.nodes, items: s.items, ok_quantifier: false, ..Parser::after_unit(o) }),
    ensures
        Parser::stepped_anc(o, s),
{
    assert(s.nodes@.drop_last() =~= o.nodes@);
    assert(s.items@.drop_last() =~= o.items@);
}

/// A one-unit item (a character or `.`), which [`Parser::push_atom`]
/// pushes from `o` with its unit read and its quantification state
/// cleared, is the item `o`'s cursor is at.
proof fn lemma_atom_stepped<'p, U: CodeUnit>(o: Parser<'p, U>, s: Parser<'p, U>)
    requires
        o.seq_ready_q(),
        crate::subset::gitem_at(o.pattern@, o.pos as int),
        !crate::subset::cls_at(o.pattern@, o.pos as int),
        !crate::subset::not_at(o.pattern@, o.pos as int),
        !crate::subset::esc_at(o.pattern@, o.pos as int),
        !crate::subset::dig_at(o.pattern@, o.pos as int),
        s.pos == o.pos + 1,
        Parser::pushed_kind(Parser::after_unit(o), s, s.nodes@.last().kind, o.pos),
        s.nodes@.last().kind == crate::subset::unit_ast_kind(o.pattern@[o.pos as int].spec_value()),
    ensures
        Parser::stepped_item(o, s),
{
    assert(crate::subset::tok_len(o.pattern@, o.pos as int) == 1);
    assert(s.seq_ready());
}

/// The [`Tok`](crate::subset::Tok)s of the pieces `items` names from the
/// `s`th to the `n`th, as their nodes lower to; the `s` before them are
/// the option setting, if any.
pub(crate) open spec fn piece_toks(nodes: Seq<Node>, items: Seq<NodeId>, s: int, n: int) -> Seq<crate::subset::Tok> {
    Seq::new((n - s) as nat, |j: int| crate::subset::nodes_tok(nodes, items[j + s].spec_index() as int))
}

/// The `s`th to the `n`th of `items` name pieces of `nodes`
/// ([`crate::subset::nodes_piece`]), the last ending just before node
/// `k`.
pub(crate) open spec fn pieces_upto(nodes: Seq<Node>, items: Seq<NodeId>, s: int, n: int, k: int) -> bool {
    &&& 0 <= s <= n <= items.len()
    &&& crate::subset::piece_start(items, n) == k
    &&& forall|j: int| s <= j < n ==> #[trigger] crate::subset::nodes_piece(nodes, items, j)
}

/// The pieces [`pieces_upto`] names end below `k`, each after the one
/// before it.
proof fn lemma_pieces_below(nodes: Seq<Node>, items: Seq<NodeId>, s: int, n: int, k: int)
    requires
        pieces_upto(nodes, items, s, n, k),
    ensures
        0 <= k,
        forall|j: int| s <= j < n ==> crate::subset::piece_start(items, j) <= (#[trigger] items[j]).spec_index() < k,
    decreases n,
{
    if n > s {
        assert(crate::subset::nodes_piece(nodes, items, n - 1));
        let k1 = crate::subset::piece_start(items, n - 1);
        lemma_pieces_below(nodes, items, s, n - 1, k1);
    }
}

/// Pieces stay pieces, of the same tokens, while the nodes before `k` and
/// the first `n` items stay.
proof fn lemma_pieces_frame(
    nodes: Seq<Node>,
    items: Seq<NodeId>,
    nodes2: Seq<Node>,
    items2: Seq<NodeId>,
    s: int,
    n: int,
    k: int,
)
    requires
        pieces_upto(nodes, items, s, n, k),
        k <= nodes2.len(),
        forall|e: int| 0 <= e < k ==> #[trigger] nodes2[e] == nodes[e],
        n <= items2.len(),
        forall|j: int| 0 <= j < n ==> #[trigger] items2[j] == items[j],
    ensures
        pieces_upto(nodes2, items2, s, n, k),
        piece_toks(nodes2, items2, s, n) == piece_toks(nodes, items, s, n),
{
    lemma_pieces_below(nodes, items, s, n, k);
    assert forall|j: int| s <= j < n implies {
        &&& #[trigger] crate::subset::nodes_piece(nodes2, items2, j)
        &&& crate::subset::nodes_tok(nodes2, items2[j].spec_index() as int) == crate::subset::nodes_tok(
            nodes,
            items[j].spec_index() as int,
        )
    } by {
        assert(crate::subset::nodes_piece(nodes, items, j));
        assert(items[j].spec_index() < k);
        if j > 0 {
            assert(items2[j - 1] == items[j - 1]);
        }
        let e = items[j].spec_index() as int;
        assert(nodes2[e] == nodes[e]);
        if e > 0 {
            assert(nodes2[e - 1] == nodes[e - 1]);
        }
    }
    if n > 0 {
        assert(items2[n - 1] == items[n - 1]);
    }
    assert forall|j: int| 0 <= j < n - s implies piece_toks(nodes2, items2, s, n)[j] == piece_toks(nodes, items, s, n)[j] by {
        assert(crate::subset::nodes_piece(nodes2, items2, j + s));
    }
    assert(piece_toks(nodes2, items2, s, n) =~= piece_toks(nodes, items, s, n));
}

/// One more piece's token, `x`, the `n`th of `items`.
proof fn lemma_piece_toks_push(nodes: Seq<Node>, items: Seq<NodeId>, s: int, n: int, x: crate::subset::Tok)
    requires
        0 <= s <= n < items.len(),
        crate::subset::nodes_tok(nodes, items[n].spec_index() as int) == x,
    ensures
        piece_toks(nodes, items, s, n + 1) == piece_toks(nodes, items, s, n).push(x),
{
    assert(piece_toks(nodes, items, s, n + 1) =~= piece_toks(nodes, items, s, n).push(x));
}

/// What [`Parser::rstate`] gives the next step: an item at the cursor
/// before a piece (phase 0), a quantifier after its item (1), a greed
/// suffix after its quantifier (2).
proof fn lemma_rstate_next<'p, U: CodeUnit>(p0: Parser<'p, U>, p: Parser<'p, U>, i: int, ph: int)
    requires
        p0.seq_base_ok(),
        Parser::rstate(p0, p, i, ph),
        p.pos < p.pattern@.len(),
    ensures
        ph == 0 ==> p.seq_ready_q() && crate::subset::item_at(p.pattern@, p.pos as int),
        ph == 1 ==> p.quant_ready() && crate::subset::quant_unit(p.pattern@[p.pos as int].spec_value()),
        ph == 2 ==> p.suffix_ready() && (p.pattern@[p.pos as int].spec_value() == 0x3f || p.pattern@[p.pos as int].spec_value() == 0x2b),
{
    if ph == 2 {
        let k = p.nodes@.len() as int;
        assert(p.nodes@[k - 1].kind is Repeat);
    }
}

/// The nodes of `b` are `a`'s and one more, `x`, a piece's node or an
/// item: the base's stay, and every node past the base is an item or a
/// repeat of the one before it, with the base's options.
proof fn lemma_nodes_push<'p, U: CodeUnit>(p0: Parser<'p, U>, a: Parser<'p, U>, b: Parser<'p, U>)
    requires
        p0.seq_base_ok(),
        p0.items@.len() <= a.nodes@.len(),
        b.nodes@.len() == a.nodes@.len() + 1,
        b.nodes@.drop_last() == a.nodes@,
        b.nodes@.last().options == p0.options,
        crate::subset::ast_sitem(&b.nodes@.last()) || crate::subset::nodes_rep_at(b.nodes@, a.nodes@.len() as int),
        forall|e: int| 0 <= e < p0.items@.len() ==> #[trigger] a.nodes@[e] == p0.nodes@[e],
        forall|e: int| 0 <= e < a.nodes@.len() ==> (#[trigger] a.nodes@[e]).options == p0.options,
        forall|e: int| p0.items@.len() <= e < a.nodes@.len() ==> crate::subset::ast_sitem(#[trigger] &a.nodes@[e])
            || crate::subset::nodes_rep_at(a.nodes@, e),
    ensures
        forall|e: int| 0 <= e < a.nodes@.len() ==> #[trigger] b.nodes@[e] == a.nodes@[e],
        forall|e: int| 0 <= e < p0.items@.len() ==> #[trigger] b.nodes@[e] == p0.nodes@[e],
        forall|e: int| 0 <= e < b.nodes@.len() ==> (#[trigger] b.nodes@[e]).options == p0.options,
        forall|e: int| p0.items@.len() <= e < b.nodes@.len() ==> crate::subset::ast_sitem(#[trigger] &b.nodes@[e])
            || crate::subset::nodes_rep_at(b.nodes@, e),
{
    let k = a.nodes@.len() as int;
    assert forall|e: int| 0 <= e < k implies #[trigger] b.nodes@[e] == a.nodes@[e] by {
        assert(b.nodes@[e] == b.nodes@.drop_last()[e]);
    }
    assert(b.nodes@[k] == b.nodes@.last());
    assert forall|e: int| p0.items@.len() <= e < k + 1 implies crate::subset::ast_sitem(#[trigger] &b.nodes@[e])
        || crate::subset::nodes_rep_at(b.nodes@, e) by {
        if e < k {
            assert(b.nodes@[e] == a.nodes@[e]);
            if e > 0 {
                assert(b.nodes@[e - 1] == a.nodes@[e - 1]);
            }
        }
    }
}

/// An item parsed before a piece (phase 0) keeps [`Parser::rstate`]:
/// after it, a quantifier comes (1), or the next piece (0).
proof fn lemma_item_step<'p, U: CodeUnit>(p0: Parser<'p, U>, a: Parser<'p, U>, b: Parser<'p, U>, i: int)
    requires
        p0.seq_base_ok(),
        Parser::rstate(p0, a, i, 0),
        a.pos < a.pattern@.len(),
        Parser::stepped_item(a, b),
    ensures
        crate::subset::quant_at(a.pattern@, i) ==> Parser::rstate(p0, b, i, 1),
        !crate::subset::quant_at(a.pattern@, i) ==> Parser::rstate(p0, b, i + crate::subset::piece_len(a.pattern@, i), 0),
{
    let pat = a.pattern@;
    let c = p0.options.compile;
    let i0 = crate::subset::pre_len(pat);
    let k = a.nodes@.len() as int;
    let n = a.items@.len() as int;
    let s = p0.items@.len() as int;
    assert(crate::subset::item_at(pat, i) && crate::subset::rseq_from(pat, i + crate::subset::piece_len(pat, i)));
    lemma_item_tok(b.nodes@.last(), pat, i);
    lemma_nodes_push(p0, a, b);
    assert forall|j: int| 0 <= j < n implies #[trigger] b.items@[j] == a.items@[j] by {
        assert(b.items@[j] == b.items@.drop_last()[j]);
    }
    assert(b.nodes@[k] == b.nodes@.last());
    lemma_pieces_frame(a.nodes@, a.items@, b.nodes@, b.items@, s, n, k);
    if !crate::subset::quant_at(pat, i) {
        let i1 = i + crate::subset::piece_len(pat, i);
        assert(b.items@[n] == b.items@.last());
        assert(crate::subset::nodes_piece(b.nodes@, b.items@, n));
        assert forall|j: int| s <= j < n + 1 implies #[trigger] crate::subset::nodes_piece(b.nodes@, b.items@, j) by {}
        lemma_piece_toks_push(b.nodes@, b.items@, s, n, crate::subset::pat_rtok(pat, i, c));
        assert(crate::subset::pat_rtoks(pat, i, c) == seq![crate::subset::pat_rtok(pat, i, c)] + crate::subset::pat_rtoks(pat, i1, c));
        assert(piece_toks(b.nodes@, b.items@, s, n + 1) + crate::subset::pat_rtoks(pat, i1, c) =~= piece_toks(a.nodes@, a.items@, s, n)
            + crate::subset::pat_rtoks(pat, i, c));
    } else {
        assert(b.items@.drop_last() =~= a.items@);
        assert(b.nodes@.drop_last() =~= a.nodes@);
    }
}

/// A quantifier after a piece's item (phase 1) keeps [`Parser::rstate`]:
/// after it, a greed suffix comes (2), or the next piece (0).
proof fn lemma_quant_step<'p, U: CodeUnit>(p0: Parser<'p, U>, a: Parser<'p, U>, b: Parser<'p, U>, i: int)
    requires
        p0.seq_base_ok(),
        Parser::rstate(p0, a, i, 1),
        Parser::stepped_quant(a, b),
    ensures
        crate::subset::suffix_at(a.pattern@, i) ==> Parser::rstate(p0, b, i, 2),
        !crate::subset::suffix_at(a.pattern@, i) ==> Parser::rstate(p0, b, i + crate::subset::piece_len(a.pattern@, i), 0),
{
    let pat = a.pattern@;
    let c = p0.options.compile;
    let k = a.nodes@.len() as int;
    let n = a.items@.len() as int;
    let s = p0.items@.len() as int;
    let q = i + crate::subset::tok_len(pat, i);
    let v = pat[q].spec_value();
    assert(b.nodes@[k] == b.nodes@.last());
    assert forall|e: int| 0 <= e < k implies #[trigger] b.nodes@[e] == a.nodes@[e] by {
        assert(b.nodes@[e] == b.nodes@.drop_last()[e]);
    }
    assert(crate::subset::nodes_rep_at(b.nodes@, k));
    lemma_nodes_push(p0, a, b);
    assert forall|j: int| 0 <= j < n - 1 implies #[trigger] b.items@[j] == a.items@[j] by {
        assert(b.items@[j] == b.items@.drop_last()[j]);
        assert(a.items@[j] == a.items@.drop_last()[j]);
    }
    assert forall|j: int| 0 <= j < s implies #[trigger] b.items@[j] == p0.items@[j] by {
        assert(b.items@[j] == a.items@[j]);
    }
    lemma_pieces_frame(a.nodes@, a.items@, b.nodes@, b.items@, s, n - 1, k - 1);
    if !crate::subset::suffix_at(pat, i) {
        let i1 = i + crate::subset::piece_len(pat, i);
        assert(b.items@[n - 1] == b.items@.last());
        assert(crate::subset::nodes_piece(b.nodes@, b.items@, n - 1));
        assert forall|j: int| s <= j < n implies #[trigger] crate::subset::nodes_piece(b.nodes@, b.items@, j) by {}
        assert(crate::subset::nodes_tok(b.nodes@, k) == crate::subset::pat_rtok(pat, i, c));
        lemma_piece_toks_push(b.nodes@, b.items@, s, n - 1, crate::subset::pat_rtok(pat, i, c));
        assert(crate::subset::pat_rtoks(pat, i, c) == seq![crate::subset::pat_rtok(pat, i, c)] + crate::subset::pat_rtoks(pat, i1, c));
        assert(piece_toks(b.nodes@, b.items@, s, n) + crate::subset::pat_rtoks(pat, i1, c) =~= piece_toks(a.nodes@, a.items@, s, n - 1)
            + crate::subset::pat_rtoks(pat, i, c));
    }
}

/// A greed suffix after a piece's quantifier (phase 2) keeps
/// [`Parser::rstate`], before the next piece (0).
proof fn lemma_suffix_step<'p, U: CodeUnit>(p0: Parser<'p, U>, a: Parser<'p, U>, b: Parser<'p, U>, i: int)
    requires
        p0.seq_base_ok(),
        Parser::rstate(p0, a, i, 2),
        Parser::stepped_suffix(a, b),
    ensures
        Parser::rstate(p0, b, i + crate::subset::piece_len(a.pattern@, i), 0),
{
    let pat = a.pattern@;
    let c = p0.options.compile;
    let k = a.nodes@.len() as int;
    let n = a.items@.len() as int;
    let s = p0.items@.len() as int;
    let i1 = i + crate::subset::piece_len(pat, i);
    assert(a.last_repeat->Some_0.spec_index() == k - 1);
    assert forall|e: int| 0 <= e < k - 1 implies #[trigger] b.nodes@[e] == a.nodes@[e] by {}
    assert(crate::subset::nodes_rep_at(b.nodes@, k - 1)) by {
        assert(b.nodes@[k - 2] == a.nodes@[k - 2]);
    }
    assert forall|e: int| 0 <= e < k implies (#[trigger] b.nodes@[e]).options == p0.options by {}
    assert forall|e: int| s <= e < k implies crate::subset::ast_sitem(#[trigger] &b.nodes@[e]) || crate::subset::nodes_rep_at(b.nodes@, e) by {
        if e < k - 1 {
            assert(b.nodes@[e] == a.nodes@[e]);
            if e > 0 {
                assert(b.nodes@[e - 1] == a.nodes@[e - 1]);
            }
        }
    }
    assert forall|e: int| 0 <= e < s implies #[trigger] b.nodes@[e] == p0.nodes@[e] by {
        assert(b.nodes@[e] == a.nodes@[e]);
    }
    lemma_pieces_frame(a.nodes@, a.items@, b.nodes@, b.items@, s, n - 1, k - 2);
    assert(b.items@[n - 1] == b.items@.last());
    assert(crate::subset::nodes_piece(b.nodes@, b.items@, n - 1));
    assert forall|j: int| s <= j < n implies #[trigger] crate::subset::nodes_piece(b.nodes@, b.items@, j) by {}
    assert(crate::subset::nodes_tok(b.nodes@, k - 1) == crate::subset::pat_rtok(pat, i, c)) by {
        assert(b.nodes@[k - 2] == a.nodes@[k - 2]);
    }
    lemma_piece_toks_push(b.nodes@, b.items@, s, n - 1, crate::subset::pat_rtok(pat, i, c));
    assert(crate::subset::pat_rtoks(pat, i, c) == seq![crate::subset::pat_rtok(pat, i, c)] + crate::subset::pat_rtoks(pat, i1, c));
    assert(piece_toks(b.nodes@, b.items@, s, n) + crate::subset::pat_rtoks(pat, i1, c) =~= piece_toks(a.nodes@, a.items@, s, n - 1)
        + crate::subset::pat_rtoks(pat, i, c));
}

/// The base a sequence's pieces are parsed from, `pb`, starting from
/// `p0`: [`Parser::seq_base`] gives what [`Parser::rstate`] needs, before
/// the first piece.
proof fn lemma_seq_base<'p, U: CodeUnit>(p0: Parser<'p, U>, pb: Parser<'p, U>)
    requires
        p0.seq_begin(),
        Parser::seq_base(p0, pb),
    ensures
        pb.seq_base_ok(),
        Parser::rstate(pb, pb, crate::subset::pre_len(pb.pattern@), 0),
        pb.pattern_options == p0.options,
        pb.options == (OptionBits { compile: crate::subset::pre_opts(p0.pattern@, p0.options.compile), extra: p0.options.extra }),
        pb.pattern == p0.pattern,
        pb.opts == p0.opts,
        pb.start_items == p0.start_items,
{
    let pat = p0.pattern@;
    let c = p0.options.compile;
    let i0 = crate::subset::pre_len(pat);
    if crate::subset::opt_pre(pat) {
        assert((c | 8) & 0x0008_0000 == 0 <== c & 0x0008_0000 == 0) by (bit_vector);
        assert((c | 8) & 0x80 == 0 <== c & 0x80 == 0) by (bit_vector);
        assert((c | 8) & 0x0100_0000 == 0 <== c & 0x0100_0000 == 0) by (bit_vector);
        assert((c | 8) & 0x0800_0000 == 0 <== c & 0x0800_0000 == 0) by (bit_vector);
        assert((c | 8) & 4 == 0 <== c & 4 == 0) by (bit_vector);
        assert(pb.items@[0] == pb.items@.last());
        assert(pb.nodes@[0] == pb.nodes@.last());
    } else {
        crate::subset::lemma_no_pre(pat);
    }
    assert(piece_toks(pb.nodes@, pb.items@, pb.items@.len() as int, pb.items@.len() as int) + crate::subset::pat_rtoks(pat, i0, pb.options.compile)
        =~= crate::subset::pat_rtoks(pat, i0, pb.options.compile));
}

/// After the last piece, the body is the sequence's
/// [`Parser::parsed_rseq`].
proof fn lemma_seq_done<'p, U: CodeUnit>(p0: Parser<'p, U>, pb: Parser<'p, U>, a: Parser<'p, U>, b: Parser<'p, U>, root: NodeId)
    requires
        p0.seq_begin(),
        Parser::seq_base(p0, pb),
        pb.seq_base_ok(),
        pb.pattern_options == p0.options,
        pb.options == (OptionBits { compile: crate::subset::pre_opts(p0.pattern@, p0.options.compile), extra: p0.options.extra }),
        Parser::rstate(pb, a, a.pos as int, 0),
        a.pos == a.pattern@.len(),
        ({
            let n = a.items@.len();
            &&& b.pattern == a.pattern
            &&& b.pattern_options == a.pattern_options
            &&& b.start_items == a.start_items
            &&& (n == 0 ==> b.nodes@.len() == a.nodes@.len() + 1 && b.nodes@.drop_last() == a.nodes@
                && b.nodes@.last().kind is Empty && b.nodes@.last().options == a.options && root.spec_index() == a.nodes@.len())
            &&& (n == 1 ==> b.nodes@ == a.nodes@ && root == a.items@[0])
            &&& (n >= 2 ==> b.nodes@.len() == a.nodes@.len() + 1 && b.nodes@.drop_last() == a.nodes@
                && b.nodes@.last().options == a.options && (b.nodes@.last().kind matches NodeKind::Concat(v) && v@ == a.items@)
                && root.spec_index() == a.nodes@.len())
        }),
    ensures
        Parser::parsed_rseq(p0, b, root),
{
    let c = pb.options.compile;
    let pat = a.pattern@;
    let i0 = crate::subset::pre_len(pat);
    let k = a.nodes@.len() as int;
    let n = a.items@.len() as int;
    let s = pb.items@.len() as int;
    let ast = Ast { nodes: b.nodes, root, options: b.pattern_options, start_items: b.start_items };
    assert(crate::subset::pat_rtoks(pat, a.pos as int, c) =~= Seq::<crate::subset::Tok>::empty());
    assert(piece_toks(a.nodes@, a.items@, s, n) =~= crate::subset::pat_rtoks(pat, i0, c));
    lemma_pieces_below(a.nodes@, a.items@, s, n, k);
    assert forall|e: int| 0 <= e < k implies #[trigger] b.nodes@[e] == a.nodes@[e] by {
        if n != 1 {
            assert(b.nodes@[e] == b.nodes@.drop_last()[e]);
        }
    }
    lemma_pieces_frame(a.nodes@, a.items@, b.nodes@, a.items@, s, n, k);
    // The base's nodes and items, the option setting if any.
    if s == 1 {
        assert(a.nodes@[0] == pb.nodes@[0]);
        assert(a.items@[0] == pb.items@[0]);
        assert(b.nodes@[0] == a.nodes@[0]);
        assert(crate::subset::ast_pre(&ast) == 1);
    } else {
        if b.nodes@.len() > 0 && b.nodes@[0].kind is SetOptions {
            if k > 0 {
                assert(b.nodes@[0] == a.nodes@[0]);
                assert(crate::subset::ast_sitem(&a.nodes@[0]) || crate::subset::nodes_rep_at(a.nodes@, 0));
            } else {
                assert(b.nodes@[0] == b.nodes@.last());
            }
        }
        assert(crate::subset::ast_pre(&ast) == 0);
    }
    assert forall|e: int| s <= e < k implies crate::subset::ast_sitem(#[trigger] &b.nodes@[e]) || crate::subset::ast_rep_at(&ast, e) by {
        assert(b.nodes@[e] == a.nodes@[e]);
        assert(crate::subset::ast_sitem(&a.nodes@[e]) || crate::subset::nodes_rep_at(a.nodes@, e));
        if e > 0 {
            assert(b.nodes@[e - 1] == a.nodes@[e - 1]);
        }
    }
    if n >= 2 {
        assert(b.nodes@[k] == b.nodes@.last());
        assert(crate::subset::ast_rseq_toks(&ast) =~= piece_toks(b.nodes@, a.items@, s, n));
    } else if n == 1 {
        if s == 0 {
            assert(crate::subset::nodes_piece(a.nodes@, a.items@, 0));
        } else {
            assert(k == 1);
        }
        assert(crate::subset::ast_rseq_toks(&ast) =~= piece_toks(b.nodes@, a.items@, s, n));
    } else {
        assert(b.nodes@[0] == b.nodes@.last());
        assert(crate::subset::ast_rseq_toks(&ast) =~= piece_toks(b.nodes@, a.items@, s, n));
    }
    assert forall|e: int| 0 <= e < b.nodes@.len() implies (#[trigger] b.nodes@[e]).options == pb.options by {
        if e < k {
            assert(b.nodes@[e] == a.nodes@[e]);
        } else {
            assert(b.nodes@[e] == b.nodes@.last());
        }
    }
}

/// A sequence [`Parser::run`] parsed is the AST of a sequence of pieces
/// ([`crate::subset::ast_is_rseq`]), whatever its pattern options.
proof fn lemma_parsed_ast<'p, U: CodeUnit>(p0: Parser<'p, U>, p: Parser<'p, U>, root: NodeId, o: OptionBits)
    requires
        Parser::parsed_rseq(p0, p, root),
    ensures
        crate::subset::ast_is_rseq(&Ast { nodes: p.nodes, root, options: o, start_items: p.start_items }),
        crate::subset::ast_rseq_toks(&Ast { nodes: p.nodes, root, options: o, start_items: p.start_items })
            == crate::subset::pat_otoks(p.pattern@, p0.options.compile),
        (crate::subset::ast_pre(&Ast { nodes: p.nodes, root, options: o, start_items: p.start_items }) == 1)
            == crate::subset::opt_pre(p.pattern@),
{
    let a = Ast { nodes: p.nodes, root, options: p.pattern_options, start_items: p.start_items };
    let b = Ast { nodes: p.nodes, root, options: o, start_items: p.start_items };
    assert(b.nodes@ == a.nodes@ && b.root == a.root && b.start_items@ == a.start_items@);
    assert(crate::subset::ast_pre(&b) == crate::subset::ast_pre(&a));
    let r = root.spec_index() as int;
    let s = crate::subset::ast_pre(&a);
    assert forall|k: int| s <= k < r implies crate::subset::ast_sitem(#[trigger] &b.nodes@[k]) || crate::subset::ast_rep_at(&b, k) by {
        assert(crate::subset::ast_sitem(&a.nodes@[k]) || crate::subset::ast_rep_at(&a, k));
    }
    if let NodeKind::Concat(items) = &a.nodes@[r].kind {
        assert forall|j: int| s <= j < items@.len() implies #[trigger] crate::subset::ast_piece(&b, items@, j) by {
            assert(crate::subset::ast_piece(&a, items@, j));
        }
    } else if !(a.nodes@[r].kind is Empty) && !(a.nodes@[r].kind is SetOptions) {
        assert(crate::subset::ast_sitem(&a.nodes@[0]) || crate::subset::ast_rep_at(&a, 1));
    }
    assert(crate::subset::ast_rseq_toks(&b) =~= crate::subset::ast_rseq_toks(&a));
}

// ---- A pattern of alternatives and groups ----

/// The levels below `n` of `b` hold what they hold in `a`: their frames,
/// the items below `ib` and branches below `bb`, and the nodes below `m`,
/// which every subtree they hold is below. They have parsed the same
/// elements and subtrees.
proof fn lemma_gs_prefix<'p, U: CodeUnit>(a: Parser<'p, U>, b: Parser<'p, U>, n: int, ib: int, bb: int, m: int)
    requires
        0 <= n <= a.stack@.len() + 1,
        n <= b.stack@.len() + 1,
        forall|l: int|
            #![trigger Parser::lv(a, l)]
            0 <= l < n ==> {
                &&& Parser::lv(b, l).items_start == Parser::lv(a, l).items_start
                &&& Parser::lv(b, l).branches_start == Parser::lv(a, l).branches_start
                &&& Parser::lv(b, l).kind == Parser::lv(a, l).kind
                &&& Parser::lv(b, l).start == Parser::lv(a, l).start
                &&& Parser::lv_iend(b, l) == Parser::lv_iend(a, l)
                &&& Parser::lv_bend(b, l) == Parser::lv_bend(a, l)
                &&& Parser::lv(a, l).items_start <= Parser::lv_iend(a, l) <= ib
                &&& Parser::lv(a, l).branches_start <= Parser::lv_bend(a, l) <= bb
            },
        ib <= a.items@.len(),
        ib <= b.items@.len(),
        bb <= a.branches@.len(),
        bb <= b.branches@.len(),
        forall|j: int| 0 <= j < ib ==> #[trigger] b.items@[j] == a.items@[j],
        forall|j: int| 0 <= j < bb ==> #[trigger] b.branches@[j] == a.branches@[j],
        0 <= m <= a.nodes@.len(),
        m <= b.nodes@.len(),
        forall|e: int| 0 <= e < m ==> #[trigger] b.nodes@[e] == a.nodes@[e],
        forall|j: int| 0 <= j < Parser::st_roots(a, n).len() ==> (#[trigger] Parser::st_roots(a, n)[j]).spec_index() < m,
    ensures
        Parser::st_toks(b, n) == Parser::st_toks(a, n),
        Parser::st_roots(b, n) == Parser::st_roots(a, n),
        Parser::st_caps(b, n) == Parser::st_caps(a, n),
    decreases n,
{
    reveal(Parser::lv_items);
    reveal(Parser::lv_brs);
    if n > 0 {
        let l = n - 1;
        let ra = Parser::st_roots(a, n);
        let pa = Parser::st_roots(a, l);
        let bs = Parser::lv_brs(a, l);
        let is = Parser::lv_items(a, l);
        assert(Parser::lv(a, l) == Parser::lv(a, l));
        assert(ra == pa + bs + is);
        assert forall|j: int| 0 <= j < pa.len() implies (#[trigger] pa[j]).spec_index() < m by {
            assert(ra[j] == pa[j]);
        }
        lemma_gs_prefix(a, b, l, ib, bb, m);
        assert(Parser::lv_items(b, l) =~= is);
        assert(Parser::lv_brs(b, l) =~= bs);
        assert forall|j: int| 0 <= j < bs.len() implies (#[trigger] bs[j]).spec_index() < m by {
            assert(ra[pa.len() + j] == bs[j]);
        }
        assert forall|j: int| 0 <= j < is.len() implies (#[trigger] is[j]).spec_index() < m by {
            assert(ra[pa.len() + bs.len() + j] == is[j]);
        }
        crate::subset::lemma_lts_frame(a.nodes@, b.nodes@, bs, m, 1);
        crate::subset::lemma_lts_frame(a.nodes@, b.nodes@, is, m, 0);
        lemma_lccaps_frame(a.nodes@, b.nodes@, is, m, 0);
        lemma_lv_caps_items(a, b, l, is, m);
        lemma_lv_caps(a, l);
        lemma_gs_level(a, l);
        lemma_gs_level(b, l);
    } else {
        reveal(Parser::st_caps);
    }
}

/// Every node has the options `o`.
#[verifier::opaque]
pub(crate) open spec fn nodes_opts(nodes: Seq<Node>, o: OptionBits) -> bool {
    forall|e: int| 0 <= e < nodes.len() ==> (#[trigger] nodes[e]).options == o
}

/// Every item names a node, no `Concat`.
#[verifier::opaque]
pub(crate) open spec fn items_ok(nodes: Seq<Node>, items: Seq<NodeId>) -> bool {
    forall|j: int|
        0 <= j < items.len() ==> (#[trigger] items[j]).spec_index() < nodes.len() && !(nodes[items[j].spec_index() as int].kind is Concat)
}

/// Every one of `ids` is below `k`.
#[verifier::opaque]
pub(crate) open spec fn ids_below(ids: Seq<NodeId>, k: int) -> bool {
    forall|j: int| 0 <= j < ids.len() ==> (#[trigger] ids[j]).spec_index() < k
}

/// A node of [`nodes_opts`] has the options `o`.
proof fn lemma_opts_at(nodes: Seq<Node>, o: OptionBits, e: int)
    requires
        nodes_opts(nodes, o),
        0 <= e < nodes.len(),
    ensures
        nodes[e].options == o,
{
    reveal(nodes_opts);
}

/// [`nodes_opts`] of `nodes2`, whose nodes are `nodes`' with the same
/// options, then any more with `o`.
proof fn lemma_opts_grow(nodes: Seq<Node>, nodes2: Seq<Node>, o: OptionBits)
    requires
        nodes_opts(nodes, o),
        nodes.len() <= nodes2.len(),
        forall|e: int| 0 <= e < nodes.len() ==> (#[trigger] nodes2[e]).options == nodes[e].options,
        forall|e: int| nodes.len() <= e < nodes2.len() ==> (#[trigger] nodes2[e]).options == o,
    ensures
        nodes_opts(nodes2, o),
{
    reveal(nodes_opts);
    assert forall|e: int| 0 <= e < nodes2.len() implies (#[trigger] nodes2[e]).options == o by {
        if e < nodes.len() {
            assert(nodes2[e].options == nodes[e].options);
        }
    }
}

/// [`items_ok`] of `items2` over `nodes2`: each item is one of `items`
/// over `nodes`, the same node there, or one of `fresh`, a node no
/// `Concat`.
proof fn lemma_items_grow(nodes: Seq<Node>, items: Seq<NodeId>, nodes2: Seq<Node>, items2: Seq<NodeId>, n: int)
    requires
        items_ok(nodes, items),
        nodes.len() <= nodes2.len(),
        0 <= n <= items.len(),
        n <= items2.len(),
        forall|j: int| 0 <= j < n ==> #[trigger] items2[j] == items[j],
        forall|e: int| 0 <= e < nodes.len() ==> (#[trigger] nodes2[e]).kind is Concat == nodes[e].kind is Concat,
        forall|j: int| n <= j < items2.len() ==> (#[trigger] items2[j]).spec_index() < nodes2.len() && !(nodes2[items2[j].spec_index() as int].kind is Concat),
    ensures
        items_ok(nodes2, items2),
{
    reveal(items_ok);
    assert forall|j: int| 0 <= j < items2.len() implies (#[trigger] items2[j]).spec_index() < nodes2.len()
        && !(nodes2[items2[j].spec_index() as int].kind is Concat) by {
        if j < n {
            assert(items2[j] == items[j]);
            assert(items[j].spec_index() < nodes.len());
        }
    }
}

/// [`ids_below`] of `ids2`: `ids`' first `n`, and then ids below `k2`.
proof fn lemma_ids_grow(ids: Seq<NodeId>, k: int, ids2: Seq<NodeId>, k2: int, n: int)
    requires
        ids_below(ids, k),
        k <= k2,
        0 <= n <= ids.len(),
        n <= ids2.len(),
        forall|j: int| 0 <= j < n ==> #[trigger] ids2[j] == ids[j],
        forall|j: int| n <= j < ids2.len() ==> (#[trigger] ids2[j]).spec_index() < k2,
    ensures
        ids_below(ids2, k2),
{
    reveal(ids_below);
    assert forall|j: int| 0 <= j < ids2.len() implies (#[trigger] ids2[j]).spec_index() < k2 by {
        if j < n {
            assert(ids2[j] == ids[j]);
        }
    }
}

/// The base a pattern of alternatives and groups is parsed from: options
/// that keep its pieces sequences'.
pub(crate) open spec fn gbase_ok<'p, U: CodeUnit>(p0: Parser<'p, U>) -> bool {
    &&& crate::subset::case_ok(p0.pattern@, p0.options.compile)
    &&& crate::subset::seq_options(p0.options.compile, p0.options.extra)
    &&& crate::subset::gcap_fit(p0.pattern@, p0.options.compile)
}

/// The parser that begins a pattern of alternatives and groups, its
/// pattern options set, is in [`Parser::gstate`] before its first
/// element.
proof fn lemma_gs_base<'p, U: CodeUnit>(p0: Parser<'p, U>, pb: Parser<'p, U>)
    requires
        p0.gseq_begin(),
        pb == (Parser { pattern_options: p0.options, ..p0 }),
    ensures
        gbase_ok(pb),
        Parser::gstate(pb, pb, 0, 0),
{
    reveal(nodes_opts);
    reveal(items_ok);
    reveal(ids_below);
    reveal(Parser::lv_items);
    reveal(Parser::lv_brs);
    assert(Parser::st_roots(pb, 0) =~= Seq::<NodeId>::empty());
    assert(Parser::st_toks(pb, 0) =~= Seq::<crate::subset::GTok>::empty());
    assert(Parser::lv_items(pb, 0) =~= Seq::<NodeId>::empty());
    assert(Parser::lv_brs(pb, 0) =~= Seq::<NodeId>::empty());
    assert(Parser::st_roots(pb, 1) =~= Seq::<NodeId>::empty());
    assert(Parser::st_toks(pb, 1) =~= Seq::<crate::subset::GTok>::empty());
    assert(Parser::st_toks(pb, 1) + crate::subset::pat_gtoks(pb.pattern@, 0, pb.options.compile) =~= crate::subset::pat_gtoks(
        pb.pattern@,
        0,
        pb.options.compile,
    ));
    reveal(Parser::caps_ok);
    reveal(Parser::counted);
    lemma_lv_caps(pb, 0);
    lemma_gs_level(pb, 0);
    lemma_lccaps_empty(pb.nodes@, 0);
    lemma_lccaps_empty(pb.nodes@, 1);
    assert(Parser::st_caps(pb, 1) =~= Seq::<int>::empty());
    assert(Parser::lv_cs(pb) =~= Seq::<bool>::empty());
}

/// The ids of a level's branches and items are among the subtrees
/// parsed ([`Parser::st_roots`]), after those of the levels before it.
proof fn lemma_gs_level<'p, U: CodeUnit>(p: Parser<'p, U>, l: int)
    requires
        0 <= l,
    ensures
        Parser::st_roots(p, l + 1) == Parser::st_roots(p, l) + Parser::lv_brs(p, l) + Parser::lv_items(p, l),
        Parser::st_toks(p, l + 1) == Parser::st_toks(p, l) + Parser::lv_toks(p, l),
        Parser::st_caps(p, l + 1) == Parser::st_caps(p, l) + Parser::lv_caps(p, l),
        Parser::st_caps(p, 0) == Seq::<int>::empty(),
{
    reveal(Parser::st_caps);
}

/// What [`Parser::lv_caps`] is.
proof fn lemma_lv_caps<'p, U: CodeUnit>(p: Parser<'p, U>, l: int)
    ensures
        Parser::lv_caps(p, l) == Parser::lv_chead(p, l) + lccaps(p.nodes@, Parser::lv_brs(p, l), 1) + lccaps(
            p.nodes@,
            Parser::lv_items(p, l),
            0,
        ),
{
    reveal(Parser::lv_caps);
}

/// Where the capturing groups of the subtree of node `k`, read as class
/// `c`, start ([`crate::subset::gcaps`]).
#[verifier::opaque]
pub(crate) open spec fn ccaps(nodes: Seq<Node>, k: int, c: int) -> Seq<int> {
    crate::subset::cstarts(nodes, crate::subset::gcaps(nodes, k, c))
}

/// Where the capturing groups of the subtrees `ids`, read as class `c`,
/// start, in order ([`crate::subset::lcaps`]).
#[verifier::opaque]
pub(crate) open spec fn lccaps(nodes: Seq<Node>, ids: Seq<NodeId>, c: int) -> Seq<int> {
    crate::subset::cstarts(nodes, crate::subset::lcaps(nodes, ids, c))
}

/// [`lccaps`] of one more subtree.
proof fn lemma_lccaps_push(nodes: Seq<Node>, ids: Seq<NodeId>, x: NodeId, c: int)
    ensures
        lccaps(nodes, ids.push(x), c) == lccaps(nodes, ids, c) + ccaps(nodes, x.spec_index() as int, c),
{
    reveal(lccaps);
    reveal(ccaps);
    crate::subset::lemma_lcaps_push(nodes, ids, x, c);
    crate::subset::lemma_cstarts_cat(nodes, crate::subset::lcaps(nodes, ids, c), crate::subset::gcaps(nodes, x.spec_index() as int, c));
}

/// [`lccaps`] of no subtree.
proof fn lemma_lccaps_empty(nodes: Seq<Node>, c: int)
    ensures
        lccaps(nodes, Seq::<NodeId>::empty(), c) == Seq::<int>::empty(),
{
    reveal(lccaps);
    assert(crate::subset::cstarts(nodes, Seq::<int>::empty()) =~= Seq::<int>::empty());
}

/// [`ccaps`] of a subtree read as a body that is no `Alternation`: the
/// same as an alternative.
proof fn lemma_ccaps_class(nodes: Seq<Node>, k: int, lo: int)
    requires
        crate::subset::gw(nodes, k, lo, 2),
        !(nodes[k].kind is Alternation),
    ensures
        ccaps(nodes, k, 2) == ccaps(nodes, k, 1),
{
    reveal(ccaps);
    crate::subset::lemma_gcaps_class(nodes, k, lo, 2);
}

/// [`lccaps`] reads only the nodes below `hi`, every one of `ids` below
/// it.
proof fn lemma_lccaps_frame(nodes: Seq<Node>, nodes2: Seq<Node>, ids: Seq<NodeId>, hi: int, c: int)
    requires
        0 <= hi <= nodes.len(),
        hi <= nodes2.len(),
        forall|e: int| 0 <= e < hi ==> #[trigger] nodes2[e] == nodes[e],
        forall|j: int| 0 <= j < ids.len() ==> (#[trigger] ids[j]).spec_index() < hi,
    ensures
        lccaps(nodes2, ids, c) == lccaps(nodes, ids, c),
{
    reveal(lccaps);
    crate::subset::lemma_lcaps_frame(nodes, nodes2, ids, hi, c);
}

/// [`ccaps`] reads only the nodes up to `k`.
proof fn lemma_ccaps_frame(nodes: Seq<Node>, nodes2: Seq<Node>, k: int, c: int)
    requires
        0 <= k < nodes.len(),
        k < nodes2.len(),
        forall|e: int| 0 <= e <= k ==> #[trigger] nodes2[e] == nodes[e],
    ensures
        ccaps(nodes2, k, c) == ccaps(nodes, k, c),
{
    reveal(ccaps);
    crate::subset::lemma_gcaps_frame(nodes, nodes2, k, c);
    crate::subset::lemma_cstarts_frame(nodes, nodes2, crate::subset::gcaps(nodes, k, c), k + 1);
}

/// A node that is no group, `Concat` or `Alternation`, nor a repeat of a
/// group, has no capturing group as a piece.
proof fn lemma_ccaps_item(nodes: Seq<Node>, k: int)
    requires
        !(nodes[k].kind is Group),
        nodes[k].kind is Repeat ==> !(nodes[nodes[k].kind->Repeat_0.child.spec_index() as int].kind is Group),
    ensures
        ccaps(nodes, k, 0) == Seq::<int>::empty(),
{
    reveal(ccaps);
    assert(crate::subset::cstarts(nodes, crate::subset::gcaps(nodes, k, 0)) =~= Seq::<int>::empty());
}

/// The repeat `k` of `nodes2` that makes the group `k - 1` optional, the
/// nodes below it those of `nodes`: its capturing groups are the group's.
proof fn lemma_ccaps_opt(nodes: Seq<Node>, nodes2: Seq<Node>, k: int)
    requires
        crate::subset::gopt_at(nodes2, k),
        k == nodes.len(),
        k < nodes2.len(),
        forall|e: int| 0 <= e < k ==> #[trigger] nodes2[e] == nodes[e],
        nodes[k - 1].kind->Group_0.child.spec_index() == k - 2,
        k >= 2,
    ensures
        ccaps(nodes2, k, 0) == ccaps(nodes, k - 1, 0),
{
    assert(nodes2[k - 1] == nodes[k - 1]);
    lemma_ccaps_group(nodes, k - 1);
    lemma_ccaps_frame(nodes, nodes2, k - 2, 2);
    reveal(ccaps);
    let own: Seq<int> = if crate::subset::acap(nodes[k - 1]) {
        seq![k - 1]
    } else {
        Seq::empty()
    };
    assert(crate::subset::gcaps(nodes2, k, 0) == own + crate::subset::gcaps(nodes2, k - 2, 2));
    crate::subset::lemma_gcaps_frame(nodes, nodes2, k - 2, 2);
    crate::subset::lemma_cstarts_cat(nodes2, own, crate::subset::gcaps(nodes2, k - 2, 2));
    crate::subset::lemma_cstarts_frame(nodes, nodes2, crate::subset::gcaps(nodes, k - 2, 2), k - 1);
    assert(crate::subset::cstarts(nodes2, own) =~= (if crate::subset::acap(nodes[k - 1]) {
        seq![nodes[k - 1].span.start as int]
    } else {
        Seq::<int>::empty()
    }));
}

/// A group of the body `ch` just before it, as a piece: itself when it
/// captures, starting where its node does, then its body's.
proof fn lemma_ccaps_group(nodes: Seq<Node>, k: int)
    requires
        0 <= k < nodes.len(),
        nodes[k].kind is Group,
        nodes[k].kind->Group_0.child.spec_index() < k,
    ensures
        ccaps(nodes, k, 0) == (if crate::subset::acap(nodes[k]) {
            seq![nodes[k].span.start as int]
        } else {
            Seq::empty()
        }) + ccaps(nodes, nodes[k].kind->Group_0.child.spec_index() as int, 2),
{
    reveal(ccaps);
    let ch = nodes[k].kind->Group_0.child.spec_index() as int;
    let own: Seq<int> = if crate::subset::acap(nodes[k]) {
        seq![k]
    } else {
        Seq::empty()
    };
    assert(crate::subset::gcaps(nodes, k, 0) == own + crate::subset::gcaps(nodes, ch, 2));
    crate::subset::lemma_cstarts_cat(nodes, own, crate::subset::gcaps(nodes, ch, 2));
    assert(crate::subset::cstarts(nodes, own) =~= (if crate::subset::acap(nodes[k]) {
        seq![nodes[k].span.start as int]
    } else {
        Seq::empty()
    }));
}

/// Three runs one after the other, either way round.
proof fn lemma_cat3(x: Seq<int>, y: Seq<int>, z: Seq<int>)
    ensures
        x + y + z == x + (y + z),
{
    assert(x + y + z =~= x + (y + z));
}

/// Level `l` of `b` is level `l` of `a` with `xs` in place of its
/// current branch, every subtree of `a`'s below `k`, where the nodes are
/// the same: its capturing groups are its own and its branches' as they
/// were, then `xs`'s.
proof fn lemma_lv_caps_items<'p, U: CodeUnit>(a: Parser<'p, U>, b: Parser<'p, U>, l: int, xs: Seq<NodeId>, k: int)
    requires
        Parser::lv(b, l).kind == Parser::lv(a, l).kind,
        Parser::lv(b, l).start == Parser::lv(a, l).start,
        Parser::lv_brs(b, l) == Parser::lv_brs(a, l),
        Parser::lv_items(b, l) == xs,
        forall|j: int| 0 <= j < Parser::lv_brs(a, l).len() ==> (#[trigger] Parser::lv_brs(a, l)[j]).spec_index() < k,
        0 <= k <= a.nodes@.len(),
        k <= b.nodes@.len(),
        forall|e: int| 0 <= e < k ==> #[trigger] b.nodes@[e] == a.nodes@[e],
    ensures
        Parser::lv_caps(b, l) == Parser::lv_chead(a, l) + lccaps(a.nodes@, Parser::lv_brs(a, l), 1) + lccaps(b.nodes@, xs, 0),
{
    lemma_lv_caps(b, l);
    lemma_lccaps_frame(a.nodes@, b.nodes@, Parser::lv_brs(a, l), k, 1);
}

/// Level `l` of `b` is level `l` of `a` with one more item `x` in its
/// current branch, every subtree of `a`'s below `k`, where the nodes are
/// the same: its capturing groups are `a`'s, then `x`'s.
proof fn lemma_lv_caps_push<'p, U: CodeUnit>(a: Parser<'p, U>, b: Parser<'p, U>, l: int, x: NodeId, k: int)
    requires
        Parser::lv(b, l).kind == Parser::lv(a, l).kind,
        Parser::lv(b, l).start == Parser::lv(a, l).start,
        Parser::lv_brs(b, l) == Parser::lv_brs(a, l),
        Parser::lv_items(b, l) == Parser::lv_items(a, l).push(x),
        forall|j: int| 0 <= j < Parser::lv_brs(a, l).len() ==> (#[trigger] Parser::lv_brs(a, l)[j]).spec_index() < k,
        forall|j: int| 0 <= j < Parser::lv_items(a, l).len() ==> (#[trigger] Parser::lv_items(a, l)[j]).spec_index() < k,
        0 <= k <= a.nodes@.len(),
        k <= b.nodes@.len(),
        forall|e: int| 0 <= e < k ==> #[trigger] b.nodes@[e] == a.nodes@[e],
    ensures
        Parser::lv_caps(b, l) == Parser::lv_caps(a, l) + ccaps(b.nodes@, x.spec_index() as int, 0),
{
    let is = Parser::lv_items(a, l);
    lemma_lv_caps(a, l);
    lemma_lv_caps_items(a, b, l, is.push(x), k);
    lemma_lccaps_frame(a.nodes@, b.nodes@, is, k, 0);
    lemma_lccaps_push(b.nodes@, is, x, 0);
    let h = Parser::lv_chead(a, l) + lccaps(a.nodes@, Parser::lv_brs(a, l), 1);
    lemma_cat3(h, lccaps(a.nodes@, is, 0), ccaps(b.nodes@, x.spec_index() as int, 0));
}

/// Level `l` of `b` is level `l` of `a` with its current branch made the
/// branch `b0`, every subtree of `a`'s below `k`, where the nodes are the
/// same: its capturing groups are its own and its branches' as they
/// were, then `b0`'s.
proof fn lemma_lv_caps_bar<'p, U: CodeUnit>(a: Parser<'p, U>, b: Parser<'p, U>, l: int, b0: NodeId, k: int)
    requires
        Parser::lv(b, l).kind == Parser::lv(a, l).kind,
        Parser::lv(b, l).start == Parser::lv(a, l).start,
        Parser::lv_brs(b, l) == Parser::lv_brs(a, l).push(b0),
        Parser::lv_items(b, l).len() == 0,
        forall|j: int| 0 <= j < Parser::lv_brs(a, l).len() ==> (#[trigger] Parser::lv_brs(a, l)[j]).spec_index() < k,
        0 <= k <= a.nodes@.len(),
        k <= b.nodes@.len(),
        forall|e: int| 0 <= e < k ==> #[trigger] b.nodes@[e] == a.nodes@[e],
    ensures
        Parser::lv_caps(b, l) == Parser::lv_chead(a, l) + lccaps(a.nodes@, Parser::lv_brs(a, l), 1) + ccaps(
            b.nodes@,
            b0.spec_index() as int,
            1,
        ),
{
    let bs = Parser::lv_brs(a, l);
    lemma_lv_caps(b, l);
    lemma_lccaps_frame(a.nodes@, b.nodes@, bs, k, 1);
    lemma_lccaps_push(b.nodes@, bs, b0, 1);
    lemma_lccaps_empty(b.nodes@, 0);
    assert(Parser::lv_items(b, l) =~= Seq::<NodeId>::empty());
    assert(Parser::lv_caps(b, l) =~= Parser::lv_chead(a, l) + lccaps(a.nodes@, bs, 1) + ccaps(b.nodes@, b0.spec_index() as int, 1));
}

/// The levels are in order on the stacks ([`Parser::glv_ok`]'s first
/// part).
pub(crate) open spec fn lv_mono<'p, U: CodeUnit>(p: Parser<'p, U>) -> bool {
    &&& forall|m: int| 0 <= m <= p.stack@.len() ==> Parser::lv(p, m).items_start <= #[trigger] Parser::lv_iend(p, m)
    &&& forall|m: int| 0 <= m <= p.stack@.len() ==> Parser::lv(p, m).branches_start <= #[trigger] Parser::lv_bend(p, m)
}

/// A group of this kind is one of a pattern of alternatives and groups
/// under the options `o`: non-capturing, or capturing with no name
/// outside `NO_AUTO_CAPTURE`.
#[verifier::opaque]
pub(crate) open spec fn gkind(kind: GroupKind, o: OptionBits) -> bool {
    ||| kind is NonCapture
    ||| kind == GroupKind::Capture { name: None } && o.compile & opt::NO_AUTO_CAPTURE == 0
}

/// A group node of a kind [`gkind`] allows, with its options: it is a
/// non-capturing or capturing group, and one the lowering numbers
/// ([`crate::subset::acap`]) just when it captures.
proof fn lemma_gkind(n: Node, kind: GroupKind, o: OptionBits)
    requires
        gkind(kind, o),
        n.kind matches NodeKind::Group(gg) && gg.kind == kind,
        n.options == o,
    ensures
        kind is NonCapture || kind is Capture,
        crate::subset::acap(n) == (kind is Capture),
{
    reveal(gkind);
}

/// The kinds of group the parser opens in a pattern of alternatives and
/// groups: non-capturing, and capturing with no name outside
/// `NO_AUTO_CAPTURE`.
proof fn lemma_gkinds(o: OptionBits)
    ensures
        gkind(GroupKind::NonCapture, o),
        o.compile & opt::NO_AUTO_CAPTURE == 0 ==> gkind(GroupKind::Capture { name: None }, o),
        forall|k: GroupKind| #[trigger] gkind(k, o) ==> k is NonCapture || k is Capture,
{
    reveal(gkind);
}

/// Of the groups whose frames are `stack`, which capture.
pub(crate) open spec fn frame_cs(stack: Seq<Frame>) -> Seq<bool> {
    Seq::new(stack.len(), |l: int| stack[l].kind is Capture)
}

/// The open groups are ones of a pattern of alternatives and groups
/// ([`gkind`]) opened with the options `o`.
pub(crate) open spec fn lv_frames(stack: Seq<Frame>, o: OptionBits) -> bool {
    forall|l: int|
        0 <= l < stack.len() ==> {
            &&& gkind((#[trigger] stack[l]).kind, o)
            &&& stack[l].saved_options == o
            &&& stack[l].reset is None
            &&& stack[l].quantifiable
        }
}

/// `b` is `a` with the ids `xs` in place of the innermost level's
/// current branch, and nodes the same below `k`, which the subtrees of
/// `a`'s other levels and branches are below: the levels below parse
/// the same, and the innermost one the same branches, then `xs`.
#[verifier::spinoff_prover]
proof fn lemma_glevel_items<'p, U: CodeUnit>(a: Parser<'p, U>, b: Parser<'p, U>, xs: Seq<NodeId>, k: int)
    requires
        lv_mono(a),
        forall|j: int|
            0 <= j < (Parser::st_roots(a, a.stack@.len() as int) + Parser::lv_brs(a, a.stack@.len() as int)).len() ==> (#[trigger] (
            Parser::st_roots(a, a.stack@.len() as int) + Parser::lv_brs(a, a.stack@.len() as int))[j]).spec_index() < k,
        b.stack == a.stack,
        b.root == a.root,
        b.branches == a.branches,
        b.items@ == a.items@.subrange(0, Parser::lv(a, a.stack@.len() as int).items_start as int) + xs,
        0 <= k <= a.nodes@.len(),
        k <= b.nodes@.len(),
        forall|e: int| 0 <= e < k ==> #[trigger] b.nodes@[e] == a.nodes@[e],
    ensures
        lv_mono(b),
        Parser::lv_items(b, a.stack@.len() as int) == xs,
        Parser::st_roots(b, a.stack@.len() as int + 1) == Parser::st_roots(a, a.stack@.len() as int) + Parser::lv_brs(
            a,
            a.stack@.len() as int,
        ) + xs,
        Parser::st_toks(b, a.stack@.len() as int + 1) == Parser::st_toks(a, a.stack@.len() as int) + Parser::lv_head(
            a,
            a.stack@.len() as int,
        ) + crate::subset::lts(b.nodes@, xs, 0),
        Parser::st_caps(b, a.stack@.len() as int) == Parser::st_caps(a, a.stack@.len() as int),
        Parser::lv_brs(b, a.stack@.len() as int) == Parser::lv_brs(a, a.stack@.len() as int),
{
    reveal(Parser::lv_items);
    reveal(Parser::lv_brs);
    let d = a.stack@.len() as int;
    let r = Parser::st_roots(a, d + 1);
    let pr = Parser::st_roots(a, d);
    let bs = Parser::lv_brs(a, d);
    let is = Parser::lv_items(a, d);
    let s = Parser::lv(a, d).items_start as int;
    lemma_gs_level(a, d);
    lemma_gs_level(b, d);
    assert(Parser::lv(a, d).items_start <= Parser::lv_iend(a, d));
    assert(Parser::lv(a, d).branches_start <= Parser::lv_bend(a, d));
    assert forall|j: int| 0 <= j < pr.len() implies (#[trigger] pr[j]).spec_index() < k by {
        assert((pr + bs)[j] == pr[j]);
    }
    assert forall|j: int| 0 <= j < bs.len() implies (#[trigger] bs[j]).spec_index() < k by {
        assert((pr + bs)[pr.len() + j] == bs[j]);
    }
    assert forall|j: int| 0 <= j < s implies #[trigger] b.items@[j] == a.items@[j] by {}
    assert forall|l: int|
        #![trigger Parser::lv(a, l)]
        0 <= l < d implies {
            &&& Parser::lv(b, l).items_start == Parser::lv(a, l).items_start
            &&& Parser::lv(b, l).branches_start == Parser::lv(a, l).branches_start
            &&& Parser::lv(b, l).kind == Parser::lv(a, l).kind
            &&& Parser::lv(b, l).start == Parser::lv(a, l).start
            &&& Parser::lv_iend(b, l) == Parser::lv_iend(a, l)
            &&& Parser::lv_bend(b, l) == Parser::lv_bend(a, l)
            &&& Parser::lv(a, l).items_start <= Parser::lv_iend(a, l) <= s
            &&& Parser::lv(a, l).branches_start <= Parser::lv_bend(a, l) <= Parser::lv(a, d).branches_start
        } by {
        assert(Parser::lv(a, l).items_start <= Parser::lv_iend(a, l));
        assert(Parser::lv(a, l).branches_start <= Parser::lv_bend(a, l));
        lemma_lv_ends(a, l, d);
    }
    lemma_gs_prefix(a, b, d, s, Parser::lv(a, d).branches_start as int, k);
    assert(Parser::lv_brs(b, d) =~= bs);
    assert(Parser::lv_items(b, d) =~= xs);
    crate::subset::lemma_lts_frame(a.nodes@, b.nodes@, bs, k, 1);
    assert(Parser::lv_head(b, d) == Parser::lv_head(a, d));
    assert forall|m: int| 0 <= m <= b.stack@.len() implies Parser::lv(b, m).items_start <= #[trigger] Parser::lv_iend(b, m) by {
        assert(Parser::lv(a, m).items_start <= Parser::lv_iend(a, m));
        if m < d {
            lemma_lv_ends(a, m, d);
        }
    }
    assert forall|m: int| 0 <= m <= b.stack@.len() implies Parser::lv(b, m).branches_start <= #[trigger] Parser::lv_bend(b, m) by {
        assert(Parser::lv(a, m).branches_start <= Parser::lv_bend(a, m));
    }
}

/// The innermost level's current branch and branches are the tails of
/// the stacks from its frame's starts.
proof fn lemma_lv_top<'p, U: CodeUnit>(p: Parser<'p, U>)
    ensures
        Parser::lv_items(p, p.stack@.len() as int) == p.items@.subrange(
            Parser::lv(p, p.stack@.len() as int).items_start as int,
            p.items@.len() as int,
        ),
        Parser::lv_brs(p, p.stack@.len() as int) == p.branches@.subrange(
            Parser::lv(p, p.stack@.len() as int).branches_start as int,
            p.branches@.len() as int,
        ),
{
    reveal(Parser::lv_items);
    reveal(Parser::lv_brs);
}

/// `b` is `a` with one more item `x` in the innermost level's current
/// branch, and the nodes the same below `k`, which the subtrees of `a`
/// are below: the subtrees and elements parsed are `a`'s and then `x`'s.
proof fn lemma_glevel_push<'p, U: CodeUnit>(a: Parser<'p, U>, b: Parser<'p, U>, x: NodeId, k: int)
    requires
        lv_mono(a),
        forall|j: int|
            0 <= j < Parser::st_roots(a, a.stack@.len() as int + 1).len() ==> (#[trigger] Parser::st_roots(
                a,
                a.stack@.len() as int + 1,
            )[j]).spec_index() < k,
        b.stack == a.stack,
        b.root == a.root,
        b.branches == a.branches,
        b.items@ == a.items@.push(x),
        0 <= k <= a.nodes@.len(),
        k <= b.nodes@.len(),
        forall|e: int| 0 <= e < k ==> #[trigger] b.nodes@[e] == a.nodes@[e],
    ensures
        lv_mono(b),
        Parser::st_roots(b, b.stack@.len() as int + 1) == Parser::st_roots(a, a.stack@.len() as int + 1).push(x),
        Parser::st_toks(b, b.stack@.len() as int + 1) == Parser::st_toks(a, a.stack@.len() as int + 1) + crate::subset::gt(
            b.nodes@,
            x.spec_index() as int,
            0,
        ),
        Parser::st_caps(b, b.stack@.len() as int + 1) == Parser::st_caps(a, a.stack@.len() as int + 1) + ccaps(
            b.nodes@,
            x.spec_index() as int,
            0,
        ),
        Parser::lv_items(b, b.stack@.len() as int).len() > 0,
{
    let d = a.stack@.len() as int;
    let r = Parser::st_roots(a, d + 1);
    let pr = Parser::st_roots(a, d);
    let bs = Parser::lv_brs(a, d);
    let is = Parser::lv_items(a, d);
    let s = Parser::lv(a, d).items_start as int;
    lemma_gs_level(a, d);
    lemma_lv_top(a);
    assert(Parser::lv(a, d).items_start <= Parser::lv_iend(a, d));
    assert(b.items@ =~= a.items@.subrange(0, s) + is.push(x));
    assert forall|j: int| 0 <= j < (pr + bs).len() implies (#[trigger] (pr + bs)[j]).spec_index() < k by {
        assert(r[j] == (pr + bs)[j]);
    }
    lemma_glevel_items(a, b, is.push(x), k);
    assert forall|j: int| 0 <= j < is.len() implies (#[trigger] is[j]).spec_index() < k by {
        assert(r[pr.len() + bs.len() + j] == is[j]);
    }
    crate::subset::lemma_lts_frame(a.nodes@, b.nodes@, is, k, 0);
    crate::subset::lemma_lts_push(b.nodes@, is, x, 0);
    assert(Parser::st_toks(b, d + 1) =~= Parser::st_toks(a, d + 1) + crate::subset::gt(b.nodes@, x.spec_index() as int, 0));
    assert(Parser::st_roots(b, d + 1) =~= r.push(x));
    assert forall|j: int| 0 <= j < bs.len() implies (#[trigger] bs[j]).spec_index() < k by {
        assert(r[pr.len() + j] == bs[j]);
    }
    lemma_lv_caps_push(a, b, d, x, k);
    lemma_gs_level(b, d);
    lemma_cat3(Parser::st_caps(a, d), Parser::lv_caps(a, d), ccaps(b.nodes@, x.spec_index() as int, 0));
}

/// One more item or anchor at the innermost level (`b` is `a` with its
/// node pushed and named in the current branch) keeps [`Parser::gcore`],
/// one more element parsed: the item's or the anchor's.
proof fn lemma_gpush<'p, U: CodeUnit>(p0: Parser<'p, U>, a: Parser<'p, U>, b: Parser<'p, U>)
    requires
        Parser::gcore(p0, a),
        b.seq_ready_q(),
        b.pattern == a.pattern,
        b.opts == a.opts,
        b.options == a.options,
        b.pattern_options == a.pattern_options,
        b.start_items == a.start_items,
        b.stack == a.stack,
        b.root == a.root,
        b.branches == a.branches,
        b.nodes@.len() == a.nodes@.len() + 1,
        b.nodes@.drop_last() == a.nodes@,
        b.nodes@.last().options == p0.options,
        crate::subset::ast_gitem(&b.nodes@.last()) || crate::subset::ast_anc(&b.nodes@.last()),
        b.items@.len() == a.items@.len() + 1,
        b.items@.drop_last() == a.items@,
        b.items@.last().spec_index() == a.nodes@.len(),
    ensures
        Parser::gcore(p0, b),
        crate::subset::ast_gitem(&b.nodes@.last()) ==> Parser::st_toks(b, b.stack@.len() as int + 1) == Parser::st_toks(
            a,
            a.stack@.len() as int + 1,
        ).push(crate::subset::GTok::P(crate::subset::ast_item_tok(&b.nodes@.last()))),
        crate::subset::ast_anc(&b.nodes@.last()) ==> Parser::st_toks(b, b.stack@.len() as int + 1) == Parser::st_toks(
            a,
            a.stack@.len() as int + 1,
        ).push(crate::subset::GTok::A(crate::subset::ast_anc_of(b.nodes@.last()))),
        Parser::st_caps(b, b.stack@.len() as int + 1) == Parser::st_caps(a, a.stack@.len() as int + 1),
        Parser::lv_items(b, b.stack@.len() as int).len() > 0,
{
    let d = a.stack@.len() as int;
    let k = a.nodes@.len() as int;
    let x = b.items@.last();
    assert(b.nodes@[k] == b.nodes@.last());
    lemma_ccaps_item(b.nodes@, k);
    assert forall|e: int| 0 <= e < k implies #[trigger] b.nodes@[e] == a.nodes@[e] by {
        assert(b.nodes@[e] == b.nodes@.drop_last()[e]);
    }
    let r = Parser::st_roots(a, d + 1);
    crate::subset::lemma_gws_lt(a.nodes@, r, 0, k, 1);
    crate::subset::lemma_gws_push_item(a.nodes@, b.nodes@, r, x, k);
    assert(b.items@ =~= a.items@.push(x));
    lemma_glevel_push(a, b, x, k);
    assert(Parser::st_caps(b, d + 1) =~= Parser::st_caps(a, d + 1));
    lemma_opts_grow(a.nodes@, b.nodes@, p0.options);
    assert forall|j: int| 0 <= j < a.items@.len() implies #[trigger] b.items@[j] == a.items@[j] by {
        assert(b.items@[j] == b.items@.drop_last()[j]);
    }
    lemma_items_grow(a.nodes@, a.items@, b.nodes@, b.items@, a.items@.len() as int);
    lemma_ids_grow(a.branches@, k, b.branches@, k + 1, a.branches@.len() as int);
}

/// The levels' current branches and branches are in order on the stacks:
/// those of level `l` end where level `n`'s start, for `l < n`.
proof fn lemma_lv_ends<'p, U: CodeUnit>(p: Parser<'p, U>, l: int, n: int)
    requires
        forall|m: int| 0 <= m <= p.stack@.len() ==> Parser::lv(p, m).items_start <= #[trigger] Parser::lv_iend(p, m),
        forall|m: int| 0 <= m <= p.stack@.len() ==> Parser::lv(p, m).branches_start <= #[trigger] Parser::lv_bend(p, m),
        0 <= l < n <= p.stack@.len(),
    ensures
        Parser::lv_iend(p, l) <= Parser::lv(p, n).items_start,
        Parser::lv_bend(p, l) <= Parser::lv(p, n).branches_start,
    decreases n - l,
{
    assert(Parser::lv(p, l + 1).items_start <= Parser::lv_iend(p, l + 1));
    assert(Parser::lv(p, l + 1).branches_start <= Parser::lv_bend(p, l + 1));
    if l + 1 < n {
        lemma_lv_ends(p, l + 1, n);
    }
}

/// [`Parser::counted`] after a step that parses the element `x`, and
/// counts it when it opens a capturing group.
proof fn lemma_counted<'p, U: CodeUnit>(a: Parser<'p, U>, b: Parser<'p, U>, x: crate::subset::GTok)
    requires
        Parser::counted(a),
        Parser::st_toks(b, b.stack@.len() as int + 1) == Parser::st_toks(a, a.stack@.len() as int + 1).push(x),
        b.capture_count == a.capture_count + if x == crate::subset::GTok::Open(true) {
            1int
        } else {
            0int
        },
    ensures
        Parser::counted(b),
{
    reveal(Parser::counted);
    crate::subset::lemma_ncap_push(Parser::st_toks(a, a.stack@.len() as int + 1), x);
}

/// [`Parser::counted`] after a step that makes the last element parsed,
/// a piece, the piece `x`.
proof fn lemma_counted_last<'p, U: CodeUnit>(a: Parser<'p, U>, b: Parser<'p, U>, x: crate::subset::GTok)
    requires
        Parser::counted(a),
        Parser::st_toks(a, a.stack@.len() as int + 1).len() >= 1,
        Parser::st_toks(a, a.stack@.len() as int + 1).last() is P,
        x is P,
        Parser::st_toks(b, b.stack@.len() as int + 1) == Parser::st_toks(a, a.stack@.len() as int + 1).drop_last().push(x),
        b.capture_count == a.capture_count,
    ensures
        Parser::counted(b),
{
    reveal(Parser::counted);
    let ta = Parser::st_toks(a, a.stack@.len() as int + 1);
    assert(ta.drop_last().push(ta.last()) =~= ta);
    crate::subset::lemma_ncap_push(ta.drop_last(), ta.last());
    crate::subset::lemma_ncap_push(ta.drop_last(), x);
}

/// [`Parser::caps_ok`] after `|`: the new branch's capturing groups,
/// `b0`'s, are those of the items it was made of.
proof fn lemma_gbar_caps<'p, U: CodeUnit>(a: Parser<'p, U>, b: Parser<'p, U>, b0: NodeId, k: int)
    requires
        Parser::caps_ok(a),
        a.pos <= b.pos,
        b.stack@.len() == a.stack@.len(),
        Parser::lv(b, a.stack@.len() as int).kind == Parser::lv(a, a.stack@.len() as int).kind,
        Parser::lv(b, a.stack@.len() as int).start == Parser::lv(a, a.stack@.len() as int).start,
        Parser::lv_brs(b, a.stack@.len() as int) == Parser::lv_brs(a, a.stack@.len() as int).push(b0),
        Parser::lv_items(b, a.stack@.len() as int).len() == 0,
        forall|j: int|
            0 <= j < Parser::lv_brs(a, a.stack@.len() as int).len() ==> (#[trigger] Parser::lv_brs(a, a.stack@.len() as int)[j]).spec_index()
                < k,
        0 <= k <= a.nodes@.len(),
        k <= b.nodes@.len(),
        forall|e: int| 0 <= e < k ==> #[trigger] b.nodes@[e] == a.nodes@[e],
        Parser::st_caps(b, a.stack@.len() as int) == Parser::st_caps(a, a.stack@.len() as int),
        ccaps(b.nodes@, b0.spec_index() as int, 1) == lccaps(a.nodes@, Parser::lv_items(a, a.stack@.len() as int), 0),
    ensures
        Parser::caps_ok(b),
{
    let d = a.stack@.len() as int;
    lemma_lv_caps_bar(a, b, d, b0, k);
    lemma_lv_caps(a, d);
    lemma_gs_level(a, d);
    lemma_gs_level(b, d);
    lemma_caps_same(a, b);
}

/// [`Parser::caps_ok`] after a step that parses no capturing group: the
/// same groups, the cursor no further back.
proof fn lemma_caps_same<'p, U: CodeUnit>(a: Parser<'p, U>, b: Parser<'p, U>)
    requires
        Parser::caps_ok(a),
        Parser::st_caps(b, b.stack@.len() as int + 1) == Parser::st_caps(a, a.stack@.len() as int + 1),
        a.pos <= b.pos,
    ensures
        Parser::caps_ok(b),
{
    reveal(Parser::caps_ok);
}

/// An item parsed before a piece (phase 0) keeps [`Parser::gstate`]: a
/// quantifier comes next (1), or the next element (0).
proof fn lemma_gitem_step<'p, U: CodeUnit>(p0: Parser<'p, U>, a: Parser<'p, U>, b: Parser<'p, U>, i: int)
    requires
        gbase_ok(p0),
        Parser::gstate(p0, a, i, 0),
        crate::subset::gitem_at(a.pattern@, i),
        Parser::stepped_item(a, b),
    ensures
        crate::subset::quant_at(a.pattern@, i) ==> Parser::gstate(p0, b, i, 1),
        !crate::subset::quant_at(a.pattern@, i) ==> Parser::gstate(p0, b, i + crate::subset::piece_len(a.pattern@, i), 0),
{
    let pat = a.pattern@;
    let c = p0.options.compile;
    let d = a.stack@.len() as int;
    let node = b.nodes@.last();
    let t = crate::subset::GTok::P(crate::subset::ast_item_tok(&node));
    lemma_item_tok(node, pat, i);
    lemma_gpush(p0, a, b);
    assert(!crate::subset::open_at(pat, i) && !crate::subset::cap_at(pat, i) && !crate::subset::bar_at(pat, i)
        && !crate::subset::close_at(pat, i) && !crate::subset::cmt_at(pat, i)) by {
        crate::subset::lemma_cls_run(pat, crate::subset::cls_from(pat, i));
    }
    let i1 = i + crate::subset::piece_len(pat, i);
    assert(crate::subset::pat_gtoks(pat, i, c) == seq![crate::subset::GTok::P(crate::subset::pat_rtok(pat, i, c))]
        + crate::subset::pat_gtoks(pat, i1, c));
    let ta = Parser::st_toks(a, d + 1);
    let tb = Parser::st_toks(b, d + 1);
    lemma_caps_same(a, b);
    lemma_counted(a, b, t);
    if !crate::subset::quant_at(pat, i) {
        assert(crate::subset::pat_rtok(pat, i, c) == crate::subset::pat_tok(pat, i, c));
        assert(tb + crate::subset::pat_gtoks(pat, i1, c) =~= ta + crate::subset::pat_gtoks(pat, i, c));
    } else {
        assert(tb.drop_last() =~= ta);
        assert(b.nodes@[b.nodes@.len() - 1] == node);
    }
}

/// What a pattern of alternatives and groups and its elements are at an
/// anchor: one element, its IR anchor, and the pattern goes on just after
/// it, not starting an alternative.
proof fn lemma_ganc_from<U: CodeUnit>(p: Seq<U>, i: int, cs: Seq<bool>, fresh: bool, lim: int, c: u32)
    requires
        crate::subset::gfrom(p, i, cs, fresh, lim),
        crate::subset::anc_at(p, i),
    ensures
        crate::subset::gfrom(p, i + 1, cs, false, lim),
        crate::subset::pat_gtoks(p, i, c) == seq![crate::subset::GTok::A(crate::subset::pat_anc(p, i, c))]
            + crate::subset::pat_gtoks(p, i + 1, c),
{
}

/// An anchor parsed before an element (phase 0) keeps
/// [`Parser::gstate`]: the next element is next (0).
#[verifier::spinoff_prover]
proof fn lemma_ganc_step<'p, U: CodeUnit>(p0: Parser<'p, U>, a: Parser<'p, U>, b: Parser<'p, U>, i: int)
    requires
        gbase_ok(p0),
        Parser::gstate(p0, a, i, 0),
        crate::subset::anc_at(a.pattern@, i),
        Parser::stepped_anc(a, b),
    ensures
        Parser::gstate(p0, b, i + 1, 0),
{
    let pat = a.pattern@;
    let c = p0.options.compile;
    let d = a.stack@.len() as int;
    let node = b.nodes@.last();
    let ta = Parser::st_toks(a, d + 1);
    let tb = Parser::st_toks(b, d + 1);
    let full = crate::subset::pat_gtoks(pat, 0, c);
    lemma_ganc_from(pat, i, Parser::lv_cs(a), Parser::lv_items(a, d).len() == 0, a.opts.parens_nest_limit as int, c);
    let t = crate::subset::GTok::A(crate::subset::pat_anc(pat, i, c));
    // Under MULTILINE the pattern has no anchor.
    assert(full[ta.len() as int] == t);
    assert(c & opt::MULTILINE == 0);
    assert(crate::subset::ast_anc(&node));
    assert(crate::subset::ast_anc_of(node) == crate::subset::pat_anc(pat, i, c));
    lemma_gpush(p0, a, b);
    lemma_caps_same(a, b);
    lemma_counted(a, b, t);
    assert(tb + crate::subset::pat_gtoks(pat, i + 1, c) =~= ta + crate::subset::pat_gtoks(pat, i, c));
}

/// `b` is `a` with the innermost level's last item, one element, made
/// `x`, and the nodes the same below `hi`, which the other subtrees are
/// below: the subtrees and elements parsed are `a`'s, the last now `x`'s.
proof fn lemma_glevel_last<'p, U: CodeUnit>(a: Parser<'p, U>, b: Parser<'p, U>, x: NodeId, hi: int)
    requires
        lv_mono(a),
        Parser::lv_items(a, a.stack@.len() as int).len() >= 1,
        forall|j: int|
            0 <= j < Parser::st_roots(a, a.stack@.len() as int + 1).len() - 1 ==> (#[trigger] Parser::st_roots(
                a,
                a.stack@.len() as int + 1,
            )[j]).spec_index() < hi,
        b.stack == a.stack,
        b.root == a.root,
        b.branches == a.branches,
        b.items@ == a.items@.drop_last().push(x),
        0 <= hi <= a.nodes@.len(),
        hi <= b.nodes@.len(),
        forall|e: int| 0 <= e < hi ==> #[trigger] b.nodes@[e] == a.nodes@[e],
        crate::subset::gt(a.nodes@, a.items@.last().spec_index() as int, 0).len() == 1,
        ccaps(a.nodes@, a.items@.last().spec_index() as int, 0) == Seq::<int>::empty(),
    ensures
        lv_mono(b),
        Parser::st_roots(b, b.stack@.len() as int + 1) == Parser::st_roots(a, a.stack@.len() as int + 1).drop_last().push(x),
        Parser::st_toks(a, a.stack@.len() as int + 1).len() >= 1,
        Parser::st_toks(b, b.stack@.len() as int + 1) == Parser::st_toks(a, a.stack@.len() as int + 1).drop_last()
            + crate::subset::gt(b.nodes@, x.spec_index() as int, 0),
        Parser::st_caps(b, b.stack@.len() as int + 1) == Parser::st_caps(a, a.stack@.len() as int + 1) + ccaps(
            b.nodes@,
            x.spec_index() as int,
            0,
        ),
{
    let d = a.stack@.len() as int;
    let r = Parser::st_roots(a, d + 1);
    let pr = Parser::st_roots(a, d);
    let bs = Parser::lv_brs(a, d);
    let is = Parser::lv_items(a, d);
    let s = Parser::lv(a, d).items_start as int;
    lemma_gs_level(a, d);
    lemma_lv_top(a);
    assert(Parser::lv(a, d).items_start <= Parser::lv_iend(a, d));
    assert(is.last() == a.items@.last());
    let xs = is.drop_last().push(x);
    assert(b.items@ =~= a.items@.subrange(0, s) + xs);
    assert forall|j: int| 0 <= j < (pr + bs).len() implies (#[trigger] (pr + bs)[j]).spec_index() < hi by {
        assert(r[j] == (pr + bs)[j]);
    }
    lemma_glevel_items(a, b, xs, hi);
    assert forall|j: int| 0 <= j < is.drop_last().len() implies (#[trigger] is.drop_last()[j]).spec_index() < hi by {
        assert(r[pr.len() + bs.len() + j] == is.drop_last()[j]);
    }
    crate::subset::lemma_lts_frame(a.nodes@, b.nodes@, is.drop_last(), hi, 0);
    crate::subset::lemma_lts_push(b.nodes@, is.drop_last(), x, 0);
    assert(is.drop_last().push(is.last()) =~= is);
    crate::subset::lemma_lts_push(a.nodes@, is.drop_last(), is.last(), 0);
    let ta = Parser::st_toks(a, d + 1);
    assert(ta.drop_last() =~= Parser::st_toks(a, d) + Parser::lv_head(a, d) + crate::subset::lts(a.nodes@, is.drop_last(), 0));
    assert(Parser::st_toks(b, d + 1) =~= ta.drop_last() + crate::subset::gt(b.nodes@, x.spec_index() as int, 0));
    assert(Parser::st_roots(b, d + 1) =~= r.drop_last().push(x));
    // The capturing groups: the last item had none.
    assert forall|j: int| 0 <= j < bs.len() implies (#[trigger] bs[j]).spec_index() < hi by {
        assert(r[pr.len() + j] == bs[j]);
    }
    lemma_lv_caps_items(a, b, d, xs, hi);
    lemma_lv_caps(a, d);
    lemma_lccaps_frame(a.nodes@, b.nodes@, is.drop_last(), hi, 0);
    lemma_lccaps_push(b.nodes@, is.drop_last(), x, 0);
    lemma_lccaps_push(a.nodes@, is.drop_last(), is.last(), 0);
    let cl = lccaps(a.nodes@, is.drop_last(), 0);
    let g = ccaps(b.nodes@, x.spec_index() as int, 0);
    assert(lccaps(a.nodes@, is, 0) =~= cl);
    let h = Parser::lv_chead(a, d) + lccaps(a.nodes@, bs, 1);
    lemma_cat3(h, cl, g);
    lemma_gs_level(b, d);
    lemma_cat3(Parser::st_caps(a, d), Parser::lv_caps(a, d), g);
}

/// `b` is `a` with the innermost level's last item, a group, made the
/// repeat `x` that makes it optional, of the same elements but its `)`,
/// `Close(true)`, and the same capturing groups; the nodes the same below
/// `hi`, which the other subtrees are below.
#[verifier::spinoff_prover]
proof fn lemma_glevel_last_opt<'p, U: CodeUnit>(a: Parser<'p, U>, b: Parser<'p, U>, x: NodeId, hi: int)
    requires
        lv_mono(a),
        Parser::lv_items(a, a.stack@.len() as int).len() >= 1,
        forall|j: int|
            0 <= j < Parser::st_roots(a, a.stack@.len() as int + 1).len() - 1 ==> (#[trigger] Parser::st_roots(
                a,
                a.stack@.len() as int + 1,
            )[j]).spec_index() < hi,
        b.stack == a.stack,
        b.root == a.root,
        b.branches == a.branches,
        b.items@ == a.items@.drop_last().push(x),
        0 <= hi <= a.nodes@.len(),
        hi <= b.nodes@.len(),
        forall|e: int| 0 <= e < hi ==> #[trigger] b.nodes@[e] == a.nodes@[e],
        crate::subset::gt(a.nodes@, a.items@.last().spec_index() as int, 0).len() >= 1,
        crate::subset::gt(b.nodes@, x.spec_index() as int, 0) == crate::subset::gt(a.nodes@, a.items@.last().spec_index() as int, 0).drop_last().push(
            crate::subset::GTok::Close(true),
        ),
        ccaps(b.nodes@, x.spec_index() as int, 0) == ccaps(a.nodes@, a.items@.last().spec_index() as int, 0),
    ensures
        lv_mono(b),
        Parser::lv_items(b, b.stack@.len() as int).len() >= 1,
        Parser::st_roots(b, b.stack@.len() as int + 1) == Parser::st_roots(a, a.stack@.len() as int + 1).drop_last().push(x),
        Parser::st_toks(a, a.stack@.len() as int + 1).len() >= 1,
        Parser::st_toks(b, b.stack@.len() as int + 1) == Parser::st_toks(a, a.stack@.len() as int + 1).drop_last().push(
            crate::subset::GTok::Close(true),
        ),
        Parser::st_caps(b, b.stack@.len() as int + 1) == Parser::st_caps(a, a.stack@.len() as int + 1),
{
    hide(crate::subset::gt);
    hide(crate::subset::ast_item_tok);
    let d = a.stack@.len() as int;
    let r = Parser::st_roots(a, d + 1);
    let pr = Parser::st_roots(a, d);
    let bs = Parser::lv_brs(a, d);
    let is = Parser::lv_items(a, d);
    let s = Parser::lv(a, d).items_start as int;
    lemma_gs_level(a, d);
    lemma_lv_top(a);
    assert(Parser::lv(a, d).items_start <= Parser::lv_iend(a, d));
    assert(is.last() == a.items@.last());
    let xs = is.drop_last().push(x);
    assert(b.items@ =~= a.items@.subrange(0, s) + xs);
    assert forall|j: int| 0 <= j < (pr + bs).len() implies (#[trigger] (pr + bs)[j]).spec_index() < hi by {
        assert(r[j] == (pr + bs)[j]);
    }
    lemma_glevel_items(a, b, xs, hi);
    assert forall|j: int| 0 <= j < is.drop_last().len() implies (#[trigger] is.drop_last()[j]).spec_index() < hi by {
        assert(r[pr.len() + bs.len() + j] == is.drop_last()[j]);
    }
    crate::subset::lemma_lts_frame(a.nodes@, b.nodes@, is.drop_last(), hi, 0);
    crate::subset::lemma_lts_push(b.nodes@, is.drop_last(), x, 0);
    assert(is.drop_last().push(is.last()) =~= is);
    crate::subset::lemma_lts_push(a.nodes@, is.drop_last(), is.last(), 0);
    let ta = Parser::st_toks(a, d + 1);
    let pre = Parser::st_toks(a, d) + Parser::lv_head(a, d) + crate::subset::lts(a.nodes@, is.drop_last(), 0);
    let ga = crate::subset::gt(a.nodes@, a.items@.last().spec_index() as int, 0);
    assert(ta =~= pre + ga);
    assert(Parser::st_toks(b, d + 1) =~= pre + crate::subset::gt(b.nodes@, x.spec_index() as int, 0));
    assert(Parser::st_toks(b, d + 1) =~= ta.drop_last().push(crate::subset::GTok::Close(true)));
    assert(Parser::st_roots(b, d + 1) =~= r.drop_last().push(x));
    lemma_glevel_last_caps(a, b, x, hi);
    lemma_gs_level(b, d);
}

/// [`lemma_glevel_last_opt`]'s capturing groups: the repeat's are the
/// group's, so the innermost level's are unchanged.
#[verifier::spinoff_prover]
proof fn lemma_glevel_last_caps<'p, U: CodeUnit>(a: Parser<'p, U>, b: Parser<'p, U>, x: NodeId, hi: int)
    requires
        lv_mono(a),
        Parser::lv_items(a, a.stack@.len() as int).len() >= 1,
        forall|j: int|
            0 <= j < Parser::st_roots(a, a.stack@.len() as int + 1).len() - 1 ==> (#[trigger] Parser::st_roots(
                a,
                a.stack@.len() as int + 1,
            )[j]).spec_index() < hi,
        b.stack == a.stack,
        b.root == a.root,
        b.branches == a.branches,
        b.items@ == a.items@.drop_last().push(x),
        0 <= hi <= a.nodes@.len(),
        hi <= b.nodes@.len(),
        forall|e: int| 0 <= e < hi ==> #[trigger] b.nodes@[e] == a.nodes@[e],
        ccaps(b.nodes@, x.spec_index() as int, 0) == ccaps(a.nodes@, a.items@.last().spec_index() as int, 0),
    ensures
        Parser::st_caps(b, b.stack@.len() as int + 1) == Parser::st_caps(a, a.stack@.len() as int + 1),
{
    hide(crate::subset::gt);
    let d = a.stack@.len() as int;
    let r = Parser::st_roots(a, d + 1);
    let pr = Parser::st_roots(a, d);
    let bs = Parser::lv_brs(a, d);
    let is = Parser::lv_items(a, d);
    let s = Parser::lv(a, d).items_start as int;
    lemma_gs_level(a, d);
    lemma_lv_top(a);
    assert(Parser::lv(a, d).items_start <= Parser::lv_iend(a, d));
    assert(is.last() == a.items@.last());
    let xs = is.drop_last().push(x);
    assert(b.items@ =~= a.items@.subrange(0, s) + xs);
    assert forall|j: int| 0 <= j < (pr + bs).len() implies (#[trigger] (pr + bs)[j]).spec_index() < hi by {
        assert(r[j] == (pr + bs)[j]);
    }
    lemma_glevel_items(a, b, xs, hi);
    assert forall|j: int| 0 <= j < is.drop_last().len() implies (#[trigger] is.drop_last()[j]).spec_index() < hi by {
        assert(r[pr.len() + bs.len() + j] == is.drop_last()[j]);
    }
    assert(is.drop_last().push(is.last()) =~= is);
    // The capturing groups: the repeat's are the group's.
    assert forall|j: int| 0 <= j < bs.len() implies (#[trigger] bs[j]).spec_index() < hi by {
        assert(r[pr.len() + j] == bs[j]);
    }
    lemma_lv_caps_items(a, b, d, xs, hi);
    lemma_lv_caps(a, d);
    lemma_lccaps_frame(a.nodes@, b.nodes@, is.drop_last(), hi, 0);
    lemma_lccaps_push(b.nodes@, is.drop_last(), x, 0);
    lemma_lccaps_push(a.nodes@, is.drop_last(), is.last(), 0);
    assert(lccaps(b.nodes@, xs, 0) == lccaps(a.nodes@, is, 0));
    assert(Parser::lv_caps(b, d) == Parser::lv_caps(a, d));
    lemma_gs_level(b, d);
}

/// The innermost level's last item is the last subtree parsed.
proof fn lemma_last_root<'p, U: CodeUnit>(a: Parser<'p, U>)
    requires
        lv_mono(a),
        Parser::lv_items(a, a.stack@.len() as int).len() >= 1,
    ensures
        Parser::st_roots(a, a.stack@.len() as int + 1).len() >= 1,
        Parser::st_roots(a, a.stack@.len() as int + 1).last() == a.items@.last(),
        a.items@.len() >= 1,
        Parser::lv(a, a.stack@.len() as int).items_start < a.items@.len(),
{
    let d = a.stack@.len() as int;
    lemma_gs_level(a, d);
    lemma_lv_top(a);
    assert(Parser::lv(a, d).items_start <= Parser::lv_iend(a, d));
    assert(Parser::lv_items(a, d).last() == a.items@.last());
}

/// A quantifier after a piece's item keeps [`Parser::gcore`], the last
/// element parsed now the repeat's.
// In a z3 instance of its own: in the module's shared one, its share
// swings from 7% to past the limit with unrelated changes elsewhere in
// the crate (#1168).
#[verifier::spinoff_prover]
proof fn lemma_gquant_core<'p, U: CodeUnit>(p0: Parser<'p, U>, a: Parser<'p, U>, b: Parser<'p, U>)
    requires
        Parser::gcore(p0, a),
        Parser::stepped_quant(a, b),
        Parser::lv_items(a, a.stack@.len() as int).len() >= 1,
        a.items@.last().spec_index() == a.nodes@.len() - 1,
        crate::subset::ast_gitem(&a.nodes@[a.nodes@.len() - 1]),
    ensures
        Parser::gcore(p0, b),
        Parser::st_toks(a, a.stack@.len() as int + 1).len() >= 1,
        Parser::st_toks(b, b.stack@.len() as int + 1) == Parser::st_toks(a, a.stack@.len() as int + 1).drop_last().push(
            crate::subset::GTok::P(crate::subset::nodes_tok(b.nodes@, a.nodes@.len() as int)),
        ),
        b.nodes@.len() == a.nodes@.len() + 1,
        b.nodes@[a.nodes@.len() - 1] == a.nodes@[a.nodes@.len() - 1],
        b.stack == a.stack,
        Parser::lv_items(b, b.stack@.len() as int).len() >= 1,
        Parser::st_caps(b, b.stack@.len() as int + 1) == Parser::st_caps(a, a.stack@.len() as int + 1),
{
    let d = a.stack@.len() as int;
    let k = a.nodes@.len() as int;
    let r = Parser::st_roots(a, d + 1);
    let x = b.items@.last();
    lemma_last_root(a);
    crate::subset::lemma_gws_lt(a.nodes@, r, 0, k, 1);
    assert(b.nodes@.last() == b.nodes@[k]);
    assert forall|e: int| 0 <= e < k implies #[trigger] b.nodes@[e] == a.nodes@[e] by {
        assert(b.nodes@[e] == b.nodes@.drop_last()[e]);
    }
    assert(crate::subset::gnodes_rep_at(b.nodes@, k));
    crate::subset::lemma_gws_rep_last(a.nodes@, b.nodes@, r, x, k);
    assert(b.items@ =~= a.items@.drop_last().push(x));
    lemma_ccaps_item(a.nodes@, k - 1);
    lemma_ccaps_item(b.nodes@, k);
    lemma_glevel_last(a, b, x, k);
    assert(Parser::st_caps(b, d + 1) =~= Parser::st_caps(a, d + 1));
    lemma_opts_grow(a.nodes@, b.nodes@, p0.options);
    lemma_items_grow(a.nodes@, a.items@, b.nodes@, b.items@, a.items@.len() - 1);
    lemma_ids_grow(a.branches@, k, b.branches@, k + 1, a.branches@.len() as int);
    lemma_lv_top(b);
    assert(Parser::lv(b, d) == Parser::lv(a, d));
}

/// A quantifier after a piece's item (phase 1) keeps [`Parser::gstate`]:
/// a greed suffix comes next (2), or the next element (0).
#[verifier::spinoff_prover]
proof fn lemma_gquant_step<'p, U: CodeUnit>(p0: Parser<'p, U>, a: Parser<'p, U>, b: Parser<'p, U>, i: int)
    requires
        gbase_ok(p0),
        Parser::gstate(p0, a, i, 1),
        Parser::stepped_quant(a, b),
    ensures
        crate::subset::suffix_at(a.pattern@, i) ==> Parser::gstate(p0, b, i, 2),
        !crate::subset::suffix_at(a.pattern@, i) ==> Parser::gstate(p0, b, i + crate::subset::piece_len(a.pattern@, i), 0),
{
    let pat = a.pattern@;
    let c = p0.options.compile;
    let d = a.stack@.len() as int;
    let k = a.nodes@.len() as int;
    lemma_gquant_core(p0, a, b);
    lemma_opts_at(b.nodes@, p0.options, k);
    lemma_opts_at(b.nodes@, p0.options, k - 1);
    let tq = crate::subset::GTok::P(crate::subset::nodes_tok(b.nodes@, k));
    let ta = Parser::st_toks(a, d + 1);
    let tb = Parser::st_toks(b, d + 1);
    let q = i + crate::subset::tok_len(pat, i);
    let v = pat[q].spec_value();
    let i1 = i + crate::subset::piece_len(pat, i);
    assert(b.nodes@[k] == b.nodes@.last());
    assert(tq == crate::subset::GTok::P(crate::subset::Tok::Rep(
        Box::new(crate::subset::rep_tok(crate::subset::pat_tok(pat, i, c), c)),
        crate::subset::quant_min(v),
        crate::subset::quant_max(v),
        crate::subset::rep_greed(Greed::Greedy, c),
    )));
    assert(!crate::subset::open_at(pat, i) && !crate::subset::cap_at(pat, i) && !crate::subset::bar_at(pat, i)
        && !crate::subset::close_at(pat, i) && !crate::subset::cmt_at(pat, i)) by {
        crate::subset::lemma_cls_run(pat, crate::subset::cls_from(pat, i));
    }
    lemma_caps_same(a, b);
    lemma_counted_last(a, b, tq);
    assert(crate::subset::pat_gtoks(pat, i, c) == seq![crate::subset::GTok::P(crate::subset::pat_rtok(pat, i, c))]
        + crate::subset::pat_gtoks(pat, i1, c));
    if !crate::subset::suffix_at(pat, i) {
        assert(tq == crate::subset::GTok::P(crate::subset::pat_rtok(pat, i, c)));
        assert(tb + crate::subset::pat_gtoks(pat, i1, c) =~= ta.drop_last() + crate::subset::pat_gtoks(pat, i, c));
    } else {
        assert(tb.drop_last() =~= ta.drop_last());
        assert(b.nodes@[k - 1] == b.nodes@[(k + 1) - 2]);
    }
}

/// A greed suffix after a piece's quantifier keeps [`Parser::gcore`],
/// the last element parsed now the repeat of the greed written.
proof fn lemma_gsuffix_core<'p, U: CodeUnit>(p0: Parser<'p, U>, a: Parser<'p, U>, b: Parser<'p, U>)
    requires
        Parser::gcore(p0, a),
        Parser::stepped_suffix(a, b),
        Parser::lv_items(a, a.stack@.len() as int).len() >= 1,
        a.items@.last().spec_index() == a.nodes@.len() - 1,
        a.last_repeat == Some(a.items@.last()),
        crate::subset::gnodes_rep_at(a.nodes@, a.nodes@.len() - 1),
    ensures
        Parser::gcore(p0, b),
        Parser::st_toks(a, a.stack@.len() as int + 1).len() >= 1,
        Parser::st_toks(b, b.stack@.len() as int + 1) == Parser::st_toks(a, a.stack@.len() as int + 1).drop_last().push(
            crate::subset::GTok::P(crate::subset::nodes_tok(b.nodes@, b.nodes@.len() - 1)),
        ),
        b.nodes@.len() == a.nodes@.len(),
        b.nodes@[b.nodes@.len() - 2] == a.nodes@[a.nodes@.len() - 2],
        b.stack == a.stack,
        b.items == a.items,
        Parser::lv_items(b, b.stack@.len() as int) == Parser::lv_items(a, a.stack@.len() as int),
        Parser::st_caps(b, b.stack@.len() as int + 1) == Parser::st_caps(a, a.stack@.len() as int + 1),
{
    lemma_lv_top(a);
    lemma_lv_top(b);
    let d = a.stack@.len() as int;
    let k = a.nodes@.len() as int;
    let r = Parser::st_roots(a, d + 1);
    let x = a.items@.last();
    lemma_last_root(a);
    crate::subset::lemma_gws_greed(a.nodes@, b.nodes@, r, k);
    crate::subset::lemma_gws_lt(a.nodes@, r.drop_last(), 0, k - 2, 1);
    assert forall|j: int| 0 <= j < r.len() - 1 implies (#[trigger] r[j]).spec_index() < k - 1 by {
        assert(r[j] == r.drop_last()[j]);
    }
    assert(a.items@.drop_last().push(x) =~= a.items@);
    lemma_ccaps_item(a.nodes@, k - 1);
    lemma_ccaps_item(b.nodes@, k - 1);
    lemma_glevel_last(a, b, x, k - 1);
    assert(Parser::st_caps(b, d + 1) =~= Parser::st_caps(a, d + 1));
    assert(r.drop_last().push(x) =~= r);
    assert forall|e: int| 0 <= e < k implies (#[trigger] b.nodes@[e]).options == a.nodes@[e].options && (b.nodes@[e].kind is Concat
        == a.nodes@[e].kind is Concat) by {
        if e != k - 1 {
            assert(b.nodes@[e] == a.nodes@[e]);
        }
    }
    lemma_opts_grow(a.nodes@, b.nodes@, p0.options);
    lemma_items_grow(a.nodes@, a.items@, b.nodes@, b.items@, a.items@.len() as int);
    lemma_ids_grow(a.branches@, k, b.branches@, k, a.branches@.len() as int);
    assert(b.nodes@[k - 2] == a.nodes@[k - 2]);
}

/// A greed suffix after a piece's quantifier (phase 2) keeps
/// [`Parser::gstate`], before the next element (0).
proof fn lemma_gsuffix_step<'p, U: CodeUnit>(p0: Parser<'p, U>, a: Parser<'p, U>, b: Parser<'p, U>, i: int)
    requires
        gbase_ok(p0),
        Parser::gstate(p0, a, i, 2),
        Parser::stepped_suffix(a, b),
    ensures
        Parser::gstate(p0, b, i + crate::subset::piece_len(a.pattern@, i), 0),
{
    let pat = a.pattern@;
    let c = p0.options.compile;
    let d = a.stack@.len() as int;
    let k = a.nodes@.len() as int;
    lemma_gsuffix_core(p0, a, b);
    lemma_opts_at(b.nodes@, p0.options, k - 1);
    lemma_opts_at(b.nodes@, p0.options, k - 2);
    let tq = crate::subset::GTok::P(crate::subset::nodes_tok(b.nodes@, k - 1));
    let ta = Parser::st_toks(a, d + 1);
    let tb = Parser::st_toks(b, d + 1);
    let i1 = i + crate::subset::piece_len(pat, i);
    assert(!crate::subset::open_at(pat, i) && !crate::subset::cap_at(pat, i) && !crate::subset::bar_at(pat, i)
        && !crate::subset::close_at(pat, i) && !crate::subset::cmt_at(pat, i)) by {
        crate::subset::lemma_cls_run(pat, crate::subset::cls_from(pat, i));
    }
    assert(crate::subset::pat_gtoks(pat, i, c) == seq![crate::subset::GTok::P(crate::subset::pat_rtok(pat, i, c))]
        + crate::subset::pat_gtoks(pat, i1, c));
    assert(tq == crate::subset::GTok::P(crate::subset::pat_rtok(pat, i, c)));
    assert(tb + crate::subset::pat_gtoks(pat, i1, c) =~= ta.drop_last() + crate::subset::pat_gtoks(pat, i, c));
    lemma_caps_same(a, b);
    lemma_counted_last(a, b, tq);
}

/// What [`Parser::branched`] makes of the innermost level's current
/// branch of `a`, its items `is` from node `s1` on: the branch `b0`, the
/// last node of `nodes1`, an alternative of those nodes of the items'
/// elements; the items below the level's stay; the nodes below `a`'s
/// stay.
proof fn lemma_gbranch<'p, U: CodeUnit>(p0: Parser<'p, U>, a: Parser<'p, U>, nodes1: Seq<Node>, items1: Seq<NodeId>, b0: NodeId)
    requires
        Parser::gcore(p0, a),
        Parser::lv_items(a, a.stack@.len() as int).len() >= 1,
        Parser::branched(Parser::after_unit(a), nodes1, items1, b0) || Parser::branched(a, nodes1, items1, b0),
    ensures
        ({
            let d = a.stack@.len() as int;
            let k = a.nodes@.len() as int;
            let pb = Parser::st_roots(a, d) + Parser::lv_brs(a, d);
            let s1 = crate::subset::gmid(pb, 0);
            let is = Parser::lv_items(a, d);
            &&& items1 == a.items@.subrange(0, Parser::lv(a, d).items_start as int)
            &&& k <= nodes1.len() <= k + 1
            &&& forall|e: int| 0 <= e < k ==> #[trigger] nodes1[e] == a.nodes@[e]
            &&& b0.spec_index() == nodes1.len() - 1
            &&& crate::subset::gw(nodes1, b0.spec_index() as int, s1, 1)
            &&& crate::subset::gt(nodes1, b0.spec_index() as int, 1) == crate::subset::lts(a.nodes@, is, 0)
            &&& ccaps(nodes1, b0.spec_index() as int, 1) == lccaps(a.nodes@, is, 0)
            &&& crate::subset::gws(a.nodes@, pb, 0, s1, 1)
            &&& s1 <= k
            &&& nodes_opts(nodes1, p0.options)
            &&& !(nodes1[b0.spec_index() as int].kind is Concat) ==> nodes1 == a.nodes@
        }),
{
    let d = a.stack@.len() as int;
    let k = a.nodes@.len() as int;
    let pr = Parser::st_roots(a, d);
    let bs = Parser::lv_brs(a, d);
    let is = Parser::lv_items(a, d);
    let pb = pr + bs;
    let r = Parser::st_roots(a, d + 1);
    let s = Parser::lv(a, d).items_start as int;
    let n = a.items@.len() as int;
    let s1 = crate::subset::gmid(pb, 0);
    assert(Parser::after_unit(a).top_spec() == Parser::lv(a, d));
    assert(a.top_spec() == Parser::lv(a, d));
    assert(Parser::after_unit(a).nodes == a.nodes && Parser::after_unit(a).items == a.items);
    lemma_gs_level(a, d);
    lemma_lv_top(a);
    lemma_last_root(a);
    assert(r == pb + is);
    crate::subset::lemma_gws_split(a.nodes@, pb, is, 0, k, 1);
    crate::subset::lemma_gws_lt(a.nodes@, is, s1, k, 1);
    crate::subset::lemma_gws_end(a.nodes@, is, s1, k, 1);
    assert forall|j: int| 0 <= j < is.len() implies !(a.nodes@[(#[trigger] is[j]).spec_index() as int].kind is Concat) by {
        reveal(items_ok);
        assert(is[j] == a.items@[s + j]);
    }
    crate::subset::lemma_gws_pieces(a.nodes@, is, s1, k);
    reveal(nodes_opts);
    if n == s + 1 {
        assert(is =~= seq![a.items@.last()]);
        assert(is.drop_last() =~= Seq::<NodeId>::empty());
        crate::subset::lemma_gws_end(a.nodes@, is, s1, k, 1);
        assert(b0 == is[0]);
        assert(b0.spec_index() == k - 1);
        assert(items1 =~= a.items@.subrange(0, s));
        assert(nodes1 == a.nodes@);
        assert(crate::subset::gw(nodes1, b0.spec_index() as int, s1, 1));
        assert(is =~= Seq::<NodeId>::empty().push(b0));
        crate::subset::lemma_lts_push(a.nodes@, Seq::<NodeId>::empty(), b0, 0);
        assert(crate::subset::lts(a.nodes@, Seq::<NodeId>::empty(), 0) =~= Seq::<crate::subset::GTok>::empty());
        assert(is[0] == b0);
        assert(crate::subset::gt(nodes1, b0.spec_index() as int, 1) == crate::subset::lts(a.nodes@, is, 0));
        assert(nodes_opts(nodes1, p0.options));
        assert(ccaps(nodes1, b0.spec_index() as int, 1) == lccaps(a.nodes@, is, 0)) by {
            reveal(ccaps);
            crate::subset::lemma_gw_class(nodes1, b0.spec_index() as int, s1, 1);
            crate::subset::lemma_gcaps_class(nodes1, b0.spec_index() as int, s1, 1);
            lemma_lccaps_push(a.nodes@, Seq::<NodeId>::empty(), b0, 0);
            lemma_lccaps_empty(a.nodes@, 0);
            assert(ccaps(nodes1, b0.spec_index() as int, 1) == ccaps(nodes1, b0.spec_index() as int, 0));
            assert(lccaps(a.nodes@, is, 0) =~= Seq::<int>::empty() + ccaps(nodes1, b0.spec_index() as int, 0));
        }
    } else {
        let v = nodes1.last().kind->Concat_0@;
        assert(v == is);
        assert forall|e: int| 0 <= e < k implies #[trigger] nodes1[e] == a.nodes@[e] by {
            assert(nodes1[e] == nodes1.drop_last()[e]);
        }
        assert(nodes1[k] == nodes1.last());
        crate::subset::lemma_gws_frame(a.nodes@, nodes1, is, s1, k, 0);
        crate::subset::lemma_gts_lts(nodes1, is, k, 0);
        crate::subset::lemma_lts_frame(a.nodes@, nodes1, is, k, 0);
        assert(crate::subset::gw(nodes1, k, s1, 1));
        assert(crate::subset::gt(nodes1, k, 1) == crate::subset::lts(a.nodes@, is, 0));
        assert(ccaps(nodes1, k, 1) == lccaps(a.nodes@, is, 0)) by {
            reveal(ccaps);
            reveal(lccaps);
            crate::subset::lemma_gcapss_lcaps(nodes1, is, k, 0);
            crate::subset::lemma_lcaps_frame(a.nodes@, nodes1, is, k, 0);
            assert(crate::subset::gcaps(nodes1, k, 1) == crate::subset::lcaps(nodes1, is, 0));
        }
        assert(items1 == a.items@.subrange(0, s));
        assert forall|e: int| 0 <= e < nodes1.len() implies (#[trigger] nodes1[e]).options == p0.options by {
            if e < k {
                assert(nodes1[e] == a.nodes@[e]);
            }
        }
    }
}
/// What [`lemma_gbody`] gives: the body `body`, the last node of
/// `nodes1`, a body of those nodes of the innermost level's elements but
/// its `(?:`; the items and branches below the level's stay; the nodes
/// below `a`'s stay.
pub(crate) open spec fn body_post<'p, U: CodeUnit>(
    p0: Parser<'p, U>,
    a: Parser<'p, U>,
    nodes1: Seq<Node>,
    items1: Seq<NodeId>,
    branches1: Seq<NodeId>,
    body: NodeId,
) -> bool {
    let d = a.stack@.len() as int;
    let k = a.nodes@.len() as int;
    let pr = Parser::st_roots(a, d);
    let s0 = crate::subset::gmid(pr, 0);
    &&& items1 == a.items@.subrange(0, Parser::lv(a, d).items_start as int)
    &&& branches1 == a.branches@.subrange(0, Parser::lv(a, d).branches_start as int)
    &&& k <= nodes1.len()
    &&& forall|e: int| 0 <= e < k ==> #[trigger] nodes1[e] == a.nodes@[e]
    &&& body.spec_index() == nodes1.len() - 1
    &&& crate::subset::gw(nodes1, body.spec_index() as int, s0, 2)
    &&& (if d > 0 {
        seq![crate::subset::GTok::Open(Parser::lv(a, d).kind is Capture)]
    } else {
        Seq::empty()
    }) + crate::subset::gt(nodes1, body.spec_index() as int, 2) == Parser::lv_toks(a, d)
    &&& ccaps(nodes1, body.spec_index() as int, 2) == lccaps(a.nodes@, Parser::lv_brs(a, d), 1) + lccaps(
        a.nodes@,
        Parser::lv_items(a, d),
        0,
    )
    &&& crate::subset::gws(a.nodes@, pr, 0, s0, 1)
    &&& nodes_opts(nodes1, p0.options)
    &&& s0 <= k
}

/// What [`Parser::bodied`] makes of the innermost level of `a`
/// ([`body_post`]).
proof fn lemma_gbody<'p, U: CodeUnit>(
    p0: Parser<'p, U>,
    a: Parser<'p, U>,
    nodes1: Seq<Node>,
    items1: Seq<NodeId>,
    branches1: Seq<NodeId>,
    body: NodeId,
)
    requires
        Parser::gcore(p0, a),
        Parser::lv_items(a, a.stack@.len() as int).len() >= 1,
        Parser::bodied(Parser::after_unit(a), nodes1, items1, branches1, body) || Parser::bodied(a, nodes1, items1, branches1, body),
    ensures
        body_post(p0, a, nodes1, items1, branches1, body),
{
    let d = a.stack@.len() as int;
    assert(Parser::after_unit(a).top_spec() == Parser::lv(a, d));
    assert(a.top_spec() == Parser::lv(a, d));
    if a.branches@.len() <= Parser::lv(a, d).branches_start {
        lemma_gbody_one(p0, a, nodes1, items1, branches1, body);
    } else {
        lemma_gbody_alt(p0, a, nodes1, items1, branches1, body);
    }
}

/// [`lemma_gbody`] for a level with no finished branch: its one branch.
proof fn lemma_gbody_one<'p, U: CodeUnit>(
    p0: Parser<'p, U>,
    a: Parser<'p, U>,
    nodes1: Seq<Node>,
    items1: Seq<NodeId>,
    branches1: Seq<NodeId>,
    body: NodeId,
)
    requires
        Parser::gcore(p0, a),
        Parser::lv_items(a, a.stack@.len() as int).len() >= 1,
        a.branches@.len() <= Parser::lv(a, a.stack@.len() as int).branches_start,
        Parser::bodied(Parser::after_unit(a), nodes1, items1, branches1, body) || Parser::bodied(a, nodes1, items1, branches1, body),
    ensures
        body_post(p0, a, nodes1, items1, branches1, body),
{
    let d = a.stack@.len() as int;
    let pr = Parser::st_roots(a, d);
    let bs = Parser::lv_brs(a, d);
    let pb = pr + bs;
    let s1 = crate::subset::gmid(pb, 0);
    let bsd = Parser::lv(a, d).branches_start as int;
    let m = Parser::after_unit(a);
    assert(m.top_spec() == Parser::lv(a, d));
    assert(a.top_spec() == Parser::lv(a, d));
    assert(m.nodes == a.nodes && m.items == a.items && m.branches == a.branches && m.options == a.options);
    lemma_lv_top(a);
    assert(Parser::lv(a, d).branches_start <= Parser::lv_bend(a, d));
    lemma_gbranch(p0, a, nodes1, items1, body);
    assert(bs =~= Seq::<NodeId>::empty());
    assert(pb =~= pr);
    crate::subset::lemma_alt_up(nodes1, body.spec_index() as int, s1);
    assert(branches1 =~= a.branches@.subrange(0, bsd));
    assert(Parser::lv_head(a, d) =~= (if d > 0 {
        seq![crate::subset::GTok::Open(Parser::lv(a, d).kind is Capture)]
    } else {
        Seq::empty()
    }));
    crate::subset::lemma_gw_class(nodes1, body.spec_index() as int, s1, 1);
    lemma_ccaps_class(nodes1, body.spec_index() as int, s1);
    lemma_lccaps_empty(a.nodes@, 1);
    assert(ccaps(nodes1, body.spec_index() as int, 2) =~= lccaps(a.nodes@, bs, 1) + lccaps(a.nodes@, Parser::lv_items(a, d), 0));
}

/// [`lemma_gbody`] for a level with finished branches: an
/// `Alternation` of them and the current one.
// In a z3 instance of its own, as `lemma_gquant_core` (29% to 73% in the
// shared one with unrelated changes, #1168).
#[verifier::spinoff_prover]
proof fn lemma_gbody_alt<'p, U: CodeUnit>(
    p0: Parser<'p, U>,
    a: Parser<'p, U>,
    nodes1: Seq<Node>,
    items1: Seq<NodeId>,
    branches1: Seq<NodeId>,
    body: NodeId,
)
    requires
        Parser::gcore(p0, a),
        Parser::lv_items(a, a.stack@.len() as int).len() >= 1,
        a.branches@.len() > Parser::lv(a, a.stack@.len() as int).branches_start,
        Parser::bodied(Parser::after_unit(a), nodes1, items1, branches1, body) || Parser::bodied(a, nodes1, items1, branches1, body),
    ensures
        body_post(p0, a, nodes1, items1, branches1, body),
{
    let d = a.stack@.len() as int;
    let k = a.nodes@.len() as int;
    let pr = Parser::st_roots(a, d);
    let bs = Parser::lv_brs(a, d);
    let pb = pr + bs;
    let s0 = crate::subset::gmid(pr, 0);
    let s1 = crate::subset::gmid(pb, 0);
    let m = Parser::after_unit(a);
    assert(m.top_spec() == Parser::lv(a, d));
    assert(a.top_spec() == Parser::lv(a, d));
    assert(m.nodes == a.nodes && m.items == a.items && m.branches == a.branches && m.options == a.options);
    lemma_lv_top(a);
    assert(Parser::lv(a, d).branches_start <= Parser::lv_bend(a, d));
    let n1 = nodes1.drop_last();
    let v = nodes1.last().kind->Alternation_0@;
    let b0 = v.last();
    lemma_gbranch(p0, a, n1, items1, b0);
    crate::subset::lemma_gws_split(a.nodes@, pr, bs, 0, s1, 1);
    crate::subset::lemma_gws_end(a.nodes@, bs, s0, s1, 1);
    crate::subset::lemma_gws_lt(a.nodes@, bs, s0, s1, 1);
    assert(v.drop_last() == bs);
    let x = body.spec_index() as int;
    assert forall|e: int| 0 <= e < x implies #[trigger] nodes1[e] == n1[e] by {
        assert(nodes1[e] == nodes1.drop_last()[e]);
    }
    assert(nodes1[x] == nodes1.last());
    crate::subset::lemma_gw_frame(n1, nodes1, b0.spec_index() as int, s1, 1);
    crate::subset::lemma_gt_frame(n1, nodes1, b0.spec_index() as int, 1);
    crate::subset::lemma_gws_frame(a.nodes@, nodes1, bs, s0, s1, 1);
    assert(crate::subset::gws(nodes1, v, s0, x, 1));
    assert(crate::subset::gw(nodes1, x, s0, 2));
    assert(v.drop_last().push(b0) =~= v);
    assert forall|j: int| 0 <= j < v.len() implies (#[trigger] v[j]).spec_index() < x by {
        if j < v.len() - 1 {
            assert(v[j] == bs[j]);
        }
    }
    crate::subset::lemma_gts_lts(nodes1, v, x, 1);
    crate::subset::lemma_lts_push(nodes1, bs, b0, 1);
    crate::subset::lemma_lts_frame(a.nodes@, nodes1, bs, k, 1);
    assert forall|e: int| 0 <= e < k implies #[trigger] nodes1[e] == a.nodes@[e] by {
        assert(nodes1[e] == n1[e]);
    }
    lemma_opts_grow(n1, nodes1, p0.options);
    assert(items1 == a.items@.subrange(0, Parser::lv(a, d).items_start as int));
    assert(branches1 == a.branches@.subrange(0, Parser::lv(a, d).branches_start as int));
    assert(k <= nodes1.len());
    assert(body.spec_index() == nodes1.len() - 1);
    assert(crate::subset::gw(nodes1, body.spec_index() as int, s0, 2));
    assert((if d > 0 { seq![crate::subset::GTok::Open(Parser::lv(a, d).kind is Capture)] } else { Seq::empty() })
        + crate::subset::gt(nodes1, body.spec_index() as int, 2) == Parser::lv_toks(a, d));
    assert(crate::subset::gws(a.nodes@, pr, 0, s0, 1));
    assert(s0 <= k);
    // The body's capturing groups: the branches', then the current one's.
    assert forall|j: int| 0 <= j < bs.len() implies (#[trigger] bs[j]).spec_index() < k by {
        assert(v[j] == bs[j]);
    }
    lemma_alt_caps(a.nodes@, n1, nodes1, bs, b0, k);
}

/// The capturing groups of an `Alternation` of the branches `bs` and
/// then `b0`, the last node of `nodes1`, `n1` the nodes before it, the
/// branches below `k`, where `n1` is `nodes`: where they start, the
/// branches' as `nodes` has them, then `b0`'s as `n1` has them.
proof fn lemma_alt_caps(nodes: Seq<Node>, n1: Seq<Node>, nodes1: Seq<Node>, bs: Seq<NodeId>, b0: NodeId, k: int)
    requires
        nodes1.len() == n1.len() + 1,
        nodes1.drop_last() == n1,
        nodes1.last().kind matches NodeKind::Alternation(v) && v@ == bs.push(b0),
        b0.spec_index() < n1.len(),
        forall|j: int| 0 <= j < bs.len() ==> (#[trigger] bs[j]).spec_index() < k,
        0 <= k <= nodes.len(),
        k <= n1.len(),
        forall|e: int| 0 <= e < k ==> #[trigger] n1[e] == nodes[e],
    ensures
        ccaps(nodes1, n1.len() as int, 2) == lccaps(nodes, bs, 1) + ccaps(n1, b0.spec_index() as int, 1),
{
    reveal(ccaps);
    reveal(lccaps);
    let x = n1.len() as int;
    let bi = b0.spec_index() as int;
    let v = nodes1.last().kind->Alternation_0@;
    assert(nodes1[x] == nodes1.last());
    assert forall|e: int| 0 <= e < x implies #[trigger] nodes1[e] == n1[e] by {
        assert(nodes1[e] == nodes1.drop_last()[e]);
    }
    assert forall|e: int| 0 <= e < k implies #[trigger] nodes1[e] == nodes[e] by {
        assert(nodes1[e] == n1[e]);
    }
    assert forall|j: int| 0 <= j < v.len() implies (#[trigger] v[j]).spec_index() < x by {
        if j < bs.len() {
            assert(v[j] == bs[j]);
        }
    }
    crate::subset::lemma_gcapss_lcaps(nodes1, v, x, 1);
    crate::subset::lemma_lcaps_push(nodes1, bs, b0, 1);
    crate::subset::lemma_lcaps_frame(nodes, nodes1, bs, k, 1);
    assert forall|e: int| 0 <= e <= bi implies #[trigger] nodes1[e] == n1[e] by {}
    crate::subset::lemma_gcaps_frame(n1, nodes1, bi, 1);
    crate::subset::lemma_cstarts_frame(n1, nodes1, crate::subset::gcaps(n1, bi, 1), x);
    let cb = crate::subset::lcaps(nodes, bs, 1);
    crate::subset::lemma_cstarts_cat(nodes1, cb, crate::subset::gcaps(nodes1, bi, 1));
    assert(crate::subset::gcaps(nodes1, x, 2) == cb + crate::subset::gcaps(nodes1, bi, 1));
}

/// `b` is `a` with a level opened at the end of the stacks: the levels
/// below parse the same, the new one its `(?:`.
proof fn lemma_glevel_open<'p, U: CodeUnit>(a: Parser<'p, U>, b: Parser<'p, U>)
    requires
        lv_mono(a),
        b.stack@.len() == a.stack@.len() + 1,
        b.stack@.drop_last() == a.stack@,
        b.stack@.last().items_start == a.items@.len(),
        b.stack@.last().branches_start == a.branches@.len(),
        b.root == a.root,
        b.items == a.items,
        b.branches == a.branches,
        b.nodes == a.nodes,
    ensures
        lv_mono(b),
        Parser::st_roots(b, b.stack@.len() as int + 1) == Parser::st_roots(a, a.stack@.len() as int + 1),
        Parser::st_toks(b, b.stack@.len() as int + 1) == Parser::st_toks(a, a.stack@.len() as int + 1).push(
            crate::subset::GTok::Open(b.stack@.last().kind is Capture),
        ),
        Parser::st_caps(b, b.stack@.len() as int + 1) == Parser::st_caps(a, a.stack@.len() as int + 1) + Parser::lv_chead(
            b,
            b.stack@.len() as int,
        ),
        Parser::lv_items(b, b.stack@.len() as int).len() == 0,
{
    reveal(Parser::lv_items);
    reveal(Parser::lv_brs);
    reveal(Parser::lv_caps);
    let d = a.stack@.len() as int;
    assert forall|l: int| 0 <= l <= d implies Parser::lv(b, l) == Parser::lv(a, l) by {
        if l > 0 {
            assert(b.stack@[l - 1] == b.stack@.drop_last()[l - 1]);
        }
    }
    assert(Parser::lv(b, d + 1) == b.stack@.last());
    assert forall|l: int| 0 <= l <= d implies Parser::lv_iend(b, l) == Parser::lv_iend(a, l) && Parser::lv_bend(b, l)
        == Parser::lv_bend(a, l) by {}
    assert forall|l: int| 0 <= l <= d implies #[trigger] Parser::lv_items(b, l) == Parser::lv_items(a, l) && Parser::lv_brs(b, l)
        == Parser::lv_brs(a, l) && Parser::lv_toks(b, l) == Parser::lv_toks(a, l) && Parser::lv_caps(b, l) == Parser::lv_caps(a, l) by {}
    lemma_st_same(a, b, d + 1);
    assert(Parser::lv_items(b, d + 1) =~= Seq::<NodeId>::empty());
    assert(Parser::lv_brs(b, d + 1) =~= Seq::<NodeId>::empty());
    lemma_gs_level(b, d + 1);
    assert(Parser::st_roots(b, d + 2) =~= Parser::st_roots(a, d + 1));
    assert(Parser::st_toks(b, d + 2) =~= Parser::st_toks(a, d + 1).push(crate::subset::GTok::Open(b.stack@.last().kind is Capture)));
    lemma_lccaps_empty(b.nodes@, 0);
    lemma_lccaps_empty(b.nodes@, 1);
    assert(Parser::st_caps(b, d + 2) =~= Parser::st_caps(a, d + 1) + Parser::lv_chead(b, d + 1));
    assert forall|m: int| 0 <= m <= b.stack@.len() implies Parser::lv(b, m).items_start <= #[trigger] Parser::lv_iend(b, m) by {
        if m <= d {
            assert(Parser::lv(a, m).items_start <= Parser::lv_iend(a, m));
        }
    }
    assert forall|m: int| 0 <= m <= b.stack@.len() implies Parser::lv(b, m).branches_start <= #[trigger] Parser::lv_bend(b, m) by {
        if m <= d {
            assert(Parser::lv(a, m).branches_start <= Parser::lv_bend(a, m));
        }
    }
}

/// The levels below `n` of `b` parse what `a`'s do when each of them is
/// the same.
proof fn lemma_st_same<'p, U: CodeUnit>(a: Parser<'p, U>, b: Parser<'p, U>, n: int)
    requires
        forall|l: int| 0 <= l < n ==> #[trigger] Parser::lv_items(b, l) == Parser::lv_items(a, l) && Parser::lv_brs(b, l)
            == Parser::lv_brs(a, l) && Parser::lv_toks(b, l) == Parser::lv_toks(a, l) && Parser::lv_caps(b, l) == Parser::lv_caps(a, l),
    ensures
        Parser::st_roots(b, n) == Parser::st_roots(a, n),
        Parser::st_toks(b, n) == Parser::st_toks(a, n),
        Parser::st_caps(b, n) == Parser::st_caps(a, n),
    decreases n,
{
    if n > 0 {
        lemma_st_same(a, b, n - 1);
        assert(Parser::lv_items(b, n - 1) == Parser::lv_items(a, n - 1));
        lemma_gs_level(a, n - 1);
        lemma_gs_level(b, n - 1);
    } else {
        reveal(Parser::st_caps);
    }
}

/// A comment skipped before an element (phase 0) keeps
/// [`Parser::gstate`]: nothing is parsed, and the next element is the one
/// after it.
proof fn lemma_gcmt_step<'p, U: CodeUnit>(p0: Parser<'p, U>, a: Parser<'p, U>, b: Parser<'p, U>, i: int)
    requires
        a.inv(),
        Parser::gstate(p0, a, i, 0),
        crate::subset::cmt_at(a.pattern@, i),
        b == (Parser { pos: crate::subset::cmt_end(a.pattern@, i) as usize, ..a }),
        crate::subset::cmt_end(a.pattern@, i) <= a.pattern@.len(),
    ensures
        Parser::gstate(p0, b, crate::subset::cmt_end(a.pattern@, i), 0),
{
    let pat = a.pattern@;
    let c = p0.options.compile;
    let d = a.stack@.len() as int;
    let e = crate::subset::cmt_end(pat, i);
    assert(a.pos == i && b.pos == e && i < e);
    reveal(Parser::lv_items);
    reveal(Parser::lv_brs);
    reveal(Parser::lv_caps);
    assert forall|l: int| 0 <= l < d + 1 implies #[trigger] Parser::lv_items(b, l) == Parser::lv_items(a, l) && Parser::lv_brs(b, l)
        == Parser::lv_brs(a, l) && Parser::lv_toks(b, l) == Parser::lv_toks(a, l) && Parser::lv_caps(b, l) == Parser::lv_caps(a, l) by {
        assert(Parser::lv(b, l) == Parser::lv(a, l));
    }
    lemma_st_same(a, b, d + 1);
    lemma_caps_same(a, b);
    reveal(Parser::counted);
    assert(lv_mono(b)) by {
        assert forall|m: int| 0 <= m <= b.stack@.len() implies Parser::lv(b, m).items_start <= #[trigger] Parser::lv_iend(b, m)
            by {
            assert(Parser::lv_iend(b, m) == Parser::lv_iend(a, m));
        }
        assert forall|m: int| 0 <= m <= b.stack@.len() implies Parser::lv(b, m).branches_start <= #[trigger] Parser::lv_bend(
            b,
            m,
        ) by {
            assert(Parser::lv_bend(b, m) == Parser::lv_bend(a, m));
        }
    }
    assert(Parser::gcore(p0, b));
    assert(!crate::subset::open_at(pat, i) && !crate::subset::cap_at(pat, i) && !crate::subset::bar_at(pat, i)
        && !crate::subset::close_at(pat, i));
    assert(crate::subset::pat_gtoks(pat, i, c) == crate::subset::pat_gtoks(pat, e, c));
    assert(Parser::lv_items(b, d) == Parser::lv_items(a, d));
}

/// `(?:` parsed before an element (phase 0) keeps [`Parser::gstate`]: a
/// level opens, its first alternative next.
proof fn lemma_gopen_step<'p, U: CodeUnit>(p0: Parser<'p, U>, a: Parser<'p, U>, b: Parser<'p, U>, i: int)
    requires
        gbase_ok(p0),
        a.inv(),
        Parser::gstate(p0, a, i, 0),
        crate::subset::open_at(a.pattern@, i),
        Parser::stepped_open(a, b),
    ensures
        Parser::gstate(p0, b, i + 3, 0),
{
    let pat = a.pattern@;
    let c = p0.options.compile;
    let d = a.stack@.len() as int;
    assert(b.stack@.drop_last() =~= a.stack@);
    lemma_glevel_open(a, b);
    lemma_gkinds(p0.options);
    assert(lv_frames(b.stack@, p0.options)) by {
        assert forall|l: int| 0 <= l < b.stack@.len() implies {
            &&& gkind((#[trigger] b.stack@[l]).kind, p0.options)
            &&& b.stack@[l].saved_options == p0.options
            &&& b.stack@[l].reset is None
            &&& b.stack@[l].quantifiable
        } by {
            if l < d {
                assert(b.stack@[l] == a.stack@[l]);
            }
        }
    }
    assert(crate::subset::pat_gtoks(pat, i, c) == seq![crate::subset::GTok::Open(false)] + crate::subset::pat_gtoks(pat, i + 3, c));
    assert(Parser::st_toks(b, d + 2) + crate::subset::pat_gtoks(pat, i + 3, c) =~= Parser::st_toks(a, d + 1)
        + crate::subset::pat_gtoks(pat, i, c));
    assert(Parser::lv_cs(b) =~= Parser::lv_cs(a).push(false));
    assert(Parser::st_caps(b, d + 2) =~= Parser::st_caps(a, d + 1));
    lemma_caps_same(a, b);
    lemma_counted(a, b, crate::subset::GTok::Open(false));
}

/// `(` that opens a capturing group, parsed before an element (phase 0),
/// keeps [`Parser::gstate`]: a level opens, its first alternative next,
/// one more group counted, and it starts at the `(`, after every group
/// before it.
proof fn lemma_gcap_step<'p, U: CodeUnit>(p0: Parser<'p, U>, a: Parser<'p, U>, b: Parser<'p, U>, i: int)
    requires
        gbase_ok(p0),
        a.inv(),
        Parser::gstate(p0, a, i, 0),
        crate::subset::cap_at(a.pattern@, i),
        Parser::stepped_cap(a, b),
    ensures
        Parser::gstate(p0, b, i + 1, 0),
{
    let pat = a.pattern@;
    let c = p0.options.compile;
    let d = a.stack@.len() as int;
    let ta = Parser::st_toks(a, d + 1);
    assert(b.stack@.drop_last() =~= a.stack@);
    lemma_glevel_open(a, b);
    assert(crate::subset::pat_gtoks(pat, i, c) == seq![crate::subset::GTok::Open(true)] + crate::subset::pat_gtoks(pat, i + 1, c));
    assert(Parser::st_toks(b, d + 2) + crate::subset::pat_gtoks(pat, i + 1, c) =~= ta + crate::subset::pat_gtoks(pat, i, c));
    assert(Parser::lv_cs(b) =~= Parser::lv_cs(a).push(true));
    // Under NO_AUTO_CAPTURE no `(` captures, and none does beyond the
    // count's room: the pattern's capturing `(`s are at least those
    // parsed and this one.
    crate::subset::lemma_ncap_cat(ta, crate::subset::pat_gtoks(pat, i, c));
    crate::subset::lemma_ncap_cat(seq![crate::subset::GTok::Open(true)], crate::subset::pat_gtoks(pat, i + 1, c));
    crate::subset::lemma_ncap_one(crate::subset::GTok::Open(true));
    assert(p0.options.compile & opt::NO_AUTO_CAPTURE == 0);
    lemma_gkinds(p0.options);
    assert(lv_frames(b.stack@, p0.options)) by {
        assert forall|l: int| 0 <= l < b.stack@.len() implies {
            &&& gkind((#[trigger] b.stack@[l]).kind, p0.options)
            &&& b.stack@[l].saved_options == p0.options
            &&& b.stack@[l].reset is None
            &&& b.stack@[l].quantifiable
        } by {
            if l < d {
                assert(b.stack@[l] == a.stack@[l]);
            }
        }
    }
    reveal(Parser::counted);
    lemma_counted(a, b, crate::subset::GTok::Open(true));
    // Where the group starts: the `(`, after every group parsed before it.
    reveal(Parser::caps_ok);
    let sa = Parser::st_caps(a, d + 1);
    assert(!crate::subset::open_at(pat, i));
    assert(Parser::lv_chead(b, d + 1) == seq![i]);
    crate::subset::lemma_sincr_cat(sa, seq![i]);
    assert(b.seq_ready_q());
    assert(Parser::gcore(p0, b));
}

/// `b` is `a` with the innermost level's current branch made the branch
/// `b0`, joining its branches; the nodes the same below `k`, which the
/// subtrees of `a` are below.
#[verifier::spinoff_prover]
proof fn lemma_glevel_bar<'p, U: CodeUnit>(a: Parser<'p, U>, b: Parser<'p, U>, b0: NodeId, k: int)
    requires
        lv_mono(a),
        forall|j: int|
            0 <= j < Parser::st_roots(a, a.stack@.len() as int + 1).len() ==> (#[trigger] Parser::st_roots(
                a,
                a.stack@.len() as int + 1,
            )[j]).spec_index() < k,
        b.stack@.len() == a.stack@.len(),
        forall|l: int| #![trigger Parser::lv(b, l)] 0 <= l <= a.stack@.len() ==> Parser::lv(b, l).items_start == Parser::lv(a, l).items_start
            && Parser::lv(b, l).branches_start == Parser::lv(a, l).branches_start && Parser::lv(b, l).kind == Parser::lv(a, l).kind
            && Parser::lv(b, l).start == Parser::lv(a, l).start,
        b.items@ == a.items@.subrange(0, Parser::lv(a, a.stack@.len() as int).items_start as int),
        b.branches@ == a.branches@.push(b0),
        0 <= k <= a.nodes@.len(),
        k <= b.nodes@.len(),
        forall|e: int| 0 <= e < k ==> #[trigger] b.nodes@[e] == a.nodes@[e],
    ensures
        lv_mono(b),
        Parser::lv_items(b, a.stack@.len() as int).len() == 0,
        Parser::st_roots(b, a.stack@.len() as int + 1) == (Parser::st_roots(a, a.stack@.len() as int) + Parser::lv_brs(
            a,
            a.stack@.len() as int,
        )).push(b0),
        Parser::st_toks(b, a.stack@.len() as int + 1) == Parser::st_toks(a, a.stack@.len() as int) + Parser::lv_head(
            a,
            a.stack@.len() as int,
        ) + crate::subset::gt(b.nodes@, b0.spec_index() as int, 1) + seq![crate::subset::GTok::Bar],
        Parser::st_caps(b, a.stack@.len() as int) == Parser::st_caps(a, a.stack@.len() as int),
        Parser::lv_brs(b, a.stack@.len() as int) == Parser::lv_brs(a, a.stack@.len() as int).push(b0),
{
    let d = a.stack@.len() as int;
    let r = Parser::st_roots(a, d + 1);
    let pr = Parser::st_roots(a, d);
    let bs = Parser::lv_brs(a, d);
    lemma_gbar_below(a, b, b0, k);
    lemma_gs_level(a, d);
    lemma_gs_level(b, d);
    lemma_lv_top(a);
    lemma_lv_top(b);
    assert(Parser::lv(a, d).items_start <= Parser::lv_iend(a, d));
    assert(Parser::lv(a, d).branches_start <= Parser::lv_bend(a, d));
    assert(Parser::lv(b, d).items_start == Parser::lv(a, d).items_start);
    assert(Parser::lv(b, d).branches_start == Parser::lv(a, d).branches_start);
    assert(Parser::lv_items(b, d) =~= Seq::<NodeId>::empty());
    assert(Parser::lv_brs(b, d) =~= bs.push(b0));
    assert forall|j: int| 0 <= j < bs.len() implies (#[trigger] bs[j]).spec_index() < k by {
        assert(r[pr.len() + j] == bs[j]);
    }
    crate::subset::lemma_lts_frame(a.nodes@, b.nodes@, bs, k, 1);
    crate::subset::lemma_lts_push(b.nodes@, bs, b0, 1);
    assert(Parser::lv_toks(b, d) =~= Parser::lv_head(a, d) + crate::subset::gt(b.nodes@, b0.spec_index() as int, 1) + seq![
        crate::subset::GTok::Bar,
    ]);
    assert(Parser::st_toks(b, d + 1) =~= Parser::st_toks(a, d) + Parser::lv_head(a, d) + crate::subset::gt(
        b.nodes@,
        b0.spec_index() as int,
        1,
    ) + seq![crate::subset::GTok::Bar]);
    assert(Parser::st_roots(b, d + 1) =~= (pr + bs).push(b0));
    lemma_mono_starts(a, b);
}

/// The levels below the innermost one of `b` hold what they hold in `a`
/// when `b` is `a` with that level's current branch joined to its
/// branches ([`lemma_glevel_bar`]'s setting): the same elements, roots
/// and captures.
#[verifier::spinoff_prover]
proof fn lemma_gbar_below<'p, U: CodeUnit>(a: Parser<'p, U>, b: Parser<'p, U>, b0: NodeId, k: int)
    requires
        lv_mono(a),
        forall|j: int|
            0 <= j < Parser::st_roots(a, a.stack@.len() as int + 1).len() ==> (#[trigger] Parser::st_roots(
                a,
                a.stack@.len() as int + 1,
            )[j]).spec_index() < k,
        b.stack@.len() == a.stack@.len(),
        forall|l: int| #![trigger Parser::lv(b, l)] 0 <= l <= a.stack@.len() ==> Parser::lv(b, l).items_start == Parser::lv(a, l).items_start
            && Parser::lv(b, l).branches_start == Parser::lv(a, l).branches_start && Parser::lv(b, l).kind == Parser::lv(a, l).kind
            && Parser::lv(b, l).start == Parser::lv(a, l).start,
        b.items@ == a.items@.subrange(0, Parser::lv(a, a.stack@.len() as int).items_start as int),
        b.branches@ == a.branches@.push(b0),
        0 <= k <= a.nodes@.len(),
        k <= b.nodes@.len(),
        forall|e: int| 0 <= e < k ==> #[trigger] b.nodes@[e] == a.nodes@[e],
    ensures
        Parser::st_toks(b, a.stack@.len() as int) == Parser::st_toks(a, a.stack@.len() as int),
        Parser::st_roots(b, a.stack@.len() as int) == Parser::st_roots(a, a.stack@.len() as int),
        Parser::st_caps(b, a.stack@.len() as int) == Parser::st_caps(a, a.stack@.len() as int),
{
    let d = a.stack@.len() as int;
    let r = Parser::st_roots(a, d + 1);
    let pr = Parser::st_roots(a, d);
    let s = Parser::lv(a, d).items_start as int;
    lemma_gs_level(a, d);
    lemma_lv_top(a);
    assert(Parser::lv(a, d).items_start <= Parser::lv_iend(a, d));
    assert(Parser::lv(a, d).branches_start <= Parser::lv_bend(a, d));
    assert forall|l: int|
        #![trigger Parser::lv(a, l)]
        0 <= l < d implies {
            &&& Parser::lv(b, l).items_start == Parser::lv(a, l).items_start
            &&& Parser::lv(b, l).branches_start == Parser::lv(a, l).branches_start
            &&& Parser::lv(b, l).kind == Parser::lv(a, l).kind
            &&& Parser::lv(b, l).start == Parser::lv(a, l).start
            &&& Parser::lv_iend(b, l) == Parser::lv_iend(a, l)
            &&& Parser::lv_bend(b, l) == Parser::lv_bend(a, l)
            &&& Parser::lv(a, l).items_start <= Parser::lv_iend(a, l) <= s
            &&& Parser::lv(a, l).branches_start <= Parser::lv_bend(a, l) <= Parser::lv(a, d).branches_start
        } by {
        assert(Parser::lv(a, l).items_start <= Parser::lv_iend(a, l));
        assert(Parser::lv(a, l).branches_start <= Parser::lv_bend(a, l));
        assert(Parser::lv(b, l + 1).items_start == Parser::lv(a, l + 1).items_start);
        assert(Parser::lv(b, l + 1).branches_start == Parser::lv(a, l + 1).branches_start);
        lemma_lv_ends(a, l, d);
    }
    assert forall|j: int| 0 <= j < s implies #[trigger] b.items@[j] == a.items@[j] by {}
    assert forall|j: int| 0 <= j < a.branches@.len() implies #[trigger] b.branches@[j] == a.branches@[j] by {}
    assert forall|j: int| 0 <= j < pr.len() implies (#[trigger] pr[j]).spec_index() < k by {
        assert(r[j] == pr[j]);
    }
    lemma_gs_prefix(a, b, d, s, Parser::lv(a, d).branches_start as int, k);
}

/// `b`'s levels start where `a`'s do, and its innermost one's current
/// branch and branches end no sooner than they start: its levels are in
/// order on the stacks as `a`'s are.
proof fn lemma_mono_starts<'p, U: CodeUnit>(a: Parser<'p, U>, b: Parser<'p, U>)
    requires
        lv_mono(a),
        b.stack@.len() == a.stack@.len(),
        forall|l: int| #![trigger Parser::lv(b, l)] 0 <= l <= a.stack@.len() ==> Parser::lv(b, l).items_start == Parser::lv(a, l).items_start
            && Parser::lv(b, l).branches_start == Parser::lv(a, l).branches_start,
        Parser::lv(a, a.stack@.len() as int).items_start <= b.items@.len(),
        Parser::lv(a, a.stack@.len() as int).branches_start <= b.branches@.len(),
    ensures
        lv_mono(b),
{
    let d = a.stack@.len() as int;
    assert forall|m: int| 0 <= m <= b.stack@.len() implies Parser::lv(b, m).items_start <= #[trigger] Parser::lv_iend(b, m) by {
        assert(Parser::lv(a, m).items_start <= Parser::lv_iend(a, m));
        assert(Parser::lv(b, m).items_start == Parser::lv(a, m).items_start);
        if m < d {
            assert(Parser::lv(b, m + 1).items_start == Parser::lv(a, m + 1).items_start);
        }
    }
    assert forall|m: int| 0 <= m <= b.stack@.len() implies Parser::lv(b, m).branches_start <= #[trigger] Parser::lv_bend(b, m) by {
        assert(Parser::lv(a, m).branches_start <= Parser::lv_bend(a, m));
        assert(Parser::lv(b, m).branches_start == Parser::lv(a, m).branches_start);
        if m < d {
            assert(Parser::lv(b, m + 1).branches_start == Parser::lv(a, m + 1).branches_start);
        }
    }
}

/// What a pattern of alternatives and groups and its elements are at a
/// `|`: it ends an alternative of one piece or more, and the next one
/// starts just after it.
proof fn lemma_gbar_from<U: CodeUnit>(p: Seq<U>, i: int, cs: Seq<bool>, fresh: bool, lim: int, c: u32)
    requires
        crate::subset::gfrom(p, i, cs, fresh, lim),
        crate::subset::bar_at(p, i),
    ensures
        !fresh,
        crate::subset::gfrom(p, i + 1, cs, true, lim),
        crate::subset::pat_gtoks(p, i, c) == seq![crate::subset::GTok::Bar] + crate::subset::pat_gtoks(p, i + 1, c),
{
}

/// `|` parsed after a piece (phase 0) keeps [`Parser::gstate`]: the
/// current branch joins the level's branches, the next alternative next.
#[verifier::spinoff_prover]
proof fn lemma_gbar_step<'p, U: CodeUnit>(p0: Parser<'p, U>, a: Parser<'p, U>, b: Parser<'p, U>, i: int)
    requires
        gbase_ok(p0),
        a.inv(),
        Parser::gstate(p0, a, i, 0),
        crate::subset::bar_at(a.pattern@, i),
        Parser::barred(Parser::after_unit(a), b),
    ensures
        Parser::gstate(p0, b, i + 1, 0),
{
    hide(crate::subset::gt);
    hide(crate::subset::gfrom);
    hide(crate::subset::pat_gtoks);
    hide(crate::subset::gcap_fit);
    hide(crate::subset::gw);
    let pat = a.pattern@;
    let c = p0.options.compile;
    let d = a.stack@.len() as int;
    lemma_gbar_from(pat, i, Parser::lv_cs(a), Parser::lv_items(a, d).len() == 0, a.opts.parens_nest_limit as int, c);
    lemma_gbar_core(p0, a, b, i);
    assert(Parser::st_toks(b, d + 1) + crate::subset::pat_gtoks(pat, i + 1, c) =~= Parser::st_toks(a, d + 1)
        + crate::subset::pat_gtoks(pat, i, c));
}

/// What `|` parsed after a piece (phase 0) keeps of [`Parser::gstate`]:
/// the current branch joins the level's branches, its elements the
/// level's with `Bar` after them, and a new branch begins.
#[verifier::spinoff_prover]
proof fn lemma_gbar_core<'p, U: CodeUnit>(p0: Parser<'p, U>, a: Parser<'p, U>, b: Parser<'p, U>, i: int)
    requires
        gbase_ok(p0),
        a.inv(),
        Parser::gstate(p0, a, i, 0),
        crate::subset::bar_at(a.pattern@, i),
        Parser::lv_items(a, a.stack@.len() as int).len() >= 1,
        Parser::barred(Parser::after_unit(a), b),
    ensures
        Parser::gcore(p0, b),
        Parser::counted(b),
        Parser::caps_ok(b),
        b.pos == i + 1,
        b.stack@.len() == a.stack@.len(),
        Parser::lv_cs(b) == Parser::lv_cs(a),
        Parser::lv_items(b, b.stack@.len() as int).len() == 0,
        Parser::st_toks(b, b.stack@.len() as int + 1) == Parser::st_toks(a, a.stack@.len() as int + 1).push(crate::subset::GTok::Bar),
{
    hide(crate::subset::gt);
    hide(crate::subset::gfrom);
    hide(crate::subset::pat_gtoks);
    hide(crate::subset::gcap_fit);
    hide(crate::subset::gw);
    let pat = a.pattern@;
    let c = p0.options.compile;
    let d = a.stack@.len() as int;
    let k = a.nodes@.len() as int;
    let pr = Parser::st_roots(a, d);
    let bs = Parser::lv_brs(a, d);
    let is = Parser::lv_items(a, d);
    let pb = pr + bs;
    let s1 = crate::subset::gmid(pb, 0);
    let s = Parser::lv(a, d).items_start as int;
    let b0 = b.branches@.last();
    let m = Parser::after_unit(a);
    lemma_gbranch(p0, a, b.nodes@, b.items@, b0);
    let r = Parser::st_roots(a, d + 1);
    crate::subset::lemma_gws_lt(a.nodes@, r, 0, k, 1);
    assert forall|l: int| #![trigger Parser::lv(b, l)] 0 <= l <= a.stack@.len() implies Parser::lv(b, l).items_start == Parser::lv(a, l).items_start
        && Parser::lv(b, l).branches_start == Parser::lv(a, l).branches_start && Parser::lv(b, l).kind == Parser::lv(a, l).kind
        && Parser::lv(b, l).start == Parser::lv(a, l).start by {
        if l > 0 {
            assert(Parser::<'p, U>::same_frame(b.stack@[l - 1], a.stack@[l - 1]));
        } else {
            assert(Parser::<'p, U>::same_frame(b.root, a.root));
        }
    }
    assert(b.branches@ =~= a.branches@.push(b0));
    lemma_glevel_bar(a, b, b0, k);
    lemma_gs_level(a, d);
    assert(Parser::st_toks(b, d + 1) == Parser::st_toks(a, d + 1).push(crate::subset::GTok::Bar)) by {
        assert(Parser::st_toks(b, d + 1) =~= Parser::st_toks(a, d + 1).push(crate::subset::GTok::Bar));
    }
    crate::subset::lemma_gws_end(a.nodes@, pb, 0, s1, 1);
    crate::subset::lemma_gws_frame(a.nodes@, b.nodes@, pb, 0, s1, 1);
    assert(pb.push(b0).drop_last() =~= pb);
    assert(crate::subset::gws(b.nodes@, pb.push(b0), 0, b.nodes@.len() as int, 1)) by {
        reveal_with_fuel(crate::subset::gw, 1);
    }
    assert forall|e: int| 0 <= e < k implies (#[trigger] b.nodes@[e]).kind is Concat == a.nodes@[e].kind is Concat by {}
    lemma_items_grow(a.nodes@, a.items@, b.nodes@, b.items@, s);
    assert forall|j: int| 0 <= j < a.branches@.len() implies #[trigger] b.branches@[j] == a.branches@[j] by {}
    lemma_ids_grow(a.branches@, k, b.branches@, b.nodes@.len() as int, a.branches@.len() as int);
    assert(lv_frames(b.stack@, p0.options)) by {
        assert forall|l: int| 0 <= l < b.stack@.len() implies {
            &&& gkind((#[trigger] b.stack@[l]).kind, p0.options)
            &&& b.stack@[l].saved_options == p0.options
            &&& b.stack@[l].reset is None
            &&& b.stack@[l].quantifiable
        } by {
            assert(Parser::<'p, U>::same_frame(b.stack@[l], a.stack@[l]));
        }
    }
    // The capturing groups: the branch's are its items'.
    assert forall|j: int| 0 <= j < bs.len() implies (#[trigger] bs[j]).spec_index() < k by {
        assert(r[pr.len() + j] == bs[j]);
    }
    lemma_gbar_caps(a, b, b0, k);
    lemma_counted(a, b, crate::subset::GTok::Bar);
    assert(Parser::<'p, U>::same_frame(b.root, a.root));
    assert(b.pos == i + 1);
    assert(b.seq_ready_q());
    assert(Parser::glv_ok(b, p0.options));
    assert(nodes_opts(b.nodes@, p0.options));
    assert(Parser::gcore(p0, b));
    assert(Parser::lv_cs(b) =~= Parser::lv_cs(a)) by {
        assert forall|l: int| 0 <= l < d implies #[trigger] b.stack@[l].kind == a.stack@[l].kind by {
            assert(Parser::<'p, U>::same_frame(b.stack@[l], a.stack@[l]));
        }
    }
}

/// The subtrees of the levels below `n` are below `k`: so are those of
/// the levels below `n - 1`, and level `n - 1`'s branches and items.
proof fn lemma_roots_split<'p, U: CodeUnit>(a: Parser<'p, U>, n: int, k: int)
    requires
        n >= 1,
        forall|j: int| 0 <= j < Parser::st_roots(a, n).len() ==> (#[trigger] Parser::st_roots(a, n)[j]).spec_index() < k,
    ensures
        forall|j: int| 0 <= j < Parser::st_roots(a, n - 1).len() ==> (#[trigger] Parser::st_roots(a, n - 1)[j]).spec_index() < k,
        forall|j: int| 0 <= j < Parser::lv_brs(a, n - 1).len() ==> (#[trigger] Parser::lv_brs(a, n - 1)[j]).spec_index() < k,
        forall|j: int| 0 <= j < Parser::lv_items(a, n - 1).len() ==> (#[trigger] Parser::lv_items(a, n - 1)[j]).spec_index() < k,
{
    let r = Parser::st_roots(a, n);
    let pr = Parser::st_roots(a, n - 1);
    let bs = Parser::lv_brs(a, n - 1);
    let is = Parser::lv_items(a, n - 1);
    lemma_gs_level(a, n - 1);
    assert forall|j: int| 0 <= j < pr.len() implies (#[trigger] pr[j]).spec_index() < k by {
        assert(r[j] == pr[j]);
    }
    assert forall|j: int| 0 <= j < bs.len() implies (#[trigger] bs[j]).spec_index() < k by {
        assert(r[pr.len() + j] == bs[j]);
    }
    assert forall|j: int| 0 <= j < is.len() implies (#[trigger] is[j]).spec_index() < k by {
        assert(r[pr.len() + bs.len() + j] == is[j]);
    }
}

/// `b` is `a` with its innermost group's frame popped: the levels below
/// it are the same, in order on the stacks as `a`'s, up to the ends
/// given.
proof fn lemma_levels_pop<'p, U: CodeUnit>(a: Parser<'p, U>, b: Parser<'p, U>)
    requires
        lv_mono(a),
        a.stack@.len() >= 1,
        b.stack@ == a.stack@.drop_last(),
        b.root == a.root,
        Parser::lv(a, a.stack@.len() - 1).items_start <= b.items@.len(),
        Parser::lv(a, a.stack@.len() - 1).branches_start <= b.branches@.len(),
    ensures
        lv_mono(b),
        Parser::lv(b, b.stack@.len() as int) == Parser::lv(a, b.stack@.len() as int),
        Parser::lv_iend(a, b.stack@.len() as int) == Parser::lv(a, a.stack@.len() as int).items_start,
        Parser::lv_bend(a, b.stack@.len() as int) == Parser::lv(a, a.stack@.len() as int).branches_start,
        forall|l: int|
            #![trigger Parser::lv(a, l)]
            0 <= l < b.stack@.len() ==> {
                &&& Parser::lv(b, l).items_start == Parser::lv(a, l).items_start
                &&& Parser::lv(b, l).branches_start == Parser::lv(a, l).branches_start
                &&& Parser::lv(b, l).kind == Parser::lv(a, l).kind
                &&& Parser::lv(b, l).start == Parser::lv(a, l).start
                &&& Parser::lv_iend(b, l) == Parser::lv_iend(a, l)
                &&& Parser::lv_bend(b, l) == Parser::lv_bend(a, l)
                &&& Parser::lv(a, l).items_start <= Parser::lv_iend(a, l) <= Parser::lv(a, b.stack@.len() as int).items_start
                &&& Parser::lv(a, l).branches_start <= Parser::lv_bend(a, l) <= Parser::lv(a, b.stack@.len() as int).branches_start
            },
{
    let d = a.stack@.len() as int;
    assert forall|l: int| 0 <= l <= d - 1 implies #[trigger] Parser::lv(b, l) == Parser::lv(a, l) by {
        if l > 0 {
            assert(b.stack@[l - 1] == a.stack@[l - 1]);
        }
    }
    assert forall|l: int|
        #![trigger Parser::lv(a, l)]
        0 <= l < d - 1 implies {
            &&& Parser::lv(b, l).items_start == Parser::lv(a, l).items_start
            &&& Parser::lv(b, l).branches_start == Parser::lv(a, l).branches_start
            &&& Parser::lv(b, l).kind == Parser::lv(a, l).kind
            &&& Parser::lv(b, l).start == Parser::lv(a, l).start
            &&& Parser::lv_iend(b, l) == Parser::lv_iend(a, l)
            &&& Parser::lv_bend(b, l) == Parser::lv_bend(a, l)
            &&& Parser::lv(a, l).items_start <= Parser::lv_iend(a, l) <= Parser::lv(a, d - 1).items_start
            &&& Parser::lv(a, l).branches_start <= Parser::lv_bend(a, l) <= Parser::lv(a, d - 1).branches_start
        } by {
        assert(Parser::lv(b, l) == Parser::lv(a, l));
        assert(Parser::lv(b, l + 1) == Parser::lv(a, l + 1));
        assert(Parser::lv(a, l).items_start <= Parser::lv_iend(a, l));
        assert(Parser::lv(a, l).branches_start <= Parser::lv_bend(a, l));
        lemma_lv_ends(a, l, d - 1);
    }
    assert forall|m: int| 0 <= m <= b.stack@.len() implies Parser::lv(b, m).items_start <= #[trigger] Parser::lv_iend(b, m) by {
        assert(Parser::lv(b, m) == Parser::lv(a, m));
        assert(Parser::lv(a, m).items_start <= Parser::lv_iend(a, m));
        if m < d - 1 {
            assert(Parser::lv(b, m + 1) == Parser::lv(a, m + 1));
        }
    }
    assert forall|m: int| 0 <= m <= b.stack@.len() implies Parser::lv(b, m).branches_start <= #[trigger] Parser::lv_bend(b, m) by {
        assert(Parser::lv(b, m) == Parser::lv(a, m));
        assert(Parser::lv(a, m).branches_start <= Parser::lv_bend(a, m));
        if m < d - 1 {
            assert(Parser::lv(b, m + 1) == Parser::lv(a, m + 1));
        }
    }
}

/// `b` is `a` with the innermost level, not the whole pattern's, closed
/// into the group `gid`, the next item of the level around it; the nodes
/// the same below `k`, which the subtrees of `a` are below.
proof fn lemma_glevel_close<'p, U: CodeUnit>(a: Parser<'p, U>, b: Parser<'p, U>, gid: NodeId, k: int)
    requires
        lv_mono(a),
        a.stack@.len() >= 1,
        forall|j: int|
            0 <= j < Parser::st_roots(a, a.stack@.len() as int + 1).len() ==> (#[trigger] Parser::st_roots(
                a,
                a.stack@.len() as int + 1,
            )[j]).spec_index() < k,
        b.stack@ == a.stack@.drop_last(),
        b.root == a.root,
        b.items@ == a.items@.subrange(0, Parser::lv(a, a.stack@.len() as int).items_start as int).push(gid),
        b.branches@ == a.branches@.subrange(0, Parser::lv(a, a.stack@.len() as int).branches_start as int),
        0 <= k <= a.nodes@.len(),
        k <= b.nodes@.len(),
        forall|e: int| 0 <= e < k ==> #[trigger] b.nodes@[e] == a.nodes@[e],
    ensures
        lv_mono(b),
        Parser::lv_items(b, b.stack@.len() as int).len() >= 1,
        Parser::st_roots(b, a.stack@.len() as int) == Parser::st_roots(a, a.stack@.len() as int).push(gid),
        Parser::st_toks(b, a.stack@.len() as int) == Parser::st_toks(a, a.stack@.len() as int) + crate::subset::gt(
            b.nodes@,
            gid.spec_index() as int,
            0,
        ),
        Parser::st_caps(b, a.stack@.len() as int) == Parser::st_caps(a, a.stack@.len() as int) + ccaps(
            b.nodes@,
            gid.spec_index() as int,
            0,
        ),
{
    let d = a.stack@.len() as int;
    let s = Parser::lv(a, d).items_start as int;
    let ib = Parser::lv(a, d - 1).items_start as int;
    let bb = Parser::lv(a, d - 1).branches_start as int;
    assert(Parser::lv(a, d).items_start <= Parser::lv_iend(a, d));
    assert(Parser::lv(a, d).branches_start <= Parser::lv_bend(a, d));
    assert(Parser::lv(a, d - 1).items_start <= Parser::lv_iend(a, d - 1));
    assert(Parser::lv(a, d - 1).branches_start <= Parser::lv_bend(a, d - 1));
    lemma_levels_pop(a, b);
    lemma_roots_split(a, d + 1, k);
    lemma_roots_split(a, d, k);
    assert forall|j: int| 0 <= j < s implies #[trigger] b.items@[j] == a.items@[j] by {}
    assert forall|j: int| 0 <= j < b.branches@.len() implies #[trigger] b.branches@[j] == a.branches@[j] by {}
    lemma_gs_prefix(a, b, d - 1, ib, bb, k);
    lemma_glevel_close_top(a, b, gid, k);
}

/// The level around the group [`lemma_glevel_close`] closes: its
/// branches as they were, its current branch with the group at its end.
#[verifier::spinoff_prover]
proof fn lemma_glevel_close_top<'p, U: CodeUnit>(a: Parser<'p, U>, b: Parser<'p, U>, gid: NodeId, k: int)
    requires
        lv_mono(a),
        a.stack@.len() >= 1,
        forall|j: int| 0 <= j < Parser::lv_brs(a, a.stack@.len() - 1).len() ==> (#[trigger] Parser::lv_brs(a, a.stack@.len() - 1)[j]).spec_index() < k,
        forall|j: int| 0 <= j < Parser::lv_items(a, a.stack@.len() - 1).len() ==> (#[trigger] Parser::lv_items(a, a.stack@.len() - 1)[j]).spec_index() < k,
        b.stack@ == a.stack@.drop_last(),
        Parser::lv(b, b.stack@.len() as int) == Parser::lv(a, b.stack@.len() as int),
        Parser::lv_iend(a, b.stack@.len() as int) == Parser::lv(a, a.stack@.len() as int).items_start,
        Parser::lv_bend(a, b.stack@.len() as int) == Parser::lv(a, a.stack@.len() as int).branches_start,
        Parser::lv(a, a.stack@.len() - 1).items_start <= Parser::lv_iend(a, a.stack@.len() - 1),
        Parser::lv(a, a.stack@.len() - 1).branches_start <= Parser::lv_bend(a, a.stack@.len() - 1),
        Parser::st_toks(b, a.stack@.len() - 1) == Parser::st_toks(a, a.stack@.len() - 1),
        Parser::st_roots(b, a.stack@.len() - 1) == Parser::st_roots(a, a.stack@.len() - 1),
        Parser::st_caps(b, a.stack@.len() - 1) == Parser::st_caps(a, a.stack@.len() - 1),
        b.items@ == a.items@.subrange(0, Parser::lv(a, a.stack@.len() as int).items_start as int).push(gid),
        b.branches@ == a.branches@.subrange(0, Parser::lv(a, a.stack@.len() as int).branches_start as int),
        0 <= k <= a.nodes@.len(),
        k <= b.nodes@.len(),
        forall|e: int| 0 <= e < k ==> #[trigger] b.nodes@[e] == a.nodes@[e],
    ensures
        Parser::lv_items(b, b.stack@.len() as int).len() >= 1,
        Parser::st_roots(b, a.stack@.len() as int) == Parser::st_roots(a, a.stack@.len() as int).push(gid),
        Parser::st_toks(b, a.stack@.len() as int) == Parser::st_toks(a, a.stack@.len() as int) + crate::subset::gt(
            b.nodes@,
            gid.spec_index() as int,
            0,
        ),
        Parser::st_caps(b, a.stack@.len() as int) == Parser::st_caps(a, a.stack@.len() as int) + ccaps(
            b.nodes@,
            gid.spec_index() as int,
            0,
        ),
{
    reveal(Parser::lv_items);
    reveal(Parser::lv_brs);
    let d = a.stack@.len() as int;
    assert(Parser::lv(a, d).items_start <= Parser::lv_iend(a, d));
    assert(Parser::lv(a, d).branches_start <= Parser::lv_bend(a, d));
    assert(b.stack@.len() == d - 1);
    lemma_gs_level(a, d - 1);
    lemma_gs_level(b, d - 1);
    let is1 = Parser::lv_items(a, d - 1);
    let bs1 = Parser::lv_brs(a, d - 1);
    assert(Parser::lv_items(b, d - 1) =~= is1.push(gid));
    assert(Parser::lv_brs(b, d - 1) =~= bs1);
    crate::subset::lemma_lts_frame(a.nodes@, b.nodes@, bs1, k, 1);
    crate::subset::lemma_lts_frame(a.nodes@, b.nodes@, is1, k, 0);
    crate::subset::lemma_lts_push(b.nodes@, is1, gid, 0);
    assert(Parser::st_toks(b, d) =~= Parser::st_toks(a, d) + crate::subset::gt(b.nodes@, gid.spec_index() as int, 0));
    assert(Parser::st_roots(b, d) =~= Parser::st_roots(a, d).push(gid));
    lemma_lv_caps_push(a, b, d - 1, gid, k);
    lemma_cat3(Parser::st_caps(a, d - 1), Parser::lv_caps(a, d - 1), ccaps(b.nodes@, gid.spec_index() as int, 0));
}

/// What a pattern of alternatives and groups and its elements are at a
/// `)`: it closes the innermost group, which a `?` after it makes
/// optional.
proof fn lemma_gclose_from<U: CodeUnit>(p: Seq<U>, i: int, cs: Seq<bool>, fresh: bool, lim: int, c: u32)
    requires
        crate::subset::gfrom(p, i, cs, fresh, lim),
        crate::subset::close_at(p, i),
    ensures
        !fresh,
        cs.len() > 0,
        crate::subset::qmark_at(p, i + 1) ==> {
            &&& crate::subset::gfrom(p, i + 2, cs.drop_last(), false, lim)
            &&& crate::subset::pat_gtoks(p, i, c) == seq![crate::subset::GTok::Close(true)] + crate::subset::pat_gtoks(p, i + 2, c)
        },
        !crate::subset::qmark_at(p, i + 1) ==> {
            &&& crate::subset::gfrom(p, i + 1, cs.drop_last(), false, lim)
            &&& crate::subset::pat_gtoks(p, i, c) == seq![crate::subset::GTok::Close(false)] + crate::subset::pat_gtoks(p, i + 1, c)
        },
{
}

/// `)` parsed after a piece (phase 0) keeps [`Parser::gstate`]: the
/// innermost level closes into a group, the last piece of the level
/// around it; a `?` that makes it optional comes next (3), or the next
/// element (0).
#[verifier::spinoff_prover]
proof fn lemma_gclose_step<'p, U: CodeUnit>(p0: Parser<'p, U>, a: Parser<'p, U>, b: Parser<'p, U>, i: int)
    requires
        gbase_ok(p0),
        a.inv(),
        Parser::gstate(p0, a, i, 0),
        crate::subset::close_at(a.pattern@, i),
        a.stack@.len() > 0,
        Parser::closed(Parser::after_unit(a), b),
    ensures
        crate::subset::qmark_at(a.pattern@, i + 1) ==> Parser::gstate(p0, b, i, 3),
        !crate::subset::qmark_at(a.pattern@, i + 1) ==> Parser::gstate(p0, b, i + 1, 0),
{
    hide(crate::subset::gt);
    hide(crate::subset::gfrom);
    hide(crate::subset::pat_gtoks);
    hide(crate::subset::gcap_fit);
    hide(crate::subset::gw);
    let pat = a.pattern@;
    let c = p0.options.compile;
    let d = a.stack@.len() as int;
    let f = a.stack@.last();
    lemma_gclose_from(pat, i, Parser::lv_cs(a), Parser::lv_items(a, d).len() == 0, a.opts.parens_nest_limit as int, c);
    lemma_gclose_core(p0, a, b, i);
    let ta = Parser::st_toks(a, d + 1);
    if crate::subset::qmark_at(pat, i + 1) {
        assert(Parser::st_toks(b, d).drop_last() =~= ta);
        // Under UNGREEDY the pattern has no optional group.
        assert((ta + crate::subset::pat_gtoks(pat, i, c))[ta.len() as int] == crate::subset::GTok::Close(true));
        assert(c & opt::UNGREEDY == 0) by {
            reveal(crate::subset::gcap_fit);
        }
    } else {
        assert(Parser::st_toks(b, d) + crate::subset::pat_gtoks(pat, i + 1, c) =~= ta + crate::subset::pat_gtoks(pat, i, c));
    }
}

/// What `)` parsed after a piece (phase 0) keeps of [`Parser::gstate`]:
/// the innermost level closes into a group, the last piece of the level
/// around it, its elements the level's with `Close(false)` after them.
#[verifier::spinoff_prover]
proof fn lemma_gclose_core<'p, U: CodeUnit>(p0: Parser<'p, U>, a: Parser<'p, U>, b: Parser<'p, U>, i: int)
    requires
        gbase_ok(p0),
        a.inv(),
        Parser::gstate(p0, a, i, 0),
        crate::subset::close_at(a.pattern@, i),
        a.stack@.len() > 0,
        Parser::lv_items(a, a.stack@.len() as int).len() >= 1,
        Parser::closed(Parser::after_unit(a), b),
    ensures
        Parser::gcore(p0, b),
        Parser::counted(b),
        Parser::caps_ok(b),
        b.stack@.len() + 1 == a.stack@.len(),
        b.pos == i + 1,
        Parser::lv_cs(b) == Parser::lv_cs(a).drop_last(),
        Parser::lv_items(b, b.stack@.len() as int).len() >= 1,
        Parser::st_toks(b, a.stack@.len() as int) == Parser::st_toks(a, a.stack@.len() as int + 1).push(crate::subset::GTok::Close(false)),
        b.nodes@.len() >= 2,
        b.items@.last().spec_index() == b.nodes@.len() - 1,
        b.nodes@[b.nodes@.len() - 1].kind matches NodeKind::Group(g) && g.kind == a.stack@.last().kind && g.child.spec_index()
            == b.nodes@.len() - 2,
        a.stack@.last().kind is NonCapture || a.stack@.last().kind is Capture,
        crate::subset::acap(b.nodes@[b.nodes@.len() - 1]) == (a.stack@.last().kind is Capture),
        b.last_repeat is None,
        b.ok_quantifier,
{
    hide(crate::subset::gt);
    hide(crate::subset::gfrom);
    hide(crate::subset::pat_gtoks);
    hide(crate::subset::gcap_fit);
    hide(crate::subset::gw);
    let pat = a.pattern@;
    let c = p0.options.compile;
    let d = a.stack@.len() as int;
    let k = a.nodes@.len() as int;
    let n1 = b.nodes@.drop_last();
    let g = b.nodes@.len() - 1;
    let gg = b.nodes@.last().kind->Group_0;
    let body = gg.child;
    let pr = Parser::st_roots(a, d);
    let s0 = crate::subset::gmid(pr, 0);
    let gid = b.items@.last();
    let f = a.stack@.last();
    assert(Parser::after_unit(a).stack == a.stack);
    lemma_lv_top(a);
    assert(Parser::lv(a, d).items_start <= Parser::lv_iend(a, d));
    lemma_gbody(p0, a, n1, b.items@.drop_last(), b.branches@, body);
    let r = Parser::st_roots(a, d + 1);
    crate::subset::lemma_gws_lt(a.nodes@, r, 0, k, 1);
    assert(b.items@ =~= b.items@.drop_last().push(gid));
    assert forall|e: int| 0 <= e < g implies #[trigger] b.nodes@[e] == n1[e] by {
        assert(b.nodes@[e] == b.nodes@.drop_last()[e]);
    }
    assert forall|e: int| 0 <= e < k implies #[trigger] b.nodes@[e] == a.nodes@[e] by {
        assert(b.nodes@[e] == n1[e]);
    }
    lemma_glevel_close(a, b, gid, k);
    assert(b.nodes@[g] == b.nodes@.last());
    crate::subset::lemma_gt_frame(n1, b.nodes@, body.spec_index() as int, 2);
    crate::subset::lemma_gw_frame(n1, b.nodes@, body.spec_index() as int, s0, 2);
    assert(f == a.stack@[d - 1]);
    assert(gkind(f.kind, p0.options) && f.saved_options == p0.options);
    lemma_gkind(b.nodes@[g], f.kind, p0.options);
    assert(crate::subset::gt(b.nodes@, g, 0) == seq![crate::subset::GTok::Open(f.kind is Capture)] + crate::subset::gt(
        n1,
        body.spec_index() as int,
        2,
    ) + seq![crate::subset::GTok::Close(false)]) by {
        reveal(crate::subset::gt);
    }
    assert(crate::subset::gw(b.nodes@, g, s0, 0)) by {
        reveal(crate::subset::gw);
    }
    crate::subset::lemma_piece_up(b.nodes@, g, s0);
    lemma_gs_level(a, d);
    assert(Parser::st_toks(b, d) =~= Parser::st_toks(a, d + 1).push(crate::subset::GTok::Close(false)));
    crate::subset::lemma_gws_end(a.nodes@, pr, 0, s0, 1);
    crate::subset::lemma_gws_frame(a.nodes@, b.nodes@, pr, 0, s0, 1);
    assert(pr.push(gid).drop_last() =~= pr);
    assert(crate::subset::gws(b.nodes@, pr.push(gid), 0, b.nodes@.len() as int, 1)) by {
        reveal_with_fuel(crate::subset::gw, 1);
    }
    assert(Parser::lv_cs(b) =~= Parser::lv_cs(a).drop_last());
    assert(f == a.stack@[d - 1]);
    lemma_opts_grow(n1, b.nodes@, p0.options);
    assert forall|e: int| 0 <= e < k implies (#[trigger] b.nodes@[e]).kind is Concat == a.nodes@[e].kind is Concat by {}
    let s = Parser::lv(a, d).items_start as int;
    assert forall|j: int| 0 <= j < s implies #[trigger] b.items@[j] == a.items@[j] by {
        assert(b.items@[j] == b.items@.drop_last()[j]);
    }
    lemma_items_grow(a.nodes@, a.items@, b.nodes@, b.items@, s);
    assert forall|j: int| 0 <= j < b.branches@.len() implies #[trigger] b.branches@[j] == a.branches@[j] by {}
    lemma_ids_grow(a.branches@, k, b.branches@, b.nodes@.len() as int, b.branches@.len() as int);
    assert(lv_frames(b.stack@, p0.options)) by {
        assert forall|l: int| 0 <= l < b.stack@.len() implies {
            &&& gkind((#[trigger] b.stack@[l]).kind, p0.options)
            &&& b.stack@[l].saved_options == p0.options
            &&& b.stack@[l].reset is None
            &&& b.stack@[l].quantifiable
        } by {
            assert(b.stack@[l] == a.stack@[l]);
        }
    }
    // The group's capturing groups: itself, starting at its `(`, then its
    // body's, the level's that closed.
    lemma_gclose_caps(a, b, n1);
    lemma_counted(a, b, crate::subset::GTok::Close(false));
}

/// The `?` after a non-capturing group's `)` keeps [`Parser::gcore`], the
/// last piece parsed now the repeat that makes the group optional.
proof fn lemma_goptq_core<'p, U: CodeUnit>(p0: Parser<'p, U>, a: Parser<'p, U>, b: Parser<'p, U>, i: int)
    requires
        Parser::gstate(p0, a, i, 3),
        Parser::stepped_quant(a, b),
    ensures
        Parser::gcore(p0, b),
        Parser::st_toks(a, a.stack@.len() as int + 1).len() >= 1,
        Parser::st_toks(b, b.stack@.len() as int + 1) == Parser::st_toks(a, a.stack@.len() as int + 1).drop_last().push(
            crate::subset::GTok::Close(true),
        ),
        Parser::st_caps(b, b.stack@.len() as int + 1) == Parser::st_caps(a, a.stack@.len() as int + 1),
        Parser::lv_items(b, b.stack@.len() as int).len() >= 1,
        b.stack == a.stack,
{
    let pat = a.pattern@;
    let c = p0.options.compile;
    let d = a.stack@.len() as int;
    let k = a.nodes@.len() as int;
    let r = Parser::st_roots(a, d + 1);
    let x = b.items@.last();
    lemma_last_root(a);
    crate::subset::lemma_gws_lt(a.nodes@, r, 0, k, 1);
    assert(b.nodes@.last() == b.nodes@[k]);
    assert forall|e: int| 0 <= e < k implies #[trigger] b.nodes@[e] == a.nodes@[e] by {
        assert(b.nodes@[e] == b.nodes@.drop_last()[e]);
    }
    assert(b.nodes@[k].options == p0.options);
    assert(crate::subset::gopt_at(b.nodes@, k));
    crate::subset::lemma_gws_opt_last(a.nodes@, b.nodes@, r, x, k);
    assert(b.items@ =~= a.items@.drop_last().push(x));
    lemma_ccaps_opt(a.nodes@, b.nodes@, k);
    lemma_glevel_last_opt(a, b, x, k);
    lemma_opts_grow(a.nodes@, b.nodes@, p0.options);
    lemma_items_grow(a.nodes@, a.items@, b.nodes@, b.items@, a.items@.len() - 1);
    lemma_ids_grow(a.branches@, k, b.branches@, k + 1, a.branches@.len() as int);
}

/// The `?` after a non-capturing group's `)` (phase 3) keeps
/// [`Parser::gstate`]: the group is optional, its repeat the last piece
/// parsed, its elements' `)` now `Close(true)`; the next element next.
proof fn lemma_goptq_step<'p, U: CodeUnit>(p0: Parser<'p, U>, a: Parser<'p, U>, b: Parser<'p, U>, i: int)
    requires
        gbase_ok(p0),
        Parser::gstate(p0, a, i, 3),
        Parser::stepped_quant(a, b),
    ensures
        Parser::gstate(p0, b, i + 2, 0),
{
    let pat = a.pattern@;
    let c = p0.options.compile;
    let d = a.stack@.len() as int;
    lemma_goptq_core(p0, a, b, i);
    assert(Parser::lv_cs(b) == Parser::lv_cs(a));
    let ta = Parser::st_toks(a, d + 1);
    let tb = Parser::st_toks(b, d + 1);
    assert(crate::subset::pat_gtoks(pat, i, c) == seq![crate::subset::GTok::Close(true)] + crate::subset::pat_gtoks(pat, i + 2, c));
    assert(tb =~= ta.drop_last().push(crate::subset::GTok::Close(true)));
    assert(tb + crate::subset::pat_gtoks(pat, i + 2, c) =~= ta.drop_last() + crate::subset::pat_gtoks(pat, i, c));
    lemma_caps_same(a, b);
    reveal(Parser::counted);
    crate::subset::lemma_ncap_push(ta.drop_last(), crate::subset::GTok::Close(false));
    crate::subset::lemma_ncap_push(ta.drop_last(), crate::subset::GTok::Close(true));
    assert(ta.drop_last().push(crate::subset::GTok::Close(false)) =~= ta);
}

/// [`Parser::caps_ok`] after `)`: the group's capturing groups are
/// itself, when it captures, starting at its `(`, then its body's, the
/// closed level's.
proof fn lemma_gclose_caps<'p, U: CodeUnit>(a: Parser<'p, U>, b: Parser<'p, U>, n1: Seq<Node>)
    requires
        Parser::caps_ok(a),
        a.pos <= b.pos,
        a.stack@.len() >= 1,
        b.stack@.len() + 1 == a.stack@.len(),
        b.nodes@.len() == n1.len() + 1,
        n1 == b.nodes@.drop_last(),
        b.nodes@.last().kind matches NodeKind::Group(gg) && gg.child.spec_index() + 1 == n1.len(),
        crate::subset::acap(b.nodes@.last()) == (Parser::lv(a, a.stack@.len() as int).kind is Capture),
        b.nodes@.last().span.start == Parser::lv(a, a.stack@.len() as int).start,
        ccaps(n1, n1.len() - 1, 2) == lccaps(a.nodes@, Parser::lv_brs(a, a.stack@.len() as int), 1) + lccaps(
            a.nodes@,
            Parser::lv_items(a, a.stack@.len() as int),
            0,
        ),
        Parser::st_caps(b, a.stack@.len() as int) == Parser::st_caps(a, a.stack@.len() as int) + ccaps(b.nodes@, n1.len() as int, 0),
    ensures
        Parser::caps_ok(b),
{
    let d = a.stack@.len() as int;
    let g = n1.len() as int;
    let bi = g - 1;
    assert(b.nodes@[g] == b.nodes@.last());
    assert forall|e: int| 0 <= e <= bi implies #[trigger] b.nodes@[e] == n1[e] by {
        assert(b.nodes@[e] == b.nodes@.drop_last()[e]);
    }
    lemma_ccaps_frame(n1, b.nodes@, bi, 2);
    lemma_ccaps_group(b.nodes@, g);
    assert((if crate::subset::acap(b.nodes@[g]) {
        seq![b.nodes@[g].span.start as int]
    } else {
        Seq::<int>::empty()
    }) == Parser::lv_chead(a, d));
    lemma_lv_caps(a, d);
    lemma_gs_level(a, d);
    assert(Parser::st_caps(b, d) =~= Parser::st_caps(a, d + 1));
    lemma_caps_same(a, b);
}

/// What [`Parser::gstate`] gives the next step: before an element
/// (phase 0), a piece's item, `(?:`, `|` or `)`, with what each step
/// asks; a quantifier after its item (1); a greed suffix after its
/// quantifier (2).
proof fn lemma_gstate_next<'p, U: CodeUnit>(p0: Parser<'p, U>, p: Parser<'p, U>, i: int, ph: int)
    requires
        gbase_ok(p0),
        Parser::gstate(p0, p, i, ph),
        p.pos < p.pattern@.len(),
    ensures
        ph == 0 ==> {
            let pat = p.pattern@;
            &&& p.seq_ready_q()
            &&& crate::subset::gitem_at(pat, i) || crate::subset::open_at(pat, i) || crate::subset::cap_at(pat, i)
                || crate::subset::bar_at(pat, i) || crate::subset::close_at(pat, i) || crate::subset::cmt_at(pat, i)
                || crate::subset::anc_at(pat, i)
            &&& !(crate::subset::anc_at(pat, i) && (crate::subset::gitem_at(pat, i) || crate::subset::open_at(pat, i)
                || crate::subset::cap_at(pat, i) || crate::subset::bar_at(pat, i) || crate::subset::close_at(pat, i)
                || crate::subset::cmt_at(pat, i)))
            &&& !(crate::subset::gitem_at(pat, i) && (crate::subset::open_at(pat, i) || crate::subset::cap_at(pat, i)
                || crate::subset::bar_at(pat, i) || crate::subset::close_at(pat, i) || crate::subset::cmt_at(pat, i)))
            &&& !(crate::subset::cmt_at(pat, i) && (crate::subset::open_at(pat, i) || crate::subset::cap_at(pat, i)
                || crate::subset::bar_at(pat, i) || crate::subset::close_at(pat, i)))
            &&& !(crate::subset::open_at(pat, i) && (crate::subset::cap_at(pat, i) || crate::subset::bar_at(pat, i)
                || crate::subset::close_at(pat, i)))
            &&& !(crate::subset::cap_at(pat, i) && (crate::subset::bar_at(pat, i) || crate::subset::close_at(pat, i)))
            &&& !(crate::subset::bar_at(pat, i) && crate::subset::close_at(pat, i))
            &&& crate::subset::cap_at(pat, i) ==> p.options.compile & opt::NO_AUTO_CAPTURE == 0 && p.capture_count
                < MAX_GROUP_NUMBER
            &&& crate::subset::bar_at(pat, i) ==> p.top_spec().reset is None
            &&& crate::subset::close_at(pat, i) ==> {
                &&& p.stack@.len() > 0
                &&& p.stack@.last().reset is None
                &&& (p.stack@.last().kind is NonCapture || p.stack@.last().kind is Capture)
                &&& p.top_spec().items_start <= p.items@.len()
                &&& p.top_spec().branches_start <= p.branches@.len()
            }
        },
        ph == 1 || ph == 3 ==> p.quant_ready() && crate::subset::quant_unit(p.pattern@[p.pos as int].spec_value()),
        ph == 2 ==> p.suffix_ready() && (p.pattern@[p.pos as int].spec_value() == 0x3f || p.pattern@[p.pos as int].spec_value()
            == 0x2b),
{
    let pat = p.pattern@;
    let d = p.stack@.len() as int;
    let k = p.nodes@.len() as int;
    assert(p.top_spec() == Parser::lv(p, d));
    assert(Parser::lv(p, d).items_start <= Parser::lv_iend(p, d));
    assert(Parser::lv(p, d).branches_start <= Parser::lv_bend(p, d));
    if d > 0 {
        assert(p.stack@.last() == p.stack@[d - 1]);
        lemma_gkinds(p0.options);
        assert(gkind(p.stack@[d - 1].kind, p0.options));
    }
    lemma_lv_top(p);
    if ph == 0 {
        if crate::subset::gitem_at(pat, i) {
            crate::subset::lemma_cls_run(pat, crate::subset::cls_from(pat, i));
        }
        if crate::subset::cap_at(pat, i) {
            // The pattern's capturing `(`s are at least those parsed and
            // this one.
            reveal(Parser::counted);
            let c = p0.options.compile;
            let ts = Parser::st_toks(p, d + 1);
            assert(crate::subset::pat_gtoks(pat, i, c) == seq![crate::subset::GTok::Open(true)] + crate::subset::pat_gtoks(
                pat,
                i + 1,
                c,
            ));
            crate::subset::lemma_ncap_cat(ts, crate::subset::pat_gtoks(pat, i, c));
            crate::subset::lemma_ncap_cat(seq![crate::subset::GTok::Open(true)], crate::subset::pat_gtoks(pat, i + 1, c));
            crate::subset::lemma_ncap_one(crate::subset::GTok::Open(true));
        }
    }
    if ph == 2 {
        assert(p.nodes@[k - 1].kind is Repeat);
    }
}

/// After the last element, the whole pattern's body is the AST of a
/// pattern of alternatives and groups ([`Parser::parsed_gseq`]).
proof fn lemma_gdone<'p, U: CodeUnit>(p0: Parser<'p, U>, pb: Parser<'p, U>, a: Parser<'p, U>, b: Parser<'p, U>, root: NodeId)
    requires
        pb == (Parser { pattern_options: p0.options, ..p0 }),
        gbase_ok(pb),
        Parser::gstate(pb, a, a.pos as int, 0),
        a.pos == a.pattern@.len(),
        Parser::bodied(a, b.nodes@, b.items@, b.branches@, root),
        b.pattern == a.pattern,
        b.pattern_options == a.pattern_options,
        b.start_items == a.start_items,
    ensures
        a.stack@.len() == 0,
        Parser::parsed_gseq(p0, b, root),
{
    let pat = a.pattern@;
    let c = pb.options.compile;
    assert(crate::subset::gfrom(pat, a.pos as int, Parser::lv_cs(a), Parser::lv_items(a, a.stack@.len() as int).len() == 0, a.opts.parens_nest_limit as int));
    assert(a.stack@.len() == 0);
    lemma_gbody(pb, a, b.nodes@, b.items@, b.branches@, root);
    assert(Parser::st_roots(a, 0) =~= Seq::<NodeId>::empty());
    assert(Parser::st_toks(a, 0) =~= Seq::<crate::subset::GTok>::empty());
    lemma_gs_level(a, 0);
    assert(crate::subset::pat_gtoks(pat, a.pos as int, c) =~= Seq::<crate::subset::GTok>::empty());
    assert(Parser::st_toks(a, 1) =~= Parser::lv_toks(a, 0));
    assert(Seq::<crate::subset::GTok>::empty() + crate::subset::gt(b.nodes@, root.spec_index() as int, 2) =~= crate::subset::gt(
        b.nodes@,
        root.spec_index() as int,
        2,
    ));
    assert(Parser::st_toks(a, 1) + crate::subset::pat_gtoks(pat, a.pos as int, c) =~= Parser::st_toks(a, 1));
    reveal(nodes_opts);
    reveal(Parser::caps_ok);
    lemma_lv_caps(a, 0);
    assert(Parser::st_caps(a, 0) =~= Seq::<int>::empty());
    lemma_lccaps_empty(a.nodes@, 1);
    assert(Parser::st_caps(a, 1) =~= ccaps(b.nodes@, root.spec_index() as int, 2));
    reveal(ccaps);
}

/// One step of [`Parser::run`] keeps [`Parser::gstate`], `b` being what
/// [`Parser::step`] makes of `a`; the piece or element and the phase
/// after it.
proof fn lemma_gstep<'p, U: CodeUnit>(pb: Parser<'p, U>, a: Parser<'p, U>, b: Parser<'p, U>, i: int, ph: int) -> (r: (int, int))
    requires
        gbase_ok(pb),
        Parser::gstate(pb, a, i, ph),
        a.inv(),
        a.pos < a.pattern@.len(),
        a.seq_ready_q() && crate::subset::gitem_at(a.pattern@, a.pos as int) ==> Parser::stepped_item(a, b),
        a.seq_ready_q() && crate::subset::anc_at(a.pattern@, a.pos as int) ==> Parser::stepped_anc(a, b),
        a.seq_ready_q() && crate::subset::cmt_at(a.pattern@, a.pos as int) ==> b == (Parser {
            pos: crate::subset::cmt_end(a.pattern@, a.pos as int) as usize,
            ..a
        }),
        a.quant_ready() && crate::subset::quant_unit(a.pattern@[a.pos as int].spec_value()) ==> Parser::stepped_quant(a, b),
        a.suffix_ready() && (a.pattern@[a.pos as int].spec_value() == 0x3f || a.pattern@[a.pos as int].spec_value() == 0x2b)
            ==> Parser::stepped_suffix(a, b),
        a.seq_ready_q() && crate::subset::open_at(a.pattern@, a.pos as int) ==> Parser::stepped_open(a, b),
        a.seq_ready_q() && crate::subset::cap_at(a.pattern@, a.pos as int) && a.options.compile & opt::NO_AUTO_CAPTURE == 0
            && a.capture_count < MAX_GROUP_NUMBER ==> Parser::stepped_cap(a, b),
        a.seq_ready_q() && crate::subset::bar_at(a.pattern@, a.pos as int) && a.top_spec().reset is None ==> Parser::barred(
            Parser::after_unit(a),
            b,
        ),
        a.seq_ready_q() && crate::subset::close_at(a.pattern@, a.pos as int) && a.stack@.len() > 0 && a.stack@.last().reset is None
            && (a.stack@.last().kind is NonCapture || a.stack@.last().kind is Capture) && a.top_spec().items_start <= a.items@.len()
            && a.top_spec().branches_start <= a.branches@.len() ==> Parser::closed(Parser::after_unit(a), b),
    ensures
        Parser::gstate(pb, b, r.0, r.1),
{
    let pat = a.pattern@;
    lemma_gstate_next(pb, a, i, ph);
    if ph == 0 {
        if crate::subset::open_at(pat, i) {
            lemma_gopen_step(pb, a, b, i);
            (i + 3, 0)
        } else if crate::subset::cap_at(pat, i) {
            lemma_gcap_step(pb, a, b, i);
            (i + 1, 0)
        } else if crate::subset::bar_at(pat, i) {
            lemma_gbar_step(pb, a, b, i);
            (i + 1, 0)
        } else if crate::subset::close_at(pat, i) {
            lemma_gclose_step(pb, a, b, i);
            if crate::subset::qmark_at(pat, i + 1) {
                (i, 3)
            } else {
                (i + 1, 0)
            }
        } else if crate::subset::cmt_at(pat, i) {
            lemma_gcmt_step(pb, a, b, i);
            (crate::subset::cmt_end(pat, i), 0)
        } else if crate::subset::anc_at(pat, i) {
            lemma_ganc_step(pb, a, b, i);
            (i + 1, 0)
        } else {
            lemma_gitem_step(pb, a, b, i);
            if crate::subset::quant_at(pat, i) {
                (i, 1)
            } else {
                (i + crate::subset::piece_len(pat, i), 0)
            }
        }
    } else if ph == 1 {
        lemma_gquant_step(pb, a, b, i);
        if crate::subset::suffix_at(pat, i) {
            (i, 2)
        } else {
            (i + crate::subset::piece_len(pat, i), 0)
        }
    } else if ph == 3 {
        lemma_goptq_step(pb, a, b, i);
        (i + 2, 0)
    } else {
        lemma_gsuffix_step(pb, a, b, i);
        (i + crate::subset::piece_len(pat, i), 0)
    }
}

impl<'p, U: CodeUnit> Parser<'p, U> {
    /// The cursor is in the pattern, whose length leaves room above it,
    /// and the POSIX look-ahead's ledger is sound, its last scan behind
    /// the cursor (PW1), as are the quantifier look-ahead's (PW2).
    pub(crate) open spec fn inv(&self) -> bool {
        &&& self.pos <= self.pattern@.len()
        &&& self.pattern@.len() <= isize::MAX
        &&& self.verbs.wf()
        &&& self.class.scans@.last < self.pos
        &&& self.class.scans@.wf(self.bytes())
        &&& self.class.scans@.repeats.behind(self.pos as int)
        &&& self.class.scans@.repeats.wf(self.bytes())
    }

    /// `p1` is `p0` with only the quantifier look-ahead's ledger for the
    /// caller `slot` changed (PW2).
    pub(crate) open spec fn recharged(p1: Self, p0: Self, slot: int) -> bool {
        &&& p1 == (Parser { class: class::State { scans: p1.class.scans, ..p0.class }, ..p0 })
        &&& p1.class.scans@ == (class::Scans { repeats: p1.class.scans@.repeats, ..p0.class.scans@ })
        &&& p1.class.scans@.repeats == p0.class.scans@.repeats.with(slot, p1.class.scans@.repeats.get(slot))
    }

    /// `p1` is `p0` with only an escape's ledgers changed: the quantifier
    /// look-ahead's for `\N{` (PW2) and the escapes' readers' (PW3).
    pub(crate) open spec fn rescanned(p1: Self, p0: Self) -> bool {
        &&& p1 == (Parser { class: class::State { scans: p1.class.scans, ..p0.class }, ..p0 })
        &&& p1.class.scans@ == (class::Scans { repeats: p1.class.scans@.repeats, ..p0.class.scans@ })
        &&& p1.class.scans@.repeats == (Repeats {
            escape: p1.class.scans@.repeats.escape,
            reads: p1.class.scans@.repeats.reads,
            ..p0.class.scans@.repeats
        })
    }

    /// The pattern's code units as [`Parser::at`] reads them, for matching
    /// syntax ([`syntax_byte`]).
    pub(crate) open spec fn bytes(&self) -> Seq<u8> {
        self.pattern@.map_values(|u: U| spec_syntax_byte(u.spec_value()))
    }

    /// The code units from `i` to `r` are spaces or tabs, and `r` is the
    /// end or not one.
    pub(crate) open spec fn spaces_to(&self, i: int, r: int) -> bool {
        &&& i <= r
        &&& (r <= self.pattern@.len() || r == i)
        &&& forall|k: int| i <= k < r ==> byte_is_space(#[trigger] self.bytes()[k])
        &&& r < self.pattern@.len() ==> !byte_is_space(self.bytes()[r])
    }

    /// The code units from `i` to `r` are decimal digits, and `r` is the
    /// end or not one.
    pub(crate) open spec fn digits_to(&self, i: int, r: int) -> bool {
        &&& i <= r
        &&& (r <= self.pattern@.len() || r == i)
        &&& forall|k: int| i <= k < r ==> byte_is_digit(#[trigger] self.bytes()[k])
        &&& r < self.pattern@.len() ==> !byte_is_digit(self.bytes()[r])
    }

    /// `self` is `old` with the same pattern, cursor, options, settings,
    /// tables and POSIX look-ahead ledger.
    pub(crate) open spec fn unmoved(self, old: Self) -> bool {
        &&& self.pattern == old.pattern
        &&& self.pos == old.pos
        &&& self.class.scans == old.class.scans
        &&& self.options == old.options
        &&& self.opts == old.opts
        &&& self.tables == old.tables
        &&& (old.verbs.wf() ==> self.verbs.wf())
    }

    /// `self` is `old` with the cursor moved on, not back, and still in
    /// the pattern.
    pub(crate) open spec fn moved_on(self, old: Self) -> bool {
        &&& self.pattern == old.pattern
        &&& old.pos <= self.pos <= self.pattern@.len()
        &&& self.opts == old.opts
        &&& self.tables == old.tables
        &&& (old.verbs.wf() ==> self.verbs.wf())
    }

    /// The innermost open group's frame, or the whole pattern's.
    pub(crate) open spec fn top_spec(&self) -> Frame {
        if self.stack@.len() > 0 {
            self.stack@.last()
        } else {
            self.root
        }
    }

    /// Two frames that differ at most in where their current branch
    /// starts.
    pub(crate) open spec fn same_frame(a: Frame, b: Frame) -> bool {
        Frame { branch_start: b.branch_start, ..a } == b
    }

    /// `p1`'s frames are `p0`'s, but for where their current branches
    /// start.
    pub(crate) open spec fn frames_like(p1: Self, p0: Self) -> bool {
        &&& p1.stack@.len() == p0.stack@.len()
        &&& Self::same_frame(p1.root, p0.root)
        &&& forall|l: int| 0 <= l < p0.stack@.len() ==> Self::same_frame(#[trigger] p1.stack@[l], p0.stack@[l])
    }

    /// What [`finish_branch`](Self::finish_branch) makes of the current
    /// branch of `p0`, the nodes and items becoming `nodes1` and `items1`
    /// and the branch `b`: an `Empty` node for no item, the item itself
    /// for one, a `Concat` of them for more; the branch's items leave the
    /// stack.
    pub(crate) open spec fn branched(p0: Self, nodes1: Seq<Node>, items1: Seq<NodeId>, b: NodeId) -> bool {
        let s = p0.top_spec().items_start as int;
        let n = p0.items@.len() as int;
        &&& n <= s ==> nodes1.len() == p0.nodes@.len() + 1 && nodes1.drop_last() == p0.nodes@ && nodes1.last().kind is Empty
            && nodes1.last().options == p0.options && b.spec_index() == p0.nodes@.len() && items1 == p0.items@
        &&& n == s + 1 ==> nodes1 == p0.nodes@ && items1 == p0.items@.drop_last() && b == p0.items@.last()
        &&& n >= s + 2 ==> {
            &&& nodes1.len() == p0.nodes@.len() + 1
            &&& nodes1.drop_last() == p0.nodes@
            &&& nodes1.last().kind matches NodeKind::Concat(v) && v@ == p0.items@.subrange(s, n)
            &&& nodes1.last().options == p0.options
            &&& items1 == p0.items@.subrange(0, s)
            &&& b.spec_index() == p0.nodes@.len()
        }
    }

    /// What [`finish_body`](Self::finish_body) makes of the current group
    /// of `p0`, the nodes, items and branches becoming `nodes1`, `items1`
    /// and `branches1` and the body `b`: its one branch
    /// ([`branched`](Self::branched)), or an `Alternation` of its
    /// branches, the current one last; its branches leave the stack.
    pub(crate) open spec fn bodied(p0: Self, nodes1: Seq<Node>, items1: Seq<NodeId>, branches1: Seq<NodeId>, b: NodeId) -> bool {
        let bs = p0.top_spec().branches_start as int;
        let nb = p0.branches@.len() as int;
        &&& nb <= bs ==> Self::branched(p0, nodes1, items1, b) && branches1 == p0.branches@
        &&& nb > bs ==> {
            &&& nodes1.len() > 0
            &&& b.spec_index() == nodes1.len() - 1
            &&& nodes1.last().options == p0.options
            &&& nodes1.last().kind matches NodeKind::Alternation(v) && v@.len() == nb - bs + 1 && v@.drop_last()
                == p0.branches@.subrange(bs, nb) && Self::branched(p0, nodes1.drop_last(), items1, v@.last())
            &&& branches1 == p0.branches@.subrange(0, bs)
        }
    }

    /// What [`alternation`](Self::alternation) makes of `p0`: its current
    /// branch ends ([`branched`](Self::branched)) and joins the group's
    /// branches, and a new one starts.
    pub(crate) open spec fn barred(p0: Self, p1: Self) -> bool {
        &&& Self::branched(p0, p1.nodes@, p1.items@, p1.branches@.last())
        &&& p1.branches@.len() == p0.branches@.len() + 1
        &&& p1.branches@.drop_last() == p0.branches@
        &&& Self::frames_like(p1, p0)
        &&& p1 == (Parser {
            nodes: p1.nodes,
            items: p1.items,
            branches: p1.branches,
            root: p1.root,
            stack: p1.stack,
            ..p0
        })
    }

    /// `p0` just after the one code unit at its cursor, as
    /// [`step`](Self::step) reads it before a `(`, `|` or `)`.
    pub(crate) open spec fn after_unit(p0: Self) -> Self {
        Parser { pos: (p0.pos + 1) as usize, ok_quantifier: false, prev_expect_cond_assert: 0, last_repeat: None, ..p0 }
    }

    /// `(?:` is just after the cursor's `(`.
    pub(crate) open spec fn nc_at(p: Self) -> bool {
        &&& p.pos + 1 < p.pattern@.len()
        &&& p.bytes()[p.pos as int] == 0x3f
        &&& p.bytes()[p.pos + 1] == 0x3a
    }

    /// The frame [`open_group`](Self::open_group) pushes for a
    /// non-capturing group whose `(` is at `start` and body at `body`, the
    /// options and the open branches being those of `p0`.
    pub(crate) open spec fn nc_frame(p0: Self, start: usize, body: usize) -> Frame {
        Frame {
            kind: GroupKind::NonCapture,
            start,
            body_start: body,
            saved_options: p0.options,
            branches_start: p0.branches.len(),
            items_start: p0.items.len(),
            branch_start: body,
            reset: None,
            quantifiable: true,
        }
    }

    /// `p1` is `p0` with the `(?:` at its cursor parsed: a non-capturing
    /// group's frame pushed.
    pub(crate) open spec fn stepped_open(p0: Self, p1: Self) -> bool {
        &&& p1.stack@ == p0.stack@.push(Self::nc_frame(p0, p0.pos, (p0.pos + 3) as usize))
        &&& p1 == (Parser { pos: (p0.pos + 3) as usize, stack: p1.stack, ..Self::after_unit(p0) })
    }

    /// Just after a `(` at the cursor, one that opens a capturing group
    /// with no name, which the count of groups leaves room for: neither
    /// `?` nor `*` follows, and `NO_AUTO_CAPTURE` is off.
    pub(crate) open spec fn cap_after(p: Self) -> bool {
        &&& p.pos < p.pattern@.len()
        &&& p.bytes()[p.pos as int] != 0x3f
        &&& p.bytes()[p.pos as int] != 0x2a
        &&& p.options.compile & opt::NO_AUTO_CAPTURE == 0
        &&& p.capture_count < MAX_GROUP_NUMBER
    }

    /// The frame [`open_group`](Self::open_group) pushes for a capturing
    /// group with no name: [`nc_frame`](Self::nc_frame)'s, of that kind.
    pub(crate) open spec fn cap_frame(p0: Self, start: usize, body: usize) -> Frame {
        Frame { kind: GroupKind::Capture { name: None }, ..Self::nc_frame(p0, start, body) }
    }

    /// `p1` is `p0` with the `(` at its cursor parsed, one that opens a
    /// capturing group: the group counted and its frame pushed.
    pub(crate) open spec fn stepped_cap(p0: Self, p1: Self) -> bool {
        &&& p1.stack@ == p0.stack@.push(Self::cap_frame(p0, p0.pos, (p0.pos + 1) as usize))
        &&& p1 == (Parser {
            pos: (p0.pos + 1) as usize,
            stack: p1.stack,
            capture_count: (p0.capture_count + 1) as u32,
            ..Self::after_unit(p0)
        })
    }

    /// What [`close_group`](Self::close_group) makes of the innermost
    /// group of `p0`, a non-capturing or capturing one: a `Group` node of
    /// its kind and its body ([`bodied`](Self::bodied)), starting at its
    /// `(`, with the options in force there, now the current ones, is the
    /// last node and the last item of the branch around it.
    pub(crate) open spec fn closed(p0: Self, p: Self) -> bool {
        let f = p0.stack@.last();
        &&& p.nodes@.len() >= 1
        &&& p.items@.len() >= 1
        &&& p.items@.last().spec_index() == p.nodes@.len() - 1
        &&& p.nodes@.last().options == f.saved_options
        &&& p.nodes@.last().span.start == f.start
        &&& p.nodes@.last().kind matches NodeKind::Group(gg) && gg.kind == f.kind && Self::bodied(
            p0,
            p.nodes@.drop_last(),
            p.items@.drop_last(),
            p.branches@,
            gg.child,
        )
        &&& p.stack@ == p0.stack@.drop_last()
        &&& p.options == f.saved_options
        &&& p.ok_quantifier == f.quantifiable
        &&& p == (Parser {
            nodes: p.nodes,
            items: p.items,
            branches: p.branches,
            stack: p.stack,
            options: p.options,
            ok_quantifier: p.ok_quantifier,
            ..p0
        })
    }

    /// Between items of a sequence: groups open no deeper than the nesting
    /// limit, no quote, no condition or quantifier or callout waiting, and
    /// none of the options that change how such an item parses.
    pub(crate) open spec fn seq_ready(&self) -> bool {
        &&& self.seq_ready_q()
        &&& self.last_repeat is None
    }

    /// [`seq_ready`](Self::seq_ready), but a quantifier just read may be
    /// waiting for a greed suffix.
    pub(crate) open spec fn seq_ready_q(&self) -> bool {
        &&& self.stack@.len() <= self.opts.parens_nest_limit
        &&& !self.in_quote
        &&& self.expect_cond_assert == 0
        &&& self.verbs.quiet()
        &&& self.options.compile & opt::UTF == 0
        &&& self.options.compile & opt::EXTENDED == 0
        &&& self.options.compile & opt::EXTENDED_MORE == 0
        &&& self.options.compile & opt::ALT_EXTENDED_CLASS == 0
        &&& self.options.compile & opt::AUTO_CALLOUT == 0
    }

    /// Just after an item of a sequence that a quantifier follows: it is
    /// the branch's last item and the arena's last node, and may be
    /// quantified.
    pub(crate) open spec fn quant_ready(&self) -> bool {
        &&& self.seq_ready()
        &&& self.ok_quantifier
        &&& self.top_spec().items_start < self.items@.len()
        &&& self.items@.last().spec_index() + 1 == self.nodes@.len()
    }

    /// `p1` is `p0` with the quantifier `*`, `+` or `?` at its cursor
    /// parsed: a greedy repeat of the branch's last item, by its counts,
    /// is the arena's next node and the branch's last item, and waits for
    /// a greed suffix.
    pub(crate) open spec fn stepped_quant(p0: Self, p1: Self) -> bool {
        let v = p0.pattern@[p0.pos as int].spec_value();
        &&& p1.stack == p0.stack
        &&& p1.pos == p0.pos + 1
        &&& p1.nodes@.len() == p0.nodes@.len() + 1
        &&& p1.nodes@.drop_last() == p0.nodes@
        &&& p1.nodes@.last().kind == NodeKind::Repeat(
            Repeat {
                child: p0.items@.last(),
                min: crate::subset::quant_min(v),
                max: crate::subset::quant_max(v),
                greed: Greed::Greedy,
            },
        )
        &&& p1.nodes@.last().options == p0.options
        &&& p1.items@.len() == p0.items@.len()
        &&& p1.items@.drop_last() == p0.items@.drop_last()
        &&& p1.items@.last().spec_index() == p0.nodes@.len()
        &&& p1.last_repeat == Some(p1.items@.last())
        &&& p1.seq_ready_q()
        &&& p1.pattern == p0.pattern
        &&& p1.opts == p0.opts
        &&& p1.options == p0.options
        &&& p1.pattern_options == p0.pattern_options
        &&& p1.root == p0.root
        &&& p1.branches == p0.branches
        &&& p1.start_items == p0.start_items
        &&& p1.capture_count == p0.capture_count
    }

    /// A quantifier just read waits for a greed suffix: the repeat it made
    /// is in the arena.
    pub(crate) open spec fn suffix_ready(&self) -> bool {
        &&& self.seq_ready_q()
        &&& self.last_repeat matches Some(id) && id.spec_index() < self.nodes@.len() && self.nodes@[id.spec_index() as int].kind is Repeat
    }

    /// `p1` is `p0` with the greed suffix at its cursor parsed: the
    /// repeat waiting for it is lazy for `?` and possessive for `+`.
    pub(crate) open spec fn stepped_suffix(p0: Self, p1: Self) -> bool {
        let v = p0.pattern@[p0.pos as int].spec_value();
        let k = p0.last_repeat->Some_0.spec_index() as int;
        let r = p0.nodes@[k].kind->Repeat_0;
        &&& p1.stack == p0.stack
        &&& p1.pos == p0.pos + 1
        &&& p1.nodes@.len() == p0.nodes@.len()
        &&& forall|j: int| 0 <= j < p0.nodes@.len() && j != k ==> #[trigger] p1.nodes@[j] == p0.nodes@[j]
        &&& p1.nodes@[k].kind == NodeKind::Repeat(
            Repeat { greed: if v == 0x3f { Greed::Lazy } else { Greed::Possessive }, ..r },
        )
        &&& p1.nodes@[k].options == p0.nodes@[k].options
        &&& p1.items == p0.items
        &&& p1.seq_ready()
        &&& p1.pattern == p0.pattern
        &&& p1.opts == p0.opts
        &&& p1.options == p0.options
        &&& p1.pattern_options == p0.pattern_options
        &&& p1.root == p0.root
        &&& p1.branches == p0.branches
        &&& p1.start_items == p0.start_items
        &&& p1.capture_count == p0.capture_count
    }

    /// `p1` is `p0` with the literal `c`, spanning `start` to the cursor,
    /// added to the current branch, as [`push_atom`](Self::push_atom) adds
    /// it.
    pub(crate) open spec fn pushed_lit(p0: Self, p1: Self, c: u32, start: usize) -> bool {
        Self::pushed_kind(p0, p1, NodeKind::Literal(c), start)
    }

    /// What [`escape`](Self::escape) does from `p0`, its cursor just past a
    /// `\`, to `p1` with result `r`, for the escapes of a pattern of
    /// alternatives and groups: a character it makes itself pushes its
    /// literal, `\d` its type, either failing only for want of memory.
    /// Opaque, so that [`step`](Self::step)'s other branches do not read it.
    #[verifier::opaque]
    pub(crate) open spec fn escaped(p0: Self, p1: Self, r: Result<(), ParseError>, start: usize) -> bool {
        &&& p0.pos < p0.pattern@.len() && p0.options.compile & opt::UTF == 0 && crate::subset::esc_unit(
            p0.pattern@[p0.pos as int].spec_value(),
        ) ==> crate::subset::heap_only(r) && (r is Ok ==> Self::pushed_lit(
            Parser { pos: (p0.pos + 1) as usize, ..p0 },
            p1,
            p0.pattern@[p0.pos as int].spec_value(),
            start,
        ))
        &&& p0.pos >= 1 && p0.options.compile & opt::UTF == 0 && crate::subset::hex_at(p0.pattern@, p0.pos - 1)
            ==> crate::subset::heap_only(r) && (r is Ok ==> Self::pushed_lit(
            Parser { pos: (p0.pos + 3) as usize, ..p0 },
            p1,
            crate::subset::esc_val(p0.pattern@, p0.pos - 1),
            start,
        ))
        &&& p0.pos < p0.pattern@.len() && p0.options.compile & opt::UTF == 0 && p0.pattern@[p0.pos as int].spec_value() == 0x64
            ==> crate::subset::heap_only(r) && (r is Ok ==> Self::pushed_kind(
            Parser { pos: (p0.pos + 1) as usize, ..p0 },
            p1,
            NodeKind::CharType(CharType::Digit),
            start,
        ))
    }

    /// `p1` is `p0` with an atom of `kind`, spanning `start` to the cursor,
    /// added to the current branch, as [`push_atom`](Self::push_atom) adds
    /// it.
    pub(crate) open spec fn pushed_kind(p0: Self, p1: Self, kind: NodeKind, start: usize) -> bool {
        &&& p1.nodes@.len() == p0.nodes@.len() + 1
        &&& p1.nodes@.drop_last() == p0.nodes@
        &&& p1.nodes@.last().kind == kind
        &&& p1.nodes@.last().options == p0.options
        &&& p1.nodes@.last().span == (Span { start, end: p0.pos })
        &&& p1.items@.len() == p0.items@.len() + 1
        &&& p1.items@.drop_last() == p0.items@
        &&& p1.items@.last().spec_index() == p0.nodes@.len()
        &&& p1 == (Parser { nodes: p1.nodes, items: p1.items, ok_quantifier: true, ..p0 })
    }

    /// `p1` is `p0` with the item at its cursor parsed: one more node, of
    /// the item ([`crate::subset::item_node`]), and its id in the branch.
    pub(crate) open spec fn stepped_item(p0: Self, p1: Self) -> bool {
        &&& p1.stack == p0.stack
        &&& p1.pos == p0.pos + crate::subset::tok_len(p0.pattern@, p0.pos as int)
        &&& p1.nodes@.len() == p0.nodes@.len() + 1
        &&& p1.nodes@.drop_last() == p0.nodes@
        &&& crate::subset::item_node(p1.nodes@.last().kind, p0.pattern@, p0.pos as int)
        &&& p1.nodes@.last().options == p0.options
        &&& p1.nodes@.last().span == (Span { start: p0.pos, end: p1.pos })
        &&& p1.items@.len() == p0.items@.len() + 1
        &&& p1.items@.drop_last() == p0.items@
        &&& p1.items@.last().spec_index() == p0.nodes@.len()
        &&& p1.ok_quantifier
        &&& p1.seq_ready()
        &&& p1.pattern == p0.pattern
        &&& p1.opts == p0.opts
        &&& p1.options == p0.options
        &&& p1.pattern_options == p0.pattern_options
        &&& p1.root == p0.root
        &&& p1.branches == p0.branches
        &&& p1.start_items == p0.start_items
        &&& p1.capture_count == p0.capture_count
    }

    /// `p1` is `p0` with the anchor at its cursor parsed
    /// ([`crate::subset::anc_at`]): one more node, its assertion (`^` the
    /// start of a line, `$` its end), and its id in the branch; it may not
    /// be quantified.
    pub(crate) open spec fn stepped_anc(p0: Self, p1: Self) -> bool {
        &&& p1.stack == p0.stack
        &&& p1.pos == p0.pos + 1
        &&& p1.nodes@.len() == p0.nodes@.len() + 1
        &&& p1.nodes@.drop_last() == p0.nodes@
        &&& p1.nodes@.last().kind == NodeKind::Assertion(
            if p0.pattern@[p0.pos as int].spec_value() == 0x5e {
                Assertion::StartLine
            } else {
                Assertion::EndLine
            },
        )
        &&& p1.nodes@.last().options == p0.options
        &&& p1.nodes@.last().span == (Span { start: p0.pos, end: p1.pos })
        &&& p1.items@.len() == p0.items@.len() + 1
        &&& p1.items@.drop_last() == p0.items@
        &&& p1.items@.last().spec_index() == p0.nodes@.len()
        &&& !p1.ok_quantifier
        &&& p1.seq_ready()
        &&& p1.pattern == p0.pattern
        &&& p1.opts == p0.opts
        &&& p1.options == p0.options
        &&& p1.pattern_options == p0.pattern_options
        &&& p1.root == p0.root
        &&& p1.branches == p0.branches
        &&& p1.start_items == p0.start_items
        &&& p1.capture_count == p0.capture_count
    }

    /// The option setting `(?i)` is at the cursor.
    pub(crate) open spec fn setting_at(p: Self) -> bool {
        &&& p.pos + 3 < p.pattern@.len()
        &&& p.pattern@[p.pos as int].spec_value() == 0x28
        &&& options::open_i(Parser { pos: (p.pos + 1) as usize, ..p })
    }

    /// `p1` is `p0` with the option setting `(?i)` at its cursor parsed
    /// ([`options::set_caseless`]).
    pub(crate) open spec fn stepped_setting(p0: Self, p1: Self) -> bool {
        options::set_caseless(
            Parser { ok_quantifier: false, prev_expect_cond_assert: 0, ..p0 },
            p1,
            p0.pos,
            (p0.pos + 4) as usize,
        )
    }

    /// `p` has parsed the pieces before piece `i` of the pattern, starting
    /// from the base `p0` ([`seq_base_ok`](Self::seq_base_ok): no node, or
    /// the option setting alone), and is in phase `ph` of that piece:
    /// before it (0); after its item, a quantifier next (1); after its
    /// quantifier, a greed suffix next (2). What is left is a sequence of
    /// pieces; the base's nodes and items stay; the pieces parsed are nodes
    /// of their tokens, each named in the branch by its last node, and
    /// every node past the base is an item or a repeat of the one before
    /// it; every node has `p0`'s options.
    pub(crate) open spec fn rstate(p0: Self, p: Self, i: int, ph: int) -> bool {
        let c = p0.options.compile;
        let pat = p.pattern@;
        let k = p.nodes@.len() as int;
        let n = p.items@.len() as int;
        let s = p0.items@.len() as int;
        let i0 = crate::subset::pre_len(pat);
        let q = i + crate::subset::tok_len(pat, i);
        &&& p.seq_ready_q()
        &&& p.stack@.len() == 0
        &&& p.pattern == p0.pattern
        &&& p.opts == p0.opts
        &&& p.options == p0.options
        &&& p.pattern_options == p0.pattern_options
        &&& p.root == p0.root
        &&& p.branches == p0.branches
        &&& p.start_items == p0.start_items
        &&& s <= n
        &&& s <= k
        &&& forall|e: int| 0 <= e < s ==> #[trigger] p.nodes@[e] == p0.nodes@[e]
        &&& forall|j: int| 0 <= j < s ==> #[trigger] p.items@[j] == p0.items@[j]
        &&& forall|e: int| 0 <= e < k ==> (#[trigger] p.nodes@[e]).options == p0.options
        &&& forall|e: int| s <= e < k ==> crate::subset::ast_sitem(#[trigger] &p.nodes@[e]) || crate::subset::nodes_rep_at(p.nodes@, e)
        &&& crate::subset::rseq_from(pat, i)
        &&& 0 <= i
        &&& 0 <= ph <= 2
        &&& (ph == 0 ==> {
            &&& i == p.pos
            &&& pieces_upto(p.nodes@, p.items@, s, n, k)
            &&& piece_toks(p.nodes@, p.items@, s, n) + crate::subset::pat_rtoks(pat, i, c) == crate::subset::pat_rtoks(pat, i0, c)
        })
        &&& (ph == 1 ==> {
            &&& i < pat.len()
            &&& crate::subset::quant_at(pat, i)
            &&& p.pos == q
            &&& n >= s + 1
            &&& pieces_upto(p.nodes@, p.items@, s, n - 1, k - 1)
            &&& p.items@.last().spec_index() == k - 1
            &&& crate::subset::ast_sitem(&p.nodes@[k - 1])
            &&& crate::subset::ast_item_tok(&p.nodes@[k - 1]) == crate::subset::pat_tok(pat, i, c)
            &&& piece_toks(p.nodes@, p.items@, s, n - 1) + crate::subset::pat_rtoks(pat, i, c) == crate::subset::pat_rtoks(pat, i0, c)
            &&& p.last_repeat is None
            &&& p.ok_quantifier
        })
        &&& (ph == 2 ==> {
            let v = pat[q].spec_value();
            &&& i < pat.len()
            &&& crate::subset::suffix_at(pat, i)
            &&& p.pos == q + 1
            &&& n >= s + 1
            &&& k >= s + 2
            &&& pieces_upto(p.nodes@, p.items@, s, n - 1, k - 2)
            &&& p.items@.last().spec_index() == k - 1
            &&& crate::subset::nodes_rep_at(p.nodes@, k - 1)
            &&& p.nodes@[k - 1].kind matches NodeKind::Repeat(r) && r.min == crate::subset::quant_min(v) && r.max
                == crate::subset::quant_max(v) && r.greed == Greed::Greedy
            &&& crate::subset::ast_item_tok(&p.nodes@[k - 2]) == crate::subset::pat_tok(pat, i, c)
            &&& piece_toks(p.nodes@, p.items@, s, n - 1) + crate::subset::pat_rtoks(pat, i, c) == crate::subset::pat_rtoks(pat, i0, c)
            &&& p.last_repeat == Some(p.items@.last())
        })
    }

    /// A parser about to parse a sequence of pieces, after its `(?i)` if
    /// it has one (`crate::subset::opt_pre`), with options that keep it
    /// one.
    pub(crate) open spec fn seq_begin(&self) -> bool {
        let c = crate::subset::pre_opts(self.pattern@, self.options.compile);
        &&& crate::subset::rseq_pattern(self.pattern@)
        &&& crate::subset::case_ok(self.pattern@, c)
        &&& crate::subset::seq_options(c, self.options.extra)
        &&& crate::subset::seq_options(self.options.compile, self.options.extra)
        &&& crate::subset::seq_options(self.opts.options, self.opts.extra_options)
        &&& self.seq_ready()
        &&& self.pos == 0
        &&& self.stack@.len() == 0
        &&& self.nodes@.len() == 0
        &&& self.items@.len() == 0
        &&& self.branches@.len() == 0
        &&& self.start_items@.len() == 0
        &&& self.root.items_start == 0
        &&& self.root.branches_start == 0
    }

    /// Where a sequence's pieces are parsed from, `pb`, for a parser that
    /// begins one, `p0` ([`seq_begin`](Self::seq_begin)), its pattern
    /// options set: `p0` itself, or after the pattern's `(?i)`.
    pub(crate) open spec fn seq_base(p0: Self, pb: Self) -> bool {
        let pz = Parser { pattern_options: p0.options, ..p0 };
        if crate::subset::opt_pre(p0.pattern@) {
            Self::stepped_setting(pz, pb)
        } else {
            pb == pz
        }
    }

    /// A base the pieces of a sequence are parsed from: options that keep
    /// it one; no node, or the option setting alone, the first item, as
    /// the pattern has a `(?i)` or not; the cursor at the first piece.
    pub(crate) open spec fn seq_base_ok(&self) -> bool {
        &&& crate::subset::case_ok(self.pattern@, self.options.compile)
        &&& crate::subset::seq_options(self.options.compile, self.options.extra)
        &&& self.nodes@.len() == self.items@.len()
        &&& self.items@.len() <= 1
        &&& self.items@.len() == 1 ==> self.items@[0].spec_index() == 0 && self.nodes@[0].kind is SetOptions
            && self.nodes@[0].options == self.options && self.nodes@[0].span.start == 0
        &&& (self.items@.len() == 1) == crate::subset::opt_pre(self.pattern@)
        &&& self.pos == crate::subset::pre_len(self.pattern@)
        &&& self.branches@.len() == 0
        &&& self.start_items@.len() == 0
        &&& self.root.items_start == 0
        &&& self.root.branches_start == 0
    }

    /// What [`run`](Self::run) leaves after a sequence of pieces, with
    /// `root` its root: the AST of a sequence of pieces of the pattern's
    /// tokens ([`crate::subset::ast_is_rseq`]), its option setting at
    /// node 0 for a `(?i)`, every node with the options its pieces are
    /// written under.
    pub(crate) open spec fn parsed_rseq(p0: Self, p: Self, root: NodeId) -> bool {
        let a = Ast { nodes: p.nodes, root, options: p.pattern_options, start_items: p.start_items };
        let o = OptionBits { compile: crate::subset::pre_opts(p0.pattern@, p0.options.compile), extra: p0.options.extra };
        &&& p.pattern == p0.pattern
        &&& p.pattern_options == p0.options
        &&& p.start_items == p0.start_items
        &&& crate::subset::ast_is_rseq(&a)
        &&& crate::subset::ast_rseq_toks(&a) == crate::subset::pat_otoks(p.pattern@, p0.options.compile)
        &&& forall|e: int| 0 <= e < p.nodes@.len() ==> (#[trigger] p.nodes@[e]).options == o
        &&& (crate::subset::ast_pre(&a) == 1) == crate::subset::opt_pre(p.pattern@)
        &&& crate::subset::ast_pre(&a) == 1 ==> p.nodes@[0].span.start == 0
    }

    // ---- A pattern of alternatives and groups ----

    /// Level `l` of the groups open in `p`: 0 the whole pattern, then
    /// the open groups, outermost first.
    pub(crate) open spec fn lv(p: Self, l: int) -> Frame {
        if l == 0 {
            p.root
        } else {
            p.stack@[l - 1]
        }
    }

    /// Where the items of level `l`'s current branch end: where the next
    /// level's start, or at the end.
    pub(crate) open spec fn lv_iend(p: Self, l: int) -> int {
        if l < p.stack@.len() {
            Self::lv(p, l + 1).items_start as int
        } else {
            p.items@.len() as int
        }
    }

    /// Where level `l`'s finished branches end.
    pub(crate) open spec fn lv_bend(p: Self, l: int) -> int {
        if l < p.stack@.len() {
            Self::lv(p, l + 1).branches_start as int
        } else {
            p.branches@.len() as int
        }
    }

    /// The items of level `l`'s current branch.
    #[verifier::opaque]
    pub(crate) open spec fn lv_items(p: Self, l: int) -> Seq<NodeId> {
        p.items@.subrange(Self::lv(p, l).items_start as int, Self::lv_iend(p, l))
    }

    /// Level `l`'s finished branches.
    #[verifier::opaque]
    pub(crate) open spec fn lv_brs(p: Self, l: int) -> Seq<NodeId> {
        p.branches@.subrange(Self::lv(p, l).branches_start as int, Self::lv_bend(p, l))
    }

    /// The elements level `l` has parsed: its `(?:` (but for the whole
    /// pattern), its finished branches, each with the `|` after it, and
    /// the current branch's pieces.
    pub(crate) open spec fn lv_toks(p: Self, l: int) -> Seq<crate::subset::GTok> {
        Self::lv_head(p, l) + crate::subset::lts(p.nodes@, Self::lv_items(p, l), 0)
    }

    /// The elements level `l` parsed before its current branch: its `(?:`
    /// or `(` (but for the whole pattern), and its finished branches, each
    /// with the `|` after it.
    pub(crate) open spec fn lv_head(p: Self, l: int) -> Seq<crate::subset::GTok> {
        (if l > 0 {
            seq![crate::subset::GTok::Open(Self::lv(p, l).kind is Capture)]
        } else {
            Seq::empty()
        }) + crate::subset::lts(p.nodes@, Self::lv_brs(p, l), 1) + (if Self::lv_brs(p, l).len() > 0 {
            seq![crate::subset::GTok::Bar]
        } else {
            Seq::empty()
        })
    }

    /// The elements the levels below `n` have parsed, outermost first.
    pub(crate) open spec fn st_toks(p: Self, n: int) -> Seq<crate::subset::GTok>
        decreases n,
    {
        if n <= 0 {
            Seq::empty()
        } else {
            Self::st_toks(p, n - 1) + Self::lv_toks(p, n - 1)
        }
    }

    /// The finished subtrees of the levels below `n`, in the order they
    /// were parsed: each level's branches, then its current branch's
    /// items.
    pub(crate) open spec fn st_roots(p: Self, n: int) -> Seq<NodeId>
        decreases n,
    {
        if n <= 0 {
            Seq::empty()
        } else {
            Self::st_roots(p, n - 1) + Self::lv_brs(p, n - 1) + Self::lv_items(p, n - 1)
        }
    }

    /// Where level `l`'s `(` is, when the group captures (never the whole
    /// pattern).
    pub(crate) open spec fn lv_chead(p: Self, l: int) -> Seq<int> {
        if l > 0 && Self::lv(p, l).kind is Capture {
            seq![Self::lv(p, l).start as int]
        } else {
            Seq::empty()
        }
    }

    /// Where level `l`'s capturing groups start, in the order of their
    /// `(`: its own ([`lv_chead`](Self::lv_chead)), then those of its
    /// finished branches, then those of its current branch's pieces.
    #[verifier::opaque]
    pub(crate) open spec fn lv_caps(p: Self, l: int) -> Seq<int> {
        Self::lv_chead(p, l) + lccaps(p.nodes@, Self::lv_brs(p, l), 1) + lccaps(p.nodes@, Self::lv_items(p, l), 0)
    }

    /// Where the capturing groups the levels below `n` have parsed start,
    /// outermost first.
    #[verifier::opaque]
    pub(crate) open spec fn st_caps(p: Self, n: int) -> Seq<int>
        decreases n,
    {
        if n <= 0 {
            Seq::empty()
        } else {
            Self::st_caps(p, n - 1) + Self::lv_caps(p, n - 1)
        }
    }

    /// The groups counted are the capturing `(`s among the elements
    /// parsed.
    #[verifier::opaque]
    pub(crate) open spec fn counted(p: Self) -> bool {
        p.capture_count == crate::subset::ncap(Self::st_toks(p, p.stack@.len() as int + 1))
    }

    /// The capturing groups parsed start in the order of their `(`, each
    /// before the cursor.
    #[verifier::opaque]
    pub(crate) open spec fn caps_ok(p: Self) -> bool {
        let s = Self::st_caps(p, p.stack@.len() as int + 1);
        &&& crate::subset::sincr(s)
        &&& forall|j: int| 0 <= j < s.len() ==> #[trigger] s[j] < p.pos
    }

    /// The open groups of `p` are ones of a pattern of alternatives and
    /// groups opened with the options `o`, unchanged since; every level's
    /// items and branches are in order on the stacks.
    pub(crate) open spec fn glv_ok(p: Self, o: OptionBits) -> bool {
        &&& p.root.items_start == 0
        &&& p.root.branches_start == 0
        &&& p.root.reset is None
        &&& lv_mono(p)
        &&& lv_frames(p.stack@, o)
    }

    /// What `p` keeps, starting from the base `p0`, while it parses a
    /// pattern of alternatives and groups: the base's settings; open groups
    /// as [`glv_ok`](Self::glv_ok) says; every node with `p0`'s options;
    /// and the finished subtrees ([`st_roots`](Self::st_roots)), one after
    /// another, all the nodes ([`crate::subset::gws`]).
    pub(crate) open spec fn gcore(p0: Self, p: Self) -> bool {
        let d = p.stack@.len() as int;
        let k = p.nodes@.len() as int;
        &&& p.seq_ready_q()
        &&& p.pattern == p0.pattern
        &&& p.opts == p0.opts
        &&& p.options == p0.options
        &&& p.pattern_options == p0.pattern_options
        &&& p.start_items == p0.start_items
        &&& Self::glv_ok(p, p0.options)
        &&& nodes_opts(p.nodes@, p0.options)
        &&& items_ok(p.nodes@, p.items@)
        &&& ids_below(p.branches@, k)
        &&& crate::subset::gws(p.nodes@, Self::st_roots(p, d + 1), 0, k, 1)
    }

    /// The groups open in `p`, outermost first: `true` for a capturing one.
    pub(crate) open spec fn lv_cs(p: Self) -> Seq<bool> {
        frame_cs(p.stack@)
    }

    /// `p` has parsed a pattern of alternatives and groups up to piece or
    /// element `i`, starting from the base `p0` ([`gcore`](Self::gcore)),
    /// in phase `ph` of it: before it (0); after a piece's item, its
    /// quantifier next (1); after its quantifier, a greed suffix next (2);
    /// after a non-capturing group's `)` at `i`, its `?` next (3).
    /// The open groups are the pattern's at `i`, and the elements parsed
    /// ([`st_toks`](Self::st_toks)) the pattern's before `i`.
    pub(crate) open spec fn gstate(p0: Self, p: Self, i: int, ph: int) -> bool {
        let c = p0.options.compile;
        let pat = p.pattern@;
        let d = p.stack@.len() as int;
        let k = p.nodes@.len() as int;
        let lim = p.opts.parens_nest_limit as int;
        let toks = Self::st_toks(p, d + 1);
        let full = crate::subset::pat_gtoks(pat, 0, c);
        let q = i + crate::subset::tok_len(pat, i);
        &&& Self::gcore(p0, p)
        &&& Self::counted(p)
        &&& Self::caps_ok(p)
        &&& 0 <= i
        &&& 0 <= ph <= 3
        &&& (ph == 0 ==> {
            &&& i == p.pos
            &&& crate::subset::gfrom(pat, i, Self::lv_cs(p), Self::lv_items(p, d).len() == 0, lim)
            &&& toks + crate::subset::pat_gtoks(pat, i, c) == full
        })
        &&& (ph == 3 ==> {
            &&& p.pos == i + 1
            &&& crate::subset::close_at(pat, i)
            &&& crate::subset::qmark_at(pat, i + 1)
            &&& crate::subset::gfrom(pat, i + 2, Self::lv_cs(p), false, lim)
            &&& c & opt::UNGREEDY == 0
            &&& Self::lv_items(p, d).len() >= 1
            &&& k >= 2
            &&& p.items@.last().spec_index() == k - 1
            &&& p.nodes@[k - 1].kind matches NodeKind::Group(g) && (g.kind is NonCapture || crate::subset::acap(p.nodes@[k - 1]))
                && g.child.spec_index() == k - 2
            &&& toks.len() >= 1
            &&& toks.last() == crate::subset::GTok::Close(false)
            &&& toks.drop_last() + crate::subset::pat_gtoks(pat, i, c) == full
            &&& p.last_repeat is None
            &&& p.ok_quantifier
        })
        &&& (1 <= ph <= 2 ==> {
            &&& i < pat.len()
            &&& crate::subset::gitem_at(pat, i)
            &&& crate::subset::quant_at(pat, i)
            &&& crate::subset::gfrom(pat, i + crate::subset::piece_len(pat, i), Self::lv_cs(p), false, lim)
            &&& Self::lv_items(p, d).len() >= 1
            &&& p.items@.last().spec_index() == k - 1
            &&& toks.len() >= 1
            &&& toks.last() is P
            &&& toks.drop_last() + crate::subset::pat_gtoks(pat, i, c) == full
        })
        &&& (ph == 1 ==> {
            &&& p.pos == q
            &&& crate::subset::ast_gitem(&p.nodes@[k - 1])
            &&& crate::subset::ast_item_tok(&p.nodes@[k - 1]) == crate::subset::pat_tok(pat, i, c)
            &&& p.last_repeat is None
            &&& p.ok_quantifier
        })
        &&& (ph == 2 ==> {
            let v = pat[q].spec_value();
            &&& crate::subset::suffix_at(pat, i)
            &&& p.pos == q + 1
            &&& crate::subset::gnodes_rep_at(p.nodes@, k - 1)
            &&& p.nodes@[k - 1].kind matches NodeKind::Repeat(r) && r.min == crate::subset::quant_min(v) && r.max
                == crate::subset::quant_max(v) && r.greed == Greed::Greedy
            &&& crate::subset::ast_item_tok(&p.nodes@[k - 2]) == crate::subset::pat_tok(pat, i, c)
            &&& p.last_repeat == Some(p.items@.last())
        })
    }

    /// A parser about to parse a pattern of alternatives and groups that
    /// is no sequence of pieces, with options that keep its pieces
    /// sequences' and its groups within the nesting limit.
    pub(crate) open spec fn gseq_begin(&self) -> bool {
        &&& crate::subset::gpattern(self.pattern@, self.opts.parens_nest_limit as int)
        &&& !crate::subset::rseq_pattern(self.pattern@)
        &&& crate::subset::case_ok(self.pattern@, self.options.compile)
        &&& crate::subset::seq_options(self.options.compile, self.options.extra)
        &&& crate::subset::seq_options(self.opts.options, self.opts.extra_options)
        &&& crate::subset::gcap_fit(self.pattern@, self.options.compile)
        &&& self.capture_count == 0
        &&& self.seq_ready()
        &&& self.stack@.len() == 0
        &&& self.pos == 0
        &&& self.nodes@.len() == 0
        &&& self.items@.len() == 0
        &&& self.branches@.len() == 0
        &&& self.start_items@.len() == 0
        &&& self.root.items_start == 0
        &&& self.root.branches_start == 0
        &&& self.root.reset is None
    }

    /// What [`run`](Self::run) leaves after a pattern of alternatives and
    /// groups, with `root` its root: its AST
    /// ([`crate::subset::ast_is_gseq`] but for the pattern options) of the
    /// pattern's elements, every node with the caller's options.
    pub(crate) open spec fn parsed_gseq(p0: Self, p: Self, root: NodeId) -> bool {
        let r = root.spec_index() as int;
        &&& p.pattern == p0.pattern
        &&& p.pattern_options == p0.options
        &&& p.start_items == p0.start_items
        &&& r == p.nodes@.len() - 1
        &&& crate::subset::gw(p.nodes@, r, 0, 2)
        &&& crate::subset::gt(p.nodes@, r, 2) == crate::subset::pat_gtoks(p.pattern@, 0, p0.options.compile)
        &&& forall|e: int| 0 <= e < p.nodes@.len() ==> (#[trigger] p.nodes@[e]).options == p0.options
        &&& crate::subset::sincr(crate::subset::cstarts(p.nodes@, crate::subset::gcaps(p.nodes@, r, 2)))
    }

    /// A decimal digit is at `i`.
    pub(crate) open spec fn digit_at_spec(&self, i: int) -> bool {
        0 <= i < self.pattern@.len() && byte_is_digit(self.bytes()[i])
    }

    fn new(pattern: &'p [U], opts: &'p ParseOptions, options: u32) -> (p: Parser<'p, U>)
        ensures
            p.inv(),
            p.pattern == pattern,
            p.pos == 0,
            p.opts == opts,
            options & opt::EXTENDED_MORE == 0 ==> p.options == (OptionBits { compile: options, extra: opts.extra_options }),
            p.pattern_options == p.options,
            p.stack@.len() == 0 && !p.in_quote && p.expect_cond_assert == 0 && p.last_repeat is None && p.verbs.quiet(),
            p.nodes@.len() == 0 && p.items@.len() == 0 && p.branches@.len() == 0 && p.start_items@.len() == 0,
            p.root.items_start == 0 && p.root.branches_start == 0 && p.root.reset is None,
            p.options_state.newline is None,
            p.capture_count == 0,
    {
        units_len(pattern);
        let mut options = OptionBits {
            compile: options,
            extra: opts.extra_options,
        };
        // PCRE2_EXTENDED_MORE implies PCRE2_EXTENDED.
        if options.compile & opt::EXTENDED_MORE != 0 {
            options.compile |= opt::EXTENDED;
        }
        Parser {
            pattern,
            pos: 0,
            opts,
            options,
            pattern_options: options,
            start_items: Vec::new(),
            capture_count: 0,
            names: NameCollector::default(),
            expect_cond_assert: 0,
            prev_expect_cond_assert: 0,
            class: class::State::new(),
            options_state: options::State::new(),
            groups: groups::State::default(),
            verbs: verbs::State::new(),
            tables: Tables::default(),
            nodes: Vec::new(),
            root: Frame::new(GroupKind::NonCapture, 0, 0, options, 0, 0),
            items: Vec::new(),
            branches: Vec::new(),
            stack: Vec::new(),
            ok_quantifier: false,
            last_repeat: None,
            in_quote: false,
        }
    }

    // ---- Cursor ----

    /// True in UTF mode.
    pub(crate) fn utf(&self) -> (r: bool)
        ensures
            r == (self.options.compile & opt::UTF != 0),
    {
        self.options.compile & opt::UTF != 0
    }

    /// Whether the tables' `ctypes` entry for character or code unit `c`
    /// has `bit` (never from 256, upstream's `MAX_255` checks).
    pub(crate) fn is_ctype(&self, c: u32, bit: u8) -> bool {
        self.tables.ctypes(c) & bit != 0
    }

    /// The value of the code unit at offset `i`, if `i` is inside the
    /// pattern.
    pub(crate) fn unit(&self, i: usize) -> (r: Option<u32>)
        ensures
            self.pattern@.len() <= isize::MAX,
            r == (if i < self.pattern@.len() {
                Some(self.pattern@[i as int].spec_value())
            } else {
                None::<u32>
            }),
    {
        units_len(self.pattern);
        proof {
            assert(self.pattern@.len() == self.pattern.len());
        }
        self.pattern.get(i).map(|u: &U| -> (v: u32)
            ensures
                v == u.spec_value(),
            { u.value() })
    }

    /// The code unit at offset `i` as a byte for matching syntax
    /// ([`syntax_byte`]: a unit above 0xff reads as 0xff).
    pub(crate) fn at(&self, i: usize) -> (r: Option<u8>)
        ensures
            self.pattern@.len() <= isize::MAX,
            r == (if i < self.pattern@.len() {
                Some(self.bytes()[i as int])
            } else {
                None::<u8>
            }),
    {
        self.unit(i).map(syntax_byte)
    }

    /// The code unit `n` places after the cursor, as [`Parser::at`] reads
    /// it.
    pub(crate) fn peek(&self, n: usize) -> (r: Option<u8>)
        ensures
            r == (if self.pos + n < self.pattern@.len() {
                Some(self.bytes()[self.pos + n])
            } else {
                None::<u8>
            }),
    {
        units_len(self.pattern);
        self.at(self.pos.checked_add(n)?)
    }

    /// The value of the code unit `n` places after the cursor.
    pub(crate) fn peek_unit(&self, n: usize) -> (r: Option<u32>)
        ensures
            r == (if self.pos + n < self.pattern@.len() {
                Some(self.pattern@[self.pos + n].spec_value())
            } else {
                None::<u32>
            }),
    {
        units_len(self.pattern);
        self.unit(self.pos.checked_add(n)?)
    }

    /// Do the code units at offset `i` spell the ASCII `text`? (A `get`,
    /// `zip` and `all`.)
    pub(crate) fn starts_with_at(&self, i: usize, text: &[u8]) -> (r: bool)
        ensures
            r <==> (i + text@.len() <= self.pattern@.len() && forall|k: int|
                0 <= k < text@.len() ==> self.pattern@[i + k].spec_value() == text@[k] as u32),
    {
        if i > self.pattern.len() || self.pattern.len() - i < text.len() {
            return false;
        }
        let Some(rest) = self.pattern.get(i..i + text.len()) else {
            return false;
        };
        let mut k: usize = 0;
        // Both bounds in the guard, so that neither index needs a check.
        while k < rest.len() && k < text.len()
            invariant
                i + text@.len() <= self.pattern@.len(),
                rest@ == self.pattern@.subrange(i as int, i + text@.len()),
                k <= text@.len(),
                forall|j: int| 0 <= j < k ==> self.pattern@[i + j].spec_value() == text@[j] as u32,
            decreases text@.len() - k,
        {
            if rest[k].value() != u32::from(text[k]) {
                return false;
            }
            k += 1;
        }
        true
    }

    /// The code units `start..end`, widened to `u32` (design 4.9). The
    /// copy is input-sized, so allocation failure is `ERROR_HEAP_FAILED`.
    /// (A `map` and `extend`.)
    pub(crate) fn units(&self, start: usize, end: usize) -> (r: Result<Box<[u32]>, ParseError>)
        ensures
            r matches Ok(b) ==> (start <= end <= self.pattern@.len() ==> b@
                == self.pattern@.subrange(start as int, end as int).map_values(
                |u: U| u.spec_value(),
            )),
            r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED && e.offset
                <= self.pattern@.len(),
    {
        let src: &[U] = match self.pattern.get(start..end) {
            Some(s) => s,
            None => &[],
        };
        let mut out = Vec::new();
        if crate::room::try_reserve_exact(&mut out, src.len()).is_err() {
            return Err(self.error(codes::ERROR_HEAP_FAILED, end));
        }
        let mut k: usize = 0;
        while k < src.len()
            invariant
                k <= src@.len(),
                out@ == src@.subrange(0, k as int).map_values(|u: U| u.spec_value()),
                crate::room::spec_capacity(&out) >= src@.len(),
            decreases src@.len() - k,
        {
            crate::room::push_within(&mut out, src[k].value());
            proof {
                assert(src@.subrange(0, k + 1).map_values(|u: U| u.spec_value()) =~= src@.subrange(
                    0,
                    k as int,
                ).map_values(|u: U| u.spec_value()).push(src@[k as int].spec_value()));
            }
            k += 1;
        }
        proof {
            assert(src@.subrange(0, src@.len() as int) =~= src@);
        }
        match crate::room::try_boxed(out) {
            Some(b) => Ok(b),
            None => Err(self.error(codes::ERROR_HEAP_FAILED, end)),
        }
    }

    /// Code units left after the cursor.
    pub(crate) fn remaining(&self) -> (r: usize)
        ensures
            r == (if self.pos <= self.pattern@.len() {
                self.pattern@.len() - self.pos
            } else {
                0
            }),
    {
        self.pattern.len().saturating_sub(self.pos)
    }

    /// True at the end of the pattern.
    pub(crate) fn at_end(&self) -> (r: bool)
        ensures
            r == (self.pos >= self.pattern@.len()),
    {
        self.pos >= self.pattern.len()
    }

    /// The character at offset `i` and its length in code units, decoding
    /// UTF in UTF mode with the width's total decoder (`CodeUnit::decode`):
    /// a malformed sequence yields its first code unit's value, with
    /// length 1. `None` at the end of the pattern.
    pub(crate) fn char_at(&self, i: usize) -> (r: Option<(u32, usize)>)
        ensures
            r is None <==> i >= self.pattern@.len(),
            r matches Some((_, len)) ==> 1 <= len && i + len <= self.pattern@.len(),
            r matches Some((c, len)) ==> {
                &&& (self.options.compile & opt::UTF == 0 || self.pattern@[i as int].spec_single())
                    ==> c == self.pattern@[i as int].spec_value() && len == 1
                &&& (c == self.pattern@[i as int].spec_value() && len == 1) || (self.options.compile
                    & opt::UTF != 0 && c <= 0x10_ffff && !(0xd800 <= c <= 0xdfff))
                &&& c < 0x80 ==> c == self.pattern@[i as int].spec_value() && len == 1
            },
            self.pattern@.len() <= isize::MAX,
    {
        units_len(self.pattern);
        let u0 = *self.pattern.get(i)?;
        if !self.utf() || u0.is_single() {
            return Some((u0.value(), 1));
        }
        proof {
            U::lemma_wide_decode(self.pattern@, i as int);
        }
        match U::decode(self.pattern, i)? {
            (Decoded::Char(c), len) => Some((u32::from(c), len)),
            (Decoded::Invalid, _) => Some((u0.value(), 1)),
        }
    }

    /// Reads the character at the cursor and advances past it.
    pub(crate) fn next_char(&mut self) -> (r: Option<u32>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).pattern == old(self).pattern,
            r is None ==> final(self).pos == old(self).pos && old(self).pos >= old(self).pattern@.len(),
            r is Some ==> final(self).pos > old(self).pos,
            final(self).options == old(self).options,
            final(self).moved_on(*old(self)),
            final(self).stack@.len() == old(self).stack@.len(),
            final(self).class.scans == old(self).class.scans,
            r matches Some(c) ==> (c < 0x80 ==> c == old(self).pattern@[old(self).pos as int].spec_value() && final(self).pos
                == old(self).pos + 1),
            old(self).options.compile & opt::UTF == 0 && old(self).pos < old(self).pattern@.len() ==> {
                &&& r == Some(old(self).pattern@[old(self).pos as int].spec_value())
                &&& final(self).pos == old(self).pos + 1
                &&& *final(self) == (Parser { pos: final(self).pos, ..*old(self) })
            },
    {
        let (c, len) = self.char_at(self.pos)?;
        self.pos = self.pos.saturating_add(len);
        Some(c)
    }

    /// The offset after the character at `i` (upstream's FORWARDCHARTEST):
    /// one code unit, plus any UTF continuation units (UTF-8 continuation
    /// bytes, a UTF-16 low surrogate).
    ///
    /// Its loop steps once per continuation unit it moves over, so from
    /// `i` inside the pattern it takes `r - i - 1` steps, each over a
    /// continuation unit, and none outside UTF mode (PW3).
    pub(crate) fn forward_char(&self, i: usize) -> (r: usize)
        ensures
            r <= self.pattern@.len(),
            i < self.pattern@.len() ==> r > i,
            i < self.pattern@.len() ==> forall|j: int| i < j < r ==> (#[trigger] self.pattern@[j]).spec_continuation(),
            i < self.pattern@.len() && self.options.compile & opt::UTF == 0 ==> r == i + 1,
    {
        let ghost i0 = i;
        proof {
            assert(self.pattern@.len() == self.pattern.len());
        }
        let mut i = i.saturating_add(1).min(self.pattern.len());
        let ghost start = i as int;
        let ghost mut steps: int = 0;
        if self.utf() {
            while i < self.pattern.len() && self.pattern[i].is_continuation()
                invariant
                    self.pattern@.len() == self.pattern.len(),
                    start <= i <= self.pattern@.len(),
                    i0 < self.pattern@.len() ==> start == i0 + 1,
                    steps == i - start,
                    forall|j: int| start <= j < i ==> (#[trigger] self.pattern@[j]).spec_continuation(),
                decreases self.pattern@.len() - i,
            {
                proof {
                    steps = steps + 1;
                }
                i += 1;
            }
        }
        proof {
            assert(i0 < self.pattern@.len() ==> steps == i - i0 - 1);
        }
        i
    }

    /// An error at offset `offset`, clamped to the pattern length.
    pub(crate) fn error(&self, code: i32, offset: usize) -> (e: ParseError)
        ensures
            e.code == code,
            e.offset == (if offset < self.pattern@.len() {
                offset
            } else {
                self.pattern@.len() as usize
            }),
    {
        ParseError {
            code,
            offset: offset.min(self.pattern.len()),
        }
    }

    /// An error at the cursor.
    pub(crate) fn error_here(&self, code: i32) -> (e: ParseError)
        ensures
            e.code == code,
            e.offset == (if self.pos < self.pattern@.len() {
                self.pos
            } else {
                self.pattern@.len() as usize
            }),
    {
        self.error(code, self.pos)
    }

    // ---- Building ----

    /// Adds a node spanning `start..` the cursor, with the current options.
    pub(crate) fn add_node(&mut self, kind: NodeKind, start: usize) -> (r: Result<NodeId, ParseError>)
        ensures
            final(self).unmoved(*old(self)),
            final(self).stack@.len() == old(self).stack@.len(),
            r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED,
            r matches Ok(id) ==> {
                &&& id.spec_index() == old(self).nodes@.len()
                &&& final(self).nodes@.drop_last() == old(self).nodes@
                &&& final(self).nodes@.len() == old(self).nodes@.len() + 1
                &&& final(self).nodes@.last().kind == kind
                &&& final(self).nodes@.last().options == old(self).options
                &&& final(self).nodes@.last().span == (Span { start, end: old(self).pos })
                &&& *final(self) == (Parser { nodes: final(self).nodes, ..*old(self) })
            },
    {
        self.add_node_span(kind, Span::new(start, self.pos))
    }

    /// Adds a node with an explicit span.
    pub(crate) fn add_node_span(
        &mut self,
        kind: NodeKind,
        span: Span,
    ) -> (r: Result<NodeId, ParseError>)
        ensures
            final(self).unmoved(*old(self)),
            final(self).stack@.len() == old(self).stack@.len(),
            r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED,
            r matches Ok(id) ==> {
                &&& id.spec_index() == old(self).nodes@.len()
                &&& final(self).nodes@ == old(self).nodes@.push(Node { kind, span, options: old(self).options })
                &&& *final(self) == (Parser { nodes: final(self).nodes, ..*old(self) })
            },
    {
        let id = NodeId::new(self.nodes.len());
        let node = Node {
            kind,
            span,
            options: self.options,
        };
        try_push(&mut self.nodes, node, self.pos)?;
        Ok(id)
    }

    /// The node with id `id`.
    pub(crate) fn node(&self, id: NodeId) -> Option<&Node> {
        self.nodes.get(id.index())
    }

    /// The node with id `id`, mutably.
    pub(crate) fn node_mut(&mut self, id: NodeId) -> (r: Option<&mut Node>)
        ensures
            final(self).unmoved(*old(self)),
            final(self).stack@.len() == old(self).stack@.len(),
    {
        self.nodes.get_mut(id.index())
    }

    /// The innermost open group, or the whole pattern.
    fn top(&mut self) -> (r: &mut Frame)
        ensures
            final(self).unmoved(*old(self)),
            final(self).stack@.len() == old(self).stack@.len(),
            *r == old(self).top_spec(),
            old(self).stack@.len() > 0 ==> final(self).stack@ == old(self).stack@.update(
                old(self).stack@.len() - 1,
                *final(r),
            ) && final(self).root == old(self).root,
            old(self).stack@.len() == 0 ==> final(self).root == *final(r) && final(self).stack@ == old(self).stack@,
            *final(self) == (Parser { stack: final(self).stack, root: final(self).root, ..*old(self) }),
    {
        match self.stack.last_mut() {
            Some(f) => f,
            None => &mut self.root,
        }
    }

    /// Appends node `id` to the current branch. `quantifiable` says whether
    /// a quantifier may follow it.
    pub(crate) fn push_node(&mut self, id: NodeId, quantifiable: bool) -> (r: Result<(), ParseError>)
        ensures
            final(self).unmoved(*old(self)),
            final(self).stack@.len() == old(self).stack@.len(),
            r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED,
            r is Ok ==> final(self).items@ == old(self).items@.push(id)
                && *final(self) == (Parser { items: final(self).items, ok_quantifier: quantifiable, ..*old(self) }),
    {
        let pos = self.pos;
        try_push(&mut self.items, id, pos)?;
        self.ok_quantifier = quantifiable;
        Ok(())
    }

    /// Adds an item that may be quantified (spanning `start..` the cursor)
    /// to the current branch.
    pub(crate) fn push_atom(&mut self, kind: NodeKind, start: usize) -> (r: Result<NodeId, ParseError>)
        ensures
            final(self).unmoved(*old(self)),
            final(self).stack@.len() == old(self).stack@.len(),
            r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED,
            r matches Ok(id) ==> {
                &&& id.spec_index() == old(self).nodes@.len()
                &&& final(self).nodes@.drop_last() == old(self).nodes@
                &&& final(self).nodes@.len() == old(self).nodes@.len() + 1
                &&& final(self).nodes@.last().kind == kind
                &&& final(self).nodes@.last().options == old(self).options
                &&& final(self).nodes@.last().span == (Span { start, end: old(self).pos })
                &&& final(self).items@ == old(self).items@.push(id)
                &&& *final(self) == (Parser { nodes: final(self).nodes, items: final(self).items, ok_quantifier: true, ..*old(self) })
            },
    {
        let id = self.add_node(kind, start)?;
        self.push_node(id, true)?;
        Ok(id)
    }

    /// Adds an item that may not be quantified to the current branch.
    pub(crate) fn push_item(&mut self, kind: NodeKind, start: usize) -> (r: Result<NodeId, ParseError>)
        ensures
            final(self).unmoved(*old(self)),
            final(self).stack@.len() == old(self).stack@.len(),
            r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED,
            r matches Ok(id) ==> {
                &&& id.spec_index() == old(self).nodes@.len()
                &&& final(self).nodes@ == old(self).nodes@.push(Node { kind, span: Span { start, end: old(self).pos }, options: old(self).options })
                &&& final(self).items@ == old(self).items@.push(id)
                &&& *final(self) == (Parser { nodes: final(self).nodes, items: final(self).items, ok_quantifier: false, ..*old(self) })
            },
    {
        let id = self.add_node(kind, start)?;
        self.push_node(id, false)?;
        Ok(id)
    }

    /// Opens a group whose `(` is at `start`; its body starts at the cursor.
    /// The current options are saved and restored at the matching `)`.
    pub(crate) fn open_group(&mut self, kind: GroupKind, start: usize) -> (r: Result<(), ParseError>)
        ensures
            final(self).unmoved(*old(self)),
            r is Ok ==> final(self).stack@.len() == old(self).stack@.len() + 1,
            r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED,
            r is Ok && (kind is NonCapture || kind is Capture) ==> final(self).stack@ == old(self).stack@.push(
                Frame {
                    kind,
                    start,
                    body_start: old(self).pos,
                    saved_options: old(self).options,
                    branches_start: old(self).branches.len(),
                    items_start: old(self).items.len(),
                    branch_start: old(self).pos,
                    reset: None,
                    quantifiable: true,
                },
            ) && *final(self) == (Parser { stack: final(self).stack, ..*old(self) }),
    {
        let mut frame = Frame::new(kind, start, self.pos, self.options, self.branches.len(), self.items.len());
        match frame.kind {
            GroupKind::BranchReset => {
                frame.reset = Some((self.capture_count, self.capture_count));
            }
            // An assertion that is a condition may not be quantified.
            GroupKind::Lookaround { .. } if self.prev_expect_cond_assert > 0 => {
                frame.quantifiable = false;
            }
            GroupKind::ScanSubstring { .. } if self.prev_expect_cond_assert > 0 => {
                frame.quantifiable = false;
            }
            _ => {}
        }
        let pos = self.pos;
        try_push(&mut self.stack, frame, pos)
    }

    /// Counts a new capturing group (`ERROR_TOO_MANY_CAPTURES` past
    /// [`MAX_GROUP_NUMBER`], at the cursor).
    pub(crate) fn count_capture(&mut self) -> (r: Result<(), ParseError>)
        ensures
            final(self).unmoved(*old(self)),
            final(self).stack@.len() == old(self).stack@.len(),
            old(self).capture_count < MAX_GROUP_NUMBER ==> r is Ok && *final(self) == (Parser {
                capture_count: (old(self).capture_count + 1) as u32,
                ..*old(self)
            }),
    {
        if self.capture_count >= MAX_GROUP_NUMBER {
            return Err(self.error_here(codes::ERROR_TOO_MANY_CAPTURES));
        }
        self.capture_count += 1;
        Ok(())
    }

    /// The innermost open group, or the whole pattern, to read.
    fn top_ref(&self) -> (r: &Frame)
        ensures
            self.stack@.len() == 0 ==> *r == self.root,
            *r == self.top_spec(),
    {
        match self.stack.last() {
            Some(f) => f,
            None => &self.root,
        }
    }

    /// Turns the current branch into one node; `end` is where it stops.
    fn finish_branch(&mut self, end: usize) -> (r: Result<NodeId, ParseError>)
        ensures
            crate::subset::heap_only(r),
            final(self).unmoved(*old(self)),
            final(self).stack@.len() == old(self).stack@.len(),
            old(self).stack@.len() == 0 && old(self).root.items_start == 0 ==> (r matches Ok(id) ==> {
                let n = old(self).items@.len();
                &&& final(self).root == old(self).root
                &&& final(self).branches == old(self).branches
                &&& final(self).pattern_options == old(self).pattern_options
                &&& final(self).start_items == old(self).start_items
                &&& (n == 0 ==> final(self).nodes@.len() == old(self).nodes@.len() + 1
                    && final(self).nodes@.drop_last() == old(self).nodes@ && final(self).nodes@.last().kind is Empty
                    && final(self).nodes@.last().options == old(self).options
                    && id.spec_index() == old(self).nodes@.len())
                &&& (n == 1 ==> final(self).nodes@ == old(self).nodes@ && id == old(self).items@[0])
                &&& (n >= 2 ==> final(self).nodes@.len() == old(self).nodes@.len() + 1
                    && final(self).nodes@.drop_last() == old(self).nodes@
                    && final(self).nodes@.last().options == old(self).options
                    && (final(self).nodes@.last().kind matches NodeKind::Concat(v) && v@ == old(self).items@)
                    && id.spec_index() == old(self).nodes@.len())
            }),
            (r matches Ok(id) ==> {
                &&& Self::branched(*old(self), final(self).nodes@, final(self).items@, id)
                &&& *final(self) == (Parser { nodes: final(self).nodes, items: final(self).items, ..*old(self) })
            }),
    {
        let ghost p0 = *self;
        let frame = self.top_ref();
        let start = frame.items_start;
        let span = Span::new(frame.branch_start, end);
        let n = self.items.len();
        if n <= start {
            let r = self.add_node_span(NodeKind::Empty, span);
            proof {
                if r is Ok {
                    assert(self.nodes@.drop_last() =~= p0.nodes@);
                }
            }
            return r;
        }
        if n - start == 1 {
            return match self.items.pop() {
                Some(only) => Ok(only),
                None => self.add_node_span(NodeKind::Empty, span),
            };
        }
        let pos = self.pos;
        let items = take_tail(&mut self.items, start, pos)?;
        let r = self.add_node_span(NodeKind::Concat(items), span);
        proof {
            if r is Ok {
                assert(self.nodes@.drop_last() =~= p0.nodes@);
            }
        }
        r
    }

    /// Turns the current group's branches into its body node.
    fn finish_body(&mut self, end: usize) -> (r: Result<NodeId, ParseError>)
        ensures
            crate::subset::heap_only(r),
            final(self).unmoved(*old(self)),
            final(self).stack@.len() == old(self).stack@.len(),
            old(self).stack@.len() == 0 && old(self).root.items_start == 0 && old(self).root.branches_start == 0
                && old(self).branches@.len() == 0 ==> (r matches Ok(id) ==> {
                let n = old(self).items@.len();
                &&& final(self).pattern_options == old(self).pattern_options
                &&& final(self).start_items == old(self).start_items
                &&& (n == 0 ==> final(self).nodes@.len() == old(self).nodes@.len() + 1
                    && final(self).nodes@.drop_last() == old(self).nodes@ && final(self).nodes@.last().kind is Empty
                    && final(self).nodes@.last().options == old(self).options
                    && id.spec_index() == old(self).nodes@.len())
                &&& (n == 1 ==> final(self).nodes@ == old(self).nodes@ && id == old(self).items@[0])
                &&& (n >= 2 ==> final(self).nodes@.len() == old(self).nodes@.len() + 1
                    && final(self).nodes@.drop_last() == old(self).nodes@
                    && final(self).nodes@.last().options == old(self).options
                    && (final(self).nodes@.last().kind matches NodeKind::Concat(v) && v@ == old(self).items@)
                    && id.spec_index() == old(self).nodes@.len())
            }),
            old(self).top_spec().items_start <= old(self).items@.len() && old(self).top_spec().branches_start
                <= old(self).branches@.len() ==> (r matches Ok(id) ==> Self::bodied(*old(self), final(self).nodes@, final(self).items@, final(self).branches@, id)
                && *final(self) == (Parser { nodes: final(self).nodes, items: final(self).items, branches: final(self).branches, ..*old(self) })),
    {
        let ghost p0 = *self;
        let branch = self.finish_branch(end)?;
        let ghost p1 = *self;
        let pos = self.pos;
        let frame = self.top_ref();
        let start = frame.branches_start;
        let span = Span::new(frame.body_start, end);
        if self.branches.len() <= start {
            return Ok(branch);
        }
        try_push(&mut self.branches, branch, pos)?;
        let branches = take_tail(&mut self.branches, start, pos)?;
        proof {
            if p0.top_spec().items_start <= p0.items@.len() {
                assert(branches@.drop_last() =~= p0.branches@.subrange(start as int, p0.branches@.len() as int));
            }
        }
        let ghost p2 = *self;
        let r = self.add_node_span(NodeKind::Alternation(branches), span);
        proof {
            if r is Ok {
                assert(self.nodes@.drop_last() =~= p2.nodes@);
                if p0.top_spec().items_start <= p0.items@.len() && p0.top_spec().branches_start <= p0.branches@.len() {
                    assert(p1.top_spec() == p0.top_spec());
                    assert(p1.branches == p0.branches);
                    assert(p2.items == p1.items);
                    assert(p2.nodes == p1.nodes);
                    assert(self.branches@ == p0.branches@.subrange(0, start as int));
                    assert(self.nodes@.last().options == p0.options);
                    assert(Self::branched(p0, self.nodes@.drop_last(), self.items@, branch));
                    assert(Self::bodied(p0, self.nodes@, self.items@, self.branches@, r->Ok_0));
                }
            }
        }
        r
    }

    /// `|`: ends the current branch.
    fn alternation(&mut self) -> (r: Result<(), ParseError>)
        ensures
            final(self).unmoved(*old(self)),
            final(self).stack@.len() == old(self).stack@.len(),
            crate::subset::heap_only(r),
            r is Ok && old(self).top_spec().reset is None ==> Self::barred(*old(self), *final(self)),
    {
        let ghost p0 = *self;
        let end = self.pos.saturating_sub(1);
        let branch = self.finish_branch(end)?;
        let capture_count = self.capture_count;
        let pos = self.pos;
        try_push(&mut self.branches, branch, pos)?;
        let ghost p1 = *self;
        let frame = self.top();
        frame.branch_start = pos;
        if let Some((reset, max)) = &mut frame.reset {
            *max = (*max).max(capture_count);
            let reset = *reset;
            self.capture_count = reset;
        }
        proof {
            if p0.top_spec().reset is None {
                assert(p1.top_spec() == p0.top_spec());
                assert(p1.branches@.drop_last() =~= p0.branches@);
                assert(self.branches@.last() == branch);
                assert(Self::same_frame(self.top_spec(), p0.top_spec()));
                assert forall|l: int| 0 <= l < p0.stack@.len() implies Self::same_frame(#[trigger] self.stack@[l], p0.stack@[l]) by {
                    if l < p0.stack@.len() - 1 {
                        assert(self.stack@[l] == p1.stack@[l]);
                    }
                }
                assert(Self::frames_like(*self, p0));
            }
        }
        Ok(())
    }

    // ---- Shared readers ----

    /// The offset of the first code unit from `i` on that is not a space
    /// or tab.
    pub(crate) fn skip_spaces(&self, i: usize) -> (r: usize)
        ensures
            self.spaces_to(i as int, r as int),
    {
        let ghost start = i;
        let mut i = i;
        while matches!(self.at(i), Some(b) if is_space_or_tab(b))
            invariant
                start <= i,
                i <= self.pattern@.len() || i == start,
                forall|k: int| start <= k < i ==> byte_is_space(#[trigger] self.bytes()[k]),
            decreases self.pattern@.len() - i,
        {
            i += 1;
        }
        i
    }

    /// The offset of the first code unit from `i` on that is not a decimal
    /// digit.
    fn skip_digits(&self, i: usize) -> (r: usize)
        ensures
            self.digits_to(i as int, r as int),
    {
        let ghost start = i;
        let mut i = i;
        while matches!(self.at(i), Some(b) if is_digit(b))
            invariant
                start <= i,
                i <= self.pattern@.len() || i == start,
                forall|k: int| start <= k < i ==> byte_is_digit(#[trigger] self.bytes()[k]),
            decreases self.pattern@.len() - i,
        {
            i += 1;
        }
        i
    }

    /// Whether a decimal digit is at `i`.
    fn digit_at(&self, i: usize) -> (r: bool)
        ensures
            r == self.digit_at_spec(i as int),
    {
        matches!(self.at(i), Some(b) if is_digit(b))
    }

    /// Reads a decimal number at `pos` (upstream's `read_number()`).
    ///
    /// `allow_sign` is `None` when a sign is not allowed. Otherwise a
    /// leading `+` or `-` makes the number relative to `allow_sign` (the
    /// capture count) and the absolute value is returned: `+0`/`-0` are
    /// `ERROR_ZERO_RELATIVE_REFERENCE` and a reference before group 1 is
    /// `ERROR_BAD_SUBPATTERN_REFERENCE`. A value above `max_value` is
    /// `max_error`, and the remaining digits are skipped. Returns the outcome
    /// and the offset after what was read.
    pub(crate) fn read_number(
        &self,
        pos: usize,
        allow_sign: Option<u32>,
        max_value: u32,
        max_error: i32,
    ) -> (r: (Number, usize))
        requires
            pos <= self.pattern@.len(),
        ensures
            pos <= r.1 <= self.pattern@.len(),
            allow_sign is None ==> {
                &&& (r.0 is Missing <==> !self.digit_at_spec(pos as int))
                &&& r.0 is Missing ==> r.1 == pos
                &&& r.0 matches Number::Value(n) ==> {
                    &&& n <= max_value
                    &&& self.digits_to(pos as int, r.1 as int)
                    &&& n == decimal(self.bytes(), pos as int, r.1 as int)
                }
                &&& r.0 matches Number::Error(e) ==> e == max_error
                &&& r.0 is Error ==> self.digits_to(pos as int, r.1 as int)
            },
            r.0 is Value ==> pos < r.1,
            r.0 matches Number::Error(e) ==> e == max_error || e
                == codes::ERROR_ZERO_RELATIVE_REFERENCE || e == codes::ERROR_BAD_SUBPATTERN_REFERENCE,
            forall|j: int| pos <= j < r.1 ==> #[trigger] self.bytes()[j] != 0x5c,
    {
        let ghost max0 = max_value;
        let mut ptr = pos;
        let mut max_value = max_value;
        let mut sign = 0i8;
        if let Some(base) = allow_sign {
            match self.at(ptr) {
                Some(b'+') => {
                    sign = 1;
                    max_value = max_value.saturating_sub(base);
                    ptr += 1;
                }
                Some(b'-') => {
                    sign = -1;
                    ptr += 1;
                }
                _ => {}
            }
        }
        // A sign is not a `\` (PW4).
        proof {
            assert(ptr == pos || (ptr == pos + 1 && self.bytes()[pos as int] != 0x5c));
        }
        if !matches!(self.at(ptr), Some(b) if is_digit(b)) {
            return (Number::Missing, ptr);
        }
        let ghost digits = ptr;
        let mut n: u32 = 0;
        loop
            invariant
                pos <= digits <= ptr <= self.pattern@.len(),
                digits == pos || (digits == pos + 1 && self.bytes()[pos as int] != 0x5c),
                allow_sign is None ==> digits == pos && max_value == max0,
                self.digit_at_spec(digits as int),
                forall|k: int| digits <= k < ptr ==> byte_is_digit(#[trigger] self.bytes()[k]),
                n == decimal(self.bytes(), digits as int, ptr as int),
                n <= max_value,
            ensures
                pos <= digits <= ptr <= self.pattern@.len(),
                digits == pos || (digits == pos + 1 && self.bytes()[pos as int] != 0x5c),
                digits < ptr,
                self.digits_to(digits as int, ptr as int),
                n == decimal(self.bytes(), digits as int, ptr as int),
                n <= max_value,
            decreases self.pattern@.len() - ptr,
        {
            let Some(b) = self.at(ptr) else { break };
            if !is_digit(b) {
                break;
            }
            ptr += 1;
            n = match n.checked_mul(10).and_then(|m: u32| -> (r: Option<u32>)
                ensures
                    r == (if m + (b - 0x30) <= u32::MAX {
                        Some((m + (b - 0x30)) as u32)
                    } else {
                        None::<u32>
                    }),
                { m.checked_add(u32::from(b - b'0')) }) {
                Some(v) if v <= max_value => v,
                _ => {
                    while matches!(self.at(ptr), Some(b) if is_digit(b))
                        invariant
                            pos <= digits <= ptr <= self.pattern@.len(),
                            digits == pos || (digits == pos + 1 && self.bytes()[pos as int] != 0x5c),
                            allow_sign is None ==> digits == pos,
                            forall|k: int| digits <= k < ptr ==> byte_is_digit(#[trigger] self.bytes()[k]),
                        decreases self.pattern@.len() - ptr,
                    {
                        ptr += 1;
                    }
                    return (Number::Error(max_error), ptr);
                }
            };
        }
        if sign != 0 {
            if let Some(base) = allow_sign {
                if n == 0 {
                    return (Number::Error(codes::ERROR_ZERO_RELATIVE_REFERENCE), ptr);
                }
                if sign > 0 {
                    n = n.saturating_add(base);
                } else if n > base {
                    return (Number::Error(codes::ERROR_BAD_SUBPATTERN_REFERENCE), ptr);
                } else {
                    n = base - n + 1;
                }
            }
        }
        (Number::Value(n), ptr)
    }

    /// Reads `{n}`, `{n,}`, `{n,m}` or `{,m}` with `pos` just after the `{`
    /// (upstream's `read_repeat_counts()`). Spaces and tabs are allowed
    /// after `{`, around the comma and before `}`. Returns the outcome and
    /// the offset after the `}` (or of the error).
    ///
    /// `k` is the opener this scan begins from for the caller `slot` (the
    /// `{`, or the `\` of `\N{`), past that caller's last one, with no
    /// other opener between it and `pos`. The scan
    /// ([`scan_repeat_counts`](Self::scan_repeat_counts)) reads only counts'
    /// units before the one it stops at, so the ledger (PW2) charges it
    /// against the stretch from `k` to that stop.
    pub(crate) fn read_repeat_counts(&mut self, pos: usize, Ghost(slot): Ghost<int>, Ghost(k): Ghost<int>) -> (r: (
        RepeatCounts,
        usize,
    ))
        requires
            old(self).inv(),
            pos <= old(self).pattern@.len(),
            0 <= slot < 3,
            0 <= k < pos,
            k < old(self).pos,
            brace_open(old(self).bytes(), slot, k),
            old(self).class.scans@.repeats.get(slot).last < k,
            forall|j: int| k < j < pos ==> !#[trigger] brace_open(old(self).bytes(), slot, j),
        ensures
            final(self).inv(),
            Self::recharged(*final(self), *old(self), slot),
            final(self).class.scans@.repeats.get(slot).last == k,
            r.0 is NotQuantifier ==> r.1 == pos,
            r.0 is Error ==> pos <= r.1 <= old(self).pattern@.len(),
            r.0 matches RepeatCounts::Error(e) ==> e == codes::ERROR_QUANTIFIER_TOO_BIG || e
                == codes::ERROR_QUANTIFIER_OUT_OF_ORDER,
            r.0 matches RepeatCounts::Counts(min, max) ==> {
                &&& pos < r.1 <= old(self).pattern@.len()
                &&& old(self).bytes()[r.1 - 1] == 0x7d
                &&& min <= MAX_REPEAT_COUNT
                &&& max matches Some(m) ==> min <= m <= MAX_REPEAT_COUNT
            },
    {
        let r = self.scan_repeat_counts(pos);
        let ghost scan = r.2@;
        self.charge_repeats(Ghost(slot), Ghost(k), Ghost(pos as int), Ghost(scan.0), Ghost(scan.1));
        (r.0, r.1)
    }

    /// [`read_repeat_counts`](Self::read_repeat_counts)'s scan. Also
    /// returns, ghost, the offset of the unit it stopped at and its work:
    /// one for the call, plus each step of the loops it runs, which is one
    /// per unit a `skip_*` loop moves over and at most one more than that
    /// for `read_number` (PW2). Every unit before the stop is a space, a
    /// tab, a digit or a comma, and the work is at most twice the units
    /// read, plus three: the check reads them once and the read again.
    #[verifier::spinoff_prover]
    fn scan_repeat_counts(&self, pos: usize) -> (r: (RepeatCounts, usize, Ghost<(int, int)>))
        requires
            pos <= self.pattern@.len(),
            self.pattern@.len() <= isize::MAX,
        ensures
            pos <= r.2@.0 <= self.pattern@.len(),
            r.2@.1 <= 2 * (r.2@.0 - pos) + 3,
            forall|j: int| pos <= j < r.2@.0 ==> count_byte(#[trigger] self.bytes()[j]),
            r.0 is NotQuantifier ==> r.1 == pos,
            r.0 is Error ==> pos <= r.1 <= self.pattern@.len(),
            r.0 matches RepeatCounts::Error(e) ==> e == codes::ERROR_QUANTIFIER_TOO_BIG || e
                == codes::ERROR_QUANTIFIER_OUT_OF_ORDER,
            r.0 matches RepeatCounts::Counts(min, max) ==> {
                &&& pos < r.1 <= self.pattern@.len()
                &&& self.bytes()[r.1 - 1] == 0x7d
                &&& min <= MAX_REPEAT_COUNT
                &&& max matches Some(m) ==> min <= m <= MAX_REPEAT_COUNT
            },
    {
        let ghost s = self.bytes();
        // Check the syntax first, so that "X{123456ABC" is a literal, not a
        // "number too big" error.
        let mut p = self.skip_spaces(pos);
        let mut pp = p;
        let had_minimum = self.digit_at(pp);
        let digits_end = self.skip_digits(pp);
        pp = self.skip_spaces(digits_end);
        // The work so far: the call and the check's steps.
        let ghost mut w: int = 1 + (pp - pos);
        let ghost mut close: int = 0;
        proof {
            assert forall|j: int| pos <= j < pp implies count_byte(#[trigger] s[j]) by {
                if j < p {
                } else if j < digits_end {
                } else {
                }
            }
        }
        match self.at(pp) {
            None => return (RepeatCounts::NotQuantifier, pos, Ghost((pp as int, w))),
            Some(b'}') => {
                if !had_minimum {
                    return (RepeatCounts::NotQuantifier, pos, Ghost((pp as int, w)));
                }
                proof {
                    close = pp as int;
                }
            }
            Some(b',') => {
                let ghost comma_at = pp as int;
                pp = self.skip_spaces(pp + 1);
                proof {
                    w = w + (pp - comma_at - 1);
                }
                if self.digit_at(pp) {
                    let ghost from = pp as int;
                    pp = self.skip_digits(pp);
                    proof {
                        w = w + (pp - from);
                    }
                } else if !had_minimum {
                    return (RepeatCounts::NotQuantifier, pos, Ghost((pp as int, w)));
                }
                let ghost from = pp as int;
                pp = self.skip_spaces(pp);
                proof {
                    w = w + (pp - from);
                    assert forall|j: int| pos <= j < pp implies count_byte(#[trigger] s[j]) by {
                        if j < comma_at {
                        } else if j == comma_at {
                        } else {
                        }
                    }
                }
                if self.at(pp) != Some(b'}') {
                    return (RepeatCounts::NotQuantifier, pos, Ghost((pp as int, w)));
                }
                proof {
                    close = pp as int;
                }
            }
            Some(_) => return (RepeatCounts::NotQuantifier, pos, Ghost((pp as int, w))),
        }
        let ghost comma = self.bytes()[pp as int] == 0x2c;
        proof {
            // The check stopped at the `}`; reading the counts goes no
            // further, and its steps are at most the check's plus two.
            assert(w <= 1 + (close - pos));
        }

        // It is a quantifier; read it for real.
        let (min, max);
        let ghost from = p as int;
        match self.read_number(p, None, MAX_REPEAT_COUNT, codes::ERROR_QUANTIFIER_TOO_BIG) {
            (Number::Error(e), q) => return (RepeatCounts::Error(e), q, Ghost((close, w + (q - from) + 1))),
            (Number::Missing, _) => {
                // {,m}
                min = 0;
                proof {
                    w = w + 1;
                }
                let ghost from = p + 1;
                p = self.skip_spaces(p + 1);
                proof {
                    w = w + (p - from);
                }
                let ghost from = p as int;
                match self.read_number(p, None, MAX_REPEAT_COUNT, codes::ERROR_QUANTIFIER_TOO_BIG) {
                    (Number::Error(e), q) => return (RepeatCounts::Error(e), q, Ghost((close, w + (q - from) + 1))),
                    (Number::Value(m), q) => {
                        max = Some(m);
                        p = q;
                        proof {
                            w = w + (q - from) + 1;
                        }
                    }
                    (Number::Missing, _) => {
                        max = None;
                        proof {
                            w = w + 1;
                        }
                    },
                }
            }
            (Number::Value(n), q) => {
                min = n;
                proof {
                    w = w + (q - from) + 1;
                }
                p = self.skip_spaces(q);
                proof {
                    w = w + (p - q);
                }
                if self.at(p) == Some(b'}') {
                    max = Some(n);
                } else {
                    let ghost from = p + 1;
                    p = self.skip_spaces(p + 1);
                    proof {
                        w = w + (p - from);
                    }
                    let ghost from = p as int;
                    match self.read_number(
                        p,
                        None,
                        MAX_REPEAT_COUNT,
                        codes::ERROR_QUANTIFIER_TOO_BIG,
                    ) {
                        (Number::Error(e), q) => {
                            return (RepeatCounts::Error(e), q, Ghost((close, w + (q - from) + 1)));
                        },
                        (Number::Value(m), q) => {
                            p = q;
                            proof {
                                w = w + (q - from) + 1;
                            }
                            if m < n {
                                return (
                                    RepeatCounts::Error(codes::ERROR_QUANTIFIER_OUT_OF_ORDER),
                                    p,
                                    Ghost((close, w)),
                                );
                            }
                            max = Some(m);
                        }
                        (Number::Missing, _) => {
                            max = None;
                            proof {
                                w = w + 1;
                            }
                        },
                    }
                }
            }
        }
        let ghost from = p as int;
        p = self.skip_spaces(p);
        assert(p == close);
        (RepeatCounts::Counts(min, max), p + 1, Ghost((close, w + (p - from))))
    }

    /// Charges a [`read_repeat_counts`](Self::read_repeat_counts) scan for
    /// the caller `slot` from the opener at `k`, which read from `from`
    /// only counts' units up to `stop` and cost `cost`, to that caller's
    /// ledger (PW2). Ghost only.
    fn charge_repeats(
        &mut self,
        Ghost(slot): Ghost<int>,
        Ghost(k): Ghost<int>,
        Ghost(from): Ghost<int>,
        Ghost(stop): Ghost<int>,
        Ghost(cost): Ghost<int>,
    )
        requires
            old(self).inv(),
            0 <= slot < 3,
            k < old(self).pos,
            old(self).class.scans@.repeats.get(slot).last < k,
            brace_open(old(self).bytes(), slot, k),
            k < from <= stop <= old(self).pattern@.len(),
            cost <= 2 * (stop - from) + 3,
            forall|j: int| k < j < from ==> !#[trigger] brace_open(old(self).bytes(), slot, j),
            forall|j: int| from <= j < stop ==> count_byte(#[trigger] old(self).bytes()[j]),
        ensures
            final(self).inv(),
            Self::recharged(*final(self), *old(self), slot),
            final(self).class.scans@.repeats.get(slot) == old(self).class.scans@.repeats.get(slot).charged(k, stop, cost),
    {
        let ghost sc = self.class.scans@;
        let ghost s = self.bytes();
        let ghost b = sc.repeats.get(slot).charged(k, stop, cost);
        proof {
            assert forall|j: int| k < j < stop implies !#[trigger] brace_open(s, slot, j) by {
                if j >= from {
                    assert(count_byte(s[j]));
                }
            }
            lemma_brace_charge(sc.repeats.get(slot), s, slot, k, stop, cost);
        }
        self.class.scans = Ghost(class::Scans { repeats: sc.repeats.with(slot, b), ..sc });
        proof {
            class::lemma_repeats_apart(sc, self.class.scans@, self.bytes());
        }
    }

    /// Charges an escape's readers (PW3): from the `\` at `k`, they moved
    /// over no other opener (a `\` followed by an ASCII unit) before
    /// `stop` and cost `cost`. A cost of one is the call alone, with no
    /// loop run, and is not charged: the ledger is left as it was. Ghost
    /// only.
    pub(crate) fn charge_reads(&mut self, Ghost(k): Ghost<int>, Ghost(stop): Ghost<int>, Ghost(cost): Ghost<int>)
        requires
            old(self).inv(),
            k < old(self).pos,
            cost > 1 ==> old(self).class.scans@.repeats.reads.last < k,
            cost > 1 ==> brace_open(old(self).bytes(), 3, k),
            0 <= k < stop <= old(self).pattern@.len(),
            cost <= 3 * (stop - k),
            forall|j: int| k < j < stop ==> !#[trigger] brace_open(old(self).bytes(), 3, j),
        ensures
            final(self).inv(),
            Self::recharged(*final(self), *old(self), 3),
            cost <= 1 ==> *final(self) == *old(self),
            cost > 1 ==> final(self).class.scans@.repeats.reads == old(self).class.scans@.repeats.reads.charged(
                k,
                stop,
                cost,
            ),
    {
        let ghost sc = self.class.scans@;
        let ghost s = self.bytes();
        let ghost b = if cost > 1 {
            sc.repeats.reads.charged(k, stop, cost)
        } else {
            sc.repeats.reads
        };
        proof {
            if cost > 1 {
                lemma_brace_charge(sc.repeats.reads, s, 3, k, stop, cost);
            }
            assert(sc.repeats.with(3, sc.repeats.reads) == sc.repeats);
            assert((class::Scans { repeats: sc.repeats, ..sc }) == sc);
        }
        self.class.scans = Ghost(class::Scans { repeats: sc.repeats.with(3, b), ..sc });
        proof {
            class::lemma_repeats_apart(sc, self.class.scans@, self.bytes());
        }
    }

    /// Charges `parse_property`'s name loop (PW3): from the `{` at `k`,
    /// past the last one it scanned from, it met no other `{` before
    /// `stop` and cost `cost`. Ghost only.
    pub(crate) fn charge_props(&mut self, Ghost(k): Ghost<int>, Ghost(stop): Ghost<int>, Ghost(cost): Ghost<int>)
        requires
            old(self).inv(),
            k < old(self).pos + 2,
            old(self).class.scans@.repeats.props.last < k,
            brace_open(old(self).bytes(), 4, k),
            k < stop <= old(self).pattern@.len(),
            cost <= 3 * (stop - k),
            forall|j: int| k < j < stop ==> #[trigger] old(self).bytes()[j] != 0x7b,
        ensures
            final(self).inv(),
            *final(self) == (Parser { class: class::State { scans: final(self).class.scans, ..old(self).class }, ..*old(self) }),
            final(self).class.scans@ == (class::Scans {
                repeats: Repeats { props: final(self).class.scans@.repeats.props, ..old(self).class.scans@.repeats },
                ..old(self).class.scans@
            }),
            final(self).class.scans@.repeats.props == old(self).class.scans@.repeats.props.charged(k, stop, cost),
    {
        let ghost sc = self.class.scans@;
        let ghost s = self.bytes();
        let ghost b = sc.repeats.props.charged(k, stop, cost);
        proof {
            assert forall|j: int| k < j < stop implies !#[trigger] brace_open(s, 4, j) by {
                assert(s[j] != 0x7b);
            }
            lemma_brace_charge(sc.repeats.props, s, 4, k, stop, cost);
        }
        self.class.scans = Ghost(class::Scans { repeats: Repeats { props: b, ..sc.repeats }, ..sc });
        proof {
            class::lemma_repeats_apart(sc, self.class.scans@, self.bytes());
        }
    }

    /// Charges a reference scan from the `\` at `k` (PW4), which read
    /// `g` (`groups::ref_read`: its front, its tail and the tail's ends,
    /// its work, and whether that work is bounded by its front), to its
    /// ledger (see [`lemma_names_charge`]). A scan not bounded so read a
    /// name too long, an error that ends the parse with the cursor at the
    /// end: it closes the ledger ([`lemma_names_close`]). Ghost only.
    pub(crate) fn charge_names(&mut self, Ghost(k): Ghost<int>, Ghost(g): Ghost<(int, bool, int, int, int, bool)>)
        requires
            old(self).inv(),
            k < old(self).pos,
            old(self).class.scans@.repeats.names.last < k,
            0 <= k,
            old(self).bytes()[k] == 0x5c,
            groups::ref_read(&*old(self), k, g),
            !g.5 ==> old(self).pos == old(self).pattern@.len(),
        ensures
            final(self).inv(),
            *final(self) == (Parser { class: class::State { scans: final(self).class.scans, ..old(self).class }, ..*old(self) }),
            final(self).class.scans@ == (class::Scans {
                repeats: Repeats { names: final(self).class.scans@.repeats.names, ..old(self).class.scans@.repeats },
                ..old(self).class.scans@
            }),
            final(self).class.scans@.repeats.names.last == (if g.5 {
                k
            } else {
                old(self).pattern@.len() - 1
            }),
    {
        let ghost (f, tail, t, e, cost, bounded) = g;
        let ghost sc = self.class.scans@;
        let ghost b = if bounded {
            sc.repeats.names.charged(k, f, tail, t, e, cost)
        } else {
            sc.repeats.names.closed(self.bytes().len() as int, cost)
        };
        proof {
            if bounded {
                lemma_names_charge(sc.repeats.names, self.bytes(), k, f, tail, t, e, cost);
            } else {
                lemma_names_close(sc.repeats.names, self.bytes(), k, cost);
            }
            assert((Repeats { names: sc.repeats.names, ..sc.repeats }) == sc.repeats);
        }
        self.class.scans = Ghost(class::Scans { repeats: Repeats { names: b, ..sc.repeats }, ..sc });
        proof {
            class::lemma_repeats_apart(sc, self.class.scans@, self.bytes());
        }
    }

    /// Reads a name (upstream's `read_name()`). `pos` is at the code unit
    /// before the name: a group delimiter such as `<`, or the `*` of a verb
    /// or alphabetic assertion. For a group name, `terminator` (if not
    /// `None`) must follow, and `}` allows spaces and tabs inside the
    /// braces. Returns the name and the offset after it (and after the
    /// terminator).
    pub(crate) fn read_name(
        &self,
        pos: usize,
        terminator: Option<u8>,
    ) -> (r: Result<(Name, usize), ParseError>)
        requires
            pos <= self.pattern@.len(),
            self.pattern@.len() <= isize::MAX,
        ensures
            r matches Ok((_, end)) ==> pos < end <= self.pattern@.len(),
    {
        self.scan_name(pos, terminator, false).0
    }

    /// [`read_name`](Self::read_name)'s reading. `lenient` says the caller
    /// takes every error as literal text (a reference under
    /// `PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL`), so where a name that is too
    /// long ends is never seen: the scan stops one unit past
    /// `MAX_NAME_SIZE` instead of reading to the end of the run, and the
    /// error's offset is there (PW4).
    ///
    /// Also returns, ghost, where the name began (after the delimiter and
    /// any spaces), where the name loop stopped, where the spaces read
    /// after the name end, whether they were read (a braced group name
    /// of an allowed length), and the work: one for the call, plus each
    /// loop's steps plus one.
    pub(crate) fn scan_name(
        &self,
        pos: usize,
        terminator: Option<u8>,
        lenient: bool,
    ) -> (r: NameScanned)
        requires
            pos <= self.pattern@.len(),
            self.pattern@.len() <= isize::MAX,
        ensures
            r.0 matches Ok((_, end)) ==> pos < end <= self.pattern@.len(),
            ({
                let (ns, ne, te, tail, cost) = r.1@;
                &&& pos < ns
                &&& pos < self.pattern@.len() ==> ns <= self.pattern@.len()
                &&& forall|j: int| pos < j < ns ==> byte_is_space(#[trigger] self.bytes()[j])
                &&& terminator == Some(0x7du8) && ns < self.pattern@.len() ==> !byte_is_space(self.bytes()[ns])
                &&& ns <= ne
                &&& (lenient || ne - ns <= MAX_NAME_SIZE) ==> cost <= (ns - pos) + 270 + (if tail {
                    te - ne
                } else {
                    0
                })
                &&& !(lenient || ne - ns <= MAX_NAME_SIZE) ==> r.0 is Err && ne <= self.pattern@.len() && cost
                    <= (ne - pos) + 3
                &&& tail ==> ns < ne <= ns + MAX_NAME_SIZE && space_run(self.bytes(), ne, te)
            }),
    {
        let is_group = self.at(pos) != Some(b'*');
        let is_braced = terminator == Some(b'}');
        let mut ptr = pos + 1;
        if is_braced {
            ptr = self.skip_spaces(ptr);
        }
        let ghost ns = ptr as int;
        let ghost head = 2 + (ns - pos);
        if ptr >= self.pattern.len() {
            let code = if is_group {
                codes::ERROR_SUBPATTERN_NAME_EXPECTED
            } else {
                codes::ERROR_VERB_UNKNOWN
            };
            return (Err(self.error(code, ptr)), Ghost((ns, ns, ns, false, head)));
        }
        let name_start = ptr;
        // The name loop's steps.
        let ghost mut w: int = 0;
        if self.utf() && is_group {
            // A group name holds letters, decimal digits and underscores,
            // and does not start with a digit.
            if let Some((c, len)) = self.char_at(ptr) {
                if is_unicode_digit(c) {
                    return (
                        Err(self.error(codes::ERROR_INVALID_SUBPATTERN_NAME, ptr + len)),
                        Ghost((ns, ns, ns, false, head + 1)),
                    );
                }
            }
            loop
                invariant
                    name_start <= ptr <= self.pattern@.len(),
                    0 <= w <= ptr - name_start,
                    lenient ==> w <= MAX_NAME_SIZE + 1,
                decreases self.pattern@.len() - ptr,
            {
                if lenient && ptr - name_start > MAX_NAME_SIZE {
                    break;
                }
                let Some((c, len)) = self.char_at(ptr) else { break };
                if !(is_unicode_digit(c) || is_unicode_letter(c) || c == u32::from(b'_')) {
                    break;
                }
                ptr += len;
                proof {
                    w = w + 1;
                }
            }
        } else {
            if is_group && matches!(self.at(ptr), Some(b) if is_digit(b)) {
                return (
                    Err(self.error(codes::ERROR_INVALID_SUBPATTERN_NAME, ptr + 1)),
                    Ghost((ns, ns, ns, false, head + 1)),
                );
            }
            // The run of code units that the tables' ctypes mark as word
            // characters (letters, digits and `_` in the default tables;
            // never a unit from 256).
            while (!lenient || ptr - name_start <= MAX_NAME_SIZE) && self.unit(ptr).is_some_and(
                |c| self.is_ctype(c, CTYPE_WORD),
            )
                invariant
                    name_start <= ptr <= self.pattern@.len(),
                    w == ptr - name_start,
                    lenient ==> w <= MAX_NAME_SIZE + 1,
                decreases self.pattern@.len() - ptr,
            {
                ptr += 1;
                proof {
                    w = w + 1;
                }
            }
        }
        let ghost ne = ptr as int;
        let ghost cost = head + w + 1;
        if ptr - name_start > MAX_NAME_SIZE {
            return (Err(self.error(codes::ERROR_SUBPATTERN_NAME_TOO_LONG, ptr)), Ghost((ns, ne, ne, false, cost)));
        }
        let ghost cost = cost + (ne - ns) + 1;
        let text = match self.units(name_start, ptr) {
            Ok(text) => text,
            Err(e) => return (Err(e), Ghost((ns, ne, ne, false, cost))),
        };
        let name = Name { text, offset: name_start };
        if is_group {
            if ptr == name_start {
                return (Err(self.error(codes::ERROR_SUBPATTERN_NAME_EXPECTED, ptr)), Ghost((ns, ne, ne, false, cost)));
            }
            let ghost mut te = ne;
            if is_braced {
                ptr = self.skip_spaces(ptr);
                proof {
                    te = ptr as int;
                }
            }
            let ghost g = (ns, ne, te, is_braced, cost + (te - ne) + 2);
            if let Some(t) = terminator {
                if self.at(ptr) != Some(t) {
                    return (Err(self.error(codes::ERROR_MISSING_NAME_TERMINATOR, ptr)), Ghost(g));
                }
                ptr += 1;
            }
            return (Ok((name, ptr)), Ghost(g));
        }
        (Ok((name, ptr)), Ghost((ns, ne, ne, false, cost)))
    }

}

impl<'p, U: CodeUnit> Parser<'p, U> {
    /// `)`: closes the innermost group.
    fn close_group(&mut self) -> (r: Result<(), ParseError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).moved_on(*old(self)),
            old(self).stack@.len() > 0 && old(self).stack@.last().reset is None && (old(self).stack@.last().kind is NonCapture
                || old(self).stack@.last().kind is Capture) && old(self).top_spec().items_start <= old(self).items@.len()
                && old(self).top_spec().branches_start <= old(self).branches@.len() ==> crate::subset::heap_only(r) && (r is Ok
                ==> Self::closed(*old(self), *final(self))),
    {
        let ghost p0 = *self;
        if self.stack.is_empty() {
            return Err(self.error_here(codes::ERROR_UNMATCHED_CLOSING_PARENTHESIS));
        }
        let end = self.pos.saturating_sub(1);
        let child = self.finish_body(end)?;
        let ghost p1 = *self;
        let Some(frame) = self.stack.pop() else {
            return Err(self.error_here(codes::ERROR_UNMATCHED_CLOSING_PARENTHESIS));
        };
        if let Some((_, max)) = frame.reset {
            self.capture_count = self.capture_count.max(max);
        }
        let span = Span::new(frame.start, self.pos);
        let kind = match frame.kind {
            GroupKind::Conditional(_) => groups::close_conditional(self, frame.kind, child)?,
            kind => NodeKind::Group(alloc::boxed::Box::new(Group { kind, child })),
        };
        // The group node carries the options in force at its `(`.
        self.options = frame.saved_options;
        let ghost p2 = *self;
        let id = self.add_node_span(kind, span)?;
        let ghost p3 = *self;
        let r = self.push_node(id, frame.quantifiable);
        proof {
            if r is Ok && p0.stack@.len() > 0 && p0.stack@.last().reset is None && (p0.stack@.last().kind is NonCapture
                || p0.stack@.last().kind is Capture)
                && p0.top_spec().items_start <= p0.items@.len() && p0.top_spec().branches_start <= p0.branches@.len() {
                assert(frame == p0.stack@.last());
                assert(self.nodes@.drop_last() =~= p1.nodes@);
                assert(self.items@.drop_last() =~= p1.items@);
                assert(self.stack@ =~= p0.stack@.drop_last());
                assert(Self::closed(p0, *self));
            }
        }
        r
    }

    // ---- The main loop ----

    fn run(&mut self) -> (r: Result<NodeId, ParseError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).pattern == old(self).pattern,
            r matches Ok(root) ==> (old(self).seq_begin() ==> Self::parsed_rseq(*old(self), *final(self), root)),
            old(self).seq_begin() && options::checks_pass(*old(self)) ==> crate::subset::heap_only(r),
            r matches Ok(root) ==> (old(self).gseq_begin() ==> Self::parsed_gseq(*old(self), *final(self), root)),
            old(self).gseq_begin() && options::checks_pass(*old(self)) ==> crate::subset::heap_only(r),
    {
        let ghost p0 = *self;
        let ghost lit = self.seq_begin();
        let ghost glit = self.gseq_begin();
        let ghost mut pb = *self;
        if self.options.compile & opt::LITERAL != 0 {
            loop
                invariant
                    self.inv(),
                    self.moved_on(*old(self)),
                    !lit,
                    !glit,
                    lit == old(self).seq_begin(),
                    glit == old(self).gseq_begin(),
                decreases self.pattern@.len() - self.pos,
            {
                let Some((c, len)) = self.char_at(self.pos) else { break };
                let start = self.pos;
                verbs::auto_callout(self, start)?;
                self.pos += len;
                self.push_atom(NodeKind::Literal(c), start)?;
            }
        } else {
            proof {
                if lit && self.pattern@.len() > 0 {
                    if crate::subset::opt_pre(self.pattern@) {
                        assert(self.bytes()[1] == self.pattern@[1].spec_value() as u8);
                    } else {
                        assert(crate::subset::item_at(self.pattern@, 0));
                        assert(self.pattern@[0].spec_value() <= 0x7f);
                        assert(self.bytes()[0] == self.pattern@[0].spec_value() as u8);
                    }
                }
                if glit {
                    if crate::subset::open_at(self.pattern@, 0) {
                        assert(self.bytes()[1] == self.pattern@[1].spec_value() as u8);
                    } else if crate::subset::cap_at(self.pattern@, 0) {
                        assert(self.bytes()[1] != 0x2a);
                    } else if crate::subset::cmt_at(self.pattern@, 0) {
                        assert(self.bytes()[1] == self.pattern@[1].spec_value() as u8);
                    } else if crate::subset::esc_at(self.pattern@, 0) || crate::subset::dig_at(self.pattern@, 0) || crate::subset::anc_at(
                        self.pattern@,
                        0,
                    ) || crate::subset::not_at(self.pattern@, 0) {
                        assert(self.bytes()[0] == self.pattern@[0].spec_value() as u8);
                    } else {
                        assert(crate::subset::item_at(self.pattern@, 0));
                        assert(self.pattern@[0].spec_value() <= 0x7f) by {
                            crate::subset::lemma_cls_run(self.pattern@, crate::subset::cls_from(self.pattern@, 0));
                        }
                        assert(self.bytes()[0] == self.pattern@[0].spec_value() as u8);
                    }
                }
            }
            options::parse_start_items(self)?;
            self.pattern_options = self.options;
            // The pieces are parsed from `pb`, after the pattern's `(?i)`
            // if it has one (phase 3 until then). The piece being parsed
            // starts at `gi`, and `gph` is the phase of it (`rstate`).
            let ghost pre = lit && crate::subset::opt_pre(self.pattern@);
            let ghost mut gi: int = 0;
            let ghost mut gph: int = 0;
            proof {
                pb = *self;
                if lit {
                    if pre {
                        gph = 3;
                    } else {
                        lemma_seq_base(p0, pb);
                    }
                }
                if glit {
                    lemma_gs_base(p0, pb);
                }
            }
            while !self.at_end()
                invariant
                    self.inv(),
                    self.moved_on(*old(self)),
                    lit == p0.seq_begin(),
                    p0 == *old(self),
                    pre == (lit && crate::subset::opt_pre(p0.pattern@)),
                    lit && gph == 3 ==> pre && *self == (Parser { pattern_options: p0.options, ..p0 }),
                    lit && gph != 3 ==> Self::rstate(pb, *self, gi, gph) && Self::seq_base(p0, pb) && pb.seq_base_ok()
                        && pb.pattern_options == p0.options && pb.options == (OptionBits {
                        compile: crate::subset::pre_opts(p0.pattern@, p0.options.compile),
                        extra: p0.options.extra,
                    }),
                    glit == p0.gseq_begin(),
                    glit ==> !lit && pb == (Parser { pattern_options: p0.options, ..p0 }) && gbase_ok(pb)
                        && Self::gstate(pb, *self, gi, gph),
                decreases self.pattern@.len() - self.pos,
            {
                let ghost before = *self;
                proof {
                    if lit {
                        if gph == 3 {
                            assert(Self::setting_at(before));
                        } else {
                            lemma_rstate_next(pb, before, gi, gph);
                        }
                    }
                    if glit {
                        lemma_gstate_next(pb, before, gi, gph);
                    }
                }
                self.step()?;
                proof {
                    if lit {
                        let pat = before.pattern@;
                        if gph == 3 {
                            pb = *self;
                            lemma_seq_base(p0, pb);
                            gi = 4;
                            gph = 0;
                        } else if gph == 0 {
                            lemma_item_step(pb, before, *self, gi);
                            if crate::subset::quant_at(pat, gi) {
                                gph = 1;
                            } else {
                                gi = gi + crate::subset::piece_len(pat, gi);
                            }
                        } else if gph == 1 {
                            lemma_quant_step(pb, before, *self, gi);
                            if crate::subset::suffix_at(pat, gi) {
                                gph = 2;
                            } else {
                                gi = gi + crate::subset::piece_len(pat, gi);
                                gph = 0;
                            }
                        } else {
                            lemma_suffix_step(pb, before, *self, gi);
                            gi = gi + crate::subset::piece_len(pat, gi);
                            gph = 0;
                        }
                    } else if glit {
                        let (ni, nph) = lemma_gstep(pb, before, *self, gi, gph);
                        gi = ni;
                        gph = nph;
                    }
                }
            }
            proof {
                if lit {
                    assert(gph != 3);
                    assert(gph == 0);
                }
                if glit {
                    assert(gph == 0);
                    assert(crate::subset::gfrom(self.pattern@, gi, Self::lv_cs(*self), Self::lv_items(*self, self.stack@.len() as int).len() == 0, self.opts.parens_nest_limit as int));
                }
            }
            if !self.stack.is_empty() {
                return Err(self.error_here(codes::ERROR_MISSING_CLOSING_PARENTHESIS));
            }
        }
        verbs::auto_callout(self, self.pos)?;
        let end = self.pos;
        let ghost before_body = *self;
        let root = self.finish_body(end)?;
        proof {
            if lit {
                lemma_seq_done(p0, pb, before_body, *self, root);
            }
            if glit {
                lemma_gdone(p0, pb, before_body, *self, root);
            }
        }
        options::finish(self, root)
    }

    /// Parses one item (or skips one ignorable piece) at the cursor.
    #[verifier::spinoff_prover]
    fn step(&mut self) -> (r: Result<(), ParseError>)
        requires
            old(self).inv(),
            old(self).pos < old(self).pattern@.len(),
        ensures
            final(self).inv(),
            final(self).moved_on(*old(self)),
            r is Ok ==> final(self).pos > old(self).pos,
            r is Ok && old(self).seq_ready_q() && crate::subset::gitem_at(old(self).pattern@, old(self).pos as int)
                ==> Self::stepped_item(*old(self), *final(self)),
            old(self).seq_ready_q() && crate::subset::gitem_at(old(self).pattern@, old(self).pos as int)
                ==> crate::subset::heap_only(r),
            old(self).seq_ready_q() && crate::subset::anc_at(old(self).pattern@, old(self).pos as int) ==> crate::subset::heap_only(r)
                && (r is Ok ==> Self::stepped_anc(*old(self), *final(self))),
            old(self).seq_ready_q() && crate::subset::cmt_at(old(self).pattern@, old(self).pos as int) ==> r is Ok,
            old(self).seq_ready_q() && crate::subset::cmt_at(old(self).pattern@, old(self).pos as int) ==> *final(self) == (Parser {
                pos: crate::subset::cmt_end(old(self).pattern@, old(self).pos as int) as usize,
                ..*old(self)
            }),
            r is Ok && old(self).quant_ready() && crate::subset::quant_unit(old(self).pattern@[old(self).pos as int].spec_value())
                ==> Self::stepped_quant(*old(self), *final(self)),
            old(self).quant_ready() && crate::subset::quant_unit(old(self).pattern@[old(self).pos as int].spec_value())
                ==> crate::subset::heap_only(r),
            old(self).suffix_ready() && (old(self).pattern@[old(self).pos as int].spec_value() == 0x3f
                || old(self).pattern@[old(self).pos as int].spec_value() == 0x2b) ==> r is Ok && Self::stepped_suffix(
                *old(self),
                *final(self),
            ),
            old(self).seq_ready() && Self::setting_at(*old(self)) ==> crate::subset::heap_only(r),
            old(self).seq_ready() && Self::setting_at(*old(self)) && r is Ok ==> Self::stepped_setting(*old(self), *final(self)),
            old(self).seq_ready_q() && crate::subset::open_at(old(self).pattern@, old(self).pos as int) ==> crate::subset::heap_only(r)
                && (r is Ok ==> Self::stepped_open(*old(self), *final(self))),
            old(self).seq_ready_q() && crate::subset::cap_at(old(self).pattern@, old(self).pos as int) && old(self).options.compile
                & opt::NO_AUTO_CAPTURE == 0 && old(self).capture_count < MAX_GROUP_NUMBER ==> crate::subset::heap_only(r) && (r is Ok
                ==> Self::stepped_cap(*old(self), *final(self))),
            old(self).seq_ready_q() && crate::subset::bar_at(old(self).pattern@, old(self).pos as int) && old(self).top_spec().reset is None
                ==> crate::subset::heap_only(r) && (r is Ok ==> Self::barred(Self::after_unit(*old(self)), *final(self))),
            old(self).seq_ready_q() && crate::subset::close_at(old(self).pattern@, old(self).pos as int) && old(self).stack@.len() > 0
                && old(self).stack@.last().reset is None && (old(self).stack@.last().kind is NonCapture
                || old(self).stack@.last().kind is Capture) && old(self).top_spec().items_start <= old(self).items@.len()
                && old(self).top_spec().branches_start <= old(self).branches@.len() ==> crate::subset::heap_only(r) && (r is Ok
                ==> Self::closed(Self::after_unit(*old(self)), *final(self))),
    {
        // A hex escape is read through `lemma_esc_val` and `escaped`.
        hide(crate::subset::hex_at);
        let ghost cp = old(self).seq_ready_q() && crate::subset::cap_at(old(self).pattern@, old(self).pos as int)
            && old(self).options.compile & opt::NO_AUTO_CAPTURE == 0 && old(self).capture_count < MAX_GROUP_NUMBER;
        let ghost gp = old(self).seq_ready_q() && (crate::subset::open_at(old(self).pattern@, old(self).pos as int)
            || crate::subset::bar_at(old(self).pattern@, old(self).pos as int) || crate::subset::close_at(old(self).pattern@, old(self).pos as int));
        proof {
            if gp && crate::subset::open_at(old(self).pattern@, old(self).pos as int) {
                assert(old(self).bytes()[old(self).pos + 1] == 0x3f);
                assert(old(self).bytes()[old(self).pos + 2] == 0x3a);
            }
            if cp {
                assert(old(self).bytes()[old(self).pos as int] == 0x28);
                assert(old(self).bytes()[old(self).pos + 1] != 0x3f);
                assert(old(self).bytes()[old(self).pos + 1] != 0x2a);
            }
        }
        let ghost setp = old(self).seq_ready() && Self::setting_at(*old(self));
        let ghost litp = old(self).seq_ready_q() && crate::subset::gitem_at(old(self).pattern@, old(self).pos as int);
        let ghost clsp = litp && crate::subset::kls_at(old(self).pattern@, old(self).pos as int);
        let ghost escp = litp && crate::subset::esc_at(old(self).pattern@, old(self).pos as int);
        proof {
            if escp {
                crate::subset::lemma_esc_val(old(self).pattern@, old(self).pos as int);
            }
        }
        let ghost digp = litp && crate::subset::dig_at(old(self).pattern@, old(self).pos as int);
        let ghost cmtp = old(self).seq_ready_q() && crate::subset::cmt_at(old(self).pattern@, old(self).pos as int);
        let ghost ancp = old(self).seq_ready_q() && crate::subset::anc_at(old(self).pattern@, old(self).pos as int);
        let ghost qp = old(self).quant_ready() && crate::subset::quant_unit(old(self).pattern@[old(self).pos as int].spec_value());
        let ghost sp = old(self).suffix_ready() && (old(self).pattern@[old(self).pos as int].spec_value() == 0x3f
            || old(self).pattern@[old(self).pos as int].spec_value() == 0x2b);
        // Nesting is checked here, before each item, as upstream does: the
        // error is at the start of the first item inside a group that is
        // too deep.
        let depth = self.stack.len();
        if u64::try_from(depth).unwrap_or(u64::MAX) > u64::from(self.opts.parens_nest_limit) {
            return Err(self.error_here(codes::ERROR_PARENTHESES_NEST_TOO_DEEP));
        }

        let start = self.pos;
        let Some(c) = self.next_char() else {
            return Ok(());
        };
        proof {
            if escp {
                assert(self.bytes()[self.pos as int] == old(self).pattern@[old(self).pos + 1].spec_value() as u8);
            }
            if cmtp {
                assert(self.bytes()[self.pos as int] == 0x3f);
                assert(self.bytes()[self.pos + 1] == 0x23);
            }
        }

        // Quoted literals, up to \E.
        if self.in_quote {
            if c == u32::from(b'\\') && self.peek(0) == Some(b'E') {
                self.in_quote = false;
                self.pos += 1;
            } else {
                verbs::auto_callout(self, start)?;
                self.push_atom(NodeKind::Literal(c), start)?;
                self.last_repeat = None;
            }
            return Ok(());
        }

        // \Q and \E do not change the quantification state: A\Q\E+ is A+.
        if c == u32::from(b'\\') && matches!(self.peek(0), Some(b'Q' | b'E')) {
            if self.expect_cond_assert > 0
                && self.peek(0) == Some(b'Q')
                && !(self.peek(1) == Some(b'\\') && self.peek(2) == Some(b'E'))
            {
                return Err(self.error(codes::ERROR_CONDITION_ASSERTION_EXPECTED, start));
            }
            self.in_quote = self.peek(0) == Some(b'Q');
            self.pos += 1;
            return Ok(());
        }

        // White space and # comments in extended mode.
        if self.options.compile & opt::EXTENDED != 0 && options::skip_extended(self, c) {
            return Ok(());
        }

        // (?#...) comments.
        if c == u32::from(b'(') && self.peek(0) == Some(b'?') && self.peek(1) == Some(b'#') {
            return options::skip_comment(self);
        }

        // Automatic callouts go before every item except a quantifier.
        proof {
            if c == 0x7b {
                assert(self.bytes()[start as int] == 0x7b);
            }
        }
        if !self.is_quantifier_start(c) {
            verbs::auto_callout(self, start)?;
        }

        // After (?( an assertion (possibly after a callout) must follow.
        if self.expect_cond_assert > 0 {
            self.check_cond_assert(c, start)?;
        }
        self.prev_expect_cond_assert = self.expect_cond_assert;
        self.expect_cond_assert = 0;

        let prev_ok_quantifier = self.ok_quantifier;
        self.ok_quantifier = false;
        let prev_repeat = self.last_repeat.take();

        // A ? or + right after a quantifier makes it lazy or possessive.
        if let Some(id) = prev_repeat {
            if c == u32::from(b'?') || c == u32::from(b'+') {
                self.greed_suffix(id, c);
                proof {
                    if sp {
                        let o = *old(self);
                        assert(c == o.pattern@[o.pos as int].spec_value());
                        assert(Self::stepped_suffix(o, *self));
                    }
                }
                return Ok(());
            }
        }
        proof {
            if sp {
                assert(false);
            }
        }

        let Ok(b) = u8::try_from(c) else {
            self.push_atom(NodeKind::Literal(c), start)?;
            return Ok(());
        };
        let ghost mid = *self;
        proof {
            if qp {
                assert(c == old(self).pattern@[old(self).pos as int].spec_value());
                assert(b as u32 == c);
            }
            if litp {
                assert(c == old(self).pattern@[old(self).pos as int].spec_value());
                assert(b as u32 == c);
                assert(crate::subset::plain(b) || b == 0x2e || (clsp && b == 0x5b) || ((escp || digp) && b == 0x5c));
                assert(!clsp && !escp && !digp ==> crate::subset::plain(b) || b == 0x2e);
                assert(mid.pos == old(self).pos + 1);
            }
            if ancp {
                assert(c == old(self).pattern@[old(self).pos as int].spec_value());
                assert(b as u32 == c);
            }
            if litp || qp || setp || gp || cp || ancp {
                assert(Self::unit_read(*old(self), mid, b, prev_ok_quantifier));
            }
            if b == 0x5b {
                assert(self.bytes()[start as int] == 0x5b);
            }
            if b == 0x7b {
                assert(self.bytes()[start as int] == 0x7b);
            }
            if b == 0x5c {
                assert(self.bytes()[start as int] == 0x5c);
            }
        }
        self.step_unit(b, start, prev_ok_quantifier, Ghost(*old(self)))
    }

    /// `p` is `o` with the code unit `b` at its cursor read, its
    /// quantification state cleared, and `q` whether `o` might be
    /// quantified.
    pub(crate) open spec fn unit_read(o: Self, p: Self, b: u8, q: bool) -> bool {
        &&& p == Self::after_unit(o)
        &&& b as u32 == o.pattern@[o.pos as int].spec_value()
        &&& q == o.ok_quantifier
    }

    /// Parses the code unit `b` that [`step`](Self::step) read at `start`,
    /// the cursor of `o`, which made the parser `old(self)` reading it: an
    /// item, a quantifier, or a group's `(`, `|` or `)`. What it parses
    /// is what `step` says of `o`.
    #[verifier::spinoff_prover]
    fn step_unit(&mut self, b: u8, start: usize, prev_ok_quantifier: bool, Ghost(o): Ghost<Self>) -> (r: Result<(), ParseError>)
        requires
            o.inv(),
            o.pos < o.pattern@.len(),
            old(self).inv(),
            old(self).moved_on(o),
            start == o.pos,
            b == 0x5b ==> old(self).pos == start + 1 && old(self).bytes()[start as int] == 0x5b
                && old(self).class.scans@.last < start,
            b == 0x7b ==> old(self).pos == start + 1 && old(self).bytes()[start as int] == 0x7b
                && old(self).class.scans@.repeats.item.last < start,
            b == 0x5c ==> old(self).pos == start + 1 && old(self).bytes()[start as int] == 0x5c
                && old(self).class.scans@.repeats.escape.last < start && old(self).class.scans@.repeats.reads.last < start
                && old(self).class.scans@.repeats.names.last < start
                && old(self).class.scans@.repeats.props.last < start + 2,
            (o.seq_ready_q() && (crate::subset::gitem_at(o.pattern@, o.pos as int) || crate::subset::open_at(o.pattern@, o.pos as int)
                || crate::subset::cap_at(o.pattern@, o.pos as int) || crate::subset::bar_at(o.pattern@, o.pos as int)
                || crate::subset::close_at(o.pattern@, o.pos as int) || crate::subset::anc_at(o.pattern@, o.pos as int)))
                || (o.quant_ready() && crate::subset::quant_unit(
                o.pattern@[o.pos as int].spec_value(),
            )) || (o.seq_ready() && Self::setting_at(o)) ==> Self::unit_read(o, *old(self), b, prev_ok_quantifier),
        ensures
            final(self).inv(),
            final(self).moved_on(*old(self)),
            o.seq_ready_q() && crate::subset::gitem_at(o.pattern@, o.pos as int) ==> crate::subset::heap_only(r) && (r is Ok
                ==> Self::stepped_item(o, *final(self))),
            o.seq_ready_q() && crate::subset::anc_at(o.pattern@, o.pos as int) ==> crate::subset::heap_only(r) && (r is Ok
                ==> Self::stepped_anc(o, *final(self))),
            o.quant_ready() && crate::subset::quant_unit(o.pattern@[o.pos as int].spec_value()) ==> crate::subset::heap_only(r) && (r
                is Ok ==> Self::stepped_quant(o, *final(self))),
            o.seq_ready() && Self::setting_at(o) ==> crate::subset::heap_only(r),
            o.seq_ready() && Self::setting_at(o) && r is Ok ==> Self::stepped_setting(o, *final(self)),
            o.seq_ready_q() && crate::subset::open_at(o.pattern@, o.pos as int) ==> crate::subset::heap_only(r) && (r is Ok
                ==> Self::stepped_open(o, *final(self))),
            o.seq_ready_q() && crate::subset::cap_at(o.pattern@, o.pos as int) && o.options.compile & opt::NO_AUTO_CAPTURE == 0
                && o.capture_count < MAX_GROUP_NUMBER ==> crate::subset::heap_only(r) && (r is Ok ==> Self::stepped_cap(
                o,
                *final(self),
            )),
            o.seq_ready_q() && crate::subset::bar_at(o.pattern@, o.pos as int) && o.top_spec().reset is None
                ==> crate::subset::heap_only(r) && (r is Ok ==> Self::barred(Self::after_unit(o), *final(self))),
            o.seq_ready_q() && crate::subset::close_at(o.pattern@, o.pos as int) && o.stack@.len() > 0 && o.stack@.last().reset is None
                && (o.stack@.last().kind is NonCapture || o.stack@.last().kind is Capture) && o.top_spec().items_start
                <= o.items@.len() && o.top_spec().branches_start <= o.branches@.len() ==> crate::subset::heap_only(r) && (r is Ok
                ==> Self::closed(Self::after_unit(o), *final(self))),
    {
        let ghost mid = *old(self);
        let ghost cp = o.seq_ready_q() && crate::subset::cap_at(o.pattern@, o.pos as int) && o.options.compile & opt::NO_AUTO_CAPTURE
            == 0 && o.capture_count < MAX_GROUP_NUMBER;
        let ghost gp = o.seq_ready_q() && (crate::subset::open_at(o.pattern@, o.pos as int) || crate::subset::bar_at(o.pattern@, o.pos as int)
            || crate::subset::close_at(o.pattern@, o.pos as int));
        let ghost setp = o.seq_ready() && Self::setting_at(o);
        let ghost litp = o.seq_ready_q() && crate::subset::gitem_at(o.pattern@, o.pos as int);
        let ghost clsp = litp && crate::subset::kls_at(o.pattern@, o.pos as int);
        let ghost qp = o.quant_ready() && crate::subset::quant_unit(o.pattern@[o.pos as int].spec_value());
        let ghost ancp = o.seq_ready_q() && crate::subset::anc_at(o.pattern@, o.pos as int);
        proof {
            if gp && crate::subset::open_at(o.pattern@, o.pos as int) {
                assert(o.bytes()[o.pos + 1] == 0x3f);
                assert(o.bytes()[o.pos + 2] == 0x3a);
            }
            if cp {
                assert(o.bytes()[o.pos as int] == 0x28);
                assert(o.bytes()[o.pos + 1] != 0x3f);
                assert(o.bytes()[o.pos + 1] != 0x2a);
            }
        }
        match b {
            b'\\' => {
                let er = self.escape(start);
                proof {
                    if litp {
                        lemma_bs_stepped(o, mid, *self, er, start);
                    }
                }
                er?;
            },
            b'^' => {
                // (Its id is read only by the proof.)
                let _id = self.push_item(NodeKind::Assertion(Assertion::StartLine), start)?;
                proof {
                    if ancp {
                        lemma_anc_stepped(o, *self, _id);
                    }
                }
            }
            b'$' => {
                // (Its id is read only by the proof.)
                let _id = self.push_item(NodeKind::Assertion(Assertion::EndLine), start)?;
                proof {
                    if ancp {
                        lemma_anc_stepped(o, *self, _id);
                    }
                }
            }
            b'.' => {
                self.push_atom(NodeKind::Dot, start)?;
                proof {
                    if litp {
                        assert(self.pos == o.pos + 1);
                        assert(!crate::subset::cls_at(o.pattern@, o.pos as int));
                        assert(!crate::subset::not_at(o.pattern@, o.pos as int));
                        assert(!crate::subset::esc_at(o.pattern@, o.pos as int));
                        assert(!crate::subset::dig_at(o.pattern@, o.pos as int));
                        assert(mid == Self::after_unit(o));
                        assert(self.items@.drop_last() == o.items@);
                        assert(self.nodes@.last().kind == crate::subset::unit_ast_kind(o.pattern@[o.pos as int].spec_value()));
                        lemma_atom_stepped(o, *self);
                    }
                }
            }
            b'*' => {
                self.quantifier(start, prev_ok_quantifier, 0, None)?;
                proof {
                    if qp {
                        assert(Self::stepped_quant(o, *self));
                    }
                }
            }
            b'+' => {
                self.quantifier(start, prev_ok_quantifier, 1, None)?;
                proof {
                    if qp {
                        assert(Self::stepped_quant(o, *self));
                    }
                }
            }
            b'?' => {
                self.quantifier(start, prev_ok_quantifier, 0, Some(1))?;
                proof {
                    if qp {
                        assert(Self::stepped_quant(o, *self));
                    }
                }
            }
            b'{' => match self.read_repeat_counts(self.pos, Ghost(0), Ghost(start as int)) {
                (RepeatCounts::NotQuantifier, _) => {
                    self.push_atom(NodeKind::Literal(b as u32), start)?;
                }
                (RepeatCounts::Error(e), q) => return Err(self.error(e, q)),
                (RepeatCounts::Counts(min, max), q) => {
                    self.pos = q;
                    self.quantifier(start, prev_ok_quantifier, min, max)?;
                }
            },
            b'[' => {
                class::parse_class(self, start)?;
                proof {
                    if litp {
                        assert(clsp);
                        assert(class::cls_ready(mid, start));
                        assert(self.stack@.len() == o.stack@.len());
                        assert(!self.in_quote);
                        assert(self.expect_cond_assert == 0);
                        assert(self.last_repeat is None);
                        assert(self.verbs.quiet());
                        assert(self.seq_ready());
                        assert(Self::stepped_item(o, *self));
                    }
                }
            },
            b'(' => {
                proof {
                    if setp {
                        assert(mid == (Parser { pos: mid.pos, ok_quantifier: false, prev_expect_cond_assert: 0, ..o }));
                        assert(options::open_i(mid));
                    }
                    if gp {
                        assert(Self::nc_at(mid));
                    }
                    if cp {
                        assert(Self::cap_after(mid));
                    }
                }
                self.open_paren(start)?;
            },
            b')' => {
                self.close_group()?
            },
            b'|' => {
                self.alternation()?
            },
            _ => {
                self.push_atom(NodeKind::Literal(b as u32), start)?;
                proof {
                    if litp {
                        assert(self.pos == o.pos + 1);
                        assert(!crate::subset::cls_at(o.pattern@, o.pos as int));
                        assert(!crate::subset::not_at(o.pattern@, o.pos as int));
                        assert(!crate::subset::esc_at(o.pattern@, o.pos as int));
                        assert(!crate::subset::dig_at(o.pattern@, o.pos as int));
                        assert(mid == Self::after_unit(o));
                        assert(self.items@.drop_last() == o.items@);
                        assert(self.nodes@.last().kind == crate::subset::unit_ast_kind(o.pattern@[o.pos as int].spec_value()));
                        lemma_atom_stepped(o, *self);
                    }
                }
            }
        }
        Ok(())
    }

    /// Is `c` (just read) the start of a quantifier? A `{` was read as the
    /// one code unit before the cursor, past the last one this look-ahead
    /// scanned from (PW2).
    fn is_quantifier_start(&mut self, c: u32) -> (r: bool)
        requires
            old(self).inv(),
            c == 0x7b ==> old(self).pos >= 1 && old(self).bytes()[old(self).pos - 1] == 0x7b
                && old(self).class.scans@.repeats.peek.last < old(self).pos - 1,
        ensures
            final(self).inv(),
            r ==> c == 0x2a || c == 0x2b || c == 0x3f || c == 0x7b,
            Self::recharged(*final(self), *old(self), 1),
            c != 0x7b ==> *final(self) == *old(self),
    {
        if c != u32::from(b'{') {
            return c == u32::from(b'*') || c == u32::from(b'+') || c == u32::from(b'?');
        }
        let (counts, _) = self.read_repeat_counts(self.pos, Ghost(1), Ghost(self.pos - 1));
        !matches!(counts, RepeatCounts::NotQuantifier | RepeatCounts::Error(_))
    }

    /// Upstream's check that an assertion follows `(?(` (and a callout).
    fn check_cond_assert(&self, c: u32, start: usize) -> Result<(), ParseError> {
        let mut ok = c == u32::from(b'(')
            && self.remaining() >= 3
            && matches!(self.peek(0), Some(b'?' | b'*'));
        if ok {
            if self.peek(0) == Some(b'*') {
                ok = self
                    .peek_unit(1)
                    .is_some_and(|c| self.is_ctype(c, CTYPE_LCLETTER));
            } else {
                ok = match self.peek(1) {
                    Some(b'C') => self.expect_cond_assert == 2,
                    Some(b'=' | b'!') => true,
                    Some(b'<') => matches!(self.peek(2), Some(b'=' | b'!')),
                    _ => false,
                };
            }
        }
        if ok {
            return Ok(());
        }
        let offset = if self.expect_cond_assert == 2 {
            self.pos
        } else {
            start
        };
        Err(self.error(codes::ERROR_CONDITION_ASSERTION_EXPECTED, offset))
    }

    /// A quantifier that ends at the cursor: wraps the last item. Outside
    /// a group, after an item it may quantify, the repeat is the arena's
    /// next node and takes the item's place in the branch.
    fn quantifier(
        &mut self,
        start: usize,
        allowed: bool,
        min: u32,
        max: Option<u32>,
    ) -> (r: Result<(), ParseError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).unmoved(*old(self)),
            allowed && old(self).top_spec().items_start < old(self).items@.len() ==> {
                &&& r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED
                &&& r is Ok ==> {
                    &&& final(self).nodes@.len() == old(self).nodes@.len() + 1
                    &&& final(self).nodes@.drop_last() == old(self).nodes@
                    &&& final(self).nodes@.last().kind == NodeKind::Repeat(
                        Repeat { child: old(self).items@.last(), min, max, greed: Greed::Greedy },
                    )
                    &&& final(self).nodes@.last().options == old(self).options
                    &&& final(self).items@.len() == old(self).items@.len()
                    &&& final(self).items@.drop_last() == old(self).items@.drop_last()
                    &&& final(self).items@.last().spec_index() == old(self).nodes@.len()
                    &&& final(self).last_repeat == Some(final(self).items@.last())
                    &&& *final(self) == (Parser {
                        nodes: final(self).nodes,
                        items: final(self).items,
                        last_repeat: final(self).last_repeat,
                        ok_quantifier: false,
                        ..*old(self)
                    })
                }
            },
    {
        if !allowed {
            return Err(self.error_here(codes::ERROR_QUANTIFIER_INVALID));
        }
        let first = self.top_ref().items_start;
        let ghost i0 = self.items@;
        let popped = if self.items.len() > first { self.items.pop() } else { None };
        let Some(child) = popped else {
            return Err(self.error(codes::ERROR_INTERNAL_UNEXPECTED_REPEAT, start));
        };
        let child_start = self.node(child).map_or(start, |n| n.span.start);
        let id = self.add_node(
            NodeKind::Repeat(Repeat {
                child,
                min,
                max,
                greed: Greed::Greedy,
            }),
            child_start,
        )?;
        self.push_node(id, false)?;
        self.last_repeat = Some(id);
        proof {
            assert(self.items@.drop_last() =~= i0.drop_last());
        }
        Ok(())
    }

    /// A `?` or `+` (`c`) just read after a quantifier: makes the repeat
    /// that quantifier made, node `id`, lazy or possessive, and ends its
    /// span at the cursor.
    fn greed_suffix(&mut self, id: NodeId, c: u32)
        ensures
            *final(self) == (Parser { nodes: final(self).nodes, ..*old(self) }),
            final(self).nodes@.len() == old(self).nodes@.len(),
            forall|j: int| 0 <= j < old(self).nodes@.len() && j != id.spec_index() ==> #[trigger] final(self).nodes@[j]
                == old(self).nodes@[j],
            id.spec_index() < old(self).nodes@.len() && old(self).nodes@[id.spec_index() as int].kind is Repeat ==> {
                let k = id.spec_index() as int;
                &&& final(self).nodes@[k].kind == NodeKind::Repeat(
                    Repeat {
                        greed: if c == 0x3f { Greed::Lazy } else { Greed::Possessive },
                        ..old(self).nodes@[k].kind->Repeat_0
                    },
                )
                &&& final(self).nodes@[k].options == old(self).nodes@[k].options
            },
    {
        let pos = self.pos;
        let i = id.index();
        if i < self.nodes.len() {
            self.nodes[i].span.end = pos;
            let greed = if c == u32::from(b'?') {
                Greed::Lazy
            } else {
                Greed::Possessive
            };
            if let NodeKind::Repeat(r) = &self.nodes[i].kind {
                let rep = Repeat {
                    child: r.child,
                    min: r.min,
                    max: r.max,
                    greed,
                };
                self.nodes[i].kind = NodeKind::Repeat(rep);
            }
        }
    }

    /// A backslash at `start`; the cursor is after it, and it is past the
    /// last one the quantifier look-ahead (PW2), the escapes' readers
    /// (PW3) and the reference readers (PW4) scanned from; the `{` two
    /// units after it is past the last one the property names' loop
    /// (PW3) scanned from.
    fn escape(&mut self, start: usize) -> (r: Result<(), ParseError>)
        requires
            old(self).inv(),
            old(self).pos == start + 1,
            old(self).bytes()[start as int] == 0x5c,
            old(self).class.scans@.repeats.escape.last < start,
            old(self).class.scans@.repeats.reads.last < start,
            old(self).class.scans@.repeats.names.last < start,
            old(self).class.scans@.repeats.props.last < start + 2,
        ensures
            final(self).inv(),
            final(self).moved_on(*old(self)),
            Self::escaped(*old(self), *final(self), r, start),
    {
        proof {
            reveal(Parser::escaped);
        }
        let after = self.pos;
        let result = match escape::check_escape(self, after, false) {
            Ok((esc, end)) => {
                self.pos = end;
                self.escape_item(esc, start)
            }
            Err(e) => Err(e),
        };
        if let Err(e) = result {
            if self.options.extra & xopt::BAD_ESCAPE_IS_LITERAL != 0
                && e.code != codes::ERROR_HEAP_FAILED
            {
                // The character after the backslash is taken literally.
                self.pos = after;
                let c = self.next_char().unwrap_or(u32::from(b'\\'));
                self.push_atom(NodeKind::Literal(c), start)?;
                return Ok(());
            }
        }
        result
    }

    /// Adds the item for a recognized escape. A reference (`\g`, `\k`,
    /// whose letter is just after the `\` at `start`) charges the
    /// reference readers' ledger (PW4), and a property (`\p`, `\P`, with
    /// the cursor after the letter) that of the property names' loop
    /// (PW3).
    fn escape_item(&mut self, esc: escape::Escape, start: usize) -> (r: Result<(), ParseError>)
        requires
            old(self).inv(),
            esc == Escape::G || esc == Escape::K ==> old(self).pos == start + 2 && old(self).bytes()[start as int]
                == 0x5c && old(self).bytes()[start + 1] != 0x5c && old(self).class.scans@.repeats.names.last < start,
            esc is Property ==> old(self).pos == start + 2 && old(self).class.scans@.repeats.props.last < start + 2,
        ensures
            final(self).inv(),
            final(self).moved_on(*old(self)),
            !(esc == Escape::G || esc == Escape::K || esc is Property) ==> final(self).class.scans == old(self).class.scans,
            final(self).class.scans@ == (class::Scans {
                repeats: Repeats {
                    names: final(self).class.scans@.repeats.names,
                    props: final(self).class.scans@.repeats.props,
                    ..old(self).class.scans@.repeats
                },
                ..old(self).class.scans@
            }),
            !(esc is Property) ==> final(self).class.scans@.repeats.props == old(self).class.scans@.repeats.props,
            esc is Property ==> final(self).class.scans@.repeats.props.last <= start + 2,
            !(esc == Escape::G || esc == Escape::K) ==> final(self).class.scans@.repeats.names
                == old(self).class.scans@.repeats.names,
            esc == Escape::G || esc == Escape::K ==> final(self).class.scans@.repeats.names.last <= start || (r is Err
                && final(self).options.extra & xopt::BAD_ESCAPE_IS_LITERAL == 0),
            esc matches Escape::Literal(c) ==> crate::subset::heap_only(r) && (r is Ok ==> Self::pushed_lit(
                *old(self),
                *final(self),
                c,
                start,
            )),
            esc == Escape::Type(CharType::Digit) ==> crate::subset::heap_only(r) && (r is Ok ==> Self::pushed_kind(
                *old(self),
                *final(self),
                NodeKind::CharType(CharType::Digit),
                start,
            )),
    {
        match esc {
            Escape::Literal(c) => {
                self.push_atom(NodeKind::Literal(c), start)?;
                proof {
                    assert(self.items@.drop_last() =~= old(self).items@);
                }
            }
            Escape::Backref(n) => {
                self.push_atom(NodeKind::Backref(Reference::Number(n)), start)?;
            }
            Escape::Type(CharType::CodeUnit)
                if self.options.compile & opt::NEVER_BACKSLASH_C != 0 =>
            {
                return Err(self.error_here(codes::ERROR_BACKSLASH_C_CALLER_DISABLED));
            }
            // In UTF-8 and UTF-16 mode `\C` is refused (ABI-031): it is the
            // only item that leaves a match inside a character, so without it
            // none is reachable on a valid subject from a start on a character
            // boundary. A UTF-32 unit is a whole character, so there it stays.
            // Under BAD_ESCAPE_IS_LITERAL, `escape` takes the error as a
            // literal `C`, as libpcre2 does its own refusals.
            Escape::Type(CharType::CodeUnit) if self.utf() && U::WIDTH != crate::Width::W32 => {
                return Err(self.error_here(codes::ERROR_BACKSLASH_C_LIBRARY_DISABLED));
            }
            Escape::Type(t) => {
                self.push_atom(NodeKind::CharType(t), start)?;
                proof {
                    assert(self.items@.drop_last() =~= old(self).items@);
                }
            }
            Escape::Assertion(a) => {
                self.push_item(NodeKind::Assertion(a), start)?;
            }
            Escape::ResetMatchStart => {
                self.push_item(NodeKind::ResetMatchStart, start)?;
            }
            Escape::BraceU => {
                // \u{ not followed by hex digits and } (EXTRA_ALT_BSUX): the
                // two literals "u{", so that "\u{ 12}" is not u{12}.
                let u = self.add_node_span(
                    NodeKind::Literal(u32::from(b'u')),
                    Span::new(start, self.pos.saturating_sub(1)),
                )?;
                self.push_node(u, true)?;
                let brace_start = self.pos.saturating_sub(1);
                self.push_atom(NodeKind::Literal(u32::from(b'{')), brace_start)?;
            }
            Escape::Property { negated } => {
                let prop = class::parse_property(self, start, negated)?;
                self.push_atom(NodeKind::Property(prop), start)?;
            }
            Escape::G | Escape::K => {
                let kind = groups::parse_escape_reference(self, Ghost(start as int), esc)?;
                self.push_atom(kind, start)?;
            }
            // \Q and \E are handled before escapes are parsed.
            Escape::Quote | Escape::EndQuote => {}
        }
        Ok(())
    }

    /// `(` at `start`; the cursor is after it.
    fn open_paren(&mut self, start: usize) -> (r: Result<(), ParseError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).moved_on(*old(self)),
            options::open_i(*old(self)) ==> crate::subset::heap_only(r),
            options::open_i(*old(self)) && r is Ok ==> options::set_caseless(
                *old(self),
                *final(self),
                start,
                (old(self).pos + 3) as usize,
            ),
            Self::nc_at(*old(self)) ==> crate::subset::heap_only(r) && (r is Ok ==> final(self).stack@ == old(self).stack@.push(
                Self::nc_frame(*old(self), start, (old(self).pos + 2) as usize),
            ) && *final(self) == (Parser { pos: (old(self).pos + 2) as usize, stack: final(self).stack, ..*old(self) })),
            Self::cap_after(*old(self)) ==> crate::subset::heap_only(r) && (r is Ok ==> final(self).stack@ == old(self).stack@.push(
                Self::cap_frame(*old(self), start, old(self).pos),
            ) && *final(self) == (Parser {
                stack: final(self).stack,
                capture_count: (old(self).capture_count + 1) as u32,
                ..*old(self)
            })),
    {
        let ghost oi = options::open_i(*self);
        let Some(next) = self.peek(0) else {
            return Err(self.error_here(codes::ERROR_MISSING_CLOSING_PARENTHESIS));
        };
        if next == b'*' {
            // "(*" then the end or ")" consumes only the "(", so that the
            // "*" is a quantifier error rather than a verb error.
            return match self.peek(1) {
                None | Some(b')') => Ok(()),
                // An alpha assertion starts with a code unit that the
                // tables' ctypes mark as a lower-case letter.
                Some(_)
                    if self
                        .peek_unit(1)
                        .is_some_and(|c| self.is_ctype(c, CTYPE_LCLETTER)) =>
                {
                    groups::parse_alpha_assertion(self, start)
                }
                Some(_) => verbs::parse_verb(self, start),
            };
        }
        if next != b'?' {
            let kind = if self.options.compile & opt::NO_AUTO_CAPTURE == 0 {
                self.count_capture()?;
                GroupKind::Capture { name: None }
            } else {
                GroupKind::NonCapture
            };
            return self.open_group(kind, start);
        }

        // Items starting (?
        self.pos += 1;
        let Some(next) = self.peek(0) else {
            return Err(self.error_here(codes::ERROR_MISSING_CLOSING_PARENTHESIS));
        };
        match next {
            b':' => {
                self.pos += 1;
                self.open_group(GroupKind::NonCapture, start)
            }
            b'\'' => self.named_group(start, b'\''),
            b'<' if !matches!(self.peek(1), Some(b'=' | b'!' | b'*')) => {
                self.named_group(start, b'>')
            }
            b'P' => match self.peek(1) {
                None => Err(self.error(codes::ERROR_MISSING_CLOSING_PARENTHESIS, self.pos + 1)),
                Some(b'<') => {
                    self.pos += 1;
                    self.named_group(start, b'>')
                }
                Some(b'=' | b'>') => groups::parse_group(self, start),
                Some(_) => {
                    let offset = self.forward_char(self.pos + 1);
                    Err(self.error(codes::ERROR_UNRECOGNIZED_AFTER_QUERY_P, offset))
                }
            },
            b'-' if matches!(self.peek(1), Some(b) if is_digit(b)) => {
                groups::parse_group(self, start)
            }
            b'|' | b'>' | b'=' | b'!' | b'*' | b'<' | b'(' | b'R' | b'+' | b'&' | b'0'..=b'9' => {
                groups::parse_group(self, start)
            }
            b'C' => verbs::parse_callout(self, start),
            b'[' => {
                self.pos += 1;
                class::parse_perl_extended_class(self, start)
            }
            _ => {
                let ghost mid = *self;
                proof {
                    if oi {
                        assert(options::setting_i(mid));
                        assert(mid == (Parser { pos: mid.pos, ..*old(self) }));
                    }
                }
                options::parse_option_setting(self, start)
            },
        }
    }

    /// `(?<name>`, `(?'name'` or `(?P<name>`: the cursor is at the opening
    /// delimiter and `terminator` closes the name. As upstream, the name is
    /// checked against the earlier ones here (too many names, a duplicate
    /// name, two names for one number), after the terminator; lowering
    /// builds the name table later.
    fn named_group(&mut self, start: usize, terminator: u8) -> (r: Result<(), ParseError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).moved_on(*old(self)),
    {
        let (name, end) = self.read_name(self.pos, Some(terminator))?;
        self.pos = end;
        self.count_capture()?;
        let dupnames = self.options.compile & opt::DUPNAMES != 0;
        self.names
            .add(&name.text, self.capture_count, dupnames, end)?;
        self.open_group(GroupKind::Capture { name: Some(name) }, start)
    }
}

/// Is `c` a decimal digit (General_Category `Nd`), for group names?
fn is_unicode_digit(c: u32) -> bool {
    cg_pcre2_unicode::props(c).category == GeneralCategory::Nd
}

/// Is `c` a letter (General_Category `L`), for group names?
fn is_unicode_letter(c: u32) -> bool {
    use GeneralCategory::{Ll, Lm, Lo, Lt, Lu};
    matches!(cg_pcre2_unicode::props(c).category, Ll | Lm | Lo | Lt | Lu)
}

} // verus!

// Kani harnesses for this file's seams (`make kani`); never part of a
// build.
#[cfg(kani)]
#[path = "../kani/parse.rs"]
mod kani_proofs;
