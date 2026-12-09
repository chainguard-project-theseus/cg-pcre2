//! Option settings and pattern-level items: start-of-pattern items such as
//! `(*UTF)` and `(*LIMIT_MATCH=n)`, inline options `(?imnrsxJU)` and
//! `(?flags:...)`, extended-mode white space and comments, `(?#...)`, and
//! the `PCRE2_EXTRA_MATCH_LINE`/`MATCH_WORD` wrapping (design 4.1).
//!
//! Option scoping is the main loop's: every group saves `Parser::options`
//! when it opens and restores it at its `)`, so an option setting only
//! changes `Parser::options` and adds a `NodeKind::SetOptions` item. Every
//! setting gets its node (or its `GroupKind::ScopedOptions` group), even
//! one that changes nothing, so the IR sees each `J` (`PCRE2_INFO_JCHANGED`)
//! in the setting's span.
//!
//! The checks upstream makes after the start-of-pattern items (`NEVER_UTF`,
//! the UTF validity of the pattern, `NEVER_UCP`, the Turkish casing rules)
//! are made here too, in upstream's order, at the offset after the items.
//! The parser therefore validates a UTF pattern itself (unless
//! `PCRE2_NO_UTF_CHECK`), because `(*UTF)` can switch UTF on.

use crate::ast::{
    Assertion, Group, GroupKind, NodeId, NodeKind, OptionBits, Span, StartItem, StartItemKind,
};
use crate::tables::{CTYPE_SPACE, Tables};
use crate::units::CodeUnit;
use crate::{Width, codes};
use vstd::prelude::*;

use super::{ParseError, Parser, opt, try_copy, try_one, try_push, xopt};

verus! {

/// `PCRE2_NEWLINE_CR`
pub const NEWLINE_CR: u32 = 1;
/// `PCRE2_NEWLINE_LF`
pub const NEWLINE_LF: u32 = 2;
/// `PCRE2_NEWLINE_CRLF`
pub const NEWLINE_CRLF: u32 = 3;
/// `PCRE2_NEWLINE_ANY`
pub const NEWLINE_ANY: u32 = 4;
/// `PCRE2_NEWLINE_ANYCRLF`
pub const NEWLINE_ANYCRLF: u32 = 5;
/// `PCRE2_NEWLINE_NUL`
pub const NEWLINE_NUL: u32 = 6;
/// `PCRE2_BSR_UNICODE`
pub const BSR_UNICODE: u32 = 1;
/// `PCRE2_BSR_ANYCRLF`
pub const BSR_ANYCRLF: u32 = 2;

/// Option parsing state kept across items.
#[derive(Debug)]
pub(crate) struct State {
    /// The newline convention set by a start-of-pattern item, if any. It
    /// decides where a `#` comment ends in extended mode.
    pub(crate) newline: Option<u32>,
}

impl State {
    /// No newline convention set yet.
    pub(crate) fn new() -> (s: State)
        ensures
            s.newline is None,
    {
        State { newline: None }
    }
}

/// Upstream's checks after the start-of-pattern items pass on `p`
/// ([`check_pattern_options`]): no UTF, no `UCP` with `NEVER_UCP`, no
/// Turkish casing, and a known newline convention from the caller.
pub(crate) open spec fn checks_pass<U: CodeUnit>(p: Parser<'_, U>) -> bool {
    &&& p.options.compile & opt::UTF == 0
    &&& !(p.options.compile & opt::UCP != 0 && p.options.compile & opt::NEVER_UCP != 0)
    &&& p.options.extra & xopt::TURKISH_CASING == 0
    &&& p.options_state.newline is None
    &&& NEWLINE_CR <= p.opts.newline <= NEWLINE_NUL
}

/// What a start-of-pattern item does.
#[derive(Clone, Copy)]
enum Effect {
    /// Sets a `PCRE2_*` compile option.
    Option(u32),
    /// Sets a `PCRE2_EXTRA_*` option.
    Extra(u32),
    /// Only recorded as a start item (flags, the `\R` convention).
    Flag,
    /// Sets the newline convention.
    Newline(u32),
    /// Reads `n)` for a limit.
    Limit,
}

/// `(*UTFn)`, the first of upstream's start items: `(*UTF8)`, `(*UTF16)`
/// or `(*UTF32)`, after the library's width.
fn utf_n(width: Width) -> &'static [u8] {
    match width {
        Width::W8 => b"UTF8)",
        Width::W16 => b"UTF16)",
        Width::W32 => b"UTF32)",
    }
}

/// Upstream's `pso_list`, in its order after `(*UTFn)` ([`utf_n`]): the
/// text after `(*` (matched as a prefix) and what it does.
// verus! needs the lifetimes written out.
#[allow(clippy::redundant_static_lifetimes)]
exec const START_ITEMS: &'static [(&'static [u8], Effect, StartItemKind)] = &[
    (b"UTF)", Effect::Option(opt::UTF), StartItemKind::Utf),
    (b"UCP)", Effect::Option(opt::UCP), StartItemKind::Ucp),
    (b"NOTEMPTY)", Effect::Flag, StartItemKind::NotEmpty),
    (
        b"NOTEMPTY_ATSTART)",
        Effect::Flag,
        StartItemKind::NotEmptyAtStart,
    ),
    (
        b"NO_AUTO_POSSESS)",
        Effect::Option(opt::NO_AUTO_POSSESS),
        StartItemKind::NoAutoPossess,
    ),
    (
        b"NO_DOTSTAR_ANCHOR)",
        Effect::Option(opt::NO_DOTSTAR_ANCHOR),
        StartItemKind::NoDotstarAnchor,
    ),
    (b"NO_JIT)", Effect::Flag, StartItemKind::NoJit),
    (
        b"NO_START_OPT)",
        Effect::Option(opt::NO_START_OPTIMIZE),
        StartItemKind::NoStartOpt,
    ),
    (
        b"CASELESS_RESTRICT)",
        Effect::Extra(xopt::CASELESS_RESTRICT),
        StartItemKind::CaselessRestrict,
    ),
    (
        b"TURKISH_CASING)",
        Effect::Extra(xopt::TURKISH_CASING),
        StartItemKind::TurkishCasing,
    ),
    (b"LIMIT_HEAP=", Effect::Limit, StartItemKind::LimitHeap(0)),
    (b"LIMIT_MATCH=", Effect::Limit, StartItemKind::LimitMatch(0)),
    (b"LIMIT_DEPTH=", Effect::Limit, StartItemKind::LimitDepth(0)),
    (
        b"LIMIT_RECURSION=",
        Effect::Limit,
        StartItemKind::LimitDepth(0),
    ),
    (
        b"CR)",
        Effect::Newline(NEWLINE_CR),
        StartItemKind::Newline(NEWLINE_CR),
    ),
    (
        b"LF)",
        Effect::Newline(NEWLINE_LF),
        StartItemKind::Newline(NEWLINE_LF),
    ),
    (
        b"CRLF)",
        Effect::Newline(NEWLINE_CRLF),
        StartItemKind::Newline(NEWLINE_CRLF),
    ),
    (
        b"ANY)",
        Effect::Newline(NEWLINE_ANY),
        StartItemKind::Newline(NEWLINE_ANY),
    ),
    (
        b"NUL)",
        Effect::Newline(NEWLINE_NUL),
        StartItemKind::Newline(NEWLINE_NUL),
    ),
    (
        b"ANYCRLF)",
        Effect::Newline(NEWLINE_ANYCRLF),
        StartItemKind::Newline(NEWLINE_ANYCRLF),
    ),
    (
        b"BSR_ANYCRLF)",
        Effect::Flag,
        StartItemKind::Bsr(BSR_ANYCRLF),
    ),
    (
        b"BSR_UNICODE)",
        Effect::Flag,
        StartItemKind::Bsr(BSR_UNICODE),
    ),
];

/// Reads the digits of a `(*LIMIT_...=` item at `pos` up to its `)`, as
/// upstream does: the value is at most 4294967289, because reading stops
/// before a digit once the value exceeds `u32::MAX / 10 - 1`. Returns the
/// value and the offset after the `)`, or `ERROR_VERB_UNKNOWN` at the
/// offset where reading stopped.
fn read_limit<U: CodeUnit>(p: &Parser<'_, U>, pos: usize) -> (r: Result<(u32, usize), ParseError>)
    requires
        pos <= p.pattern@.len(),
    ensures
        r matches Ok((_, end)) ==> pos < end <= p.pattern@.len(),
{
    let mut value: u32 = 0;
    let mut i = pos;
    loop
        invariant
            pos <= i <= p.pattern@.len(),
        decreases p.pattern@.len() - i,
    {
        let Some(b) = p.at(i) else { break };
        if !b.is_ascii_digit() {
            break;
        }
        let next = if value > u32::MAX / 10 - 1 {
            None
        } else {
            value
                .checked_mul(10)
                .and_then(|v| v.checked_add(u32::from(b - b'0')))
        };
        let Some(next) = next else { break };
        value = next;
        i += 1;
    }
    if i == pos || p.at(i) != Some(b')') {
        return Err(p.error(codes::ERROR_VERB_UNKNOWN, i));
    }
    Ok((value, i + 1))
}

/// Start-of-pattern items, read before the pattern body, then upstream's
/// checks that follow them (`check_pattern_options`). Updates
/// `Parser::options` and `Parser::start_items`, and leaves the cursor at
/// the body. An unknown `(*` item ends the list and is left for the verb
/// parser.
pub(crate) fn parse_start_items<U: CodeUnit>(p: &mut Parser<'_, U>) -> (r: Result<(), ParseError>)
    requires
        old(p).inv(),
    ensures
        final(p).inv(),
        final(p).moved_on(*old(p)),
        old(p).pos == 0 && (old(p).pattern@.len() <= 1 || old(p).bytes()[0] != 0x28 || old(p).bytes()[1] != 0x2a) ==> *final(p) == *old(p),
        old(p).pos == 0 && (old(p).pattern@.len() <= 1 || old(p).bytes()[0] != 0x28 || old(p).bytes()[1] != 0x2a) && checks_pass(*old(p)) ==> r is Ok,
{
    let ghost none = old(p).pos == 0 && (old(p).pattern@.len() <= 1 || old(p).bytes()[0] != 0x28 || old(p).bytes()[1] != 0x2a);
    while p.at(p.pos) == Some(b'(') && p.peek(1) == Some(b'*')
        invariant
            p.inv(),
            p.moved_on(*old(p)),
            none == (old(p).pos == 0 && (old(p).pattern@.len() <= 1 || old(p).bytes()[0] != 0x28 || old(p).bytes()[1] != 0x2a)),
            none ==> *p == *old(p),
        decreases p.pattern@.len() - p.pos,
    {
        let start = p.pos;
        let name_start = start + 2;
        let utf_item = (
            utf_n(U::WIDTH),
            Effect::Option(opt::UTF),
            StartItemKind::Utf,
        );
        // The first item the units at `name_start` spell (`find` over
        // `(*UTFn)` and then `START_ITEMS`).
        let mut found: Option<(&'static [u8], Effect, StartItemKind)> = None;
        if p.starts_with_at(name_start, utf_item.0) {
            found = Some(utf_item);
        } else {
            let items = START_ITEMS;
            let mut k: usize = 0;
            while k < items.len()
                invariant
                    found matches Some(f) ==> name_start + f.0@.len() <= p.pattern@.len(),
                decreases items@.len() - k,
            {
                let item = items[k];
                if p.starts_with_at(name_start, item.0) {
                    found = Some(item);
                    break;
                }
                k += 1;
            }
        }
        let Some((name, effect, kind)) = found else {
            break;
        };
        let mut end = name_start + name.len();
        let kind = match effect {
            Effect::Option(bit) => {
                p.options.compile |= bit;
                kind
            }
            Effect::Extra(bit) => {
                p.options.extra |= bit;
                kind
            }
            Effect::Flag => kind,
            Effect::Newline(nl) => {
                p.options_state.newline = Some(nl);
                kind
            }
            Effect::Limit => {
                let (value, after) = read_limit(p, end)?;
                end = after;
                match kind {
                    StartItemKind::LimitHeap(_) => StartItemKind::LimitHeap(value),
                    StartItemKind::LimitMatch(_) => StartItemKind::LimitMatch(value),
                    _ => StartItemKind::LimitDepth(value),
                }
            }
        };
        p.pos = end;
        let item = StartItem {
            kind,
            span: Span::new(start, end),
        };
        try_push(&mut p.start_items, item, end)?;
    }
    check_pattern_options(p, p.pos)
}

/// Upstream's checks after the start-of-pattern items, in its order, with
/// the errors at `offset` (the end of the items).
// Comparisons, not `RangeInclusive::contains`, which Verus does not
// specify.
#[allow(clippy::manual_range_contains)]
fn check_pattern_options<U: CodeUnit>(p: &Parser<'_, U>, offset: usize) -> (r: Result<(), ParseError>)
    ensures
        checks_pass(*p) ==> r is Ok,
{
    let compile = p.options.compile;
    let extra = p.options.extra;
    let utf = compile & opt::UTF != 0;
    if utf {
        if p.opts.options & opt::NEVER_UTF != 0 {
            return Err(p.error(codes::ERROR_UTF_IS_DISABLED, offset));
        }
        if p.opts.options & opt::NO_UTF_CHECK == 0 {
            if let Err(e) = U::validate(p.pattern) {
                return Err(p.error(e.code, e.offset));
            }
        }
        // UTF-16 cannot hold a surrogate code point.
        if U::WIDTH == Width::W16 && p.opts.extra_options & xopt::ALLOW_SURROGATE_ESCAPES != 0 {
            return Err(p.error(codes::ERROR_NO_SURROGATES_IN_UTF16, offset));
        }
    }
    let ucp = compile & opt::UCP != 0;
    if ucp && compile & opt::NEVER_UCP != 0 {
        return Err(p.error(codes::ERROR_UCP_IS_DISABLED, offset));
    }
    if extra & xopt::TURKISH_CASING != 0 {
        if !utf && !ucp {
            return Err(p.error(codes::ERROR_EXTRA_CASING_REQUIRES_UNICODE, offset));
        }
        // The 8-bit library cannot hold the dotted and dotless I outside
        // UTF mode.
        if !utf && U::WIDTH == Width::W8 {
            return Err(p.error(codes::ERROR_TURKISH_CASING_REQUIRES_UTF, offset));
        }
        if extra & xopt::CASELESS_RESTRICT != 0 {
            return Err(p.error(codes::ERROR_EXTRA_CASING_INCOMPATIBLE, offset));
        }
    }
    let nl = newline(p);
    if nl < NEWLINE_CR || nl > NEWLINE_NUL {
        return Err(p.error(codes::ERROR_INTERNAL_UNKNOWN_NEWLINE, offset));
    }
    Ok(())
}

/// The newline convention in force: the last newline start item, else the
/// compile context's.
fn newline<U: CodeUnit>(p: &Parser<'_, U>) -> (r: u32)
    ensures
        p.options_state.newline is None ==> r == p.opts.newline,
{
    p.options_state.newline.unwrap_or(p.opts.newline)
}

/// The length of the newline at `i` under the current convention
/// (upstream's `IS_NEWLINE`), or `None` if there is none.
/// CR at `i`: CRLF if LF follows, else CR alone.
fn cr_lf<U: CodeUnit>(p: &Parser<'_, U>, i: usize) -> Option<usize> {
    if p.at(i.checked_add(1)?) == Some(b'\n') {
        Some(2)
    } else {
        Some(1)
    }
}

fn newline_at<U: CodeUnit>(p: &Parser<'_, U>, i: usize) -> Option<usize> {
    match newline(p) {
        NEWLINE_CR => (p.at(i)? == b'\r').then_some(1),
        NEWLINE_LF => (p.at(i)? == b'\n').then_some(1),
        NEWLINE_NUL => (p.at(i)? == 0).then_some(1),
        NEWLINE_CRLF => (p.at(i)? == b'\r' && p.at(i.checked_add(1)?)? == b'\n').then_some(2),
        NEWLINE_ANYCRLF => match p.char_at(i)?.0 {
            0x0a => Some(1),
            0x0d => cr_lf(p, i),
            _ => None,
        },
        NEWLINE_ANY => match p.char_at(i)? {
            (0x0a..=0x0c, _) => Some(1),
            (0x0d, _) => cr_lf(p, i),
            (0x85 | 0x2028 | 0x2029, len) => Some(len),
            _ => None,
        },
        _ => None,
    }
}

/// Is `c` extended-mode white space? These are the characters below 256
/// that the tables' `ctypes` mark as space (the `isspace()` characters of
/// the tables' locale; HT, LF, VT, FF, CR and space in the default ones),
/// and the rest of Unicode's Pattern White Space: NEL, U+200E, U+200F,
/// U+2028 and U+2029.
fn is_extended_space(c: u32, tables: Tables<'_>) -> bool {
    (c < 256 && tables.ctypes(c) & CTYPE_SPACE != 0)
        || matches!(c, 0x85 | 0x200e | 0x200f | 0x2028 | 0x2029)
}

/// Called in extended mode with the character `c` just read. Returns true
/// if it was white space or a `#` comment (skipped, with the cursor after
/// it), false if it is an item.
pub(crate) fn skip_extended<U: CodeUnit>(p: &mut Parser<'_, U>, c: u32) -> (r: bool)
    requires
        old(p).inv(),
    ensures
        final(p).inv(),
        final(p).moved_on(*old(p)),
        final(p).options == old(p).options,
        !r ==> *final(p) == *old(p),
{
    if is_extended_space(c, p.tables) {
        return true;
    }
    if c != u32::from(b'#') {
        return false;
    }
    // A comment runs to the end of the line under the current newline
    // convention, or to the end of the pattern.
    while !p.at_end()
        invariant
            p.inv(),
            p.moved_on(*old(p)),
            p.options == old(p).options,
        decreases p.pattern@.len() - p.pos,
    {
        if let Some(len) = newline_at(p, p.pos) {
            p.pos = p.pos.saturating_add(len).min(p.pattern.len());
            break;
        }
        p.pos = p.forward_char(p.pos);
    }
    true
}

/// `(?#`, with the cursor after the `(`: skips the comment up to its `)`.
/// `ERROR_MISSING_COMMENT_CLOSING` at the end of the pattern if there is
/// none.
pub(crate) fn skip_comment<U: CodeUnit>(p: &mut Parser<'_, U>) -> (r: Result<(), ParseError>)
    requires
        old(p).inv(),
    ensures
        final(p).inv(),
        final(p).moved_on(*old(p)),
        final(p).options == old(p).options,
        r is Ok ==> final(p).pos > old(p).pos,
        old(p).pos >= 1 && crate::subset::cmt_at(old(p).pattern@, old(p).pos - 1) ==> r is Ok,
        old(p).pos >= 1 && crate::subset::cmt_at(old(p).pattern@, old(p).pos - 1) ==> *final(p) == (Parser {
            pos: crate::subset::cmt_end(old(p).pattern@, old(p).pos - 1) as usize,
            ..*old(p)
        }),
{
    let ghost cm = old(p).pos >= 1 && crate::subset::cmt_at(old(p).pattern@, old(p).pos - 1);
    let ghost s = old(p).pos - 1 + 3;
    let ghost close = s + crate::subset::cmt_run(old(p).pattern@, s);
    proof {
        crate::subset::lemma_cmt_run(old(p).pattern@, s);
        if cm {
            assert(close + 1 == crate::subset::cmt_end(old(p).pattern@, old(p).pos - 1));
        }
    }
    // The cursor is at the "?"; the comment text starts after the "#"
    // (`position` of the first ")" from there).
    let body = p.pos.saturating_add(2);
    assert(body == s);
    let mut i = body;
    loop
        invariant
            body <= i,
            i <= p.pattern@.len() || i == body,
            p.inv(),
            p.pos <= body,
            *p == *old(p),
            body == s,
            cm == (old(p).pos >= 1 && crate::subset::cmt_at(old(p).pattern@, old(p).pos - 1)),
            cm ==> close + 1 == crate::subset::cmt_end(old(p).pattern@, old(p).pos - 1),
            cm ==> i <= close,
            cm ==> close < p.pattern@.len() && p.bytes()[close] == 0x29,
            cm ==> forall|k: int| body <= k < close ==> (#[trigger] p.pattern@[k].spec_value()) <= 0x7f && crate::subset::plain(
                p.pattern@[k].spec_value() as u8,
            ),
        decreases p.pattern@.len() - i,
    {
        proof {
            if cm && i < close {
                assert(p.pattern@[i as int].spec_value() <= 0x7f);
                assert(p.bytes()[i as int] == p.pattern@[i as int].spec_value() as u8);
            }
        }
        match p.at(i) {
            None => return Err(p.error(codes::ERROR_MISSING_COMMENT_CLOSING, p.pattern.len())),
            Some(b')') => {
                p.pos = i + 1;
                return Ok(());
            }
            Some(_) => i += 1,
        }
    }
}

/// `(?` at `start` followed by an option letter, `^`, `-` (not before a
/// digit), `)` or anything else that is not a group, with the cursor after
/// the `?`: an option setting `(?i)` or a group `(?i:...)`
/// (`Parser::open_group` with `GroupKind::ScopedOptions`, called before the
/// options change).
///
/// Follows upstream: letters are read one code unit at a time, so an error
/// is reported just after the offending code unit.
pub(crate) fn parse_option_setting<U: CodeUnit>(
    p: &mut Parser<'_, U>,
    start: usize,
) -> (r: Result<(), ParseError>)
    requires
        old(p).inv(),
    ensures
        final(p).inv(),
        final(p).moved_on(*old(p)),
        r is Ok ==> final(p).pos > old(p).pos,
        setting_i(*old(p)) ==> crate::subset::heap_only(r),
        setting_i(*old(p)) && r is Ok ==> set_caseless(*old(p), *final(p), start, (old(p).pos + 2) as usize),
{
    let ghost p0 = *p;
    let ghost si = setting_i(p0);
    let mut options = p.options;
    let (mut set, mut unset) = (OptionBits { compile: 0, extra: 0 }, OptionBits { compile: 0, extra: 0 });
    let mut unsetting = false;
    let mut hyphen_ok = true;

    // "^" unsets imnrsx (not U or J) and forbids a later "-".
    if p.peek(0) == Some(b'^') {
        options.compile &= !(opt::CASELESS
            | opt::MULTILINE
            | opt::NO_AUTO_CAPTURE
            | opt::DOTALL
            | opt::EXTENDED
            | opt::EXTENDED_MORE);
        options.extra &= !xopt::CASELESS_RESTRICT;
        hyphen_ok = false;
        p.pos += 1;
    }

    loop
        invariant
            p.inv(),
            p.moved_on(p0),
            p0 == *old(p),
            si == setting_i(p0),
            si ==> options == p0.options && *p == (Parser { pos: p.pos, ..p0 }) && !unsetting
                && unset == (OptionBits { compile: 0, extra: 0 }) && ((p.pos == p0.pos && set == (OptionBits { compile: 0, extra: 0 }))
                || (p.pos == p0.pos + 1 && set == (OptionBits { compile: opt::CASELESS, extra: 0 }))),
        ensures
            p.inv(),
            p.moved_on(p0),
            p.pos < p.pattern@.len(),
            si ==> options == p0.options && *p == (Parser { pos: p.pos, ..p0 }) && unset == (OptionBits { compile: 0, extra: 0 })
                && p.pos == p0.pos + 1 && set == (OptionBits { compile: opt::CASELESS, extra: 0 }),
        decreases p.pattern@.len() - p.pos,
    {
        let Some(b) = p.peek(0) else {
            return Err(p.error_here(codes::ERROR_MISSING_CLOSING_PARENTHESIS));
        };
        if b == b')' || b == b':' {
            break;
        }
        p.pos += 1;
        let target = if unsetting { &mut unset } else { &mut set };
        match b {
            b'-' => {
                if !hyphen_ok {
                    return Err(p.error_here(codes::ERROR_INVALID_HYPHEN_IN_OPTIONS));
                }
                unsetting = true;
                hyphen_ok = false;
            }
            b'a' => {
                // (?aD), (?aS), (?aW), (?aP), (?aT), or (?a) for all.
                let bits = match p.peek(0) {
                    Some(b'D') => xopt::ASCII_BSD,
                    Some(b'P') => xopt::ASCII_POSIX | xopt::ASCII_DIGIT,
                    Some(b'S') => xopt::ASCII_BSS,
                    Some(b'T') => xopt::ASCII_DIGIT,
                    Some(b'W') => xopt::ASCII_BSW,
                    _ => {
                        xopt::ASCII_BSD
                            | xopt::ASCII_BSS
                            | xopt::ASCII_BSW
                            | xopt::ASCII_DIGIT
                            | xopt::ASCII_POSIX
                    }
                };
                if matches!(p.peek(0), Some(b'D' | b'P' | b'S' | b'T' | b'W')) {
                    p.pos += 1;
                }
                target.extra |= bits;
            }
            b'J' => target.compile |= opt::DUPNAMES,
            b'i' => {
                target.compile |= opt::CASELESS;
                proof {
                    assert(0u32 | 8u32 == 8u32) by (bit_vector);
                }
            },
            b'm' => target.compile |= opt::MULTILINE,
            b'n' => target.compile |= opt::NO_AUTO_CAPTURE,
            b'r' => target.extra |= xopt::CASELESS_RESTRICT,
            b's' => target.compile |= opt::DOTALL,
            b'U' => target.compile |= opt::UNGREEDY,
            b'x' => {
                // "xx" is PCRE2_EXTENDED_MORE.
                target.compile |= opt::EXTENDED;
                if p.peek(0) == Some(b'x') {
                    target.compile |= opt::EXTENDED_MORE;
                    p.pos += 1;
                }
            }
            _ => return Err(p.error_here(codes::ERROR_INVALID_AFTER_PARENS_QUERY)),
        }
    }

    proof {
        if si {
            assert(8u32 & (0x80u32 | 0x0100_0000u32) != 0x80u32) by (bit_vector);
            assert(0u32 & 0x80u32 == 0) by (bit_vector);
        }
    }
    // Setting x without xx, or unsetting x, also unsets xx.
    if set.compile & (opt::EXTENDED | opt::EXTENDED_MORE) == opt::EXTENDED
        || unset.compile & opt::EXTENDED != 0
    {
        unset.compile |= opt::EXTENDED_MORE;
    }
    options.compile = (options.compile | set.compile) & !unset.compile;
    options.extra = (options.extra | set.extra) & !unset.extra;
    proof {
        if si {
            let c = p0.options.compile;
            let x = p0.options.extra;
            assert(8u32 & (0x80u32 | 0x0100_0000u32) != 0x80u32) by (bit_vector);
            assert((c | 8u32) & !0u32 == c | 8u32) by (bit_vector);
            assert((x | 0u32) & !0u32 == x) by (bit_vector);
        }
    }

    // The loop stopped at ")" or ":".
    let scoped = p.peek(0) == Some(b':');
    p.pos += 1;
    if scoped {
        p.open_group(GroupKind::ScopedOptions(options), start)?;
        p.options = options;
    } else {
        p.options = options;
        let ghost p1 = *p;
        p.push_item(NodeKind::SetOptions(options), start)?;
        proof {
            if si {
                let o = OptionBits { compile: p0.options.compile | opt::CASELESS, extra: p0.options.extra };
                assert(options == o);
                assert(p1 == (Parser { pos: (p0.pos + 2) as usize, options, ..p0 }));
                assert(p.nodes@ == p0.nodes@.push(crate::ast::Node { kind: NodeKind::SetOptions(o), span: Span { start, end: (p0.pos + 2) as usize }, options: o }));
                assert(p.items@.drop_last() =~= p0.items@);
                assert(*p == (Parser { nodes: p.nodes, items: p.items, ok_quantifier: false, options: o, pos: (p0.pos + 2) as usize, ..p0 }));
            }
        }
    }
    Ok(())
}

/// The group whose `(` is just before the cursor of `p` is the option
/// setting `(?i)`.
pub(crate) open spec fn open_i<'a, U: CodeUnit>(p: Parser<'a, U>) -> bool {
    &&& p.pos + 2 < p.pattern@.len()
    &&& p.pattern@[p.pos as int].spec_value() == 0x3f
    &&& p.pattern@[p.pos + 1].spec_value() == 0x69
    &&& p.pattern@[p.pos + 2].spec_value() == 0x29
}

/// The option setting whose `(?` is just before the cursor of `p` is
/// `(?i)`.
pub(crate) open spec fn setting_i<'a, U: CodeUnit>(p: Parser<'a, U>) -> bool {
    &&& p.pos + 1 < p.pattern@.len()
    &&& p.pattern@[p.pos as int].spec_value() == 0x69
    &&& p.pattern@[p.pos + 1].spec_value() == 0x29
}

/// `p1` is `p0` with the option setting `(?i)` whose `(` is at `start`
/// parsed, the cursor at `end` after it: an item that may not be
/// quantified, `SetOptions` of the options with `CASELESS` added,
/// spanning it, and those options in force.
pub(crate) open spec fn set_caseless<'a, U: CodeUnit>(p0: Parser<'a, U>, p1: Parser<'a, U>, start: usize, end: usize) -> bool {
    let o = OptionBits { compile: p0.options.compile | opt::CASELESS, extra: p0.options.extra };
    &&& p1.nodes@ == p0.nodes@.push(crate::ast::Node { kind: NodeKind::SetOptions(o), span: Span { start, end }, options: o })
    &&& p1.items@.len() == p0.items@.len() + 1
    &&& p1.items@.drop_last() == p0.items@
    &&& p1.items@.last().spec_index() == p0.nodes@.len()
    &&& p1 == (Parser { nodes: p1.nodes, items: p1.items, ok_quantifier: false, options: o, pos: end, ..p0 })
}

/// Called once the whole pattern is parsed, with its root node: applies
/// `PCRE2_EXTRA_MATCH_LINE` (`^(?:pattern)$`) or `PCRE2_EXTRA_MATCH_WORD`
/// (`\b(?:pattern)\b`), as upstream does. The added nodes carry the
/// pattern-level options; the assertions have empty spans at the start and
/// end of the pattern. Returns the new root.
///
/// Under `PCRE2_LITERAL` there are no start-of-pattern items, and this is
/// where the checks that follow them are made.
pub(crate) fn finish<U: CodeUnit>(
    p: &mut Parser<'_, U>,
    root: NodeId,
) -> (r: Result<NodeId, ParseError>)
    requires
        old(p).inv(),
    ensures
        final(p).inv(),
        final(p).pattern == old(p).pattern,
        old(p).opts.options & opt::LITERAL == 0
            && old(p).opts.extra_options & xopt::MATCH_LINE == 0 && old(p).opts.extra_options & xopt::MATCH_WORD == 0 ==> r == Ok::<NodeId, ParseError>(root)
            && *final(p) == *old(p),
{
    if p.opts.options & opt::LITERAL != 0 {
        check_pattern_options(p, 0)?;
    }
    let extra = p.opts.extra_options;
    let (before, after) = if extra & xopt::MATCH_LINE != 0 {
        (Assertion::StartLine, Assertion::EndLine)
    } else if extra & xopt::MATCH_WORD != 0 {
        (Assertion::WordBoundary, Assertion::WordBoundary)
    } else {
        return Ok(root);
    };
    let len = p.pattern.len();
    p.options = p.pattern_options;
    // A root with no top-level `|` needs no group: `^(?:abc)$` is
    // `^abc$`, whose literal head the gate and the engines read. A root
    // sequence's items join the new one, the old root an unreachable leaf.
    let inner = match p.node(root).map(|n| &n.kind) {
        Some(NodeKind::Concat(items)) => Some(try_copy(items.as_slice(), len)?),
        Some(NodeKind::Alternation(_)) => None,
        _ => Some(try_one(root, len)?),
    };
    let first = p.add_node_span(NodeKind::Assertion(before), Span::new(0, 0))?;
    let body = match inner {
        Some(inner) => {
            if let Some(n) = p.node_mut(root) {
                if matches!(n.kind, NodeKind::Concat(_)) {
                    n.kind = NodeKind::Empty;
                }
            }
            inner
        },
        None => {
            let group = p.add_node_span(
                NodeKind::Group(alloc::boxed::Box::new(Group {
                    kind: GroupKind::NonCapture,
                    child: root,
                })),
                Span::new(0, len),
            )?;
            try_one(group, len)?
        },
    };
    let last = p.add_node_span(NodeKind::Assertion(after), Span::new(len, len))?;
    let room = match body.len().checked_add(2) {
        Some(n) => n,
        None => return Err(p.error(codes::ERROR_HEAP_FAILED, len)),
    };
    let mut items = alloc::vec::Vec::new();
    if crate::room::try_reserve_exact(&mut items, room).is_err() {
        return Err(p.error(codes::ERROR_HEAP_FAILED, len));
    }
    crate::room::push_within(&mut items, first);
    crate::room::extend_within(&mut items, body.as_slice());
    crate::room::push_within(&mut items, last);
    p.add_node_span(NodeKind::Concat(items), Span::new(0, len))
}

} // verus!
