//! Backslash escapes: upstream's `check_escape()` for patterns.
//!
//! [`check_escape`] reads one escape after its backslash and classifies it.
//! It applies the escape-related options: `PCRE2_ALT_BSUX` and
//! `PCRE2_EXTRA_ALT_BSUX` (`\u`, `\U`, `\x`), `PCRE2_EXTRA_ALLOW_SURROGATE_ESCAPES`,
//! `PCRE2_EXTRA_NO_BS0`, `PCRE2_EXTRA_PYTHON_OCTAL` and
//! `PCRE2_EXTRA_ESCAPED_CR_IS_LF`. `PCRE2_EXTRA_BAD_ESCAPE_IS_LITERAL` is
//! applied by the caller, which knows what to fall back to.
//!
//! Escapes that are followed by more syntax (`\p{..}`, `\g..`, `\k..`) are
//! returned as markers, and the caller hands them to `class` or `groups`.
//! Outside UTF mode a character is one code unit, so it is at most
//! `U::MAX` (upstream's `MAX_NON_UTF_CHAR`: 0xff, 0xffff or 0xffffffff).

use crate::ast::{Assertion, CharType};
use crate::units::CodeUnit;
use crate::{Width, codes};
use vstd::prelude::*;

use super::{MAX_GROUP_NUMBER, Number, ParseError, Parser, RepeatCounts, hex_value, opt, xopt};

verus! {

/// The largest Unicode code point.
const MAX_UTF_CHAR: u32 = 0x10_ffff;

/// What an escape is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Escape {
    /// A data character.
    Literal(u32),
    /// A numbered backreference (`\1`..., outside a class).
    Backref(u32),
    /// A character type such as `\d`.
    Type(CharType),
    /// An assertion such as `\b` (in a class, `\b` is the caller's to
    /// handle).
    Assertion(Assertion),
    /// `\K`
    ResetMatchStart,
    /// `\p` (`negated` false) or `\P`: the property follows the cursor.
    Property {
        /// True for `\P`.
        negated: bool,
    },
    /// `\g` outside a class: a reference or call follows the cursor.
    G,
    /// `\k`: a named reference follows the cursor.
    K,
    /// `\Q`
    Quote,
    /// `\E`
    EndQuote,
    /// `\u{` not followed by hex digits and `}` under
    /// `PCRE2_EXTRA_ALT_BSUX` (outside a class): the literals `u` and `{`.
    BraceU,
}

/// A character the mode allows from an escape: at most `U::MAX` (one code
/// unit) without UTF, a code point with it, and no surrogate in UTF mode
/// unless `PCRE2_EXTRA_ALLOW_SURROGATE_ESCAPES`.
pub(crate) open spec fn char_ok<U: CodeUnit>(p: &Parser<'_, U>, c: u32) -> bool {
    &&& p.options.compile & opt::UTF == 0 ==> c <= U::MAX
    &&& p.options.compile & opt::UTF != 0 ==> c <= 0x10_ffff
    &&& p.options.compile & opt::UTF != 0 && p.options.extra & xopt::ALLOW_SURROGATE_ESCAPES == 0
        ==> !(0xd800 <= c <= 0xdfff)
}

/// What an escape read from `from` gives: an offset at or after it and
/// inside the pattern, a literal the mode allows, and no reference or
/// property (those are only ever `\g`, `\k`, `\p` or `\P` itself).
pub(crate) open spec fn escape_ok<U: CodeUnit>(
    p: &Parser<'_, U>,
    r: Result<(Escape, usize), ParseError>,
    from: int,
) -> bool {
    r matches Ok((esc, end)) ==> {
        &&& from <= end <= p.pattern@.len()
        &&& esc matches Escape::Literal(c) ==> char_ok(p, c)
        &&& !(esc == Escape::G || esc == Escape::K || esc is Property)
    }
}

/// [`check_escape`]'s outcome from `pos`: [`escape_ok`], except that an
/// escaped character that is not an ASCII letter or digit is itself, one
/// code unit read as it stands (an invalid UTF sequence in a pattern that
/// was not checked, or any unit outside UTF mode) or a code point.
pub(crate) open spec fn check_escape_ok<U: CodeUnit>(
    p: &Parser<'_, U>,
    r: Result<(Escape, usize), ParseError>,
    pos: int,
) -> bool {
    r matches Ok((esc, end)) ==> {
        &&& pos <= end <= p.pattern@.len()
        &&& esc matches Escape::Literal(c) ==> char_ok(p, c) || (end == pos + 1
            && c == p.pattern@[pos].spec_value())
    }
}

/// An escape reader's outcome, and, ghost, where it stopped and its loop
/// steps ([`read_to`], PW3).
type Scanned = (Result<(Escape, usize), ParseError>, Ghost<(int, int)>);

/// What an escape's readers did from `from` (PW3), as `g`: they stopped
/// at `g.0` having moved over no opener of the ledger before it (a `\`
/// followed by an ASCII unit: an error offset's continuation units may
/// follow the `\` the reading stopped at), and their loops took `g.1`
/// steps, at most twice the units moved over, plus two.
pub(crate) open spec fn read_to<U: CodeUnit>(p: &Parser<'_, U>, from: int, g: (int, int)) -> bool {
    &&& from <= g.0 <= p.pattern@.len()
    &&& 0 <= g.1 <= 2 * (g.0 - from) + 2
    &&& forall|j: int| from <= j < g.0 ==> !#[trigger] super::brace_open(p.bytes(), 3, j)
}

/// A reader's [`read_to`] from just after the escape's letter at `pos`
/// gives [`scan_escape`]'s bounds once the call's one is added.
proof fn lemma_after_letter<U: CodeUnit>(p: &Parser<'_, U>, pos: int, g: (int, int))
    requires
        0 <= pos < p.pattern@.len(),
        p.bytes()[pos] != 0x5c,
        read_to(p, pos + 1, g),
    ensures
        pos <= g.0,
        1 <= 1 + g.1 <= 3 * (g.0 - pos + 1),
        forall|j: int| pos <= j < g.0 ==> !#[trigger] super::brace_open(p.bytes(), 3, j),
{
}

/// The error offset after the unit at `ptr`, where an escape's readers
/// stopped at `ptr` from `from` with `w` steps ([`read_to`]): the
/// continuation units `forward_char` moves over are read too, and its
/// loop's steps added. A `\` at `ptr` followed by one is no opener.
proof fn lemma_forward<U: CodeUnit>(p: &Parser<'_, U>, from: int, ptr: int, w: int, at: int)
    requires
        read_to(p, from, (ptr, w)),
        ptr < at <= p.pattern@.len(),
        forall|j: int| ptr < j < at ==> (#[trigger] p.pattern@[j]).spec_continuation(),
    ensures
        read_to(p, from, forward_read(ptr, w, at)),
{
    let s = p.bytes();
    if at > ptr + 1 {
        assert forall|j: int| from <= j < at implies !#[trigger] super::brace_open(s, 3, j) by {
            if j >= ptr {
                U::lemma_unit_ascii(p.pattern@[j + 1]);
            }
            if j > ptr {
                U::lemma_unit_ascii(p.pattern@[j]);
            }
        }
    }
}

/// Where a reader that stopped at `ptr` with `w` steps stopped, and its
/// steps, once its error offset `at` has moved over the continuation
/// units after `ptr` (`forward_char`'s loop: one step for each).
pub(crate) open spec fn forward_read(ptr: int, w: int, at: int) -> (int, int) {
    if at > ptr + 1 {
        (at, w + (at - ptr - 1))
    } else {
        (ptr, w)
    }
}

/// Reads the escape whose backslash ends just before `pos`. `in_class` is
/// true inside a character class. Returns the escape and the offset after
/// it, or upstream's error code and offset.
///
/// The cursor is at `pos`, and the backslash is past the last one the
/// escapes' readers scanned from: their work is charged to that ledger
/// (PW3) when they run a loop. Outside a class the backslash is also past
/// the last one the quantifier look-ahead scanned `\N{` from: `\N{`
/// charges that ledger (PW2). Nothing else changes the parser.
pub(crate) fn check_escape<U: CodeUnit>(
    p: &mut Parser<'_, U>,
    pos: usize,
    in_class: bool,
) -> (r: Result<(Escape, usize), ParseError>)
    requires
        old(p).inv(),
        pos <= old(p).pattern@.len(),
        old(p).pos == pos,
        pos >= 1,
        old(p).bytes()[pos - 1] == 0x5c,
        old(p).class.scans@.repeats.reads.last < pos - 1,
        !in_class ==> old(p).class.scans@.repeats.escape.last < pos - 1,
    ensures
        final(p).inv(),
        Parser::rescanned(*final(p), *old(p)),
        in_class || !(pos < old(p).pattern@.len() && old(p).pattern@[pos as int].spec_value() == 0x4e)
            ==> Parser::recharged(*final(p), *old(p), 3),
        check_escape_ok(&*old(p), r, pos as int),
        r matches Ok((esc, end)) ==> ((esc == Escape::G || esc == Escape::K || esc is Property) ==> end == pos + 1 && pos
            < old(p).pattern@.len() && old(p).bytes()[pos as int] != 0x5c),
        pos < old(p).pattern@.len() && old(p).options.compile & opt::UTF == 0 && crate::subset::esc_unit(
            old(p).pattern@[pos as int].spec_value(),
        ) ==> (r matches Ok((Escape::Literal(c), end)) && c == old(p).pattern@[pos as int].spec_value() && end == pos
            + 1) && *final(p) == *old(p),
        pos < old(p).pattern@.len() && old(p).options.compile & opt::UTF == 0 && old(p).pattern@[pos as int].spec_value()
            == 0x64 ==> r == Ok::<(Escape, usize), ParseError>((Escape::Type(CharType::Digit), (pos + 1) as usize))
            && *final(p) == *old(p),
        old(p).options.compile & opt::UTF == 0 && crate::subset::hex_at(old(p).pattern@, pos - 1) ==> r == Ok::<
            (Escape, usize),
            ParseError,
        >((Escape::Literal(crate::subset::esc_val(old(p).pattern@, pos - 1)), (pos + 3) as usize)) && *final(p) == *old(p),
{
    let rg = scan_escape(p, pos, in_class);
    let ghost g = rg.1@;
    let ghost mid = *p;
    proof {
        let s = old(p).bytes();
        assert forall|j: int| pos - 1 < j < g.0 implies !#[trigger] super::brace_open(s, 3, j) by {
            assert(pos <= j);
        }
    }
    p.charge_reads(Ghost(pos - 1), Ghost(g.0), Ghost(g.1));
    proof {
        assert(Parser::recharged(mid, *old(p), 2));
        assert(p.class.scans@.repeats == (super::Repeats {
            escape: p.class.scans@.repeats.escape,
            reads: p.class.scans@.repeats.reads,
            ..old(p).class.scans@.repeats
        }));
    }
    rg.0
}

/// [`check_escape`]'s reading. Also returns, ghost, where its readers
/// stopped and their work: one for the call, plus each step of the loops
/// they run (the quantifier look-ahead's, `\N{`, are PW2's). They move
/// over no `\` before the stop, and the work is at most three times the
/// stretch from the backslash to it (PW3). A call that runs no loop costs
/// one, which [`check_escape`] does not charge.
#[verifier::spinoff_prover]
fn scan_escape<U: CodeUnit>(
    p: &mut Parser<'_, U>,
    pos: usize,
    in_class: bool,
) -> (r: Scanned)
    requires
        old(p).inv(),
        pos <= old(p).pattern@.len(),
        !in_class ==> old(p).pos == pos && pos >= 1 && old(p).bytes()[pos - 1] == 0x5c
            && old(p).class.scans@.repeats.escape.last < pos - 1,
    ensures
        final(p).inv(),
        Parser::recharged(*final(p), *old(p), 2),
        in_class || !(pos < old(p).pattern@.len() && old(p).pattern@[pos as int].spec_value() == 0x4e) ==> *final(p)
            == *old(p),
        check_escape_ok(&*old(p), r.0, pos as int),
        r.0 matches Ok((esc, end)) ==> ((esc == Escape::G || esc == Escape::K || esc is Property) ==> end == pos + 1 && pos
            < old(p).pattern@.len() && old(p).bytes()[pos as int] != 0x5c),
        pos <= r.1@.0 <= old(p).pattern@.len(),
        1 <= r.1@.1 <= 3 * (r.1@.0 - pos + 1),
        forall|j: int| pos <= j < r.1@.0 ==> !#[trigger] super::brace_open(old(p).bytes(), 3, j),
        r.1@.1 > 1 ==> pos < old(p).pattern@.len() && old(p).bytes()[pos as int] < 0x80,
        pos < old(p).pattern@.len() && old(p).options.compile & opt::UTF == 0 && crate::subset::esc_unit(
            old(p).pattern@[pos as int].spec_value(),
        ) ==> (r.0 matches Ok((Escape::Literal(c), end)) && c == old(p).pattern@[pos as int].spec_value() && end == pos
            + 1) && r.1@.1 == 1,
        pos < old(p).pattern@.len() && old(p).options.compile & opt::UTF == 0 && old(p).pattern@[pos as int].spec_value()
            == 0x64 ==> r.0 == Ok::<(Escape, usize), ParseError>((Escape::Type(CharType::Digit), (pos + 1) as usize))
            && r.1@.1 == 1,
        old(p).options.compile & opt::UTF == 0 && crate::subset::hex_at(old(p).pattern@, pos - 1) ==> r.0 == Ok::<
            (Escape, usize),
            ParseError,
        >((Escape::Literal(crate::subset::esc_val(old(p).pattern@, pos - 1)), (pos + 3) as usize)) && r.1@.1 == 1,
{
    proof {
        U::lemma_max();
    }
    let ghost s = p.bytes();
    // No loop has run: the call alone.
    let ghost none = (pos as int, 1int);
    let Some((c, len)) = p.char_at(pos) else {
        return (Err(p.error(codes::ERROR_END_BACKSLASH, pos)), Ghost(none));
    };
    let mut ptr = pos + len;

    // Everything but ASCII letters and digits is a literal.
    let Ok(b) = u8::try_from(c) else {
        return (Ok((Escape::Literal(c), ptr)), Ghost(none));
    };
    if !b.is_ascii_alphanumeric() {
        return (Ok((Escape::Literal(c), ptr)), Ghost(none));
    }
    proof {
        assert(len == 1);
        assert(s[pos as int] == b);
    }

    let simple = match b {
        b'a' => Some(Escape::Literal(0x07)),
        b'e' => Some(Escape::Literal(0x1b)),
        b'f' => Some(Escape::Literal(0x0c)),
        b'n' => Some(Escape::Literal(0x0a)),
        b'r' => Some(Escape::Literal(
            if p.options.extra & xopt::ESCAPED_CR_IS_LF != 0 {
                0x0a
            } else {
                0x0d
            },
        )),
        b't' => Some(Escape::Literal(0x09)),
        b'A' => Some(Escape::Assertion(Assertion::StartSubject)),
        b'B' => Some(Escape::Assertion(Assertion::NotWordBoundary)),
        b'b' => Some(Escape::Assertion(Assertion::WordBoundary)),
        b'G' => Some(Escape::Assertion(Assertion::StartMatch)),
        b'Z' => Some(Escape::Assertion(Assertion::EndSubjectOrNewline)),
        b'z' => Some(Escape::Assertion(Assertion::EndSubject)),
        b'K' => Some(Escape::ResetMatchStart),
        b'C' => Some(Escape::Type(CharType::CodeUnit)),
        b'd' => Some(Escape::Type(CharType::Digit)),
        b'D' => Some(Escape::Type(CharType::NotDigit)),
        b's' => Some(Escape::Type(CharType::Space)),
        b'S' => Some(Escape::Type(CharType::NotSpace)),
        b'w' => Some(Escape::Type(CharType::Word)),
        b'W' => Some(Escape::Type(CharType::NotWord)),
        b'h' => Some(Escape::Type(CharType::HSpace)),
        b'H' => Some(Escape::Type(CharType::NotHSpace)),
        b'v' => Some(Escape::Type(CharType::VSpace)),
        b'V' => Some(Escape::Type(CharType::NotVSpace)),
        b'R' => Some(Escape::Type(CharType::Newline)),
        b'X' => Some(Escape::Type(CharType::ExtendedGrapheme)),
        b'p' => Some(Escape::Property { negated: false }),
        b'P' => Some(Escape::Property { negated: true }),
        b'k' => Some(Escape::K),
        b'Q' => Some(Escape::Quote),
        b'E' => Some(Escape::EndQuote),
        _ => None,
    };
    if let Some(esc) = simple {
        return (Ok((esc, ptr)), Ghost(none));
    }

    match b {
        b'N' => {
            let ghost p0 = *p;
            let rg = not_newline(p, ptr, in_class);
            let ghost g = rg.1@;
            proof {
                lemma_after_letter(&p0, pos as int, g);
            }
            (rg.0, Ghost((g.0, 1 + g.1)))
        },

        // Perl escapes that PCRE2 does not support.
        b'F' | b'l' | b'L' => (Err(p.error(codes::ERROR_UNSUPPORTED_ESCAPE_SEQUENCE, ptr)), Ghost(none)),

        b'u' => {
            let rg = backslash_u(p, ptr, in_class);
            let ghost g = rg.1@;
            proof {
                lemma_after_letter(&*p, pos as int, g);
            }
            (rg.0, Ghost((g.0, 1 + g.1)))
        },
        b'U' => {
            if alt_bsux(p) {
                (Ok((Escape::Literal(c), ptr)), Ghost(none))
            } else {
                (Err(p.error(codes::ERROR_UNSUPPORTED_ESCAPE_SEQUENCE, ptr)), Ghost(none))
            }
        },

        // In a class \g is a literal "g"; outside it introduces a reference
        // or a subroutine call, which the caller reads.
        b'g' => {
            if in_class {
                (Ok((Escape::Literal(c), ptr)), Ghost(none))
            } else {
                (Ok((Escape::G, ptr)), Ghost(none))
            }
        },

        b'1'..=b'9' => {
            // Where a number read from `pos` stopped and its steps.
            let ghost mut pre: (int, int) = (pos as int, 0);
            if !in_class {
                if p.options.extra & xopt::PYTHON_OCTAL != 0 {
                    // Python: an octal escape has three octal digits (or a
                    // leading zero); anything else is a backreference.
                    let three_octal = b <= b'7'
                        && matches!(p.at(ptr), Some(b'0'..=b'7'))
                        && matches!(p.at(ptr + 1), Some(b'0'..=b'7'));
                    if !three_octal {
                        let (n, q) = p.read_number(pos, None, MAX_GROUP_NUMBER, 0);
                        let ghost g = (q as int, 1 + (q - pos) + 1);
                        proof {
                            assert(forall|j: int| pos <= j < q ==> super::byte_is_digit(#[trigger] s[j]));
                        }
                        return match n {
                            Number::Value(n) => (Ok((Escape::Backref(n), q)), Ghost(g)),
                            _ => (Err(p.error(codes::ERROR_SUBPATTERN_NUMBER_TOO_BIG, q)), Ghost(g)),
                        };
                    }
                } else {
                    // Perl: \1 to \9 are always backreferences, and so are
                    // \8x and \9x. \1x to \7x are octal escapes when there
                    // are fewer than that many captures so far.
                    let (num, q) = p.read_number(pos, None, MAX_GROUP_NUMBER, 0);
                    proof {
                        pre = (q as int, (q - pos) + 1);
                        assert(forall|j: int| pos <= j < q ==> super::byte_is_digit(#[trigger] s[j]));
                    }
                    let n = match num {
                        Number::Value(n) => Some(n),
                        _ => None,
                    };
                    // A number too big for a group may still be octal.
                    let is_backref = match n {
                        Some(n) => n < 10 || b >= b'8' || n <= p.capture_count,
                        None => b >= b'8',
                    };
                    if is_backref {
                        return match n {
                            Some(n) => (Ok((Escape::Backref(n), q)), Ghost((pre.0, 1 + pre.1))),
                            None => (Err(p.error(codes::ERROR_SUBPATTERN_NUMBER_TOO_BIG, q)), Ghost((pre.0, 1 + pre.1))),
                        };
                    }
                }
            }
            // A literal 8 or 9 (only reachable in a class), else octal.
            if b >= b'8' {
                return (Ok((Escape::Literal(c), ptr)), Ghost((pre.0, 1 + pre.1)));
            }
            let rg = octal(p, u32::from(b - b'0'), ptr, false);
            let ghost g = rg.1@;
            let ghost stop = if g.0 > pre.0 {
                g.0
            } else {
                pre.0
            };
            proof {
                assert forall|j: int| pos <= j < stop implies !#[trigger] super::brace_open(s, 3, j) by {
                    if j == pos {
                    } else if j < pre.0 {
                        assert(super::byte_is_digit(s[j]));
                    } else {
                        assert(j < g.0);
                    }
                }
            }
            (rg.0, Ghost((stop, 1 + pre.1 + g.1)))
        },

        b'0' => {
            let rg = octal(p, 0, ptr, true);
            let ghost g = rg.1@;
            proof {
                lemma_after_letter(&*p, pos as int, g);
            }
            (rg.0, Ghost((g.0, 1 + g.1)))
        },

        b'o' => {
            let rg = backslash_o(p, ptr);
            let ghost g = rg.1@;
            proof {
                lemma_after_letter(&*p, pos as int, g);
            }
            (rg.0, Ghost((g.0, 1 + g.1)))
        },
        b'x' => {
            let rg = backslash_x(p, ptr);
            let ghost g = rg.1@;
            proof {
                lemma_after_letter(&*p, pos as int, g);
            }
            (rg.0, Ghost((g.0, 1 + g.1)))
        },

        b'c' => {
            let Some(next) = p.at(ptr) else {
                return (Err(p.error(codes::ERROR_END_BACKSLASH_C, ptr)), Ghost(none));
            };
            let upper = next.to_ascii_uppercase();
            if !(32..=126).contains(&upper) {
                // The error offset's continuation units are read too
                // (PW3): one step for each, after the unit at `ptr`.
                let at = p.forward_char(ptr);
                proof {
                    assert(s[ptr as int] == next);
                    assert forall|j: int| pos <= j < at implies !#[trigger] super::brace_open(s, 3, j) by {
                        if j > ptr {
                            U::lemma_unit_ascii(p.pattern@[j]);
                        }
                    }
                }
                return (Err(p.error(codes::ERROR_BACKSLASH_C_SYNTAX, at)), Ghost((at as int, (at - ptr) as int)));
            }
            ptr += 1;
            (Ok((Escape::Literal(u32::from(upper ^ 0x40)), ptr)), Ghost(none))
        },

        // Any other letter is an error.
        _ => (Err(p.error(codes::ERROR_UNKNOWN_ESCAPE, ptr)), Ghost(none)),
    }
}

fn alt_bsux<U: CodeUnit>(p: &Parser<'_, U>) -> bool {
    p.options.compile & opt::ALT_BSUX != 0 || p.options.extra & xopt::ALT_BSUX != 0
}

/// The offset of the first code unit from `i` on that is not a hex digit
/// (its loop steps once per unit it moves over).
fn skip_hex<U: CodeUnit>(p: &Parser<'_, U>, i: usize) -> (r: usize)
    ensures
        i <= r,
        r <= p.pattern@.len() || r == i,
        forall|k: int| i <= k < r ==> super::byte_is_hex(#[trigger] p.bytes()[k]),
{
    let ghost start = i;
    let mut i = i;
    while matches!(p.at(i), Some(b) if hex_value(b).is_some())
        invariant
            start <= i,
            i <= p.pattern@.len() || i == start,
            forall|k: int| start <= k < i ==> super::byte_is_hex(#[trigger] p.bytes()[k]),
        decreases p.pattern@.len() - i,
    {
        i += 1;
    }
    i
}

/// The offset of the first code unit from `i` on that is not an octal
/// digit (its loop steps once per unit it moves over).
fn skip_octal<U: CodeUnit>(p: &Parser<'_, U>, i: usize) -> (r: usize)
    ensures
        i <= r,
        r <= p.pattern@.len() || r == i,
        forall|k: int| i <= k < r ==> super::byte_is_digit(#[trigger] p.bytes()[k]),
{
    let ghost start = i;
    let mut i = i;
    while matches!(p.at(i), Some(b'0'..=b'7'))
        invariant
            start <= i,
            i <= p.pattern@.len() || i == start,
            forall|k: int| start <= k < i ==> super::byte_is_digit(#[trigger] p.bytes()[k]),
        decreases p.pattern@.len() - i,
    {
        i += 1;
    }
    i
}

/// Is `c` a surrogate that the options forbid here?
fn bad_surrogate<U: CodeUnit>(p: &Parser<'_, U>, c: u32) -> (r: bool)
    ensures
        !r ==> (p.options.compile & opt::UTF != 0 && p.options.extra
            & xopt::ALLOW_SURROGATE_ESCAPES == 0 ==> !(0xd800 <= c <= 0xdfff)),
{
    p.utf()
        && (0xd800..=0xdfff).contains(&c)
        && p.options.extra & xopt::ALLOW_SURROGATE_ESCAPES == 0
}

/// The largest character an escape may name: a Unicode code point in UTF
/// mode, else one code unit (`MAX_NON_UTF_CHAR`).
fn max_char<U: CodeUnit>(p: &Parser<'_, U>) -> (r: u32)
    ensures
        r == (if p.options.compile & opt::UTF != 0 {
            MAX_UTF_CHAR
        } else {
            U::MAX
        }),
{
    if p.utf() { MAX_UTF_CHAR } else { U::MAX }
}

/// `\N` with `ptr` after the `N`: "not newline", `\N{U+hh..}`, or `\N`
/// followed by a `{n,m}` quantifier. `\N{name}` is not supported.
///
/// Outside a class the cursor is at the `N`, and the backslash before it
/// is past the last one the quantifier look-ahead scanned from (PW2).
/// Also returns, ghost, what its own readers did ([`read_to`], PW3); the
/// quantifier look-ahead's work is PW2's.
fn not_newline<U: CodeUnit>(
    p: &mut Parser<'_, U>,
    ptr: usize,
    in_class: bool,
) -> (r: Scanned)
    requires
        old(p).inv(),
        ptr <= old(p).pattern@.len(),
        !in_class ==> ptr >= 2 && old(p).pos + 1 == ptr && old(p).bytes()[ptr - 2] == 0x5c && old(p).bytes()[ptr - 1]
            == 0x4e && old(p).class.scans@.repeats.escape.last < ptr - 2,
    ensures
        final(p).inv(),
        Parser::recharged(*final(p), *old(p), 2),
        in_class ==> *final(p) == *old(p),
        escape_ok(&*old(p), r.0, ptr as int),
        read_to(&*old(p), ptr as int, r.1@),
{
    let ghost s = p.bytes();
    let ok = Ok((Escape::Type(CharType::NotNewline), ptr));
    if p.at(ptr) != Some(b'{') {
        return (ok, Ghost((ptr as int, 0)));
    }
    let q = p.skip_spaces(ptr + 1);
    // The `{` and the spaces after it.
    let ghost brace = (q as int, q - ptr - 1);
    proof {
        assert forall|j: int| ptr <= j < q implies #[trigger] s[j] != 0x5c by {
            if j > ptr {
                assert(super::byte_is_space(s[j]));
            }
        }
    }
    if p.at(q) == Some(b'U') && p.at(q + 1) == Some(b'+') {
        if p.utf() {
            let rg = braced_hex(p, q + 2);
            let ghost g = rg.1@;
            proof {
                assert forall|j: int| ptr <= j < g.0 implies !#[trigger] super::brace_open(s, 3, j) by {
                    if j >= q + 2 {
                    } else if j >= q {
                    }
                }
            }
            return (rg.0, Ghost((g.0, brace.1 + g.1)));
        }
        // Only in Unicode mode; point after the would-be code point.
        let h = skip_hex(p, q + 2);
        let mut e = p.skip_spaces(h);
        let ghost g = (e as int, brace.1 + (h - q - 2) + (e - h));
        proof {
            assert forall|j: int| ptr <= j < e implies #[trigger] s[j] != 0x5c by {
                if j >= h {
                    assert(super::byte_is_space(s[j]));
                } else if j >= q + 2 {
                    assert(super::byte_is_hex(s[j]));
                } else if j >= q {
                }
            }
        }
        if p.at(e) == Some(b'}') {
            e += 1;
        }
        return (Err(p.error(codes::ERROR_SUPPORTED_ONLY_IN_UNICODE, e)), Ghost(g));
    }
    if in_class {
        return (Err(p.error(codes::ERROR_UNSUPPORTED_ESCAPE_SEQUENCE, ptr + 1)), Ghost(brace));
    }
    // \N{2,3} is a quantified \N; anything else in braces is a name.
    match p.read_repeat_counts(ptr + 1, Ghost(2), Ghost(ptr - 2)) {
        // A bad number in the quantifier is reported at the "{".
        (RepeatCounts::Error(e), _) => (Err(p.error(e, ptr)), Ghost(brace)),
        (RepeatCounts::NotQuantifier, _) => {
            (Err(p.error(codes::ERROR_UNSUPPORTED_ESCAPE_SEQUENCE, ptr + 1)), Ghost(brace))
        }
        (RepeatCounts::Counts(..), _) => (ok, Ghost(brace)),
    }
}

/// The hex digits and `}` of `\x{` or `\N{U+`, with `ptr` at the first
/// digit (after any spaces). Also returns, ghost, what its readers did
/// ([`read_to`], PW3).
fn braced_hex<U: CodeUnit>(
    p: &Parser<'_, U>,
    ptr: usize,
) -> (r: Scanned)
    requires
        ptr <= p.pattern@.len(),
        p.pattern@.len() <= isize::MAX,
    ensures
        escape_ok(p, r.0, ptr as int),
        read_to(p, ptr as int, r.1@),
{
    let ghost s = p.bytes();
    let mut ptr = ptr;
    if matches!(p.at(ptr), None | Some(b'}')) {
        return (Err(p.error(codes::ERROR_MISSING_OCTAL_OR_HEX_DIGITS, ptr)), Ghost((ptr as int, 0)));
    }
    let max = max_char(p);
    let mut c: u32 = 0;
    let mut overflow = false;
    let ghost ptr0 = ptr;
    let ghost mut steps: int = 0;
    loop
        invariant_except_break
            !overflow,
            c <= max,
            steps == ptr - ptr0,
        invariant
            ptr0 <= ptr <= p.pattern@.len(),
            s == p.bytes(),
            forall|j: int| ptr0 <= j < ptr ==> super::byte_is_hex(#[trigger] s[j]),
        ensures
            ptr0 <= ptr <= p.pattern@.len(),
            !overflow ==> c <= max,
            0 <= steps <= ptr - ptr0 + 1,
            forall|j: int| ptr0 <= j < ptr ==> super::byte_is_hex(#[trigger] s[j]),
        decreases p.pattern@.len() - ptr,
    {
        proof {
            steps = steps + 1;
        }
        let Some(d) = p.at(ptr).and_then(hex_value) else { break };
        proof {
            assert(super::byte_is_hex(s[ptr as int]));
        }
        ptr += 1;
        if c == 0 && d == 0 {
            continue; // leading zeros
        }
        // Only a 32-bit non-UTF value can get this far; another digit
        // would shift bits out (upstream's 32-bit check).
        if c >= 0x1000_0000 {
            overflow = true;
            break;
        }
        c = (c << 4) | d;
        if c > max {
            overflow = true;
            break;
        }
    }
    let ghost digits_end = ptr as int;
    ptr = p.skip_spaces(ptr);
    // The digits and the spaces after them.
    let ghost w = steps + (ptr - digits_end);
    proof {
        assert forall|j: int| ptr0 <= j < ptr implies #[trigger] s[j] != 0x5c by {
            if j >= digits_end {
                assert(super::byte_is_space(s[j]));
            } else {
                assert(super::byte_is_hex(s[j]));
            }
        }
    }
    if overflow {
        let x = skip_hex(p, ptr);
        proof {
            assert forall|j: int| ptr0 <= j < x implies #[trigger] s[j] != 0x5c by {
                if j >= ptr {
                    assert(super::byte_is_hex(s[j]));
                }
            }
        }
        return (Err(p.error(codes::ERROR_CODE_POINT_TOO_BIG, x)), Ghost((x as int, w + (x - ptr))));
    }
    if bad_surrogate(p, c) {
        return (Err(p.error(codes::ERROR_UNICODE_DISALLOWED_CODE_POINT, ptr)), Ghost((ptr as int, w)));
    }
    if p.at(ptr) == Some(b'}') {
        return (Ok((Escape::Literal(c), ptr + 1)), Ghost((ptr as int, w)));
    }
    // The error offset's continuation units are read too (PW3).
    if ptr < p.pattern.len() {
        let at = p.forward_char(ptr);
        proof {
            lemma_forward(p, ptr0 as int, ptr as int, w, at as int);
        }
        return (Err(p.error(codes::ERROR_INVALID_HEXADECIMAL, at)), Ghost(forward_read(ptr as int, w, at as int)));
    }
    (Err(p.error(codes::ERROR_INVALID_HEXADECIMAL, ptr)), Ghost((ptr as int, w)))
}

/// `\x` with the cursor after the `x`. Also returns, ghost, what its
/// readers did ([`read_to`], PW3).
fn backslash_x<U: CodeUnit>(
    p: &Parser<'_, U>,
    ptr: usize,
) -> (r: Scanned)
    requires
        ptr <= p.pattern@.len(),
        p.pattern@.len() <= isize::MAX,
    ensures
        escape_ok(p, r.0, ptr as int),
        read_to(p, ptr as int, r.1@),
        ptr >= 2 && crate::subset::hex_at(p.pattern@, ptr - 2) ==> r.0 == Ok::<(Escape, usize), ParseError>(
            (Escape::Literal(crate::subset::esc_val(p.pattern@, ptr - 2)), (ptr + 2) as usize),
        ) && r.1@.1 == 0,
{
    proof {
        U::lemma_max();
        assert(forall|h: u32, l: u32| h < 16 && l < 16 ==> #[trigger] ((h << 4u32) | l) <= 0xff)
            by (bit_vector);
        assert(forall|h: u32, l: u32| h < 16 && l < 16 ==> #[trigger] ((h << 4u32) | l) == h * 16 + l)
            by (bit_vector);
        if ptr >= 2 && crate::subset::hex_at(p.pattern@, ptr - 2) {
            reveal(crate::subset::hex_digits);
            let s = p.bytes();
            assert(s[ptr as int] as u32 == p.pattern@[ptr as int].spec_value());
            assert(s[ptr + 1] as u32 == p.pattern@[ptr + 1].spec_value());
        }
    }
    let ghost s = p.bytes();
    // No loop: nothing moved over.
    let ghost none = (ptr as int, 0int);
    if alt_bsux(p) {
        // Exactly two hex digits, else a literal "x".
        return match (
            p.at(ptr).and_then(hex_value),
            p.at(ptr + 1).and_then(hex_value),
        ) {
            (Some(h), Some(l)) => (Ok((Escape::Literal((h << 4) | l), ptr + 2)), Ghost(none)),
            _ => (Ok((Escape::Literal(u32::from(b'x')), ptr)), Ghost(none)),
        };
    }
    if p.at(ptr) == Some(b'{') {
        let sp = p.skip_spaces(ptr + 1);
        let rg = braced_hex(p, sp);
        let ghost g = rg.1@;
        proof {
            assert forall|j: int| ptr <= j < g.0 implies !#[trigger] super::brace_open(s, 3, j) by {
                if j >= sp {
                } else if j > ptr {
                    assert(super::byte_is_space(s[j]));
                }
            }
        }
        return (rg.0, Ghost((g.0, (sp - ptr - 1) + g.1)));
    }
    // One or two hex digits; none is an error (Perl reads it as NUL).
    let Some(h) = p.at(ptr).and_then(hex_value) else {
        return (Err(p.error(codes::ERROR_MISSING_OCTAL_OR_HEX_DIGITS, ptr)), Ghost(none));
    };
    match p.at(ptr + 1).and_then(hex_value) {
        Some(l) => (Ok((Escape::Literal((h << 4) | l), ptr + 2)), Ghost(none)),
        None => (Ok((Escape::Literal(h), ptr + 1)), Ghost(none)),
    }
}

/// `\o{ddd}` with the cursor after the `o`. Also returns, ghost, what its
/// readers did ([`read_to`], PW3).
fn backslash_o<U: CodeUnit>(
    p: &Parser<'_, U>,
    ptr: usize,
) -> (r: Scanned)
    requires
        ptr <= p.pattern@.len(),
        p.pattern@.len() <= isize::MAX,
    ensures
        escape_ok(p, r.0, ptr as int),
        read_to(p, ptr as int, r.1@),
{
    let ghost s = p.bytes();
    let ghost from = ptr as int;
    if p.at(ptr) != Some(b'{') {
        return (Err(p.error(codes::ERROR_BACKSLASH_O_MISSING_BRACE, ptr)), Ghost((from, 0)));
    }
    let mut ptr = p.skip_spaces(ptr + 1);
    let ghost ptr0 = ptr as int;
    proof {
        assert forall|j: int| from <= j < ptr0 implies #[trigger] s[j] != 0x5c by {
            if j > from {
                assert(super::byte_is_space(s[j]));
            }
        }
    }
    if matches!(p.at(ptr), None | Some(b'}')) {
        return (Err(p.error(codes::ERROR_MISSING_OCTAL_OR_HEX_DIGITS, ptr)), Ghost((ptr0, ptr0 - from - 1)));
    }
    let max = max_char(p);
    let mut c: u32 = 0;
    let mut overflow = false;
    let ghost mut steps: int = 0;
    loop
        invariant_except_break
            !overflow,
            c <= max,
            steps == ptr - ptr0,
        invariant
            ptr0 <= ptr <= p.pattern@.len(),
            s == p.bytes(),
            forall|j: int| ptr0 <= j < ptr ==> super::byte_is_digit(#[trigger] s[j]),
        ensures
            ptr0 <= ptr <= p.pattern@.len(),
            !overflow ==> c <= max,
            0 <= steps <= ptr - ptr0 + 1,
            forall|j: int| ptr0 <= j < ptr ==> super::byte_is_digit(#[trigger] s[j]),
        decreases p.pattern@.len() - ptr,
    {
        proof {
            steps = steps + 1;
        }
        let Some(d) = p.at(ptr) else { break };
        if !matches!(d, b'0'..=b'7') {
            break;
        }
        ptr += 1;
        if c == 0 && d == b'0' {
            continue; // leading zeros
        }
        // Only a 32-bit non-UTF value can get this far; another digit
        // would shift bits out (upstream's 32-bit check).
        if c >= 0x2000_0000 {
            overflow = true;
            break;
        }
        proof {
            assert(c < 0x2000_0000 ==> (c << 3u32) == c * 8) by (bit_vector);
        }
        c = (c << 3) + u32::from(d - b'0');
        if c > max {
            overflow = true;
            break;
        }
    }
    let ghost digits_end = ptr as int;
    ptr = p.skip_spaces(ptr);
    // The `{`, the spaces, the digits and the spaces after them.
    let ghost w = (ptr0 - from - 1) + steps + (ptr - digits_end);
    proof {
        assert forall|j: int| from <= j < ptr implies #[trigger] s[j] != 0x5c by {
            if j >= digits_end {
                assert(super::byte_is_space(s[j]));
            } else if j >= ptr0 {
                assert(super::byte_is_digit(s[j]));
            }
        }
    }
    if overflow {
        let x = skip_octal(p, ptr);
        proof {
            assert forall|j: int| from <= j < x implies #[trigger] s[j] != 0x5c by {
                if j >= ptr {
                    assert(super::byte_is_digit(s[j]));
                }
            }
        }
        return (Err(p.error(codes::ERROR_CODE_POINT_TOO_BIG, x)), Ghost((x as int, w + (x - ptr))));
    }
    if bad_surrogate(p, c) {
        return (Err(p.error(codes::ERROR_UNICODE_DISALLOWED_CODE_POINT, ptr)), Ghost((ptr as int, w)));
    }
    if p.at(ptr) == Some(b'}') {
        return (Ok((Escape::Literal(c), ptr + 1)), Ghost((ptr as int, w)));
    }
    // The error offset's continuation units are read too (PW3).
    if ptr < p.pattern.len() {
        let at = p.forward_char(ptr);
        proof {
            lemma_forward(p, from, ptr as int, w, at as int);
        }
        return (Err(p.error(codes::ERROR_INVALID_OCTAL, at)), Ghost(forward_read(ptr as int, w, at as int)));
    }
    (Err(p.error(codes::ERROR_INVALID_OCTAL, ptr)), Ghost((ptr as int, w)))
}

/// An octal escape: `first` is the value of the first digit, `ptr` is after
/// it, and up to two more octal digits follow. `is_bs0` is true when the
/// escape started with `\0`. Also returns, ghost, what its readers did
/// ([`read_to`], PW3).
fn octal<U: CodeUnit>(
    p: &Parser<'_, U>,
    first: u32,
    ptr: usize,
    is_bs0: bool,
) -> (r: Scanned)
    requires
        ptr <= p.pattern@.len(),
        p.pattern@.len() <= isize::MAX,
        first <= 7,
    ensures
        escape_ok(p, r.0, ptr as int),
        read_to(p, ptr as int, r.1@),
{
    proof {
        U::lemma_max();
    }
    let ghost s = p.bytes();
    let mut ptr = ptr;
    let mut c = first;
    let ghost ptr0 = ptr;
    let mut more: u32 = 0;
    let ghost mut steps: int = 0;
    while more < 2
        invariant_except_break
            steps == more,
        invariant
            ptr <= p.pattern@.len(),
            ptr0 <= ptr,
            more <= 2,
            more == 0 ==> c <= 7,
            more == 1 ==> c <= 63,
            more == 2 ==> c <= 511,
            steps <= more + 1,
            ptr == ptr0 + more,
            s == p.bytes(),
            forall|j: int| ptr0 <= j < ptr ==> super::byte_is_digit(#[trigger] s[j]),
        ensures
            ptr <= p.pattern@.len(),
            c <= 511,
            ptr0 <= ptr,
            0 <= steps <= 2,
            forall|j: int| ptr0 <= j < ptr ==> super::byte_is_digit(#[trigger] s[j]),
        decreases 2 - more,
    {
        proof {
            steps = steps + 1;
        }
        let Some(d) = p.at(ptr) else { break };
        if !matches!(d, b'0'..=b'7') {
            break;
        }
        c = c * 8 + u32::from(d - b'0');
        ptr += 1;
        more += 1;
    }
    let ghost g = (ptr as int, steps);
    if c > 0xff {
        if p.options.extra & xopt::PYTHON_OCTAL != 0 {
            return (Err(p.error(codes::ERROR_OVERSIZE_PYTHON_OCTAL, ptr)), Ghost(g));
        }
        // Only the 8-bit library limits it, outside UTF mode.
        if !p.utf() && U::WIDTH == Width::W8 {
            return (Err(p.error(codes::ERROR_OCTAL_BYTE_TOO_BIG, ptr)), Ghost(g));
        }
    }
    // EXTRA_NO_BS0 forbids a bare \0, but not \00, \000 or \x00.
    if is_bs0 && more == 0 && p.options.extra & xopt::NO_BS0 != 0 {
        return (Err(p.error(codes::ERROR_MISSING_OCTAL_DIGIT, ptr)), Ghost(g));
    }
    (Ok((Escape::Literal(c), ptr)), Ghost(g))
}

/// `\u` with the cursor after the `u`. Also returns, ghost, what its
/// readers did ([`read_to`], PW3).
fn backslash_u<U: CodeUnit>(
    p: &Parser<'_, U>,
    ptr: usize,
    in_class: bool,
) -> (r: Scanned)
    requires
        ptr <= p.pattern@.len(),
        p.pattern@.len() <= isize::MAX,
    ensures
        escape_ok(p, r.0, ptr as int),
        read_to(p, ptr as int, r.1@),
{
    let ghost s = p.bytes();
    // No loop: nothing moved over.
    let ghost none = (ptr as int, 0int);
    if !alt_bsux(p) {
        return (Err(p.error(codes::ERROR_UNSUPPORTED_ESCAPE_SEQUENCE, ptr)), Ghost(none));
    }
    proof {
        U::lemma_max();
    }
    let literal_u = Ok((Escape::Literal(u32::from(b'u')), ptr));
    assert(escape_ok(p, literal_u, ptr as int));
    if p.at(ptr).is_none() {
        return (literal_u, Ghost(none));
    }
    // What the digits' loop did.
    let ghost mut g: (int, int) = none;
    let (c, end) = if p.at(ptr) == Some(b'{') && p.options.extra & xopt::ALT_BSUX != 0 {
        // \u{hh..}: any number of hex digits, no spaces.
        let mut h = ptr + 1;
        let mut cc: u32 = 0;
        let mut overflow_at: Option<usize> = None;
        let ghost mut steps: int = 0;
        loop
            invariant_except_break
                steps == h - ptr - 1,
            invariant
                ptr < h <= p.pattern@.len(),
                overflow_at matches Some(a) ==> a <= p.pattern@.len(),
                s == p.bytes(),
                forall|j: int| ptr < j < h ==> super::byte_is_hex(#[trigger] s[j]),
            ensures
                ptr < h <= p.pattern@.len(),
                overflow_at matches Some(a) ==> a <= p.pattern@.len(),
                0 <= steps <= h - ptr,
                forall|j: int| ptr < j < h ==> super::byte_is_hex(#[trigger] s[j]),
            decreases p.pattern@.len() - h,
        {
            proof {
                steps = steps + 1;
            }
            let Some(d) = p.at(h).and_then(hex_value) else { break };
            proof {
                assert(super::byte_is_hex(s[h as int]));
            }
            if cc & 0xf000_0000 != 0 {
                overflow_at = Some(h);
                break;
            }
            cc = (cc << 4) | d;
            h += 1;
        }
        proof {
            g = (h as int, steps);
            assert forall|j: int| ptr <= j < g.0 implies #[trigger] s[j] != 0x5c by {
                if j > ptr {
                    assert(super::byte_is_hex(s[j]));
                }
            }
        }
        if h == ptr + 1 || p.at(h) != Some(b'}') {
            if let Some(at) = overflow_at {
                // The overflow error stands; the cursor is past the "{".
                let at = if in_class { at } else { at + 1 };
                return (Err(p.error(codes::ERROR_BACKSLASH_U_CODE_POINT_TOO_BIG, at)), Ghost(g));
            }
            if in_class {
                return (literal_u, Ghost(g));
            }
            return (Ok((Escape::BraceU, ptr + 1)), Ghost(g));
        }
        (cc, h + 1)
    } else {
        // Exactly four hex digits, else a literal "u".
        let mut cc: u32 = 0;
        for k in 0..4
            invariant
                ptr + k <= p.pattern@.len(),
                p.pattern@.len() <= isize::MAX,
                escape_ok(p, literal_u, ptr as int),
                s == p.bytes(),
                forall|j: int| ptr <= j < ptr + k ==> super::byte_is_hex(#[trigger] s[j]),
        {
            match p.at(ptr + k).and_then(hex_value) {
                Some(d) => {
                    proof {
                        assert(super::byte_is_hex(s[ptr + k]));
                    }
                    cc = (cc << 4) | d;
                },
                // The loop's steps: this one and those before it.
                None => return (literal_u, Ghost(((ptr + k) as int, k + 1))),
            }
        }
        proof {
            g = ((ptr + 4) as int, 4);
            assert forall|j: int| ptr <= j < g.0 implies #[trigger] s[j] != 0x5c by {
                assert(super::byte_is_hex(s[j]));
            }
        }
        (cc, ptr + 4)
    };
    if p.utf() {
        if c > MAX_UTF_CHAR {
            return (Err(p.error(codes::ERROR_BACKSLASH_U_CODE_POINT_TOO_BIG, end)), Ghost(g));
        }
        if bad_surrogate(p, c) {
            return (Err(p.error(codes::ERROR_UNICODE_DISALLOWED_CODE_POINT, end)), Ghost(g));
        }
    } else if c > U::MAX {
        return (Err(p.error(codes::ERROR_BACKSLASH_U_CODE_POINT_TOO_BIG, end)), Ghost(g));
    }
    (Ok((Escape::Literal(c), end)), Ghost(g))
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse::ParseOptions;

    fn esc(pattern: &[u8], options: u32, extra: u32) -> Result<(Escape, usize), ParseError> {
        let opts = ParseOptions {
            options,
            extra_options: extra,
            ..ParseOptions::default()
        };
        let mut p = Parser::new(pattern, &opts, options);
        check_escape(&mut p, 1, false)
    }

    #[test]
    fn digits_in_a_class_are_octal_or_literal() {
        let opts = ParseOptions::default();
        let mut p = Parser::new(b"\\12\\9", &opts, 0);
        assert_eq!(
            check_escape(&mut p, 1, true),
            Ok((Escape::Literal(0o12), 3))
        );
        assert_eq!(
            check_escape(&mut p, 4, true),
            Ok((Escape::Literal(u32::from(b'9')), 5))
        );
        // \g is a literal in a class.
        let mut p = Parser::new(b"\\g", &opts, 0);
        assert_eq!(
            check_escape(&mut p, 1, true),
            Ok((Escape::Literal(u32::from(b'g')), 2))
        );
    }

    #[test]
    fn markers() {
        assert_eq!(esc(b"\\g1", 0, 0), Ok((Escape::G, 2)));
        assert_eq!(esc(b"\\k<a>", 0, 0), Ok((Escape::K, 2)));
        assert_eq!(
            esc(b"\\pL", 0, 0),
            Ok((Escape::Property { negated: false }, 2))
        );
        assert_eq!(
            esc(b"\\P{L}", 0, 0),
            Ok((Escape::Property { negated: true }, 2))
        );
    }

    #[test]
    fn brace_u_in_a_class_is_a_literal_u() {
        let opts = ParseOptions {
            extra_options: xopt::ALT_BSUX,
            ..ParseOptions::default()
        };
        let mut p = Parser::new(b"\\u{zz}", &opts, 0);
        assert_eq!(
            check_escape(&mut p, 1, true),
            Ok((Escape::Literal(u32::from(b'u')), 2))
        );
        assert_eq!(check_escape(&mut p, 1, false), Ok((Escape::BraceU, 3)));
    }

    #[test]
    fn backslash_n_brace_in_a_class() {
        // testoutput2: /[\N{4}]/ -> error 137 at offset 4.
        let opts = ParseOptions::default();
        let mut p = Parser::new(b"[\\N{4}]", &opts, 0);
        assert_eq!(
            check_escape(&mut p, 2, true),
            Err(ParseError {
                code: codes::ERROR_UNSUPPORTED_ESCAPE_SEQUENCE,
                offset: 4
            })
        );
    }
}
