//! Upstream's `convert_posix()`: POSIX basic (BRE) and extended (ERE)
//! patterns to PCRE2 syntax, step for step, quirks included.
//!
//! The output starts with `(*NUL)`, so only a NUL ends a line. Outside a
//! bracket expression:
//!
//! - In both kinds, `.` and `$` are copied, a backslash at the end is
//!   `PCRE2_ERROR_END_BACKSLASH`, a `)` with no open group is a literal,
//!   repeated `*`s count as one, and any other character of
//!   `\ ? * + | . ^ $ { } [ ] ( )` (and NUL) that is not special is escaped.
//! - ERE: `( ) ? + { } | ^ *` are copied, and a backslash makes the next
//!   character literal, whatever it is (so `\1` is the digit).
//! - BRE: `? + { } | ( )` are literals; `\( \) \{ \}` become the
//!   metacharacters and `\1`..`\9` back references; any other escaped
//!   character is a literal. `^` is an anchor only at the start or after
//!   `\(`, and `*` is a literal there (or after `^`).
//!
//! Inside a bracket expression everything is copied, a backslash is
//! doubled (it is not special in POSIX), `]` first (after an optional `^`)
//! is a member, `[:name:]` is kept, and a missing `]` is
//! `PCRE2_ERROR_MISSING_SQUARE_BRACKET`.
//!
//! Characters are compared as upstream compares them: a UTF character of
//! several units by its first unit (which is never ASCII), and the look at
//! the next character by its first unit. A character never extends past
//! the end of the pattern, even in invalid UTF.

use cg_pcre2_syntax::{Width, codes};

use super::Writer;
use vstd::prelude::*;

verus! {

/// Upstream's `pcre2_escaped_literals`.
// Verus needs the lifetime spelled out.
#[allow(clippy::redundant_static_lifetimes)]
exec const ESCAPED_LITERALS: &'static [u8] = b"\\?*+|.^${}[]()";
/// Upstream's `posix_meta_escapes`: what a backslash makes special in BRE.
#[allow(clippy::redundant_static_lifetimes)]
exec const META_ESCAPES: &'static [u8] = b"(){}123456789";

/// Upstream's POSIX states, in its order (the code compares them).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum State {
    StartRegex,
    Anchored,
    NotBracket,
    ClassNotStarted,
    ClassStarting,
    ClassStarted,
}

/// `c < 255 && strchr(set, c) != NULL`. `strchr` finds the terminator, so
/// NUL is in every set: upstream escapes a NUL literal, and copies a NUL
/// after a BRE backslash as if it were a metacharacter.
fn in_set(set: &[u8], c: u32) -> bool {
    c < 255 && (c == 0 || u8::try_from(c).is_ok_and(|b| set.contains(&b)))
}

/// Upstream's `ISLOWER`.
fn is_lower(c: u32) -> bool {
    (u32::from(b'a')..=u32::from(b'z')).contains(&c)
}

/// The units of the character starting at `i < pattern.len()`, upstream's
/// `GETCHARLENTEST`, cut at the end of the pattern.
fn char_len(pattern: &[u32], i: usize, utf: bool, width: Width) -> (r: usize)
    requires
        i < pattern@.len(),
    ensures
        1 <= r <= pattern@.len() - i,
{
    let c = pattern.get(i).copied().unwrap_or(0);
    let len = match width {
        _ if !utf => 1,
        // Upstream's utf8_table4 for a lead byte.
        Width::W8 => match c {
            0xc0..=0xdf => 2,
            0xe0..=0xef => 3,
            0xf0..=0xf7 => 4,
            0xf8..=0xfb => 5,
            0xfc.. => 6,
            _ => 1,
        },
        Width::W16 if c & 0xfc00 == 0xd800 => 2,
        Width::W16 | Width::W32 => 1,
    };
    super::cut_len(len, pattern.len().saturating_sub(i))
}

const fn ch(b: u8) -> u32 {
    b as u32
}

/// Converts `pattern` (BRE, or ERE when `extended`) into `w`. The error is
/// upstream's code; upstream reports every one at the end of the pattern.
#[verifier::spinoff_prover]
pub(super) fn convert(
    pattern: &[u32],
    extended: bool,
    utf: bool,
    width: Width,
    w: &mut Writer<'_>,
) -> (r: Result<(), i32>)
    ensures
        final(w).limit == old(w).limit,
        // Bounded by the pattern: `(*NUL)`, then at most two units for
        // each of the pattern's.
        old(w).out@.len() <= final(w).out@.len() <= old(w).out@.len() + 6 + 2 * pattern@.len(),
        old(w).limit matches Some(l) ==> old(w).out@.len() <= l ==> final(w).out@.len() <= l,
{
    let mut i = 0;
    let mut bracount: usize = 0;
    let mut state = State::StartRegex;
    let mut lastspecial: u32 = 0;
    let mut nextisliteral = false;

    w.ascii(b"(*NUL)")?;

    while i < pattern.len()
        invariant
            i <= pattern.len(),
            w.limit == old(w).limit,
            old(w).out@.len() <= w.out@.len() <= old(w).out@.len() + 6 + 2 * i,
            old(w).limit matches Some(l) ==> old(w).out@.len() <= l ==> w.out@.len() <= l,
        decreases pattern@.len() - i,
    {
        let len = char_len(pattern, i, utf, width);
        let item = pattern.get(i..i + len).unwrap_or_default();
        let c = item.first().copied().unwrap_or(0);
        i += len;
        let next = pattern.get(i).copied();

        let sc = if nextisliteral { 0 } else { c };
        nextisliteral = false;

        // Inside a bracket expression.
        if state >= State::ClassNotStarted {
            if c == ch(b']') {
                w.ascii(b"]")?;
                state = State::NotBracket;
                continue;
            }
            match state {
                State::ClassStarted if is_lower(c) => {}
                State::ClassStarted => {
                    state = State::ClassNotStarted;
                    if c == ch(b':') && next == Some(ch(b']')) {
                        w.ascii(b":]")?;
                        i += 1;
                        continue;
                    }
                    if c == ch(b'[') {
                        state = State::ClassStarting;
                    }
                }
                State::ClassNotStarted if c == ch(b'[') => state = State::ClassStarting,
                State::ClassStarting if c == ch(b':') => state = State::ClassStarted,
                _ => {}
            }
            if c == ch(b'\\') {
                w.ascii(b"\\")?;
            }
            w.units(item)?;
            continue;
        }

        // What each case of upstream's switch ends with.
        enum Then {
            Nothing,
            CopySpecial,
            EscapeLiteral,
            Default,
        }
        let then = match u8::try_from(sc).unwrap_or(0) {
            _ if sc > 0x7f => Then::Default,
            b'[' => {
                w.ascii(b"[")?;
                state = State::ClassNotStarted;
                if pattern.get(i) == Some(&ch(b'^')) {
                    i += 1;
                    w.ascii(b"^")?;
                }
                if pattern.get(i) == Some(&ch(b']')) {
                    i += 1;
                    w.ascii(b"]")?;
                }
                Then::Nothing
            }
            b'\\' => {
                let Some(n) = next else {
                    return Err(codes::ERROR_END_BACKSLASH);
                };
                if extended || !in_set(META_ESCAPES, n) {
                    nextisliteral = true;
                } else {
                    if (ch(b'0')..=ch(b'9')).contains(&n) {
                        w.ascii(b"\\")?;
                    }
                    w.unit(n)?;
                    lastspecial = n;
                    i += 1;
                }
                Then::Nothing
            }
            b')' if !extended || bracount == 0 => Then::EscapeLiteral,
            b')' => {
                bracount -= 1;
                Then::CopySpecial
            }
            b'(' | b'?' | b'+' | b'{' | b'}' | b'|' => {
                if sc == ch(b'(') {
                    bracount = bracount.saturating_add(1);
                }
                if extended {
                    state = State::NotBracket;
                    Then::CopySpecial
                } else {
                    Then::EscapeLiteral
                }
            }
            b'.' | b'$' => {
                state = State::NotBracket;
                Then::CopySpecial
            }
            // Second and later asterisks are dropped.
            b'*' if lastspecial == ch(b'*') => Then::Nothing,
            b'*' if !extended && (state < State::NotBracket || lastspecial == ch(b'(')) => {
                Then::EscapeLiteral
            }
            b'*' => Then::CopySpecial,
            b'^' if extended => Then::CopySpecial,
            b'^' if state == State::StartRegex || lastspecial == ch(b'(') => {
                state = State::Anchored;
                Then::CopySpecial
            }
            _ => Then::Default,
        };

        match then {
            Then::Nothing => {}
            Then::CopySpecial => {
                lastspecial = c;
                w.unit(c)?;
            }
            Then::EscapeLiteral | Then::Default => {
                if matches!(then, Then::EscapeLiteral) || in_set(ESCAPED_LITERALS, c) {
                    w.ascii(b"\\")?;
                }
                lastspecial = 0xff;
                w.units(item)?;
                state = State::NotBracket;
            }
        }
    }

    if state >= State::ClassNotStarted {
        return Err(codes::ERROR_MISSING_SQUARE_BRACKET);
    }
    Ok(())
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nul_is_in_every_set_as_strchr_finds_it() {
        assert!(in_set(ESCAPED_LITERALS, 0));
        assert!(in_set(META_ESCAPES, 0));
        assert!(in_set(ESCAPED_LITERALS, ch(b'(')));
        assert!(!in_set(ESCAPED_LITERALS, ch(b'a')));
        assert!(!in_set(ESCAPED_LITERALS, 0x100 + ch(b'(')));
        assert!(!in_set(ESCAPED_LITERALS, 0xff));
    }

    #[test]
    fn characters_never_pass_the_end() {
        assert_eq!(char_len(&[0xc3, 0xa9], 0, true, Width::W8), 2);
        assert_eq!(char_len(&[0xf0, 0x41], 0, true, Width::W8), 2);
        assert_eq!(char_len(&[0xff], 0, true, Width::W8), 1);
        assert_eq!(char_len(&[0xc3, 0xa9], 0, false, Width::W8), 1);
        assert_eq!(char_len(&[0xd800, 0xdc00], 0, true, Width::W16), 2);
        assert_eq!(char_len(&[0xd800], 0, true, Width::W16), 1);
        assert_eq!(char_len(&[0xd800, 0xdc00], 0, true, Width::W32), 1);
    }
}
