//! UTF-16 validation and total decoding (design 4.9, design 5.3 rule 6,
//! design 6 rule 7), the 16-bit counterpart of [`crate::utf`].
//!
//! [`validate`] is upstream's `valid_utf` for the 16-bit library: the same
//! `PCRE2_ERROR_UTF16_ERR1..3` code and offset for each malformation.
//!
//! [`decode`] and [`prev_char_start`] are total: they never read outside the
//! slice and never panic. A valid surrogate pair is one character; any
//! other surrogate (a high one not followed by a low one, or a low one not
//! preceded by a high one) decodes as [`Decoded::Invalid`] with length 1,
//! which no pattern item matches, so `PCRE2_NO_UTF_CHECK` with invalid
//! input is defined behaviour.

use crate::codes;
use crate::units::UtfError;
pub use crate::utf::Decoded;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::is_scalar;

verus! {

/// Whether `u` is a high surrogate, as a range.
pub open spec fn high(u: u16) -> bool {
    0xd800 <= u <= 0xdbff
}

/// Whether `u` is a low surrogate, as a range.
pub open spec fn low(u: u16) -> bool {
    0xdc00 <= u <= 0xdfff
}

/// Whether a surrogate pair (a high surrogate, then a low one) starts at
/// `pos`.
pub open spec fn pair_at(s: Seq<u16>, pos: int) -> bool {
    0 <= pos && pos + 1 < s.len() && high(s[pos]) && low(s[pos + 1])
}

/// The character UTF-16 encodes at `pos` (RFC 2781): a unit that is not a
/// surrogate, or the code point of a surrogate pair, with its length.
/// `None` for a lone surrogate.
pub open spec fn char16(s: Seq<u16>, pos: int) -> Option<(u32, int)> {
    if !(0xd800 <= s[pos] <= 0xdfff) {
        Some((s[pos] as u32, 1))
    } else if pair_at(s, pos) {
        Some(((0x1_0000 + (s[pos] - 0xd800) * 0x400 + (s[pos + 1] - 0xdc00)) as u32, 2))
    } else {
        None
    }
}

/// Where [`decode`] goes next from `pos`.
pub open spec fn step16(s: Seq<u16>, pos: int) -> int {
    if pair_at(s, pos) {
        pos + 2
    } else {
        pos + 1
    }
}

/// A decode position: not between the two units of a pair. Position 0 is
/// one and so is every [`step16`] from one ([`lemma_step16_is_decode_pos`]).
pub open spec fn decode_pos16(s: Seq<u16>, pos: int) -> bool {
    0 <= pos <= s.len() && !pair_at(s, pos - 1)
}

/// Whether `u` is a high (leading) surrogate, `0xD800..=0xDBFF`.
#[inline]
pub const fn is_high_surrogate(u: u16) -> (r: bool)
    ensures
        r <==> high(u),
{
    assert(u & 0xfc00 == 0xd800 <==> 0xd800 <= u <= 0xdbff) by (bit_vector);
    u & 0xfc00 == 0xd800
}

/// Whether `u` is a low (trailing) surrogate, `0xDC00..=0xDFFF`: upstream's
/// `NOT_FIRSTCU` for the 16-bit library.
#[inline]
pub const fn is_low_surrogate(u: u16) -> (r: bool)
    ensures
        r <==> low(u),
{
    assert(u & 0xfc00 == 0xdc00 <==> 0xdc00 <= u <= 0xdfff) by (bit_vector);
    u & 0xfc00 == 0xdc00
}

/// Whether `u` is a surrogate of either kind, `0xD800..=0xDFFF`.
#[inline]
pub const fn is_surrogate(u: u16) -> (r: bool)
    ensures
        r <==> 0xd800 <= u <= 0xdfff,
{
    assert(u & 0xf800 == 0xd800 <==> 0xd800 <= u <= 0xdfff) by (bit_vector);
    u & 0xf800 == 0xd800
}

/// Checks that `units` is valid UTF-16, the way upstream's `valid_utf` does.
///
/// - `ERR1`: a high surrogate is the last unit; the offset is the high
///   surrogate's.
/// - `ERR2`: a high surrogate is followed by a unit that is not a low
///   surrogate; the offset is the high surrogate's.
/// - `ERR3`: a low surrogate with no high surrogate before it; the offset is
///   the low surrogate's.
pub fn validate(units: &[u16]) -> (r: Result<(), UtfError>)
    ensures
        r is Ok <==> forall|q: int|
            #![trigger char16(units@, q)]
            decode_pos16(units@, q) && q < units@.len() ==> char16(units@, q) is Some,
        r matches Err(e) ==> {
            &&& decode_pos16(units@, e.offset as int)
            &&& forall|q: int|
                #![trigger char16(units@, q)]
                decode_pos16(units@, q) && q < e.offset ==> char16(units@, q) is Some
            &&& e.offset < units@.len()
            &&& char16(units@, e.offset as int) is None
            &&& e.code == if low(units@[e.offset as int]) {
                codes::ERROR_UTF16_ERR3
            } else if e.offset + 1 == units@.len() {
                codes::ERROR_UTF16_ERR1
            } else {
                codes::ERROR_UTF16_ERR2
            }
        },
{
    let mut i = 0;
    while i < units.len()
        invariant
            i <= units@.len(),
            decode_pos16(units@, i as int),
            forall|q: int|
                #![trigger char16(units@, q)]
                decode_pos16(units@, q) && q < i ==> char16(units@, q) is Some,
        decreases units@.len() - i,
    {
        let c = units[i];
        if !is_surrogate(c) {
            i += 1;
            continue;
        }
        if is_low_surrogate(c) {
            return Err(UtfError { code: codes::ERROR_UTF16_ERR3, offset: i });
        }
        match units.get(i + 1) {
            None => return Err(UtfError { code: codes::ERROR_UTF16_ERR1, offset: i }),
            Some(&d) if !is_low_surrogate(d) => {
                return Err(UtfError { code: codes::ERROR_UTF16_ERR2, offset: i });
            },
            Some(_) => i += 2,
        }
    }
    Ok(())
}

/// Decodes the character at `pos`: the character (or [`Decoded::Invalid`])
/// and its length in units (1 or 2). `None` when `pos` is at or past the
/// end.
///
/// Total: any units are accepted and nothing outside `units` is read. A
/// high surrogate followed by a low one is one character of length 2; any
/// other surrogate is [`Decoded::Invalid`] of length 1.
pub fn decode(units: &[u16], pos: usize) -> (r: Option<(Decoded, usize)>)
    ensures
        r is None <==> pos >= units@.len(),
        r matches Some((d, n)) ==> {
            &&& pos + n == step16(units@, pos as int)
            &&& (d is Invalid <==> char16(units@, pos as int) is None)
            &&& (d matches Decoded::Char(ch) ==> char16(units@, pos as int) == Some(
                (ch as u32, n as int),
            ))
        },
{
    let s = units.get(pos..)?;
    let c = *s.first()?;
    const INVALID: Option<(Decoded, usize)> = Some((Decoded::Invalid, 1));
    if !is_surrogate(c) {
        assert(is_scalar(c as u32));
        return match char::from_u32(u32::from(c)) {
            Some(ch) => Some((Decoded::Char(ch), 1)),
            None => INVALID,
        };
    }
    match s.get(1) {
        Some(&d) if is_high_surrogate(c) && is_low_surrogate(d) => {
            assert(0x1_0000 + ((((c & 0x3ff) as u32) << 10) | ((d & 0x3ff) as u32)) == 0x1_0000
                + (c - 0xd800) * 0x400 + (d - 0xdc00) && 0x1_0000 + ((((c & 0x3ff) as u32) << 10)
                | ((d & 0x3ff) as u32)) <= 0x10_ffff) by (bit_vector)
                requires
                    0xd800 <= c <= 0xdbff,
                    0xdc00 <= d <= 0xdfff,
            ;
            let v = 0x1_0000 + ((u32::from(c & 0x3ff) << 10) | u32::from(d & 0x3ff));
            match char::from_u32(v) {
                Some(ch) => Some((Decoded::Char(ch), 2)),
                None => INVALID,
            }
        },
        _ => INVALID,
    }
}

/// The surrogate code point of a lone surrogate at `pos` (one that
/// [`decode`] reports as [`Decoded::Invalid`]), as a matcher reads it in a
/// subject that was not checked (`PCRE2_NO_UTF_CHECK`). `None` when the
/// unit at `pos` is not a lone surrogate.
///
/// Upstream reads a lone low surrogate as its code point, one unit long,
/// and so does this. Upstream combines a lone high surrogate with whatever
/// unit follows it, reading past the end of the subject when there is
/// none; cg-pcre2 instead reads it alone, as its own code point, one unit
/// long (design 4.6).
pub fn surrogate_at(units: &[u16], pos: usize) -> (r: Option<u32>)
    ensures
        r is Some <==> (pos < units@.len() && char16(units@, pos as int) is None),
        r matches Some(v) ==> v == units@[pos as int] && 0xd800 <= v <= 0xdfff,
{
    match decode(units, pos)? {
        (Decoded::Invalid, _) => units.get(pos).cloned().map(u32::from),
        (Decoded::Char(_), _) => None,
    }
}

/// Whether the unit at `i` is a low surrogate; `false` past the end.
#[inline]
fn low_at(units: &[u16], i: usize) -> (r: bool)
    ensures
        r <==> (i < units@.len() && low(units@[i as int])),
{
    match units.get(i) {
        Some(&u) => is_low_surrogate(u),
        None => false,
    }
}

/// Whether the unit at `i` is a high surrogate; `false` past the end.
#[inline]
fn high_at(units: &[u16], i: usize) -> (r: bool)
    ensures
        r <==> (i < units@.len() && high(units@[i as int])),
{
    match units.get(i) {
        Some(&u) => is_high_surrogate(u),
        None => false,
    }
}

/// The start of the character that ends at `pos`, for stepping backward.
/// `None` when `pos` is 0 or past the end.
///
/// It is the inverse of [`decode`]: if `pos` is a position reached by
/// decoding forward from 0, the result is the previous such position, on
/// valid and invalid text alike. Only the 2 units before `pos` are looked
/// at.
pub fn prev_char_start(units: &[u16], pos: usize) -> (r: Option<usize>)
    ensures
        r is None <==> (pos == 0 || pos > units@.len()),
        r matches Some(p) ==> p < pos && pos - p <= 2,
        r matches Some(p) ==> p == if pos >= 2 && low(units@[pos - 1]) && high(units@[pos - 2]) {
            pos - 2
        } else {
            pos - 1
        },
        forall|q: int|
            #![trigger step16(units@, q)]
            decode_pos16(units@, q) && q < units@.len() && step16(units@, q) == pos ==> r == Some(
                q as usize,
            ),
{
    if pos == 0 || pos > units.len() {
        return None;
    }
    let prev = pos - 1;
    match prev.checked_sub(1) {
        Some(start) if low_at(units, prev) && high_at(units, start) => return Some(start),
        _ => {},
    }
    Some(prev)
}

/// Whether `pos` is at a character boundary: the end of `units`, or a unit
/// that is not a low surrogate (upstream's `NOT_FIRSTCU`). `false` past the
/// end.
///
/// `pcre2_match` returns `PCRE2_ERROR_BADUTFOFFSET` for a nonzero start
/// offset that is not a boundary (`ERR3` for offset 0).
pub fn is_char_boundary(units: &[u16], pos: usize) -> (r: bool)
    ensures
        r <==> (pos == units@.len() || (pos < units@.len() && !low(units@[pos as int]))),
{
    match units.get(pos) {
        Some(&u) => !is_low_surrogate(u),
        None => pos == units.len(),
    }
}

/// The UTF-16 decode walk from `i` (LZ1): where it first meets a position
/// where no well-formed character starts, or the end.
pub open spec fn bad_from16(s: Seq<u16>, i: int) -> int
    decreases s.len() - i,
{
    if 0 <= i < s.len() && char16(s, i) is Some && i < step16(s, i) <= s.len() {
        bad_from16(s, step16(s, i))
    } else if 0 <= i < s.len() {
        i
    } else {
        s.len() as int
    }
}

/// `p` moved back over low surrogates, stopping at 0
/// ([`back_chars`]'s inner loop).
pub open spec fn skip_back16(s: Seq<u16>, p: int) -> int
    decreases p,
{
    if 0 < p < s.len() && low(s[p]) {
        skip_back16(s, p - 1)
    } else {
        p
    }
}

/// `n` characters back from `p` by upstream's rule ([`back_chars`]).
pub open spec fn back_n16(s: Seq<u16>, p: int, n: int) -> int
    decreases n,
{
    if n <= 0 || p <= 0 {
        p
    } else {
        back_n16(s, skip_back16(s, p - 1), n - 1)
    }
}

/// [`back_chars`]'s result.
pub open spec fn back_chars_spec16(s: Seq<u16>, pos: int, n: int) -> int {
    back_n16(
        s,
        if pos < s.len() {
            pos
        } else {
            s.len() as int
        },
        n,
    )
}

/// [`back_chars_spec16`] stays between 0 and the start (LZ1).
pub proof fn lemma_back_chars16(s: Seq<u16>, p: int, n: int)
    requires
        0 <= p,
    ensures
        0 <= back_n16(s, p, n) <= p,
    decreases n,
{
    if n > 0 && p > 0 {
        lemma_skip_back16(s, p - 1);
        lemma_back_chars16(s, skip_back16(s, p - 1), n - 1);
    }
}

/// [`skip_back16`] stays between 0 and where it starts.
pub proof fn lemma_skip_back16(s: Seq<u16>, p: int)
    requires
        0 <= p,
    ensures
        0 <= skip_back16(s, p) <= p,
    decreases p,
{
    if 0 < p < s.len() && low(s[p]) {
        lemma_skip_back16(s, p - 1);
    }
}

/// Moves back `n` characters from `pos` the way upstream's 16-bit
/// `pcre2_match` does before checking a subject (`max_lookbehind`
/// characters before the start offset): each step goes back one unit and
/// then over low surrogates, stopping at 0. `pos` past the end counts as
/// the end.
///
/// On valid text this is `n` steps of [`prev_char_start`]. On invalid text
/// it gives the start upstream checks from (a run of low surrogates is
/// crossed in one step), so a UTF error offset in the lookbehind region
/// matches upstream's.
pub fn back_chars(units: &[u16], pos: usize, n: usize) -> (r: usize)
    ensures
        r <= pos,
        r <= units@.len(),
        r == back_chars_spec16(units@, pos as int, n as int),
{
    let mut p = pos.min(units.len());
    for _i in 0..n
        invariant
            p <= pos,
            p <= units@.len(),
            back_n16(units@, p as int, n - _i) == back_chars_spec16(
                units@,
                pos as int,
                n as int,
            ),
        ensures
            p == back_chars_spec16(units@, pos as int, n as int),
    {
        if p == 0 {
            break;
        }
        p -= 1;
        let ghost q = p;
        while p > 0 && low_at(units, p)
            invariant
                p < units@.len(),
                p <= pos,
                skip_back16(units@, p as int) == skip_back16(units@, q as int),
            decreases p,
        {
            p -= 1;
        }
    }
    p
}

/// Position 0 is a decode position.
pub proof fn lemma_start16_is_decode_pos(s: Seq<u16>)
    ensures
        decode_pos16(s, 0),
{
}

/// A [`step16`] from a decode position is a decode position: the second
/// unit of a pair is a low surrogate, which starts no pair.
pub proof fn lemma_step16_is_decode_pos(s: Seq<u16>, p: int)
    requires
        decode_pos16(s, p),
        p < s.len(),
    ensures
        decode_pos16(s, step16(s, p)),
{
}

} // verus!
