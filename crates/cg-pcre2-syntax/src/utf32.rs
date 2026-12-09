//! UTF-32 validation and total decoding (design 4.9, design 5.3 rule 6,
//! design 6 rule 7), the 32-bit counterpart of [`crate::utf`].
//!
//! [`validate`] is upstream's `valid_utf` for the 32-bit library: the same
//! `PCRE2_ERROR_UTF32_ERR1..2` code and offset for each malformation.
//!
//! Every unit is one decode position. A unit that is a Unicode scalar value
//! decodes as that character; a surrogate (`0xD800..=0xDFFF`) or a value
//! above `0x10FFFF` decodes as [`Decoded::Invalid`] of length 1. A matcher
//! that follows upstream on an unchecked subject reads such a unit as its
//! value ([`unchecked_value_at`]): a surrogate is General_Category Cs, and
//! a value above `0x10FFFF` gets upstream's dummy property record
//! (`cg_pcre2_unicode::props::DEFAULT_RECORD`, design 4.6).

use crate::codes;
use crate::units::UtfError;
pub use crate::utf::Decoded;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::is_scalar;

verus! {

/// Checks that `units` is valid UTF-32, the way upstream's `valid_utf` does:
/// `ERR1` for a surrogate, `ERR2` for a value above `0x10FFFF`, with the
/// offset of the first bad unit.
pub fn validate(units: &[u32]) -> (r: Result<(), UtfError>)
    ensures
        r is Ok <==> forall|i: int| 0 <= i < units@.len() ==> is_scalar(#[trigger] units@[i]),
        r matches Err(e) ==> {
            &&& e.offset < units@.len()
            &&& !is_scalar(units@[e.offset as int])
            &&& forall|i: int| 0 <= i < e.offset ==> is_scalar(#[trigger] units@[i])
            &&& e.code == if 0xd800 <= units@[e.offset as int] <= 0xdfff {
                codes::ERROR_UTF32_ERR1
            } else {
                codes::ERROR_UTF32_ERR2
            }
        },
{
    let mut offset = 0;
    while offset < units.len()
        invariant
            offset <= units@.len(),
            forall|i: int| 0 <= i < offset ==> is_scalar(#[trigger] units@[i]),
        decreases units@.len() - offset,
    {
        let c = units[offset];
        assert(c & 0xffff_f800 == 0xd800 <==> 0xd800 <= c <= 0xdfff) by (bit_vector);
        let code = if c & 0xffff_f800 == 0xd800 {
            codes::ERROR_UTF32_ERR1
        } else if c > 0x10_ffff {
            codes::ERROR_UTF32_ERR2
        } else {
            offset += 1;
            continue;
        };
        return Err(UtfError { code, offset });
    }
    Ok(())
}

/// Decodes the character at `pos`: the character (or [`Decoded::Invalid`]
/// for a surrogate or a value above `0x10FFFF`) and its length, always 1.
/// `None` when `pos` is at or past the end. Total: nothing outside `units`
/// is read.
pub fn decode(units: &[u32], pos: usize) -> (r: Option<(Decoded, usize)>)
    ensures
        r is None <==> pos >= units@.len(),
        r matches Some((d, n)) ==> {
            &&& n == 1
            &&& (d is Invalid <==> !is_scalar(units@[pos as int]))
            &&& (d matches Decoded::Char(ch) ==> ch as u32 == units@[pos as int])
        },
{
    let c = *units.get(pos)?;
    Some(match char::from_u32(c) {
        Some(ch) => (Decoded::Char(ch), 1),
        None => (Decoded::Invalid, 1),
    })
}

/// The value of a unit at `pos` that [`decode`] reports as
/// [`Decoded::Invalid`] (a surrogate or a value above `0x10FFFF`), as
/// upstream's matchers read it in a subject that was not checked
/// (`PCRE2_NO_UTF_CHECK`): the unit itself, one unit long. Property
/// lookups of a value above `0x10FFFF` give the dummy record. `None` when
/// the unit is a valid character or `pos` is past the end.
pub fn unchecked_value_at(units: &[u32], pos: usize) -> (r: Option<u32>)
    ensures
        r is Some <==> (pos < units@.len() && !is_scalar(units@[pos as int])),
        r matches Some(v) ==> v == units@[pos as int],
{
    let c = *units.get(pos)?;
    match char::from_u32(c) {
        Some(_) => None,
        None => Some(c),
    }
}

/// The start of the character that ends at `pos`: `pos - 1`. `None` when
/// `pos` is 0 or past the end. The exact inverse of [`decode`].
pub fn prev_char_start(units: &[u32], pos: usize) -> (r: Option<usize>)
    ensures
        r is None <==> (pos == 0 || pos > units@.len()),
        r matches Some(p) ==> p + 1 == pos,
{
    if pos > units.len() {
        return None;
    }
    pos.checked_sub(1)
}

/// Whether `pos` is a character boundary: any position up to and including
/// the end. `false` past the end.
pub fn is_char_boundary(units: &[u32], pos: usize) -> (r: bool)
    ensures
        r <==> pos <= units@.len(),
{
    pos <= units.len()
}

/// The UTF-32 decode walk from `i` (LZ1): the first unit at or after `i`
/// that is not a scalar value, or the end.
pub open spec fn bad_from32(s: Seq<u32>, i: int) -> int
    decreases s.len() - i,
{
    if 0 <= i < s.len() && is_scalar(s[i]) {
        bad_from32(s, i + 1)
    } else if 0 <= i < s.len() {
        i
    } else {
        s.len() as int
    }
}

/// Moves back `n` characters from `pos` the way upstream's 32-bit
/// `pcre2_match` does before checking a subject: `n` units, stopping at 0.
/// `pos` past the end counts as the end.
pub fn back_chars(units: &[u32], pos: usize, n: usize) -> (r: usize)
    ensures
        r == if pos < units@.len() { pos as int } else { units@.len() as int } - n || (r == 0
            && n >= if pos < units@.len() { pos as int } else { units@.len() as int }),
        r <= pos,
{
    pos.min(units.len()).saturating_sub(n)
}

} // verus!
