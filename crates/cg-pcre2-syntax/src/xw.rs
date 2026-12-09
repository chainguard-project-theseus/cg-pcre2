//! XW1 (verus/theorems/XW1.md, #446): the three widths' decoders read the
//! same scalar text the same way. For any `char` sequence, encoding it at
//! a width ([`CodeUnit::spec_encode`], one character after another) and
//! decoding from the start ([`decode_from`]: [`CodeUnit::spec_char`] at each
//! position, then on to [`CodeUnit::spec_step`]) gives the characters back
//! ([`lemma_decode_encoded_u8`], `_u16`, `_u32`). So the 8-, 16- and 32-bit
//! decodings of the same text are equal ([`lemma_cross_width_decode`]).
//! The executable decoders are these specifications (T1, T1b:
//! `CodeUnit::decode`).
//!
//! Proof only: nothing here runs.

#[cfg(verus_keep_ghost)]
use crate::units::CodeUnit;
#[cfg(verus_keep_ghost)]
use crate::units::encode16;
#[cfg(verus_keep_ghost)]
use crate::{utf, utf16};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{
    char_is_scalar, decode_first_scalar, encode_scalar, encode_utf8, encode_utf8_first_scalar,
    is_scalar, length_of_first_scalar,
};

verus! {

/// `cs` encoded at the width of `U`: each character's units in turn.
pub open spec fn encode_all<U: CodeUnit>(cs: Seq<char>) -> Seq<U>
    decreases cs.len(),
{
    if cs.len() == 0 {
        Seq::empty()
    } else {
        U::spec_encode(cs[0]) + encode_all::<U>(cs.drop_first())
    }
}

/// What decoding `s` from `p` reads: the character at each position
/// ([`CodeUnit::spec_char`], `None` for an invalid sequence), going on to
/// [`CodeUnit::spec_step`] (at least one unit on, at most to the end).
pub open spec fn decode_from<U: CodeUnit>(s: Seq<U>, p: int) -> Seq<Option<u32>>
    decreases s.len() - p,
{
    if p < 0 || p >= s.len() {
        Seq::empty()
    } else {
        let q = U::spec_step(s, p);
        let q = if q <= p {
            p + 1
        } else if q > s.len() {
            s.len() as int
        } else {
            q
        };
        seq![U::spec_char(s, p)] + decode_from(s, q)
    }
}

/// The scalar values of `cs`, as a decoder reports them.
pub open spec fn scalars(cs: Seq<char>) -> Seq<Option<u32>> {
    cs.map_values(|c: char| Some(c as u32))
}

/// [`scalars`] of a non-empty sequence: the first, then the rest's.
proof fn lemma_scalars_first(cs: Seq<char>)
    requires
        cs.len() > 0,
    ensures
        scalars(cs) == seq![Some(cs[0] as u32)] + scalars(cs.drop_first()),
{
    assert(scalars(cs) =~= seq![Some(cs[0] as u32)] + scalars(cs.drop_first()));
}

/// UTF-8's [`encode_all`] is vstd's `encode_utf8`.
proof fn lemma_encode_all_u8(cs: Seq<char>)
    ensures
        encode_all::<u8>(cs) == encode_utf8(cs),
    decreases cs.len(),
{
    if cs.len() > 0 {
        lemma_encode_all_u8(cs.drop_first());
    }
}

/// UTF-8: the text decodes to its characters from wherever it starts.
pub proof fn lemma_decode_encoded_u8(pre: Seq<u8>, cs: Seq<char>)
    ensures
        decode_from::<u8>(pre + encode_all::<u8>(cs), pre.len() as int) == scalars(cs),
    decreases cs.len(),
{
    let s = pre + encode_all::<u8>(cs);
    let p = pre.len() as int;
    if cs.len() == 0 {
        assert(s.len() == p);
        assert(scalars(cs) =~= Seq::<Option<u32>>::empty());
    } else {
        lemma_encode_all_u8(cs);
        encode_utf8_first_scalar(cs);
        let e = encode_scalar(cs[0] as u32);
        let tail = encode_all::<u8>(cs.drop_first());
        assert(utf::rest(s, p) =~= encode_utf8(cs));
        assert(utf::char_at(s, p));
        assert(u8::spec_char(s, p) == Some(cs[0] as u32));
        assert(u8::spec_step(s, p) == p + e.len());
        let pre2 = pre + e;
        assert(s =~= pre2 + tail);
        lemma_decode_encoded_u8(pre2, cs.drop_first());
        lemma_scalars_first(cs);
    }
}

/// UTF-16: the text decodes to its characters from wherever it starts.
pub proof fn lemma_decode_encoded_u16(pre: Seq<u16>, cs: Seq<char>)
    ensures
        decode_from::<u16>(pre + encode_all::<u16>(cs), pre.len() as int) == scalars(cs),
    decreases cs.len(),
{
    let s = pre + encode_all::<u16>(cs);
    let p = pre.len() as int;
    if cs.len() == 0 {
        assert(s.len() == p);
        assert(scalars(cs) =~= Seq::<Option<u32>>::empty());
    } else {
        let c = cs[0];
        char_is_scalar(c);
        let v = c as u32;
        let e = encode16(c);
        let tail = encode_all::<u16>(cs.drop_first());
        assert(s =~= pre + e + tail);
        if v < 0x1_0000 {
            assert(s[p] == v as u16);
            assert(!(0xd800 <= s[p] <= 0xdfff));
            assert(!utf16::pair_at(s, p));
            assert(u16::spec_char(s, p) == Some(v));
            assert(u16::spec_step(s, p) == p + 1);
        } else {
            let hi = (0xd800 + ((v - 0x1_0000) / 0x400)) as u16;
            let lo = (0xdc00 + ((v - 0x1_0000) % 0x400)) as u16;
            assert(v <= 0x10ffff);
            assert(0 <= (v - 0x1_0000) / 0x400 <= 0x3ff) by (nonlinear_arith)
                requires
                    0x1_0000 <= v <= 0x10ffff,
            ;
            assert(0 <= (v - 0x1_0000) % 0x400 < 0x400) by (nonlinear_arith)
                requires
                    0x1_0000 <= v,
            ;
            assert(s[p] == hi && s[p + 1] == lo);
            assert(utf16::high(hi) && utf16::low(lo));
            assert(utf16::pair_at(s, p));
            assert(0x1_0000 + (hi - 0xd800) * 0x400 + (lo - 0xdc00) == v) by (nonlinear_arith)
                requires
                    hi == 0xd800 + (v - 0x1_0000) / 0x400,
                    lo == 0xdc00 + (v - 0x1_0000) % 0x400,
                    0x1_0000 <= v,
            ;
            assert(u16::spec_char(s, p) == Some(v));
            assert(u16::spec_step(s, p) == p + 2);
        }
        let pre2 = pre + e;
        assert(s =~= pre2 + tail);
        lemma_decode_encoded_u16(pre2, cs.drop_first());
        lemma_scalars_first(cs);
    }
}

/// UTF-32: the text decodes to its characters from wherever it starts.
pub proof fn lemma_decode_encoded_u32(pre: Seq<u32>, cs: Seq<char>)
    ensures
        decode_from::<u32>(pre + encode_all::<u32>(cs), pre.len() as int) == scalars(cs),
    decreases cs.len(),
{
    let s = pre + encode_all::<u32>(cs);
    let p = pre.len() as int;
    if cs.len() == 0 {
        assert(s.len() == p);
        assert(scalars(cs) =~= Seq::<Option<u32>>::empty());
    } else {
        char_is_scalar(cs[0]);
        let e = u32::spec_encode(cs[0]);
        let tail = encode_all::<u32>(cs.drop_first());
        assert(s =~= pre + e + tail);
        assert(s[p] == cs[0] as u32);
        assert(is_scalar(s[p]));
        assert(u32::spec_char(s, p) == Some(cs[0] as u32));
        let pre2 = pre + e;
        assert(s =~= pre2 + tail);
        lemma_decode_encoded_u32(pre2, cs.drop_first());
        lemma_scalars_first(cs);
    }
}

/// XW1 (a): the same scalar text decodes to the same scalar sequence at
/// the 8-, 16- and 32-bit widths: its own characters.
pub proof fn lemma_cross_width_decode(cs: Seq<char>)
    ensures
        decode_from::<u8>(encode_all::<u8>(cs), 0) == scalars(cs),
        decode_from::<u16>(encode_all::<u16>(cs), 0) == scalars(cs),
        decode_from::<u32>(encode_all::<u32>(cs), 0) == scalars(cs),
{
    lemma_decode_encoded_u8(Seq::empty(), cs);
    assert(Seq::<u8>::empty() + encode_all::<u8>(cs) =~= encode_all::<u8>(cs));
    lemma_decode_encoded_u16(Seq::empty(), cs);
    assert(Seq::<u16>::empty() + encode_all::<u16>(cs) =~= encode_all::<u16>(cs));
    lemma_decode_encoded_u32(Seq::empty(), cs);
    assert(Seq::<u32>::empty() + encode_all::<u32>(cs) =~= encode_all::<u32>(cs));
}

} // verus!
