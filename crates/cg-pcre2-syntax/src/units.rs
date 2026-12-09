//! Code units (design 4.9): the `CodeUnit` trait every width-generic part
//! of the engine is written against, and its `u8`, `u16` and `u32`
//! implementations.
//!
//! The parser, the VM, the driver, the DFA and substitute all read code
//! units through this trait; `cg_pcre2::vm::CodeUnit` re-exports it. The
//! trait grows only additively. The UTF rules of each width live in
//! [`crate::utf`] (UTF-8), [`crate::utf16`] and [`crate::utf32`]; the trait
//! methods forward to them.
//!
//! The trait's contracts are width-generic: each width says, with spec
//! functions (`spec_char_at`, `spec_step`, `spec_decode_pos`,
//! `spec_continuation`), what a character, a decode step and a decode
//! position are, and the methods are specified against those, so generic
//! code can be verified once for all three widths.

use alloc::vec::Vec;
use core::fmt;

use crate::utf::{Decoded, Utf8Error};
use crate::{Width, utf, utf16, utf32};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{
    codepoint_width_3, decode_first_scalar, encode_scalar, is_continuation_byte, is_scalar,
    valid_first_scalar, valid_utf8,
};

verus! {

/// A UTF validity error of any width: upstream's code
/// (`PCRE2_ERROR_UTF8_ERR*`, `UTF16_ERR*` or `UTF32_ERR*`) and the
/// code-unit offset of the start of the bad character.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UtfError {
    /// The negative error code upstream returns.
    pub code: i32,
    /// Code-unit offset of the start of the bad character.
    pub offset: usize,
}

/// `UtfError::from` keeps the code and the offset.
#[cfg(verus_keep_ghost)]
impl vstd::std_specs::convert::FromSpecImpl<Utf8Error> for UtfError {
    open spec fn obeys_from_spec() -> bool {
        true
    }

    open spec fn from_spec(e: Utf8Error) -> UtfError {
        UtfError { code: e.code, offset: e.offset }
    }
}

impl From<Utf8Error> for UtfError {
    fn from(e: Utf8Error) -> (r: Self)
        ensures
            r.code == e.code,
            r.offset == e.offset,
    {
        UtfError {
            code: e.code,
            offset: e.offset,
        }
    }
}

mod sealed {
    /// Only `u8`, `u16` and `u32` are code units: the trait's contracts are
    /// proved for these three impls, and no other crate can add one.
    pub trait Sealed {}

    impl Sealed for u8 {}

    impl Sealed for u16 {}

    impl Sealed for u32 {}
}

/// A code unit: `u8`, `u16` or `u32` (sealed).
pub trait CodeUnit: Copy + Eq + fmt::Debug + 'static + sealed::Sealed {
    /// The library width this unit belongs to.
    const WIDTH: Width;

    /// The largest value a unit holds.
    const MAX: u32;

    /// The unit's value.
    spec fn spec_value(self) -> u32;

    /// UTF mode: this unit is a whole character by itself.
    spec fn spec_single(self) -> bool;

    /// UTF mode: this unit continues a multi-unit character.
    spec fn spec_continuation(self) -> bool;

    /// UTF mode: a well-formed character starts at `pos`.
    spec fn spec_char_at(s: Seq<Self>, pos: int) -> bool;

    /// UTF mode: the code point [`decode`](Self::decode) gives for the
    /// character at `pos`.
    spec fn spec_char(s: Seq<Self>, pos: int) -> Option<u32>;

    /// UTF mode: where decoding goes from `pos`, past the character there
    /// or one unit on.
    spec fn spec_step(s: Seq<Self>, pos: int) -> int;

    /// UTF mode: `pos` is not strictly inside a well-formed character, so
    /// decoding forward from 0 reaches it.
    spec fn spec_decode_pos(s: Seq<Self>, pos: int) -> bool;

    /// UTF mode: the units that encode `c`.
    spec fn spec_encode(c: char) -> Seq<Self>;

    /// A unit holds at least a byte, and a wide unit at least 16 bits.
    proof fn lemma_max()
        ensures
            Self::MAX >= 0xff,
            Self::WIDTH != Width::W8 ==> Self::MAX >= 0xffff,
            Self::WIDTH == Width::W8 ==> Self::MAX == 0xff,
    ;

    /// A unit's value is at most [`MAX`](Self::MAX).
    proof fn lemma_value(u: Self)
        ensures
            u.spec_value() <= Self::MAX,
    ;

    /// `==` on units is equality, as vstd's `PartialEqSpec` states it, so
    /// `==` on unit slices is equality of their sequences.
    proof fn lemma_eq_spec()
        ensures
            <Self as vstd::std_specs::cmp::PartialEqSpec>::obeys_eq_spec(),
            forall|a: Self, b: Self|
                #[trigger] <Self as vstd::std_specs::cmp::PartialEqSpec>::eq_spec(&a, &b) <==> (a == b),
    ;

    /// A unit is at least a byte, so a slice of units, at most
    /// `isize::MAX` bytes, has at most `isize::MAX` of them.
    proof fn lemma_unit_bytes()
        ensures
            vstd::layout::size_of::<Self>() >= 1,
    ;

    /// The unit's width as a spec value, so that a proof about one unit
    /// type can name it (Verus does not unfold `WIDTH` outside the impl).
    spec fn spec_width() -> Width;

    /// `WIDTH` is [`CodeUnit::spec_width`].
    proof fn lemma_width()
        ensures
            Self::WIDTH == Self::spec_width(),
    ;

    /// UTF mode: where decoding forward from `i` first meets a position
    /// where no well-formed character starts; the end of `s` if it never
    /// does ([`lemma_bad_from_unfold`](Self::lemma_bad_from_unfold)). From
    /// 0 it is [`validate`](Self::validate)'s error offset.
    spec fn spec_bad_from(s: Seq<Self>, i: int) -> int;

    /// [`unicode_newline_at`](Self::unicode_newline_at)'s answer (VS2).
    spec fn spec_unicode_newline_at(s: Seq<Self>, pos: int, utf: bool) -> Option<int>;

    /// [`unicode_newline_before`](Self::unicode_newline_before)'s answer
    /// (VS2).
    spec fn spec_unicode_newline_before(s: Seq<Self>, pos: int, utf: bool) -> bool;

    /// UTF mode: what [`unchecked_char_at`](Self::unchecked_char_at)
    /// reads at `pos` (VS2).
    spec fn spec_unchecked(s: Seq<Self>, pos: int) -> Option<(u32, int)>;

    /// UTF mode: [`prev_char_start`](Self::prev_char_start)'s result for
    /// `0 < pos <= s.len()` (VS2).
    spec fn spec_prev_start(s: Seq<Self>, pos: int) -> int;

    /// UTF mode: [`back_chars`](Self::back_chars)'s result.
    spec fn spec_back_chars(s: Seq<Self>, pos: int, n: int) -> int;

    /// [`spec_back_chars`](Self::spec_back_chars) is at most where it starts.
    proof fn lemma_back_chars(s: Seq<Self>, pos: int, n: int)
        requires
            0 <= pos,
            0 <= n,
        ensures
            0 <= Self::spec_back_chars(s, pos, n) <= pos,
            Self::spec_back_chars(s, pos, n) <= s.len(),
    ;

    /// [`spec_bad_from`](Self::spec_bad_from) is the decode walk.
    proof fn lemma_bad_from_unfold(s: Seq<Self>, i: int)
        ensures
            Self::spec_bad_from(s, i) == if 0 <= i < s.len() && Self::spec_char_at(s, i) && i
                < Self::spec_step(s, i) <= s.len() {
                Self::spec_bad_from(s, Self::spec_step(s, i))
            } else if 0 <= i < s.len() {
                i
            } else {
                s.len() as int
            },
    ;

    /// UTF mode: what [`unchecked_char_at`](Self::unchecked_char_at) reads
    /// is the width's surrogate form, inside `s` (VS2).
    proof fn lemma_unchecked_bounds(s: Seq<Self>, pos: int)
        ensures
            Self::spec_unchecked(s, pos) matches Some((v, n)) ==> {
                &&& n == if Self::WIDTH == Width::W8 {
                    3int
                } else {
                    1int
                }
                &&& 0 <= pos
                &&& pos + n <= s.len()
            },
    ;

    /// UTF mode: where no well-formed character starts at `pos`, the
    /// unchecked form there is the same in a prefix that keeps all of it,
    /// a prefix finds none where `s` finds none, and the units after its
    /// first continue it. A script run's check reads it in windows cut at
    /// different ends (`vm::script_run`, SC1).
    proof fn lemma_unchecked_read(s: Seq<Self>, m: int, pos: int)
        requires
            0 <= pos < m <= s.len(),
            !Self::spec_char_at(s, pos),
        ensures
            Self::spec_unchecked(s, pos) matches Some((_, n)) && pos + n <= m ==> Self::spec_unchecked(
                s.subrange(0, m),
                pos,
            ) == Self::spec_unchecked(s, pos),
            Self::spec_unchecked(s, pos) is None ==> Self::spec_unchecked(s.subrange(0, m), pos) is None,
            Self::spec_unchecked(s, pos) matches Some((_, n)) ==> forall|j: int|
                pos < j < pos + n ==> (#[trigger] s[j]).spec_continuation(),
    ;

    /// UTF mode: a well-formed character has a code point.
    proof fn lemma_char_some(s: Seq<Self>, pos: int)
        requires
            Self::spec_char_at(s, pos),
        ensures
            Self::spec_char(s, pos) is Some,
    ;

    /// UTF mode: the unchecked form at `q`, `n` units long, reads no unit
    /// at or past `q + n` but one, so a prefix that keeps `q + n` answers
    /// the same (VS2).
    proof fn lemma_unchecked_prefix(s: Seq<Self>, m: int, q: int, n: int)
        requires
            0 <= q,
            q + n < m <= s.len(),
            n == if Self::WIDTH == Width::W8 {
                3int
            } else {
                1int
            },
        ensures
            Self::spec_unchecked(s.subrange(0, m), q) == Self::spec_unchecked(s, q),
    ;

    /// UTF mode: the previous character's start is before `pos`, at most
    /// four units back (VS2).
    proof fn lemma_prev_start_bounds(s: Seq<Self>, pos: int)
        requires
            0 < pos <= s.len(),
        ensures
            0 <= Self::spec_prev_start(s, pos) < pos,
            pos - Self::spec_prev_start(s, pos) <= 4,
    ;

    /// UTF mode: the previous character's start reads no unit at or past
    /// `pos`, so a prefix that keeps `pos` answers the same (VS2).
    proof fn lemma_prev_start_local(s: Seq<Self>, m: int, pos: int)
        requires
            0 < pos <= m <= s.len(),
        ensures
            Self::spec_prev_start(s.subrange(0, m), pos) == Self::spec_prev_start(s, pos),
    ;

    /// UTF mode: a unit below 128 is a character by itself (VS2).
    proof fn lemma_ascii_char(s: Seq<Self>, i: int)
        requires
            0 <= i < s.len(),
            s[i].spec_value() < 0x80,
        ensures
            Self::spec_char_at(s, i),
            Self::spec_step(s, i) == i + 1,
    ;

    /// UTF mode: a unit below 128 is a character by itself, and a unit
    /// that continues a character is not below 128.
    proof fn lemma_unit_ascii(u: Self)
        ensures
            u.spec_value() < 0x80 ==> u.spec_single(),
            u.spec_continuation() ==> u.spec_value() >= 0x80,
    ;

    /// UTF mode: a unit that is not a character by itself decodes, checked
    /// or not, to a character above 127, so a character below 128 is only
    /// ever its own unit.
    proof fn lemma_wide_decode(s: Seq<Self>, i: int)
        requires
            0 <= i < s.len(),
            !s[i].spec_single(),
        ensures
            Self::spec_char(s, i) matches Some(c) ==> c >= 0x80,
            Self::spec_unchecked(s, i) matches Some((c, _)) ==> c >= 0x80,
    ;

    /// UTF mode: a unit that is not a character by itself decodes, checked
    /// or not, to no value that a unit which is one holds, so a one-unit
    /// character never matches there.
    proof fn lemma_wide_not_single(s: Seq<Self>, i: int, u: Self)
        requires
            0 <= i < s.len(),
            !s[i].spec_single(),
            u.spec_single(),
        ensures
            Self::spec_char(s, i) matches Some(c) ==> c != u.spec_value(),
            Self::spec_unchecked(s, i) matches Some((c, _)) ==> c != u.spec_value(),
    ;

    /// UTF mode: a NEL, LS or PS newline at `pos` starts at a unit that
    /// continues no character, and lies inside the character there (VS2).
    proof fn lemma_newline_in_char(s: Seq<Self>, pos: int)
        requires
            Self::spec_unicode_newline_at(s, pos, true) is Some,
        ensures
            0 <= pos < s.len(),
            !s[pos].spec_continuation(),
            Self::spec_char_at(s, pos) ==> pos + Self::spec_unicode_newline_at(s, pos, true)->0
                <= Self::spec_step(s, pos),
    ;

    /// UTF mode: a NEL, LS or PS newline reads only its own units (VS2).
    proof fn lemma_unicode_newline_prefix(s: Seq<Self>, m: int, pos: int)
        requires
            0 <= pos < m <= s.len(),
            Self::spec_unicode_newline_at(s, pos, true) matches Some(n) ==> pos + n <= m,
        ensures
            Self::spec_unicode_newline_at(s.subrange(0, m), pos, true) == Self::spec_unicode_newline_at(
                s,
                pos,
                true,
            ),
    ;

    /// UTF mode: at a continuation unit, what
    /// [`unchecked_char_at`](Self::unchecked_char_at) reads depends on
    /// that unit only (VS2).
    proof fn lemma_unchecked_local(s: Seq<Self>, t: Seq<Self>, pos: int)
        requires
            0 <= pos < s.len(),
            pos < t.len(),
            s[pos] == t[pos],
            s[pos].spec_continuation(),
        ensures
            Self::spec_unchecked(s, pos) == Self::spec_unchecked(t, pos),
    ;

    /// UTF mode: a well-formed character is its own units: the same units
    /// anywhere else are the same character, as long.
    proof fn lemma_char_local(s: Seq<Self>, i: int, t: Seq<Self>, k: int)
        requires
            Self::spec_char_at(s, i),
            0 <= k,
            k + (Self::spec_step(s, i) - i) <= t.len(),
            t.subrange(k, k + (Self::spec_step(s, i) - i)) == s.subrange(i, Self::spec_step(s, i)),
        ensures
            Self::spec_char_at(t, k),
            Self::spec_step(t, k) == k + (Self::spec_step(s, i) - i),
            Self::spec_char(t, k) == Self::spec_char(s, i),
    ;

    /// UTF mode: a well-formed character is a unit that continues none,
    /// then continuation units, at most four units in all.
    proof fn lemma_char_shape(s: Seq<Self>, i: int)
        requires
            Self::spec_char_at(s, i),
        ensures
            0 <= i < Self::spec_step(s, i) <= i + 4,
            Self::spec_step(s, i) <= s.len(),
            !s[i].spec_continuation(),
            forall|j: int| i < j < Self::spec_step(s, i) ==> (#[trigger] s[j]).spec_continuation(),
    ;

    /// UTF mode: a well-formed character that is a unit by itself is one
    /// unit long; one that is not is longer, and its last unit is not one
    /// by itself. Stepping back from its end
    /// ([`spec_prev_start`](Self::spec_prev_start)) finds its start, so
    /// reading back from the end reads the character read forward.
    proof fn lemma_char_ends(s: Seq<Self>, i: int)
        requires
            Self::spec_char_at(s, i),
        ensures
            s[i].spec_single() ==> Self::spec_step(s, i) == i + 1,
            !s[i].spec_single() ==> i + 2 <= Self::spec_step(s, i) && !s[Self::spec_step(s, i) - 1].spec_single(),
            Self::spec_prev_start(s, Self::spec_step(s, i)) == i,
    ;

    /// A unit is its value: two units of one value are the same unit.
    proof fn lemma_value_injective(a: Self, b: Self)
        ensures
            a.spec_value() == b.spec_value() ==> a == b,
    ;

    /// The unit's value.
    fn value(self) -> (r: u32)
        ensures
            r == self.spec_value(),
    ;

    /// UTF mode: this unit is a whole character by itself (ASCII for
    /// UTF-8).
    fn is_single(self) -> (r: bool)
        ensures
            r == self.spec_single(),
    ;

    /// UTF mode: this unit continues a multi-unit character.
    fn is_continuation(self) -> (r: bool)
        ensures
            r == self.spec_continuation(),
    ;

    /// `PCRE2_NEWLINE_ANY`: the length of a NEL, LS or PS newline at `pos`
    /// (the ones outside ASCII), if there is one.
    fn unicode_newline_at(s: &[Self], pos: usize, utf: bool) -> (r: Option<usize>)
        ensures
            r matches Some(n) ==> 1 <= n && pos + n <= s@.len(),
            r is None <==> Self::spec_unicode_newline_at(s@, pos as int, utf) is None,
            r matches Some(n) ==> Self::spec_unicode_newline_at(s@, pos as int, utf) == Some(n as int),
    ;

    /// `PCRE2_NEWLINE_ANY`: a NEL, LS or PS newline ends just before
    /// `pos`.
    fn unicode_newline_before(s: &[Self], pos: usize, utf: bool) -> (r: bool)
        ensures
            r ==> 1 <= pos <= s@.len(),
            r == Self::spec_unicode_newline_before(s@, pos as int, utf),
    ;

    /// The unit holding `v`, if `v` fits (non-UTF mode, where a character
    /// is one unit).
    fn from_value(v: u32) -> (r: Option<Self>)
        ensures
            r is Some <==> v <= Self::MAX,
            r matches Some(u) ==> u.spec_value() == v,
    ;

    /// Checks that `s` is valid UTF of this width, with upstream's error
    /// code and offset (`valid_utf`).
    fn validate(s: &[Self]) -> (r: Result<(), UtfError>)
        ensures
            r matches Err(e) ==> e.offset < s@.len() && !Self::spec_char_at(s@, e.offset as int),
            r is Ok <==> Self::spec_bad_from(s@, 0) == s@.len(),
            r matches Err(e) ==> e.offset == Self::spec_bad_from(s@, 0),
    ;

    /// UTF mode: decodes the character at `pos`, giving it (or
    /// [`Decoded::Invalid`]) and its length in units, at least 1. `None` at
    /// or past the end. Total on any input; an invalid sequence is one unit
    /// long, so backward stepping can invert it.
    fn decode(s: &[Self], pos: usize) -> (r: Option<(Decoded, usize)>)
        ensures
            r is None <==> pos >= s@.len(),
            r matches Some((d, n)) ==> {
                &&& pos + n == Self::spec_step(s@, pos as int)
                &&& 1 <= n && pos + n <= s@.len()
                &&& (d is Invalid <==> !Self::spec_char_at(s@, pos as int))
                &&& (d is Invalid ==> n == 1)
                &&& (d matches Decoded::Char(ch) ==> Self::spec_char(s@, pos as int) == Some(ch as u32))
            },
    ;

    /// UTF mode: where [`decode`](Self::decode) gives
    /// [`Decoded::Invalid`], the code point and length upstream's matchers
    /// read at `pos` in a subject that was not checked
    /// (`PCRE2_NO_UTF_CHECK`), when cg-pcre2 follows them (design 4.6): an
    /// encoded surrogate in UTF-8 (3 units), a lone surrogate in UTF-16,
    /// and a surrogate or a value above `0x10FFFF` in UTF-32 (1 unit).
    /// `None` elsewhere, including at a valid character.
    fn unchecked_char_at(s: &[Self], pos: usize) -> (r: Option<(u32, usize)>)
        ensures
            r matches Some((v, n)) ==> {
                &&& pos < s@.len()
                &&& 1 <= n && pos + n <= s@.len()
                &&& !Self::spec_char_at(s@, pos as int)
            },
            r is None <==> Self::spec_unchecked(s@, pos as int) is None,
            r matches Some((v, n)) ==> Self::spec_unchecked(s@, pos as int) == Some((v, n as int)),
    ;

    /// UTF mode: the start of the character that ends at `pos`, the exact
    /// inverse of [`decode`](Self::decode) on positions reached by decoding
    /// forward from 0. `None` when `pos` is 0 or past the end.
    fn prev_char_start(s: &[Self], pos: usize) -> (r: Option<usize>)
        ensures
            r is None <==> (pos == 0 || pos > s@.len()),
            r matches Some(p) ==> p < pos,
            forall|q: int|
                #![trigger Self::spec_step(s@, q)]
                Self::spec_decode_pos(s@, q) && 0 <= q < s@.len() && Self::spec_step(s@, q) == pos
                    ==> r == Some(q as usize),
            r matches Some(p) ==> p == Self::spec_prev_start(s@, pos as int),
    ;

    /// UTF mode: `n` characters back from `pos`, by upstream's rule for
    /// where `pcre2_match` starts checking a subject (`max_lookbehind`
    /// characters before the start offset). Stops at 0.
    fn back_chars(s: &[Self], pos: usize, n: usize) -> (r: usize)
        ensures
            r <= pos,
            r <= s@.len(),
            r == Self::spec_back_chars(s@, pos as int, n as int),
    ;

    /// UTF mode: `pos` is the end of `s` or the start of a character
    /// (not a continuation unit). `false` past the end.
    fn is_char_boundary(s: &[Self], pos: usize) -> (r: bool)
        ensures
            r <==> (pos == s@.len() || (pos < s@.len() && !s@[pos as int].spec_continuation())),
    ;

    /// UTF mode: appends the units that encode `c`.
    fn encode_utf(c: char, out: &mut Vec<Self>)
        ensures
            final(out)@ == old(out)@ + Self::spec_encode(c),
    ;

    /// The first `unit` in `hay`: the search hook for prefilters (upstream's
    /// `memchr`). A loop by default.
    #[inline]
    fn find_unit(hay: &[Self], unit: Self) -> (r: Option<usize>)
        ensures
            r matches Some(i) ==> i < hay@.len(),
            r matches Some(i) ==> forall|j: int| 0 <= j < i ==> hay@[j] != unit,
            r is None ==> forall|j: int| 0 <= j < hay@.len() ==> hay@[j] != unit,
    {
        let mut i = 0;
        loop
            invariant
                i <= hay@.len(),
                forall|j: int| 0 <= j < i ==> hay@[j] != unit,
            decreases hay@.len() - i,
        {
            let &u = hay.get(i)?;
            proof {
                assert(hay@.len() == hay.len());
                Self::lemma_eq_spec();
            }
            if u == unit {
                return Some(i);
            }
            i += 1;
        }
    }

    /// `s` as bytes in the 8-bit library, so width-generic code can call
    /// byte searchers (`memchr`, the prefilter) without `unsafe`. `None` by
    /// default; `u8` gives the slice itself.
    #[inline]
    #[allow(unused_variables)]
    fn as_bytes(s: &[Self]) -> (r: Option<&[u8]>)
        ensures
            r matches Some(b) ==> {
                &&& Self::WIDTH == Width::W8
                &&& b@.len() == s@.len()
                &&& forall|i: int| 0 <= i < s@.len() ==> b@[i] as u32 == #[trigger] s@[i].spec_value()
            },
    {
        None
    }
}

/// A slice of code units is at most `isize::MAX` units long: "the total
/// size `len * size_of::<T>()` of the slice must be no larger than
/// `isize::MAX`" (`core::slice::from_raw_parts`), which vstd's
/// `layout_for_val_is_valid` and `layout_of_slices` state, and a code unit
/// is at least a byte ([`CodeUnit::lemma_unit_bytes`]). So an offset at
/// most a slice's length can be stepped past by a few code units without
/// overflow. The parser calls it on a pattern, cg-pcre2's driver, DFA and
/// substitute on a subject or replacement. No code: the vstd call is an
/// empty `inline(always)` function.
// `s` is read only by the ghost argument, which ordinary builds erase.
#[allow(unused_variables)]
#[inline(always)]
pub fn units_len<U: CodeUnit>(s: &[U])
    ensures
        s@.len() <= isize::MAX,
{
    vstd::layout::layout_for_val_is_valid::<[U]>(Tracked(s));
    proof {
        broadcast use vstd::layout::layout_of_slices;

        U::lemma_unit_bytes();
        let n = s@.len();
        let z = vstd::layout::size_of::<U>();
        assert(n <= n * z) by (nonlinear_arith)
            requires
                z >= 1,
        ;
    }
}

// ---- UTF validity of any width, as a decode walk (LZ1) ----

/// UTF mode: the offset of the first malformation in `s`, or its length
/// when `s` is valid ([`CodeUnit::validate`]'s error offset).
pub open spec fn first_bad<U: CodeUnit>(s: Seq<U>) -> int {
    U::spec_bad_from(s, 0)
}

/// UTF mode: [`CodeUnit::spec_bad_from`].
pub open spec fn bad_from<U: CodeUnit>(s: Seq<U>, i: int) -> int {
    U::spec_bad_from(s, i)
}

/// `s` cut at `end` keeps every character before `end` whole: `end` is the
/// end, or its unit continues no character, or the four units before it
/// all continue one (which no well-formed character allows).
pub open spec fn cut_ok<U: CodeUnit>(s: Seq<U>, end: int) -> bool {
    ||| end == s.len()
    ||| (0 <= end < s.len() && !s[end].spec_continuation())
    ||| (4 <= end <= s.len() && forall|j: int| end - 4 <= j < end ==> (#[trigger] s[j]).spec_continuation())
}

/// A walk from `i` stays between `i` and the end.
pub proof fn lemma_bad_from_range<U: CodeUnit>(s: Seq<U>, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        i <= bad_from(s, i) <= s.len(),
    decreases s.len() - i,
{
    U::lemma_bad_from_unfold(s, i);
    if i < s.len() && U::spec_char_at(s, i) && i < U::spec_step(s, i) <= s.len() {
        lemma_bad_from_range(s, U::spec_step(s, i));
    }
}

/// A walk from inside `b` in `a + b` is the walk in `b`, shifted.
pub proof fn lemma_bad_shift<U: CodeUnit>(a: Seq<U>, b: Seq<U>, j: int)
    requires
        0 <= j <= b.len(),
    ensures
        bad_from(a + b, a.len() + j) == a.len() + bad_from(b, j),
    decreases b.len() - j,
{
    let s = a + b;
    let i = a.len() + j;
    U::lemma_bad_from_unfold(s, i);
    U::lemma_bad_from_unfold(b, j);
    if j < b.len() {
        if U::spec_char_at(b, j) {
            U::lemma_char_shape(b, j);
            let st = U::spec_step(b, j);
            assert(s.subrange(i, i + (st - j)) =~= b.subrange(j, st));
            U::lemma_char_local(b, j, s, i);
            lemma_bad_shift(a, b, st);
            assert(a.len() + st == U::spec_step(s, i));
        } else if U::spec_char_at(s, i) {
            U::lemma_char_shape(s, i);
            let st = U::spec_step(s, i);
            assert(b.subrange(j, j + (st - i)) =~= s.subrange(i, st));
            U::lemma_char_local(s, i, b, j);
        }
    }
}

/// A walk in `a` that reaches `a`'s end goes on as the walk in `a + b`
/// from there.
proof fn lemma_bad_concat_from<U: CodeUnit>(a: Seq<U>, b: Seq<U>, i: int)
    requires
        0 <= i <= a.len(),
        bad_from(a, i) == a.len(),
    ensures
        bad_from(a + b, i) == bad_from(a + b, a.len() as int),
    decreases a.len() - i,
{
    U::lemma_bad_from_unfold(a, i);
    U::lemma_bad_from_unfold(a + b, i);
    if i < a.len() {
        U::lemma_char_shape(a, i);
        let st = U::spec_step(a, i);
        let s = a + b;
        assert(s.subrange(i, i + (st - i)) =~= a.subrange(i, st));
        U::lemma_char_local(a, i, s, i);
        lemma_bad_concat_from(a, b, st);
    }
}

/// Valid UTF followed by more: the first malformation is the rest's.
pub proof fn lemma_bad_concat<U: CodeUnit>(a: Seq<U>, b: Seq<U>)
    requires
        first_bad(a) == a.len(),
    ensures
        first_bad(a + b) == a.len() + first_bad(b),
{
    lemma_bad_concat_from(a, b, 0);
    lemma_bad_shift(a, b, 0);
}

/// The walk in `s` cut at `end`: a malformation before `end` is the one
/// found, and when there is none before `end` and the cut keeps every
/// character whole ([`cut_ok`]), the cut is valid.
pub proof fn lemma_bad_cut<U: CodeUnit>(s: Seq<U>, end: int, i: int)
    requires
        0 <= i <= end <= s.len(),
    ensures
        bad_from(s, i) < end ==> bad_from(s.subrange(0, end), i) == bad_from(s, i),
        bad_from(s, i) >= end && cut_ok(s, end) ==> bad_from(s.subrange(0, end), i) == end,
    decreases end - i,
{
    let p = s.subrange(0, end);
    lemma_bad_from_range(s, i);
    U::lemma_bad_from_unfold(s, i);
    U::lemma_bad_from_unfold(p, i);
    if i < end {
        if U::spec_char_at(s, i) {
            U::lemma_char_shape(s, i);
            let st = U::spec_step(s, i);
            lemma_bad_from_range(s, st);
            if st <= end {
                assert(p.subrange(i, i + (st - i)) =~= s.subrange(i, st));
                U::lemma_char_local(s, i, p, i);
                lemma_bad_cut(s, end, st);
            } else if bad_from(s, i) >= end && cut_ok(s, end) {
                // The character at `i` straddles `end`, whose unit then
                // continues it.
                assert(s[end].spec_continuation());
                if 4 <= end && forall|j: int| end - 4 <= j < end ==> (#[trigger] s[j]).spec_continuation() {
                    assert(!(end - 4 <= i < end));
                }
            }
        } else if U::spec_char_at(p, i) {
            U::lemma_char_shape(p, i);
            let st = U::spec_step(p, i);
            assert(s.subrange(i, i + (st - i)) =~= p.subrange(i, st));
            U::lemma_char_local(p, i, s, i);
        }
    }
}

/// In a valid stretch from the walk position `i`, every unit that
/// continues no character starts one, which ends inside the stretch (VS2).
pub proof fn lemma_walk_covers<U: CodeUnit>(t: Seq<U>, i: int, j: int)
    requires
        0 <= i <= j < t.len(),
        bad_from(t, i) == t.len(),
        !t[j].spec_continuation(),
    ensures
        U::spec_char_at(t, j),
        U::spec_step(t, j) <= t.len(),
    decreases t.len() - i,
{
    U::lemma_bad_from_unfold(t, i);
    U::lemma_char_shape(t, i);
    let st = U::spec_step(t, i);
    if j > i {
        if j < st {
            assert(t[j].spec_continuation());
        } else {
            lemma_walk_covers(t, st, j);
        }
    }
}

/// [`lemma_walk_covers`] in the subject: a unit that continues no
/// character, inside a valid stretch `[floor, end)` of `s`, starts a
/// character that ends inside it (VS2).
pub proof fn lemma_valid_char_at<U: CodeUnit>(s: Seq<U>, floor: int, end: int, pos: int)
    requires
        0 <= floor <= pos < end <= s.len(),
        first_bad(s.subrange(floor, end)) == end - floor,
        !s[pos].spec_continuation(),
    ensures
        U::spec_char_at(s, pos),
        U::spec_step(s, pos) <= end,
{
    let t = s.subrange(floor, end);
    let j = pos - floor;
    assert(t[j] == s[pos]);
    lemma_walk_covers(t, 0, j);
    U::lemma_char_shape(t, j);
    let st = U::spec_step(t, j);
    assert(s.subrange(pos, pos + (st - j)) =~= t.subrange(j, st));
    U::lemma_char_local(t, j, s, pos);
}

/// The walk up to the first malformation from `i`, cut there: valid.
pub proof fn lemma_bad_upto<U: CodeUnit>(s: Seq<U>, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        bad_from(s.subrange(0, bad_from(s, i)), i) == bad_from(s, i),
    decreases s.len() - i,
{
    lemma_bad_from_range(s, i);
    let b = bad_from(s, i);
    let p = s.subrange(0, b);
    U::lemma_bad_from_unfold(s, i);
    U::lemma_bad_from_unfold(p, i);
    if i < b {
        U::lemma_char_shape(s, i);
        let st = U::spec_step(s, i);
        lemma_bad_from_range(s, st);
        assert(p.subrange(i, i + (st - i)) =~= s.subrange(i, st));
        U::lemma_char_local(s, i, p, i);
        lemma_bad_upto(s, st);
    }
}

/// The UTF-8 walk: decoding forward from `i` (a valid prefix before it)
/// reaches the end exactly when the bytes are valid, and otherwise stops
/// at the first malformation.
proof fn lemma_bad_u8(s: Seq<u8>, i: int)
    requires
        0 <= i <= s.len(),
        valid_utf8(s.subrange(0, i)),
    ensures
        i <= utf::bad_from8(s, i) <= s.len(),
        utf::bad_from8(s, i) == s.len() <==> valid_utf8(s),
        utf::bad_from8(s, i) < s.len() ==> utf::first_error(s, utf::bad_from8(s, i)),
    decreases s.len() - i,
{
    if i == s.len() {
        assert(s.subrange(0, i) =~= s);
    } else if utf::char_at(s, i) {
        utf::lemma_char_shape(s, i);
        utf::lemma_extend(s, i);
        lemma_bad_u8(s, utf::step(s, i));
    } else {
        utf::lemma_fail(s, i);
    }
}

/// The UTF-16 walk: decoding forward from a decode position `i` (every
/// character before it well-formed) reaches the end exactly when every
/// decode position starts a character, and otherwise stops at the first
/// that does not.
proof fn lemma_bad_u16(s: Seq<u16>, i: int)
    requires
        0 <= i <= s.len(),
        utf16::decode_pos16(s, i),
        forall|q: int|
            #![trigger utf16::char16(s, q)]
            utf16::decode_pos16(s, q) && q < i ==> utf16::char16(s, q) is Some,
    ensures
        i <= utf16::bad_from16(s, i) <= s.len(),
        utf16::bad_from16(s, i) == s.len() <==> forall|q: int|
            #![trigger utf16::char16(s, q)]
            utf16::decode_pos16(s, q) && q < s.len() ==> utf16::char16(s, q) is Some,
        utf16::bad_from16(s, i) < s.len() ==> {
            &&& utf16::decode_pos16(s, utf16::bad_from16(s, i))
            &&& utf16::char16(s, utf16::bad_from16(s, i)) is None
            &&& forall|q: int|
                #![trigger utf16::char16(s, q)]
                utf16::decode_pos16(s, q) && q < utf16::bad_from16(s, i) ==> utf16::char16(s, q) is Some
        },
    decreases s.len() - i,
{
    if i < s.len() && utf16::char16(s, i) is Some {
        let st = utf16::step16(s, i);
        utf16::lemma_step16_is_decode_pos(s, i);
        assert forall|q: int|
            #![trigger utf16::char16(s, q)]
            utf16::decode_pos16(s, q) && q < st implies utf16::char16(s, q) is Some by {
            if q > i {
                assert(q == i + 1);
            }
        }
        lemma_bad_u16(s, st);
    } else if i < s.len() {
        assert(!(utf16::decode_pos16(s, i) && i < s.len() ==> utf16::char16(s, i) is Some));
    }
}

/// The UTF-32 walk: every unit a scalar up to the end, or up to the first
/// that is not.
proof fn lemma_bad_u32(s: Seq<u32>, i: int)
    requires
        0 <= i <= s.len(),
        forall|j: int| 0 <= j < i ==> is_scalar(#[trigger] s[j]),
    ensures
        i <= utf32::bad_from32(s, i) <= s.len(),
        utf32::bad_from32(s, i) == s.len() <==> forall|j: int| 0 <= j < s.len() ==> is_scalar(#[trigger] s[j]),
        utf32::bad_from32(s, i) < s.len() ==> !is_scalar(s[utf32::bad_from32(s, i)]) && forall|j: int|
            0 <= j < utf32::bad_from32(s, i) ==> is_scalar(#[trigger] s[j]),
    decreases s.len() - i,
{
    if i < s.len() && is_scalar(s[i]) {
        lemma_bad_u32(s, i + 1);
    }
}

/// The surrogate form `surrogate_at` finds starts no character.
proof fn lemma_surrogate_not_char(s: Seq<u8>, pos: int)
    requires
        0 <= pos,
        pos + 3 <= s.len(),
        s[pos] == 0xed,
        0xa0 <= s[pos + 1] <= 0xbf,
        0x80 <= s[pos + 2] <= 0xbf,
    ensures
        !utf::char_at(s, pos),
{
    let r = utf::rest(s, pos);
    assert(r[0] == s[pos] && r[1] == s[pos + 1] && r[2] == s[pos + 2]);
    let (c, d, e) = (r[0], r[1], r[2]);
    assert(0xd800 <= codepoint_width_3(c, d, e) <= 0xdfff) by (bit_vector)
        requires
            c == 0xed,
            0xa0 <= d <= 0xbf,
            0x80 <= e <= 0xbf,
    ;
}

/// A well-formed character ends within the bytes.
proof fn lemma_step_in_bounds(s: Seq<u8>)
    ensures
        forall|pos: int|
            #![trigger utf::step(s, pos)]
            utf::char_at(s, pos) ==> utf::step(s, pos) <= s.len(),
{
    assert forall|pos: int| #![trigger utf::step(s, pos)] utf::char_at(s, pos) implies utf::step(
        s,
        pos,
    ) <= s.len() by {
        assert(utf::rest(s, pos).len() == s.len() - pos);
    }
}

impl CodeUnit for u8 {
    const WIDTH: Width = Width::W8;
    const MAX: u32 = 0xff;

    proof fn lemma_max() {
    }

    open spec fn spec_width() -> Width {
        Width::W8
    }

    proof fn lemma_width() {
    }

    proof fn lemma_value(u: u8) {
    }

    proof fn lemma_eq_spec() {
    }

    proof fn lemma_unit_bytes() {
        broadcast use vstd::layout::layout_of_primitives;
    }

    proof fn lemma_char_local(s: Seq<u8>, i: int, t: Seq<u8>, k: int) {
        utf::lemma_char_shape(s, i);
        let n = utf::step(s, i) - i;
        let a = utf::rest(s, i);
        let b = utf::rest(t, k);
        assert forall|j: int| 0 <= j < n implies a[j] == b[j] by {
            assert(s.subrange(i, utf::step(s, i))[j] == t.subrange(k, k + n)[j]);
        }
        utf::lemma_scalar_same(a, b, n);
    }

    proof fn lemma_char_shape(s: Seq<u8>, i: int) {
        utf::lemma_char_shape(s, i);
    }

    proof fn lemma_unchecked_local(s: Seq<u8>, t: Seq<u8>, pos: int) {
    }

    proof fn lemma_unchecked_bounds(s: Seq<u8>, pos: int) {
    }

    proof fn lemma_unchecked_read(s: Seq<u8>, m: int, pos: int) {
        let p = s.subrange(0, m);
        assert(forall|j: int| 0 <= j < m ==> p[j] == s[j]);
    }

    proof fn lemma_char_some(s: Seq<u8>, pos: int) {
    }

    proof fn lemma_ascii_char(s: Seq<u8>, i: int) {
    }

    proof fn lemma_unit_ascii(u: u8) {
    }

    proof fn lemma_wide_decode(s: Seq<u8>, i: int) {
        if utf::char_at(s, i) {
            let r = utf::rest(s, i);
            utf::lemma_rest_index(s, i, 0);
            assert(r[0] >= 0x80);
        }
        if Self::spec_unchecked(s, i) is Some {
            let (a, b) = (s[i + 1], s[i + 2]);
            assert(0xd000u32 | (((a & 0x3f) as u32) << 6) | ((b & 0x3f) as u32) >= 0x80) by (bit_vector);
        }
    }

    proof fn lemma_wide_not_single(s: Seq<u8>, i: int, u: u8) {
        Self::lemma_wide_decode(s, i);
    }

    proof fn lemma_unicode_newline_prefix(s: Seq<u8>, m: int, pos: int) {
        let p = s.subrange(0, m);
        assert(forall|j: int| 0 <= j < m ==> p[j] == s[j]);
    }

    proof fn lemma_newline_in_char(s: Seq<u8>, pos: int) {
    }

    proof fn lemma_unchecked_prefix(s: Seq<u8>, m: int, q: int, n: int) {
        let p = s.subrange(0, m);
        assert(forall|j: int| 0 <= j < m ==> p[j] == s[j]);
    }

    proof fn lemma_prev_start_bounds(s: Seq<u8>, pos: int) {
    }

    proof fn lemma_prev_start_local(s: Seq<u8>, m: int, pos: int) {
        utf::lemma_prev_start8_prefix(s, m, pos);
    }

    open spec fn spec_unicode_newline_at(s: Seq<u8>, pos: int, utf: bool) -> Option<int> {
        if !utf {
            if 0 <= pos < s.len() && s[pos] == 0x85 {
                Some(1)
            } else {
                None
            }
        } else if 0 <= pos && pos + 2 <= s.len() && s[pos] == 0xc2 && s[pos + 1] == 0x85 {
            Some(2)
        } else if 0 <= pos && pos + 3 <= s.len() && s[pos] == 0xe2 && s[pos + 1] == 0x80 && (s[pos + 2]
            == 0xa8 || s[pos + 2] == 0xa9) {
            Some(3)
        } else {
            None
        }
    }

    open spec fn spec_unicode_newline_before(s: Seq<u8>, pos: int, utf: bool) -> bool {
        if !(0 <= pos <= s.len()) {
            false
        } else if !utf {
            pos >= 1 && s[pos - 1] == 0x85
        } else {
            (pos >= 2 && s[pos - 2] == 0xc2 && s[pos - 1] == 0x85) || (pos >= 3 && s[pos - 3] == 0xe2
                && s[pos - 2] == 0x80 && (s[pos - 1] == 0xa8 || s[pos - 1] == 0xa9))
        }
    }

    open spec fn spec_unchecked(s: Seq<u8>, pos: int) -> Option<(u32, int)> {
        if 0 <= pos && pos + 3 <= s.len() && s[pos] == 0xed && 0xa0 <= s[pos + 1] <= 0xbf && 0x80
            <= s[pos + 2] <= 0xbf {
            Some((utf::surrogate_value8(s, pos), 3))
        } else {
            None
        }
    }

    open spec fn spec_prev_start(s: Seq<u8>, pos: int) -> int {
        utf::prev_start8(s, pos)
    }

    open spec fn spec_bad_from(s: Seq<u8>, i: int) -> int {
        utf::bad_from8(s, i)
    }

    open spec fn spec_back_chars(s: Seq<u8>, pos: int, n: int) -> int {
        utf::back_chars_spec8(s, pos, n)
    }

    proof fn lemma_bad_from_unfold(s: Seq<u8>, i: int) {
    }

    proof fn lemma_back_chars(s: Seq<u8>, pos: int, n: int) {
        utf::lemma_back_chars8(s, if pos < s.len() {
            pos
        } else {
            s.len() as int
        }, n);
    }

    proof fn lemma_char_ends(s: Seq<u8>, i: int) {
        utf::lemma_char_shape(s, i);
        utf::lemma_rest_index(s, i, 0);
        let e = utf::step(s, i);
        reveal_with_fuel(utf::scan_back8, 5);
        let floor = if e >= 4 {
            e - 4
        } else {
            0
        };
        if s[i] < 0x80 {
            assert(e == i + 1);
            assert(utf::scan_back8(s, i, floor) == i);
        } else {
            // A lead byte above ASCII starts a character of two units or more.
            assert(e >= i + 2);
            assert(is_continuation_byte(s[e - 1]));
            assert(utf::scan_back8(s, i, floor) == i);
            if e >= i + 3 {
                assert(is_continuation_byte(s[e - 2]));
            }
            if e >= i + 4 {
                assert(is_continuation_byte(s[e - 3]));
            }
            assert(utf::scan_back8(s, e - 1, floor) == i);
        }
    }

    proof fn lemma_value_injective(a: Self, b: Self) {
    }

    open spec fn spec_value(self) -> u32 {
        self as u32
    }

    open spec fn spec_single(self) -> bool {
        self < 0x80
    }

    open spec fn spec_continuation(self) -> bool {
        is_continuation_byte(self)
    }

    open spec fn spec_char_at(s: Seq<u8>, pos: int) -> bool {
        utf::char_at(s, pos)
    }

    open spec fn spec_char(s: Seq<u8>, pos: int) -> Option<u32> {
        if utf::char_at(s, pos) {
            Some(decode_first_scalar(utf::rest(s, pos)))
        } else {
            None
        }
    }

    open spec fn spec_step(s: Seq<u8>, pos: int) -> int {
        utf::step(s, pos)
    }

    open spec fn spec_decode_pos(s: Seq<u8>, pos: int) -> bool {
        utf::decode_pos(s, pos)
    }

    open spec fn spec_encode(c: char) -> Seq<u8> {
        encode_scalar(c as u32)
    }

    fn value(self) -> u32 {
        u32::from(self)
    }

    fn is_single(self) -> bool {
        self < 0x80
    }

    fn is_continuation(self) -> bool {
        assert(self & 0xc0 == 0x80 <==> 0x80 <= self <= 0xbf) by (bit_vector);
        self & 0xc0 == 0x80
    }

    fn unicode_newline_at(s: &[u8], pos: usize, utf: bool) -> Option<usize> {
        if !utf {
            return (s.get(pos) == Some(&0x85)).then_some(1);
        }
        let rest = s.get(pos..)?;
        match (rest.first(), rest.get(1)) {
            (Some(&0xc2), Some(&0x85)) => Some(2),
            (Some(&0xe2), Some(&0x80)) => match rest.get(2) {
                Some(&(0xa8 | 0xa9)) => Some(3),
                _ => None,
            },
            _ => None,
        }
    }

    fn unicode_newline_before(s: &[u8], pos: usize, utf: bool) -> bool {
        let Some(head) = s.get(..pos) else {
            return false;
        };
        if !utf {
            return head.last() == Some(&0x85);
        }
        // The last three bytes, as `[.., a, b, c]` would bind them.
        let n = head.len();
        matches!(
            (head.get(n.wrapping_sub(3)), head.get(n.wrapping_sub(2)), head.last()),
            (_, Some(&0xc2), Some(&0x85)) | (Some(&0xe2), Some(&0x80), Some(&(0xa8 | 0xa9)))
        )
    }

    #[inline]
    fn from_value(v: u32) -> Option<u8> {
        u8::try_from(v).ok()
    }

    fn validate(s: &[u8]) -> Result<(), UtfError> {
        let r = utf::validate(s);
        proof {
            assert(s@.subrange(0, 0) =~= Seq::<u8>::empty());
            lemma_bad_u8(s@, 0);
            if let Err(e) = r {
                if utf::bad_from8(s@, 0) < s@.len() {
                    utf::lemma_first_error_unique(s@, e.offset as int, utf::bad_from8(s@, 0));
                }
            }
        }
        r.map_err(UtfError::from)
    }

    #[inline]
    fn decode(s: &[u8], pos: usize) -> Option<(Decoded, usize)> {
        proof {
            lemma_step_in_bounds(s@);
        }
        utf::decode(s, pos)
    }

    fn unchecked_char_at(s: &[u8], pos: usize) -> Option<(u32, usize)> {
        proof {
            if pos + 3 <= s@.len() && s@[pos as int] == 0xed && 0xa0 <= s@[pos + 1] <= 0xbf && 0x80
                <= s@[pos + 2] <= 0xbf {
                lemma_surrogate_not_char(s@, pos as int);
            }
        }
        utf::surrogate_at(s, pos).map(
            |c: u32| -> (r: (u32, usize))
                ensures
                    r == (c, 3usize),
                { (c, 3) },
        )
    }

    #[inline]
    fn prev_char_start(s: &[u8], pos: usize) -> Option<usize> {
        utf::prev_char_start(s, pos)
    }

    fn back_chars(s: &[u8], pos: usize, n: usize) -> usize {
        utf::back_chars(s, pos, n)
    }

    #[inline]
    fn is_char_boundary(s: &[u8], pos: usize) -> bool {
        utf::is_char_boundary(s, pos)
    }

    /// vstd's `encode_scalar`, byte for byte (`char::encode_utf8`).
    #[allow(clippy::cast_possible_truncation)]
    fn encode_utf(c: char, out: &mut Vec<u8>) {
        let v = u32::from(c);
        proof {
            vstd::utf8::char_is_scalar(c);
        }
        let ghost before = out@;
        if v < 0x80 {
            out.push((v & 0x7F) as u8);
        } else if v < 0x800 {
            out.push(0xC0 | ((v >> 6) & 0x1F) as u8);
            out.push(0x80 | (v & 0x3F) as u8);
        } else if v < 0x1_0000 {
            out.push(0xE0 | ((v >> 12) & 0x0F) as u8);
            out.push(0x80 | ((v >> 6) & 0x3F) as u8);
            out.push(0x80 | (v & 0x3F) as u8);
        } else {
            out.push(0xF0 | ((v >> 18) & 0x07) as u8);
            out.push(0x80 | ((v >> 12) & 0x3F) as u8);
            out.push(0x80 | ((v >> 6) & 0x3F) as u8);
            out.push(0x80 | (v & 0x3F) as u8);
        }
        proof {
            assert(out@ =~= before + encode_scalar(v));
        }
    }

    #[inline]
    fn as_bytes(s: &[u8]) -> Option<&[u8]> {
        Some(s)
    }
}

/// NEL, LS and PS: one unit each in the 16- and 32-bit libraries, UTF or
/// not (upstream's `is_newline` and `was_newline`).
fn is_wide_unicode_newline(v: u32) -> (r: bool)
    ensures
        r <==> (v == 0x85 || v == 0x2028 || v == 0x2029),
{
    matches!(v, 0x85 | 0x2028 | 0x2029)
}

/// RFC 2781's encoding of `c`: one unit below `0x10000`, a surrogate pair
/// from it.
pub open spec fn encode16(c: char) -> Seq<u16> {
    let v = c as u32;
    if v < 0x1_0000 {
        seq![v as u16]
    } else {
        seq![(0xd800 + ((v - 0x1_0000) / 0x400)) as u16, (0xdc00 + ((v - 0x1_0000) % 0x400)) as u16]
    }
}

impl CodeUnit for u16 {
    const WIDTH: Width = Width::W16;
    const MAX: u32 = 0xffff;

    proof fn lemma_max() {
    }

    open spec fn spec_width() -> Width {
        Width::W16
    }

    proof fn lemma_width() {
    }

    proof fn lemma_value(u: u16) {
    }

    proof fn lemma_eq_spec() {
    }

    proof fn lemma_unit_bytes() {
        broadcast use vstd::layout::layout_of_primitives;
    }

    proof fn lemma_char_local(s: Seq<u16>, i: int, t: Seq<u16>, k: int) {
        let n = utf16::step16(s, i) - i;
        assert(t[k] == s[i]) by {
            assert(t.subrange(k, k + n)[0] == s.subrange(i, utf16::step16(s, i))[0]);
        }
        if utf16::pair_at(s, i) {
            assert(t[k + 1] == s[i + 1]) by {
                assert(t.subrange(k, k + n)[1] == s.subrange(i, utf16::step16(s, i))[1]);
            }
        }
    }

    proof fn lemma_char_shape(s: Seq<u16>, i: int) {
    }

    proof fn lemma_unchecked_local(s: Seq<u16>, t: Seq<u16>, pos: int) {
    }

    proof fn lemma_unchecked_bounds(s: Seq<u16>, pos: int) {
    }

    proof fn lemma_unchecked_read(s: Seq<u16>, m: int, pos: int) {
        let p = s.subrange(0, m);
        assert(forall|j: int| 0 <= j < m ==> p[j] == s[j]);
    }

    proof fn lemma_char_some(s: Seq<u16>, pos: int) {
    }

    proof fn lemma_ascii_char(s: Seq<u16>, i: int) {
    }

    proof fn lemma_unit_ascii(u: u16) {
    }

    proof fn lemma_wide_decode(s: Seq<u16>, i: int) {
    }

    proof fn lemma_wide_not_single(s: Seq<u16>, i: int, u: u16) {
    }

    proof fn lemma_unicode_newline_prefix(s: Seq<u16>, m: int, pos: int) {
        let p = s.subrange(0, m);
        assert(forall|j: int| 0 <= j < m ==> p[j] == s[j]);
    }

    proof fn lemma_newline_in_char(s: Seq<u16>, pos: int) {
    }

    proof fn lemma_unchecked_prefix(s: Seq<u16>, m: int, q: int, n: int) {
        let p = s.subrange(0, m);
        assert(forall|j: int| 0 <= j < m ==> p[j] == s[j]);
    }

    proof fn lemma_prev_start_bounds(s: Seq<u16>, pos: int) {
    }

    proof fn lemma_prev_start_local(s: Seq<u16>, m: int, pos: int) {
    }

    open spec fn spec_unicode_newline_at(s: Seq<u16>, pos: int, utf: bool) -> Option<int> {
        if 0 <= pos < s.len() && (s[pos] == 0x85 || s[pos] == 0x2028 || s[pos] == 0x2029) {
            Some(1)
        } else {
            None
        }
    }

    open spec fn spec_unicode_newline_before(s: Seq<u16>, pos: int, utf: bool) -> bool {
        1 <= pos <= s.len() && (s[pos - 1] == 0x85 || s[pos - 1] == 0x2028 || s[pos - 1] == 0x2029)
    }

    open spec fn spec_unchecked(s: Seq<u16>, pos: int) -> Option<(u32, int)> {
        if 0 <= pos < s.len() && utf16::char16(s, pos) is None {
            Some((s[pos] as u32, 1))
        } else {
            None
        }
    }

    open spec fn spec_prev_start(s: Seq<u16>, pos: int) -> int {
        if pos >= 2 && utf16::low(s[pos - 1]) && utf16::high(s[pos - 2]) {
            pos - 2
        } else {
            pos - 1
        }
    }

    open spec fn spec_bad_from(s: Seq<u16>, i: int) -> int {
        utf16::bad_from16(s, i)
    }

    open spec fn spec_back_chars(s: Seq<u16>, pos: int, n: int) -> int {
        utf16::back_chars_spec16(s, pos, n)
    }

    proof fn lemma_bad_from_unfold(s: Seq<u16>, i: int) {
    }

    proof fn lemma_back_chars(s: Seq<u16>, pos: int, n: int) {
        utf16::lemma_back_chars16(s, if pos < s.len() {
            pos
        } else {
            s.len() as int
        }, n);
    }

    proof fn lemma_char_ends(s: Seq<u16>, i: int) {
    }

    proof fn lemma_value_injective(a: Self, b: Self) {
    }

    open spec fn spec_value(self) -> u32 {
        self as u32
    }

    open spec fn spec_single(self) -> bool {
        !(0xd800 <= self <= 0xdfff)
    }

    open spec fn spec_continuation(self) -> bool {
        utf16::low(self)
    }

    open spec fn spec_char_at(s: Seq<u16>, pos: int) -> bool {
        0 <= pos < s.len() && utf16::char16(s, pos) is Some
    }

    open spec fn spec_char(s: Seq<u16>, pos: int) -> Option<u32> {
        if 0 <= pos < s.len() {
            match utf16::char16(s, pos) {
                Some((c, _)) => Some(c),
                None => None,
            }
        } else {
            None
        }
    }

    open spec fn spec_step(s: Seq<u16>, pos: int) -> int {
        utf16::step16(s, pos)
    }

    open spec fn spec_decode_pos(s: Seq<u16>, pos: int) -> bool {
        utf16::decode_pos16(s, pos)
    }

    open spec fn spec_encode(c: char) -> Seq<u16> {
        encode16(c)
    }

    #[inline]
    fn value(self) -> u32 {
        u32::from(self)
    }

    /// Not a surrogate.
    #[inline]
    fn is_single(self) -> bool {
        !utf16::is_surrogate(self)
    }

    /// A low surrogate (upstream's `NOT_FIRSTCU`).
    #[inline]
    fn is_continuation(self) -> bool {
        utf16::is_low_surrogate(self)
    }

    fn unicode_newline_at(s: &[u16], pos: usize, _utf: bool) -> Option<usize> {
        // (`s.get(pos).is_some_and(..).then_some(1)`.)
        match s.get(pos) {
            Some(&u) => if is_wide_unicode_newline(u32::from(u)) {
                Some(1)
            } else {
                None
            },
            None => None,
        }
    }

    fn unicode_newline_before(s: &[u16], pos: usize, _utf: bool) -> bool {
        // (`pos.checked_sub(1).and_then(|p| s.get(p)).is_some_and(..)`.)
        if pos == 0 {
            return false;
        }
        match s.get(pos - 1) {
            Some(&u) => is_wide_unicode_newline(u32::from(u)),
            None => false,
        }
    }

    #[inline]
    fn from_value(v: u32) -> Option<u16> {
        u16::try_from(v).ok()
    }

    fn validate(s: &[u16]) -> Result<(), UtfError> {
        let r = utf16::validate(s);
        proof {
            utf16::lemma_start16_is_decode_pos(s@);
            lemma_bad_u16(s@, 0);
            let b = utf16::bad_from16(s@, 0);
            if let Err(e) = r {
                if b == s@.len() {
                    assert(utf16::char16(s@, e.offset as int) is Some);
                } else if e.offset < b {
                    assert(utf16::char16(s@, e.offset as int) is Some);
                } else if b < e.offset {
                    assert(utf16::char16(s@, b) is Some);
                }
            }
        }
        r
    }

    #[inline]
    fn decode(s: &[u16], pos: usize) -> Option<(Decoded, usize)> {
        utf16::decode(s, pos)
    }

    fn unchecked_char_at(s: &[u16], pos: usize) -> Option<(u32, usize)> {
        utf16::surrogate_at(s, pos).map(
            |c: u32| -> (r: (u32, usize))
                ensures
                    r == (c, 1usize),
                { (c, 1) },
        )
    }

    #[inline]
    fn prev_char_start(s: &[u16], pos: usize) -> Option<usize> {
        utf16::prev_char_start(s, pos)
    }

    fn back_chars(s: &[u16], pos: usize, n: usize) -> usize {
        utf16::back_chars(s, pos, n)
    }

    #[inline]
    fn is_char_boundary(s: &[u16], pos: usize) -> bool {
        utf16::is_char_boundary(s, pos)
    }

    /// [`encode16`] (`char::encode_utf16`).
    #[allow(clippy::cast_possible_truncation)]
    fn encode_utf(c: char, out: &mut Vec<u16>) {
        let v = u32::from(c);
        proof {
            vstd::utf8::char_is_scalar(c);
        }
        let ghost before = out@;
        if v < 0x1_0000 {
            out.push(v as u16);
        } else {
            out.push((0xd800 + (v - 0x1_0000) / 0x400) as u16);
            out.push((0xdc00 + (v - 0x1_0000) % 0x400) as u16);
        }
        proof {
            assert(out@ =~= before + encode16(c));
        }
    }
}

impl CodeUnit for u32 {
    const WIDTH: Width = Width::W32;
    const MAX: u32 = 0xffff_ffff;

    proof fn lemma_max() {
    }

    open spec fn spec_width() -> Width {
        Width::W32
    }

    proof fn lemma_width() {
    }

    proof fn lemma_value(u: u32) {
    }

    proof fn lemma_eq_spec() {
    }

    proof fn lemma_unit_bytes() {
        broadcast use vstd::layout::layout_of_primitives;
    }

    proof fn lemma_char_local(s: Seq<u32>, i: int, t: Seq<u32>, k: int) {
        assert(t[k] == s[i]) by {
            assert(t.subrange(k, k + 1)[0] == s.subrange(i, i + 1)[0]);
        }
    }

    proof fn lemma_char_shape(s: Seq<u32>, i: int) {
    }

    proof fn lemma_unchecked_local(s: Seq<u32>, t: Seq<u32>, pos: int) {
    }

    proof fn lemma_unchecked_bounds(s: Seq<u32>, pos: int) {
    }

    proof fn lemma_unchecked_read(s: Seq<u32>, m: int, pos: int) {
        let p = s.subrange(0, m);
        assert(forall|j: int| 0 <= j < m ==> p[j] == s[j]);
    }

    proof fn lemma_char_some(s: Seq<u32>, pos: int) {
    }

    proof fn lemma_ascii_char(s: Seq<u32>, i: int) {
    }

    proof fn lemma_unit_ascii(u: u32) {
    }

    proof fn lemma_wide_decode(s: Seq<u32>, i: int) {
    }

    proof fn lemma_wide_not_single(s: Seq<u32>, i: int, u: u32) {
    }

    proof fn lemma_unicode_newline_prefix(s: Seq<u32>, m: int, pos: int) {
        let p = s.subrange(0, m);
        assert(forall|j: int| 0 <= j < m ==> p[j] == s[j]);
    }

    proof fn lemma_newline_in_char(s: Seq<u32>, pos: int) {
    }

    proof fn lemma_unchecked_prefix(s: Seq<u32>, m: int, q: int, n: int) {
        let p = s.subrange(0, m);
        assert(forall|j: int| 0 <= j < m ==> p[j] == s[j]);
    }

    proof fn lemma_prev_start_bounds(s: Seq<u32>, pos: int) {
    }

    proof fn lemma_prev_start_local(s: Seq<u32>, m: int, pos: int) {
    }

    open spec fn spec_unicode_newline_at(s: Seq<u32>, pos: int, utf: bool) -> Option<int> {
        if 0 <= pos < s.len() && (s[pos] == 0x85 || s[pos] == 0x2028 || s[pos] == 0x2029) {
            Some(1)
        } else {
            None
        }
    }

    open spec fn spec_unicode_newline_before(s: Seq<u32>, pos: int, utf: bool) -> bool {
        1 <= pos <= s.len() && (s[pos - 1] == 0x85 || s[pos - 1] == 0x2028 || s[pos - 1] == 0x2029)
    }

    open spec fn spec_unchecked(s: Seq<u32>, pos: int) -> Option<(u32, int)> {
        if 0 <= pos < s.len() && !is_scalar(s[pos]) {
            Some((s[pos], 1))
        } else {
            None
        }
    }

    open spec fn spec_prev_start(s: Seq<u32>, pos: int) -> int {
        pos - 1
    }

    open spec fn spec_bad_from(s: Seq<u32>, i: int) -> int {
        utf32::bad_from32(s, i)
    }

    open spec fn spec_back_chars(s: Seq<u32>, pos: int, n: int) -> int {
        let p = if pos < s.len() {
            pos
        } else {
            s.len() as int
        };
        if p > n {
            p - n
        } else {
            0
        }
    }

    proof fn lemma_bad_from_unfold(s: Seq<u32>, i: int) {
    }

    proof fn lemma_back_chars(s: Seq<u32>, pos: int, n: int) {
    }

    proof fn lemma_char_ends(s: Seq<u32>, i: int) {
    }

    proof fn lemma_value_injective(a: Self, b: Self) {
    }

    open spec fn spec_value(self) -> u32 {
        self
    }

    open spec fn spec_single(self) -> bool {
        true
    }

    open spec fn spec_continuation(self) -> bool {
        false
    }

    open spec fn spec_char_at(s: Seq<u32>, pos: int) -> bool {
        0 <= pos < s.len() && is_scalar(s[pos])
    }

    open spec fn spec_char(s: Seq<u32>, pos: int) -> Option<u32> {
        if 0 <= pos < s.len() && is_scalar(s[pos]) {
            Some(s[pos])
        } else {
            None
        }
    }

    open spec fn spec_step(s: Seq<u32>, pos: int) -> int {
        pos + 1
    }

    open spec fn spec_decode_pos(s: Seq<u32>, pos: int) -> bool {
        0 <= pos <= s.len()
    }

    open spec fn spec_encode(c: char) -> Seq<u32> {
        seq![c as u32]
    }

    #[inline]
    fn value(self) -> u32 {
        self
    }

    /// Every unit is a whole character (or an invalid unit) by itself.
    #[inline]
    fn is_single(self) -> bool {
        true
    }

    /// No unit continues a character.
    #[inline]
    fn is_continuation(self) -> bool {
        false
    }

    fn unicode_newline_at(s: &[u32], pos: usize, _utf: bool) -> Option<usize> {
        // (`s.get(pos).is_some_and(..).then_some(1)`.)
        match s.get(pos) {
            Some(&u) => if is_wide_unicode_newline(u) {
                Some(1)
            } else {
                None
            },
            None => None,
        }
    }

    fn unicode_newline_before(s: &[u32], pos: usize, _utf: bool) -> bool {
        // (`pos.checked_sub(1).and_then(|p| s.get(p)).is_some_and(..)`.)
        if pos == 0 {
            return false;
        }
        match s.get(pos - 1) {
            Some(&u) => is_wide_unicode_newline(u),
            None => false,
        }
    }

    #[inline]
    fn from_value(v: u32) -> Option<u32> {
        Some(v)
    }

    fn validate(s: &[u32]) -> Result<(), UtfError> {
        let r = utf32::validate(s);
        proof {
            lemma_bad_u32(s@, 0);
            let b = utf32::bad_from32(s@, 0);
            if let Err(e) = r {
                if b == s@.len() {
                    assert(is_scalar(s@[e.offset as int]));
                } else if e.offset < b {
                    assert(is_scalar(s@[e.offset as int]));
                } else if b < e.offset {
                    assert(is_scalar(s@[b]));
                }
            }
        }
        r
    }

    #[inline]
    fn decode(s: &[u32], pos: usize) -> Option<(Decoded, usize)> {
        utf32::decode(s, pos)
    }

    fn unchecked_char_at(s: &[u32], pos: usize) -> Option<(u32, usize)> {
        utf32::unchecked_value_at(s, pos).map(
            |c: u32| -> (r: (u32, usize))
                ensures
                    r == (c, 1usize),
                { (c, 1) },
        )
    }

    #[inline]
    fn prev_char_start(s: &[u32], pos: usize) -> Option<usize> {
        utf32::prev_char_start(s, pos)
    }

    fn back_chars(s: &[u32], pos: usize, n: usize) -> usize {
        utf32::back_chars(s, pos, n)
    }

    #[inline]
    fn is_char_boundary(s: &[u32], pos: usize) -> bool {
        utf32::is_char_boundary(s, pos)
    }

    fn encode_utf(c: char, out: &mut Vec<u32>) {
        out.push(u32::from(c));
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    /// xorshift64: a deterministic generator for the property tests.
    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }

        fn below(&mut self, n: u32) -> u32 {
            u32::try_from(self.next() % u64::from(n)).unwrap_or(0)
        }

        fn unit(&mut self) -> u32 {
            u32::try_from(self.next() >> 32).unwrap_or(0)
        }
    }

    /// Raw unit values that are interesting at some width: continuation
    /// and lead bytes, surrogates, NEL/LS/PS, values around U+10FFFF.
    const RAW: &[u32] = &[
        0x00,
        0x41,
        0x7f,
        0x80,
        0x85,
        0xbf,
        0xc0,
        0xc2,
        0xdf,
        0xe0,
        0xed,
        0xef,
        0xf0,
        0xf4,
        0xf5,
        0xf8,
        0xfc,
        0xfe,
        0xff,
        0x2028,
        0xd7ff,
        0xd800,
        0xdbff,
        0xdc00,
        0xdfff,
        0xe000,
        0xffff,
        0x10ffff,
        0x110000,
        0xffff_ffff,
    ];

    /// A random sequence of up to `max` units, mixing encoded characters
    /// with raw units (truncated pairs and lone surrogates included).
    fn random_units<U: CodeUnit>(rng: &mut Rng, max: u32) -> Vec<U> {
        let len = rng.below(max + 1);
        let mut out = Vec::new();
        while out.len() < len as usize {
            match rng.below(4) {
                0 => {
                    let c = char::from_u32(rng.below(0x11_0000)).unwrap_or('\u{fffd}');
                    U::encode_utf(c, &mut out);
                }
                1 => {
                    let c = char::from_u32(rng.below(0x800)).unwrap_or('a');
                    U::encode_utf(c, &mut out);
                }
                2 => {
                    let raw = RAW
                        .get(rng.below(u32::try_from(RAW.len()).unwrap_or(1)) as usize)
                        .copied()
                        .unwrap_or(0);
                    out.extend(U::from_value(raw));
                }
                _ => out.extend(U::from_value(rng.unit() & U::MAX)),
            }
        }
        out
    }

    /// The decode positions of `s`, forward from 0.
    fn forward<U: CodeUnit>(s: &[U]) -> Vec<usize> {
        let mut pos = vec![0];
        let mut p = 0;
        while let Some((_, len)) = U::decode(s, p) {
            assert!(len >= 1 && p + len <= s.len(), "{s:x?} at {p}");
            p += len;
            pos.push(p);
        }
        pos
    }

    /// The positions reached stepping backward from the end.
    fn backward<U: CodeUnit>(s: &[U]) -> Vec<usize> {
        let mut pos = vec![s.len()];
        let mut p = s.len();
        while let Some(q) = U::prev_char_start(s, p) {
            assert!(q < p, "{s:x?} at {p}");
            p = q;
            pos.push(p);
        }
        pos.reverse();
        pos
    }

    fn properties<U: CodeUnit>(seed: u64) {
        let mut rng = Rng(seed);
        for _ in 0..20_000 {
            let s = random_units::<U>(&mut rng, 12);
            let fwd = forward(&s);
            // Forward decoding and backward stepping visit the same
            // positions, and backward stepping ends at 0.
            assert_eq!(fwd, backward(&s), "{s:x?}");
            // Validation agrees with decoding: the error offset is the
            // first position that decodes as Invalid.
            let first_invalid = fwd
                .iter()
                .copied()
                .find(|&p| matches!(U::decode(&s, p), Some((Decoded::Invalid, _))));
            assert_eq!(
                U::validate(&s).err().map(|e| e.offset),
                first_invalid,
                "{s:x?}"
            );
            // Every boundary is a decode position (an invalid continuation
            // unit is a decode position too, but not a boundary); decoding
            // anywhere (mid-character and past the end included) stays in
            // bounds.
            for p in 0..s.len() + 3 {
                if U::is_char_boundary(&s, p) {
                    assert!(fwd.contains(&p), "{s:x?} at {p}");
                }
                if let Some((_, len)) = U::decode(&s, p) {
                    assert!(len >= 1 && p + len <= s.len());
                }
                if let Some((_, len)) = U::unchecked_char_at(&s, p) {
                    assert!(matches!(U::decode(&s, p), Some((Decoded::Invalid, _))));
                    assert!(p + len <= s.len());
                }
                let n = rng.below(5) as usize;
                assert!(U::back_chars(&s, p, n) <= p.min(s.len()));
                assert_eq!(U::back_chars(&s, p, usize::MAX), 0);
            }
            // On valid text back_chars is repeated prev_char_start.
            if U::validate(&s).is_ok() {
                for (i, &p) in fwd.iter().enumerate() {
                    for n in 0..=i {
                        assert_eq!(fwd.get(i - n), Some(&U::back_chars(&s, p, n)));
                    }
                }
            }
        }
    }

    #[test]
    fn forward_backward_and_validation_agree_u8() {
        properties::<u8>(0x9e37_79b9_7f4a_7c15);
    }

    #[test]
    fn forward_backward_and_validation_agree_u16() {
        properties::<u16>(0xd1b5_4a32_d192_ed03);
    }

    #[test]
    fn forward_backward_and_validation_agree_u32() {
        properties::<u32>(0x8cb9_2ba7_2f3d_8dd7);
    }

    /// `encode_utf` writes what `char::encode_utf8` and `encode_utf16`
    /// write, for every character.
    #[test]
    fn encode_utf_is_std() {
        for c in (0..=0x10_ffff).filter_map(char::from_u32) {
            let (mut b, mut w) = (Vec::new(), Vec::new());
            u8::encode_utf(c, &mut b);
            u16::encode_utf(c, &mut w);
            let (mut b4, mut w2) = ([0; 4], [0; 2]);
            assert_eq!(b, c.encode_utf8(&mut b4).as_bytes(), "{c:?}");
            assert_eq!(w, c.encode_utf16(&mut w2), "{c:?}");
        }
    }

    fn round_trip<U: CodeUnit>() {
        let mut buf = Vec::new();
        for c in (0..=0x10_ffff).filter_map(char::from_u32) {
            buf.clear();
            U::encode_utf(c, &mut buf);
            assert_eq!(U::validate(&buf), Ok(()), "{c:?}");
            assert_eq!(U::decode(&buf, 0), Some((Decoded::Char(c), buf.len())));
            assert_eq!(U::prev_char_start(&buf, buf.len()), Some(0));
        }
    }

    #[test]
    fn encode_then_decode_is_identity_u8() {
        round_trip::<u8>();
    }

    #[test]
    fn encode_then_decode_is_identity_u16() {
        round_trip::<u16>();
    }

    #[test]
    fn encode_then_decode_is_identity_u32() {
        round_trip::<u32>();
    }

    #[test]
    fn find_unit_and_from_value() {
        assert_eq!(u8::find_unit(b"abcb", b'b'), Some(1));
        assert_eq!(u8::find_unit(b"abc", b'z'), None);
        assert_eq!(u16::find_unit(&[1, 0xd800, 2], 0xd800), Some(1));
        assert_eq!(u32::find_unit(&[], 0), None);
        assert_eq!(u8::from_value(0xff), Some(0xff));
        assert_eq!(u8::from_value(0x100), None);
        assert_eq!(u16::from_value(0xffff), Some(0xffff));
        assert_eq!(u16::from_value(0x1_0000), None);
        assert_eq!(u32::from_value(u32::MAX), Some(u32::MAX));
    }

    #[test]
    fn u8_width_and_max() {
        assert_eq!(<u8 as CodeUnit>::WIDTH, Width::W8);
        assert_eq!(<u8 as CodeUnit>::MAX, 0xff);
        assert_eq!(<u16 as CodeUnit>::WIDTH, Width::W16);
        assert_eq!(<u16 as CodeUnit>::MAX, 0xffff);
        assert_eq!(<u32 as CodeUnit>::WIDTH, Width::W32);
        assert_eq!(<u32 as CodeUnit>::MAX, 0xffff_ffff);
    }

    // Only the 8-bit library sees its units as bytes: the default `None`
    // also meets the contract, so this is what catches a lost override
    // (the byte scans, the borrowed pattern and the linear engine would go
    // quietly to their generic paths).
    #[test]
    fn only_u8_is_bytes() {
        assert_eq!(<u8 as CodeUnit>::as_bytes(b"ab"), Some(&b"ab"[..]));
        assert_eq!(<u8 as CodeUnit>::as_bytes(b""), Some(&b""[..]));
        assert_eq!(<u16 as CodeUnit>::as_bytes(&[0x61]), None);
        assert_eq!(<u32 as CodeUnit>::as_bytes(&[0x61]), None);
    }
}
