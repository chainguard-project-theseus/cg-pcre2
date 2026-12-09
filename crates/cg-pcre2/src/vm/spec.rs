//! The VM's functional spec (verus/theorems/VS1.md, VS2.md): what the
//! steps read of the subject, as spec functions of the window they see,
//! and the locality of each read.
//!
//! A query is a spec function of the window (`Machine::input.subject`:
//! the subject cut at the attempt's end, or at a scanned group's end) and
//! a position. The exec helpers that answer a query ensure they return its
//! value and record its reach in the inspected range. A locality lemma says
//! a query gives the same answer in the window cut at a later end `f`, the
//! first fragment's end under `MATCH_INVALID_UTF`, as long as its reach is
//! before `f`. That is the step from which LZ1's premise S-lz1-1 follows,
//! once the steps themselves are specified.

#[cfg(verus_keep_ghost)]
use super::exec::CodeUnit;
#[cfg(verus_keep_ghost)]
use super::prog::{
    Anchor, Bsr, Condition, Inst, LookKind, Newline, Program, PropKind, RepeatMode, Verb,
};
#[cfg(verus_keep_ghost)]
use super::stack::Undo;
#[cfg(verus_keep_ghost)]
use super::stack::{Frame, GroupKind};
#[cfg(verus_keep_ghost)]
use super::verify::class_member;
#[cfg(verus_keep_ghost)]
use crate::tables::{CTYPE_WORD, CTYPES_OFFSET, LCC_OFFSET, Tables};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::Width;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::units::{first_bad, lemma_valid_char_at};

verus! {

/// An exec answer `(value, length)` with its length as an `int`.
pub(crate) open spec fn opt_len(x: Option<(u32, usize)>) -> Option<(u32, int)> {
    match x {
        Some((v, n)) => Some((v, n as int)),
        None => None,
    }
}

/// An exec length with its value as an `int`.
pub(crate) open spec fn opt_int(x: Option<usize>) -> Option<int> {
    match x {
        Some(n) => Some(n as int),
        None => None,
    }
}

/// What `Machine::newline_at` answers at `pos` of the window `s` under
/// the program's convention `nl`: the newline's length, or nothing.
#[verifier::opaque]
pub(crate) open spec fn newline_at_spec<U: CodeUnit>(s: Seq<U>, nl: Newline, utf: bool, pos: int) -> Option<
    int,
> {
    if !(0 <= pos < s.len()) {
        None
    } else {
        let c = s[pos].spec_value();
        let lf_next = pos + 1 < s.len() && s[pos + 1].spec_value() == 0x0a;
        match nl {
            Newline::Lf => if c == 0x0a {
                Some(1)
            } else {
                None
            },
            Newline::Cr => if c == 0x0d {
                Some(1)
            } else {
                None
            },
            Newline::Nul => if c == 0 {
                Some(1)
            } else {
                None
            },
            Newline::CrLf => if c == 0x0d && lf_next {
                Some(2)
            } else {
                None
            },
            Newline::AnyCrLf | Newline::Any => if c == 0x0a {
                Some(1)
            } else if c == 0x0d {
                Some(
                    if lf_next {
                        2
                    } else {
                        1
                    },
                )
            } else if (c == 0x0b || c == 0x0c) && nl == Newline::Any {
                Some(1)
            } else if nl == Newline::Any {
                U::spec_unicode_newline_at(s, pos, utf)
            } else {
                None
            },
        }
    }
}

/// What `unicode::decode` reads at `pos` in UTF mode: the well-formed
/// character there and its length, or what upstream reads in an unchecked
/// subject (`CodeUnit::unchecked_char_at`), or nothing.
pub(crate) open spec fn decode_spec<U: CodeUnit>(s: Seq<U>, pos: int) -> Option<(u32, int)> {
    if !(0 <= pos < s.len()) {
        None
    } else if U::spec_char_at(s, pos) {
        match U::spec_char(s, pos) {
            Some(c) => Some((c, U::spec_step(s, pos) - pos)),
            None => None,
        }
    } else {
        U::spec_unchecked(s, pos)
    }
}

/// What `Machine::char_at` answers at `pos` of the window `s`: the unit
/// outside UTF mode or when it is a whole character, else
/// [`decode_spec`]; nothing at or past the end.
#[verifier::opaque]
pub(crate) open spec fn char_at_spec<U: CodeUnit>(s: Seq<U>, utf: bool, pos: int) -> Option<(u32, int)> {
    if !(0 <= pos < s.len()) {
        None
    } else if !utf || s[pos].spec_single() {
        Some((s[pos].spec_value(), 1))
    } else {
        decode_spec(s, pos)
    }
}

/// A character below 128 that [`char_at_spec`] reads at `pos` is the unit
/// there, alone: a unit that is not a character by itself decodes, checked
/// or not, to one above 127 (`CodeUnit::lemma_wide_decode`).
pub(crate) proof fn lemma_ascii_read<U: CodeUnit>(s: Seq<U>, utf: bool, pos: int, c: u32, n: int)
    requires
        char_at_spec(s, utf, pos) == Some((c, n)),
        c < 0x80,
    ensures
        0 <= pos < s.len(),
        n == 1,
        s[pos].spec_value() == c,
{
    reveal(char_at_spec);
    if utf && !s[pos].spec_single() {
        U::lemma_wide_decode(s, pos);
    }
}

/// What `unicode::decode_before` reads before `pos` of `t` (the window
/// from the floor on): the character that ends at `pos`, found from
/// `CodeUnit::prev_char_start`, or the unchecked form that ends there.
pub(crate) open spec fn decode_before_spec<U: CodeUnit>(t: Seq<U>, pos: int) -> Option<(u32, int)> {
    if pos <= 0 || pos > t.len() {
        None
    } else {
        let start = U::spec_prev_start(t, pos);
        let back: int = if U::WIDTH == Width::W8 {
            3
        } else {
            1
        };
        if U::spec_char_at(t, start) && U::spec_step(t, start) == pos && U::spec_char(t, start) is Some {
            match U::spec_char(t, start) {
                Some(c) => Some((c, pos - start)),
                None => None,
            }
        } else if pos >= back {
            match U::spec_unchecked(t, pos - back) {
                Some((c, n)) => if n == back {
                    Some((c, n))
                } else {
                    None
                },
                None => None,
            }
        } else {
            None
        }
    }
}

/// What `unicode::split_char` finds at `pos` of `t`, trying the
/// character start `k` units back, then further back up to three: a
/// character ([`decode_spec`]: well-formed, or what upstream reads
/// unchecked) that starts before `pos` and ends after it, with its value,
/// `k` and its length. Only `\C` leaves a match inside a character.
pub(crate) open spec fn split_char_spec<U: CodeUnit>(t: Seq<U>, pos: int, k: int) -> Option<(u32, int, int)>
    decreases 4 - k,
{
    if k < 1 || k > 3 || k > pos || pos >= t.len() {
        None
    } else {
        match decode_spec(t, pos - k) {
            Some((c, n)) => if n > k {
                Some((c, k, n))
            } else {
                split_char_spec(t, pos, k + 1)
            },
            None => split_char_spec(t, pos, k + 1),
        }
    }
}

/// What `Machine::split_unit` reads at `pos` of the window `s` with floor
/// `floor`: in UTF mode, where `pos` is inside a character that starts
/// after the floor ([`split_char_spec`]), the unit at `pos` as its value.
#[verifier::opaque]
pub(crate) open spec fn split_unit_spec<U: CodeUnit>(s: Seq<U>, floor: int, utf: bool, pos: int) -> Option<u32> {
    if utf && 0 <= floor < pos < s.len() && split_char_spec(s.subrange(floor, s.len() as int), pos - floor, 1) is Some {
        Some(s[pos].spec_value())
    } else {
        None
    }
}

/// What `Machine::char_before` answers at `pos` of the window `s` with
/// floor `floor` (when it does not refuse: `pos - 1` is inside the
/// window).
#[verifier::opaque]
pub(crate) open spec fn char_before_spec<U: CodeUnit>(s: Seq<U>, floor: int, utf: bool, pos: int) -> Option<
    (u32, int),
> {
    if pos <= floor {
        None
    } else if !utf || s[pos - 1].spec_single() {
        Some((s[pos - 1].spec_value(), 1))
    } else {
        decode_before_spec(s.subrange(floor, s.len() as int), pos - floor)
    }
}

/// What `Machine::boundary_char_before` answers at `pos` of the window `s`
/// with floor `floor`, the character before `pos` that `\b` reads:
/// [`char_before_spec`]'s, which ends at `pos`, or else, in UTF mode, the
/// character `pos` is inside (well-formed, or what upstream reads
/// unchecked), which only `\C` leaves a match at ([`split_char_spec`] of
/// the window from the floor on), `pos` minus its start long.
#[verifier::opaque]
pub(crate) open spec fn boundary_char_before_spec<U: CodeUnit>(s: Seq<U>, floor: int, utf: bool, pos: int) -> Option<
    (u32, int),
> {
    match char_before_spec(s, floor, utf, pos) {
        Some(x) => Some(x),
        None => if utf && 0 <= floor < pos {
            match split_char_spec(s.subrange(floor, s.len() as int), pos - floor, 1) {
                Some((c, k, _)) => Some((c, k)),
                None => None,
            }
        } else {
            None
        },
    }
}

/// `char_at`'s answer at `pos` is local: in a valid stretch
/// `[floor, f)` of the window `w`, the window cut at `f` answers the same,
/// and the character read ends inside the stretch.
pub(crate) proof fn lemma_char_at_local<U: CodeUnit>(w: Seq<U>, floor: int, f: int, utf: bool, pos: int)
    requires
        0 <= floor <= pos < f <= w.len(),
        first_bad(w.subrange(floor, f)) == f - floor,
    ensures
        char_at_spec(w.subrange(0, f), utf, pos) == char_at_spec(w, utf, pos),
        char_at_spec(w, utf, pos) matches Some((_, n)) ==> pos + n <= f,
{
    reveal(char_at_spec);
    let c = w.subrange(0, f);
    assert(c[pos] == w[pos]);
    if utf && !w[pos].spec_single() {
        if w[pos].spec_continuation() {
            // No character starts at a continuation unit, in either.
            if U::spec_char_at(w, pos) {
                U::lemma_char_shape(w, pos);
            }
            if U::spec_char_at(c, pos) {
                U::lemma_char_shape(c, pos);
            }
            U::lemma_unchecked_local(w, c, pos);
            U::lemma_unchecked_bounds(c, pos);
        } else {
            lemma_valid_char_at(w, floor, f, pos);
            U::lemma_char_shape(w, pos);
            let st = U::spec_step(w, pos);
            assert(c.subrange(pos, pos + (st - pos)) =~= w.subrange(pos, st));
            U::lemma_char_local(w, pos, c, pos);
        }
    }
}

/// [`split_char_spec`] is local: in a valid stretch `[0, f)` of `t`, the
/// character a position before `f` is inside ends by `f`, so `t` cut at
/// `f` finds the same.
pub(crate) proof fn lemma_split_char_local<U: CodeUnit>(t: Seq<U>, f: int, pos: int, k: int)
    requires
        0 <= pos < f <= t.len(),
        first_bad(t.subrange(0, f)) == f,
    ensures
        split_char_spec(t.subrange(0, f), pos, k) == split_char_spec(t, pos, k),
    decreases 4 - k,
{
    let c = t.subrange(0, f);
    if 1 <= k <= 3 && k <= pos {
        let q = pos - k;
        assert(c[q] == t[q]);
        if t[q].spec_continuation() {
            // No character starts at a continuation unit, in either, and
            // what is read unchecked there is that unit's.
            if U::spec_char_at(t, q) {
                U::lemma_char_shape(t, q);
            }
            if U::spec_char_at(c, q) {
                U::lemma_char_shape(c, q);
            }
            U::lemma_unchecked_local(t, c, q);
        } else {
            lemma_valid_char_at(t, 0, f, q);
            U::lemma_char_shape(t, q);
            let st = U::spec_step(t, q);
            assert(c.subrange(q, q + (st - q)) =~= t.subrange(q, st));
            U::lemma_char_local(t, q, c, q);
        }
        lemma_split_char_local(t, f, pos, k + 1);
    }
}

/// `char_before`'s answer at `pos` is local: it reads only units before
/// `pos`, and one at `pos` (a low surrogate after a lone high one), so the
/// window cut at any `f` past `pos` answers the same.
pub(crate) proof fn lemma_char_before_local<U: CodeUnit>(w: Seq<U>, floor: int, f: int, utf: bool, pos: int)
    requires
        0 <= floor < pos < f <= w.len(),
    ensures
        char_before_spec(w.subrange(0, f), floor, utf, pos) == char_before_spec(w, floor, utf, pos),
{
    reveal(char_before_spec);
    let c = w.subrange(0, f);
    assert(c[pos - 1] == w[pos - 1]);
    let tw = w.subrange(floor, w.len() as int);
    let tc = c.subrange(floor, c.len() as int);
    let p = pos - floor;
    assert(tc =~= tw.subrange(0, f - floor));
    U::lemma_prev_start_local(tw, f - floor, p);
    let start = U::spec_prev_start(tw, p);
    U::lemma_prev_start_bounds(tw, p);
    if U::spec_char_at(tw, start) && U::spec_step(tw, start) == p {
        U::lemma_char_shape(tw, start);
        assert(tc.subrange(start, start + (p - start)) =~= tw.subrange(start, p));
        U::lemma_char_local(tw, start, tc, start);
    }
    if U::spec_char_at(tc, start) && U::spec_step(tc, start) == p {
        U::lemma_char_shape(tc, start);
        assert(tw.subrange(start, start + (p - start)) =~= tc.subrange(start, p));
        U::lemma_char_local(tc, start, tw, start);
    }
    let back: int = if U::WIDTH == Width::W8 {
        3
    } else {
        1
    };
    if p >= back {
        U::lemma_unchecked_prefix(tw, f - floor, p - back, back);
    }
}

/// `newline_at`'s answer at `pos` is local in UTF mode: in a valid stretch
/// `[floor, f)` that ends where no character starts (or at the window's
/// end), the window cut at `f` answers the same. A CR before `f` sees no
/// LF at `f`, which would be a character; a NEL, LS or PS lies inside the
/// character at `pos`, which ends by `f`.
pub(crate) proof fn lemma_newline_at_local<U: CodeUnit>(w: Seq<U>, floor: int, f: int, nl: Newline, pos: int)
    requires
        0 <= floor <= pos < f <= w.len(),
        first_bad(w.subrange(floor, f)) == f - floor,
        f == w.len() || !U::spec_char_at(w, f),
    ensures
        newline_at_spec(w.subrange(0, f), nl, true, pos) == newline_at_spec(w, nl, true, pos),
{
    reveal(newline_at_spec);
    let c = w.subrange(0, f);
    assert forall|j: int| 0 <= j < f implies c[j] == w[j] by {}
    if pos + 1 == f && f < w.len() && w[f].spec_value() == 0x0a {
        U::lemma_ascii_char(w, f);
    }
    if U::spec_unicode_newline_at(w, pos, true) is Some {
        U::lemma_newline_in_char(w, pos);
        lemma_valid_char_at(w, floor, f, pos);
    }
    U::lemma_unicode_newline_prefix(w, f, pos);
}

/// The unit at `j` of `s`, or 0 outside it (`exec::unit_or_zero`).
pub(crate) open spec fn unit_or_zero_spec<U: CodeUnit>(s: Seq<U>, j: int) -> u32 {
    if 0 <= j < s.len() {
        s[j].spec_value()
    } else {
        0
    }
}

/// Where `exec::back_char` stops stepping back from `pos`, never below
/// `floor`: over every continuation unit in UTF-8, one in UTF-16, none in
/// UTF-32.
pub(crate) open spec fn back_char_spec<U: CodeUnit>(s: Seq<U>, pos: int, floor: int) -> int
    decreases pos - floor,
{
    if pos > floor && 0 <= pos < s.len() && s[pos].spec_continuation() {
        if U::WIDTH == Width::W8 {
            back_char_spec(s, pos - 1, floor)
        } else if U::WIDTH == Width::W16 {
            pos - 1
        } else {
            pos
        }
    } else {
        pos
    }
}

/// A UTF-8 lead unit's length and the mask of its value bits, as
/// `exec::unchecked_char` reads them (2 to 6 units).
pub(crate) open spec fn lead8_spec(c: u32) -> (int, u32) {
    if c <= 0xdf {
        (2, 0x1f)
    } else if c <= 0xef {
        (3, 0x0f)
    } else if c <= 0xf7 {
        (4, 0x07)
    } else if c <= 0xfb {
        (5, 0x03)
    } else {
        (6, 0x01)
    }
}

/// `v` with the low six bits of the units at `i + k` up to `i + len`
/// appended (`exec::unchecked_char`'s loop).
pub(crate) open spec fn fold8_spec<U: CodeUnit>(s: Seq<U>, i: int, v: u32, k: int, len: int) -> u32
    decreases len - k,
{
    if k < len {
        fold8_spec(s, i, (v << 6u32) | (unit_or_zero_spec(s, i + k) & 0x3f), k + 1, len)
    } else {
        v
    }
}

/// The character upstream's `GETCHAR` reads at `i` in UTF mode, unchecked
/// (`exec::unchecked_char`): units past the end read as 0.
pub(crate) open spec fn unchecked_char_spec<U: CodeUnit>(s: Seq<U>, i: int) -> u32 {
    let c = unit_or_zero_spec(s, i);
    if U::WIDTH == Width::W8 && c >= 0xc0 {
        fold8_spec(s, i, c & lead8_spec(c).1, 1, lead8_spec(c).0)
    } else if U::WIDTH == Width::W16 && c & 0xfc00 == 0xd800 {
        ((((c & 0x3ff) << 10u32) | (unit_or_zero_spec(s, i + 1) & 0x3ff)) + 0x10000) as u32
    } else {
        c
    }
}

/// The link from upstream's unchecked `GETCHAR` to the independent UTF-8
/// definitions (VS2): at a well-formed character starting at `i` (vstd's
/// `valid_first_scalar`), [`unchecked_char_spec`] reads vstd's
/// `decode_first_scalar`, and stepping back from its last unit
/// ([`back_char_spec`], `spec_prev_start`) finds `i`. On invalid input
/// the two specs are restatements of the code: there is no independent
/// definition of what upstream reads there (VS2.md).
pub(crate) proof fn lemma_getchar_valid8(s: Seq<u8>, i: int)
    requires
        u8::spec_char_at(s, i),
    ensures
        u8::spec_char(s, i) == Some(unchecked_char_spec(s, i)),
        back_char_spec(s, u8::spec_step(s, i) - 1, 0) == i,
        u8::spec_prev_start(s, u8::spec_step(s, i)) == i,
{
    u8::lemma_width();
    let r = s.subrange(i, s.len() as int);
    assert(r[0] == s[i]);
    let b0 = s[i];
    let c = b0 as u32;
    reveal_with_fuel(fold8_spec, 5);
    reveal_with_fuel(back_char_spec, 5);
    reveal_with_fuel(cg_pcre2_syntax::utf::scan_back8, 5);
    if b0 <= 0x7f {
        assert(c < 0xc0);
        assert(((b0 & 0x7f) as u32) == c) by (bit_vector)
            requires
                c == b0 as u32,
                b0 <= 0x7f,
        ;
    } else if b0 <= 0xdf {
        assert(r[1] == s[i + 1]);
        let b1 = s[i + 1];
        assert(((c & 0x1fu32) << 6u32) | ((b1 as u32) & 0x3fu32) == (((b0 & 0x1f) as u32) << 6u32) | ((b1 & 0x3f) as u32)) by (bit_vector)
            requires
                c == b0 as u32,
        ;
        assert(c >= 0xc0 && c <= 0xdf);
    } else if b0 <= 0xef {
        assert(r[1] == s[i + 1] && r[2] == s[i + 2]);
        let b1 = s[i + 1];
        let b2 = s[i + 2];
        assert(((((c & 0x0fu32) << 6u32) | ((b1 as u32) & 0x3fu32)) << 6u32) | ((b2 as u32) & 0x3fu32) == ((
            (b0 & 0x0f) as u32) << 12u32) | (((b1 & 0x3f) as u32) << 6u32) | ((b2 & 0x3f) as u32)) by (bit_vector)
            requires
                c == b0 as u32,
        ;
    } else {
        assert(r[1] == s[i + 1] && r[2] == s[i + 2] && r[3] == s[i + 3]);
        let b1 = s[i + 1];
        let b2 = s[i + 2];
        let b3 = s[i + 3];
        assert(((((((c & 0x07u32) << 6u32) | ((b1 as u32) & 0x3fu32)) << 6u32) | ((b2 as u32) & 0x3fu32)) << 6u32) | ((
            b3 as u32) & 0x3fu32) == (((b0 & 0x07) as u32) << 18u32) | (((b1 & 0x3f) as u32) << 12u32) | (((b2
            & 0x3f) as u32) << 6u32) | ((b3 & 0x3f) as u32)) by (bit_vector)
            requires
                c == b0 as u32,
        ;
    }
}

/// [`lemma_getchar_valid8`] for UTF-16 (RFC 2781): at a unit that is not a
/// surrogate or at a surrogate pair, the unchecked read is the character,
/// and stepping back from its last unit finds its start.
pub(crate) proof fn lemma_getchar_valid16(s: Seq<u16>, i: int)
    requires
        u16::spec_char_at(s, i),
    ensures
        u16::spec_char(s, i) == Some(unchecked_char_spec(s, i)),
        back_char_spec(s, u16::spec_step(s, i) - 1, 0) == i,
        u16::spec_prev_start(s, u16::spec_step(s, i)) == i,
{
    u16::lemma_width();
    let u = s[i];
    let c = u as u32;
    if cg_pcre2_syntax::utf16::pair_at(s, i) {
        let d = s[i + 1] as u32;
        assert(((((c & 0x3ffu32) << 10u32) | (d & 0x3ffu32)) + 0x10000) as u32 == (0x1_0000 + (c - 0xd800) * 0x400 + (d
            - 0xdc00)) as u32) by (bit_vector)
            requires
                0xd800 <= c <= 0xdbff,
                0xdc00 <= d <= 0xdfff,
        ;
        assert(c & 0xfc00u32 == 0xd800u32) by (bit_vector)
            requires
                0xd800 <= c <= 0xdbff,
        ;
    } else {
        assert(c & 0xfc00u32 != 0xd800u32) by (bit_vector)
            requires
                !(0xd800 <= c <= 0xdfff),
                c <= 0xffff,
        ;
    }
}

/// [`lemma_getchar_valid8`] for UTF-32: a scalar value is read as itself,
/// and its start is one unit back from its end.
pub(crate) proof fn lemma_getchar_valid32(s: Seq<u32>, i: int)
    requires
        u32::spec_char_at(s, i),
    ensures
        u32::spec_char(s, i) == Some(unchecked_char_spec(s, i)),
        back_char_spec(s, u32::spec_step(s, i) - 1, 0) == i,
        u32::spec_prev_start(s, u32::spec_step(s, i)) == i,
{
    u32::lemma_width();
}

/// What `exec::was_newline` answers: a newline under `nl` ends just
/// before `pos` of `s`. For `ANY` and `ANYCRLF` in UTF mode, the character
/// read is the one upstream's `GETCHAR` reads, unchecked, from the start
/// `back_char` steps back to, so it may take units at and after `pos`.
#[verifier::opaque]
pub(crate) open spec fn was_newline_spec<U: CodeUnit>(s: Seq<U>, pos: int, nl: Newline, utf: bool) -> bool {
    if !(1 <= pos <= s.len()) {
        false
    } else {
        let c = s[pos - 1].spec_value();
        match nl {
            Newline::Lf => c == 0x0a,
            Newline::Cr => c == 0x0d,
            Newline::Nul => c == 0,
            Newline::CrLf => c == 0x0a && pos >= 2 && s[pos - 2].spec_value() == 0x0d,
            Newline::AnyCrLf => if utf {
                let v = unchecked_char_spec(s, back_char_spec(s, pos - 1, 0));
                v == 0x0a || v == 0x0d
            } else {
                c == 0x0a || c == 0x0d
            },
            Newline::Any => if utf {
                let v = unchecked_char_spec(s, back_char_spec(s, pos - 1, 0));
                v == 0x0a || v == 0x0d || v == 0x0b || v == 0x0c || v == 0x85 || v == 0x2028 || v
                    == 0x2029
            } else {
                (0x0a <= c <= 0x0d) || U::spec_unicode_newline_before(s, pos, utf)
            },
        }
    }
}

/// What a literal compare answers at `pos` of the window `s`: all of
/// `lit` is there.
#[verifier::opaque]
pub(crate) open spec fn literal_spec<U>(s: Seq<U>, pos: int, lit: Seq<U>) -> bool {
    0 <= pos && pos + lit.len() <= s.len() && s.subrange(pos, pos + lit.len()) == lit
}

/// A literal compare is local: one that holds in the window cut at `f`
/// holds in the window, and one that ends by `f` holds in both or
/// neither. So a compare that fails, whatever it read, fails on every cut
/// too.
pub(crate) proof fn lemma_literal_local<U>(w: Seq<U>, f: int, pos: int, lit: Seq<U>)
    requires
        0 <= f <= w.len(),
    ensures
        literal_spec(w.subrange(0, f), pos, lit) ==> literal_spec(w, pos, lit),
        pos + lit.len() <= f ==> literal_spec(w.subrange(0, f), pos, lit) == literal_spec(w, pos, lit),
{
    reveal(literal_spec);
    if 0 <= pos && pos + lit.len() <= f {
        assert(w.subrange(0, f).subrange(pos, pos + lit.len()) =~= w.subrange(pos, pos + lit.len()));
    }
}

/// Group `g`'s span in the capture slots, if both its slots are set.
pub(crate) open spec fn group_span_spec(slots: Seq<Option<usize>>, g: int) -> Option<(usize, usize)> {
    if 0 <= 2 * g && 2 * g + 1 < slots.len() {
        match (slots[2 * g], slots[2 * g + 1]) {
            (Some(s), Some(e)) => Some((s, e)),
            _ => None,
        }
    } else {
        None
    }
}

/// What a case-sensitive backreference to group `g` answers at `pos` of
/// the window `s`, with the whole subject `whole` and the capture slots
/// `slots`: an unset group matches only under `PCRE2_MATCH_UNSET_BACKREF`
/// (`unset_ok`), and a set one when its text, from the whole subject, is
/// there as a literal.
pub(crate) open spec fn backref_spec<U>(
    s: Seq<U>,
    whole: Seq<U>,
    slots: Seq<Option<usize>>,
    g: int,
    pos: int,
    unset_ok: bool,
) -> bool {
    match group_span_spec(slots, g) {
        None => unset_ok,
        Some((b, e)) => b <= e <= whole.len() && literal_spec(s, pos, whole.subrange(b as int, e as int)),
    }
}

/// A case-sensitive backreference is local as a literal compare is: one
/// that holds in the window cut at `f` holds in the window, and one whose
/// text ends by `f` holds in both or neither. This is SW3's first
/// unrecorded read made harmless: the compare reads all of its text and
/// records nothing when it fails, but a failure in the window is a failure
/// in every cut.
pub(crate) proof fn lemma_backref_local<U>(
    w: Seq<U>,
    f: int,
    whole: Seq<U>,
    slots: Seq<Option<usize>>,
    g: int,
    pos: int,
    unset_ok: bool,
)
    requires
        0 <= f <= w.len(),
    ensures
        backref_spec(w.subrange(0, f), whole, slots, g, pos, unset_ok) ==> backref_spec(
            w,
            whole,
            slots,
            g,
            pos,
            unset_ok,
        ),
        (match group_span_spec(slots, g) {
            None => true,
            Some((b, e)) => pos + (e - b) <= f,
        }) ==> backref_spec(w.subrange(0, f), whole, slots, g, pos, unset_ok) == backref_spec(
            w,
            whole,
            slots,
            g,
            pos,
            unset_ok,
        ),
{
    if let Some((b, e)) = group_span_spec(slots, g) {
        if b <= e <= whole.len() {
            lemma_literal_local(w, f, pos, whole.subrange(b as int, e as int));
        }
    }
}

/// Where `exec::across_char` stops from `pos`: past the continuation
/// units there, every one in UTF-8, one in UTF-16, none in UTF-32.
pub(crate) open spec fn across_char_spec<U: CodeUnit>(s: Seq<U>, pos: int) -> int
    decreases s.len() - pos,
{
    if 0 <= pos < s.len() && s[pos].spec_continuation() {
        if U::WIDTH == Width::W8 {
            across_char_spec(s, pos + 1)
        } else if U::WIDTH == Width::W16 {
            pos + 1
        } else {
            pos
        }
    } else {
        pos
    }
}

/// What `Machine::next_char_end` answers at `pos` of the window `s`: the
/// end of the character there (one unit, then the continuation units
/// after it in UTF mode), or nothing at or past the end.
pub(crate) open spec fn next_char_end_spec<U: CodeUnit>(s: Seq<U>, utf: bool, pos: int) -> Option<int> {
    if !(0 <= pos < s.len()) {
        None
    } else if utf {
        Some(across_char_spec(s, pos + 1))
    } else {
        Some(pos + 1)
    }
}

/// The items a step decides from the units at the position alone: the
/// single-character items, `.` with and without DOTALL, and literals;
/// and (VS-prop) a `\p{..}` or `\P{..}` whose property converts
/// ([`super::spec_prop::prop_local`]); and (VS-cset) a caseless set
/// ([`super::spec_cset::cset_char`]); and (VS-propw) the native view's
/// mode-free property ([`super::spec_propw::propw_local`]).
pub(crate) open spec fn local_item(inst: Inst) -> bool {
    inst is Char || inst is CharCaseless || inst is NotChar || inst is NotCharCaseless || inst is Any
        || inst is AnyUnit || inst is Class || inst is AnyNotNewline || inst is Literal
        || (inst is Prop && super::spec_prop::prop_local(inst)) || inst is CaselessSet
        || (inst is PropWide && super::spec_propw::propw_local(inst))
}

/// A local item that tests one character (not a literal): what a
/// `RepeatOne` repeats among the local items (WB1).
pub(crate) open spec fn unit_item(inst: Inst) -> bool {
    local_item(inst) && !(inst is Literal)
}

/// The character `char_at` reads takes at most four units (WB1's
/// margin): a well-formed UTF-8 character, a UTF-16 pair, or the
/// unchecked forms (three units at 8 bits, one wider).
pub(crate) proof fn lemma_char_len<U: CodeUnit>(s: Seq<U>, utf: bool, pos: int)
    ensures
        char_at_spec(s, utf, pos) matches Some((_, n)) ==> 1 <= n <= 4 && pos + n <= s.len(),
{
    reveal(char_at_spec);
    if 0 <= pos < s.len() && utf && !s[pos].spec_single() {
        if U::spec_char_at(s, pos) {
            U::lemma_char_shape(s, pos);
        } else {
            U::lemma_unchecked_bounds(s, pos);
        }
    }
}

/// Whether the character `v` passes the single-character item `inst` of
/// `prog`.
pub(crate) open spec fn char_ok<U>(prog: Program<U>, inst: Inst, v: u32) -> bool {
    match inst {
        Inst::Char(c) => v == c,
        Inst::CharCaseless(a, b) => v == a || v == b,
        Inst::NotChar(c) => v != c,
        Inst::NotCharCaseless(a, b) => v != a && v != b,
        Inst::Class(i) => i < prog.classes@.len() && class_member(prog.classes@[i as int], v),
        // VS-prop: the property, inverted when negated.
        Inst::Prop { prop, negated } => super::spec_prop::prop_char(prop, negated, v),
        // VS-propw: the same test as `Prop`'s.
        Inst::PropWide { prop, negated } => super::spec_prop::prop_char(prop, negated, v),
        // VS-cset: a member of the set.
        Inst::CaselessSet(i) => super::spec_cset::cset_char(prog.sets@, i, v),
        _ => false,
    }
}

/// Where a local item moves the position to from `pos` of
/// the window `s`, or nothing when it fails: what `Machine::step` does for
/// it.
pub(crate) open spec fn local_item_spec<U: CodeUnit>(prog: Program<U>, s: Seq<U>, pos: int, inst: Inst) -> Option<
    int,
> {
    match inst {
        Inst::AnyUnit => if 0 <= pos < s.len() {
            Some(pos + 1)
        } else {
            None
        },
        Inst::Any => next_char_end_spec(s, prog.utf, pos),
        Inst::AnyNotNewline => if newline_at_spec(s, prog.newline, prog.utf, pos) is Some {
            None
        } else {
            next_char_end_spec(s, prog.utf, pos)
        },
        Inst::Literal(i) => if i < prog.literals@.len() && literal_spec(s, pos, prog.literals@[i as int]@) {
            Some(pos + prog.literals@[i as int]@.len())
        } else {
            None
        },
        // VS-propw: the character as UTF mode reads it, whatever the mode.
        Inst::PropWide { .. } => match char_at_spec(s, true, pos) {
            Some((v, n)) => if char_ok(prog, inst, v) {
                Some(pos + n)
            } else {
                None
            },
            None => None,
        },
        _ => match char_at_spec(s, prog.utf, pos) {
            Some((v, n)) => if char_ok(prog, inst, v) {
                Some(pos + n)
            } else {
                None
            },
            None => None,
        },
    }
}

/// Where the native view's `AnyWide { nl }` moves the position from
/// `pos` of the window `s`, or nothing when it fails (VS-wany, #1971):
/// as `.` does in UTF mode ([`Inst::Any`], with `nl`
/// [`Inst::AnyNotNewline`]: [`local_item_spec`]), whatever `prog.utf`
/// is, so that the view's program outside UTF mode (the native code's,
/// `btsim::nonutf`) steps it as the program does in UTF mode.
pub(crate) open spec fn wany_spec<U: CodeUnit>(prog: Program<U>, s: Seq<U>, pos: int, nl: bool) -> Option<int> {
    if nl && newline_at_spec(s, prog.newline, true, pos) is Some {
        None
    } else {
        next_char_end_spec(s, true, pos)
    }
}

/// The `.` whose step `AnyWide { nl }` takes: `AnyNotNewline` with `nl`,
/// else `Any`.
pub(crate) open spec fn wany_of(nl: bool) -> Inst {
    if nl {
        Inst::AnyNotNewline
    } else {
        Inst::Any
    }
}

/// VS-wany: in UTF mode `AnyWide { nl }` steps as its `.`
/// ([`wany_of`]).
pub(crate) proof fn lemma_wany_utf<U: CodeUnit>(prog: Program<U>, s: Seq<U>, pos: int, nl: bool)
    requires
        prog.utf,
    ensures
        wany_spec(prog, s, pos, nl) == local_item_spec(prog, s, pos, wany_of(nl)),
{
}

/// VS-wany: `AnyWide { nl }` steps the same in either mode, and in
/// both as its `.` in UTF mode: its step reads `prog.newline` and not
/// `prog.utf`.
pub(crate) proof fn lemma_wany_mode<U: CodeUnit>(p: Program<U>, q: Program<U>, s: Seq<U>, pos: int, nl: bool)
    requires
        p.newline == q.newline,
    ensures
        wany_spec(p, s, pos, nl) == wany_spec(q, s, pos, nl),
{
}

/// VS-wany: `AnyWide`'s step moves forward, by at least one unit, and
/// stays in the window.
pub(crate) proof fn lemma_wany_moves<U: CodeUnit>(prog: Program<U>, s: Seq<U>, pos: int, nl: bool)
    ensures
        wany_spec(prog, s, pos, nl) matches Some(e) ==> pos < e <= s.len(),
{
    if 0 <= pos < s.len() {
        lemma_across_ge(s, pos + 1);
        super::witness::lemma_across_le(s, pos + 1);
    }
}

/// `across_char_spec` never moves back.
pub(crate) proof fn lemma_across_ge<U: CodeUnit>(s: Seq<U>, q: int)
    ensures
        across_char_spec(s, q) >= q,
    decreases s.len() - q,
{
    if 0 <= q < s.len() && s[q].spec_continuation() && U::WIDTH == Width::W8 {
        lemma_across_ge(s, q + 1);
    }
}

/// `across_char_spec` is local: the window cut at `f` stops where the
/// window does, when the window stops by `f`.
pub(crate) proof fn lemma_across_local<U: CodeUnit>(w: Seq<U>, f: int, q: int)
    requires
        0 <= q <= f <= w.len(),
        across_char_spec(w, q) <= f,
    ensures
        across_char_spec(w.subrange(0, f), q) == across_char_spec(w, q),
    decreases f - q,
{
    let c = w.subrange(0, f);
    if q < f {
        assert(c[q] == w[q]);
        if w[q].spec_continuation() && U::WIDTH == Width::W8 {
            lemma_across_local(w, f, q + 1);
        }
    } else if q < w.len() && w[q].spec_continuation() {
        if U::WIDTH == Width::W8 {
            lemma_across_ge(w, q + 1);
        }
    }
}

/// A local item's step is local: in a valid stretch `[floor, f)` of
/// the window `w`, a step at `pos` inside it that does not move past `f`
/// (or fails) moves the same way in the window cut at `f`. A `.` can move
/// past `f`, over stray continuation units after the stretch, and so in
/// the window could a literal; then the position is past the cut, which
/// the lazy search records.
pub(crate) proof fn lemma_local_item<U: CodeUnit>(
    prog: Program<U>,
    w: Seq<U>,
    floor: int,
    f: int,
    pos: int,
    inst: Inst,
)
    requires
        0 <= floor <= pos < f <= w.len(),
        first_bad(w.subrange(floor, f)) == f - floor,
        local_item(inst),
        local_item_spec(prog, w, pos, inst) matches Some(e) ==> e <= f,
        inst is AnyNotNewline ==> prog.utf && (f == w.len() || !U::spec_char_at(w, f)),
    ensures
        local_item_spec(prog, w.subrange(0, f), pos, inst) == local_item_spec(prog, w, pos, inst),
{
    match inst {
        Inst::AnyUnit => {},
        Inst::Any => {
            if prog.utf {
                lemma_across_local(w, f, pos + 1);
            }
        },
        Inst::AnyNotNewline => {
            lemma_newline_at_local(w, floor, f, prog.newline, pos);
            if newline_at_spec(w, prog.newline, prog.utf, pos) is None {
                lemma_across_local(w, f, pos + 1);
            }
        },
        Inst::Literal(i) => {
            if i < prog.literals@.len() {
                lemma_literal_local(w, f, pos, prog.literals@[i as int]@);
            }
        },
        // VS-propw: read as in UTF mode.
        Inst::PropWide { .. } => {
            lemma_char_at_local(w, floor, f, true, pos);
        },
        _ => {
            lemma_char_at_local(w, floor, f, prog.utf, pos);
        },
    }
}

/// In a valid stretch `[floor, f)` that ends where no character starts, a
/// newline at a position inside it ends by `f`.
pub(crate) proof fn lemma_newline_at_within<U: CodeUnit>(w: Seq<U>, floor: int, f: int, nl: Newline, pos: int)
    requires
        0 <= floor <= pos < f <= w.len(),
        first_bad(w.subrange(floor, f)) == f - floor,
        f == w.len() || !U::spec_char_at(w, f),
    ensures
        newline_at_spec(w, nl, true, pos) matches Some(n) ==> pos + n <= f,
{
    reveal(newline_at_spec);
    if pos + 1 == f && f < w.len() && w[f].spec_value() == 0x0a {
        U::lemma_ascii_char(w, f);
    }
    if U::spec_unicode_newline_at(w, pos, true) is Some {
        U::lemma_newline_in_char(w, pos);
        lemma_valid_char_at(w, floor, f, pos);
    }
}

/// `\Z`'s test at `pos` of the window `s`: at `end`, or before a newline
/// that ends there.
pub(crate) open spec fn final_newline_spec<U: CodeUnit>(s: Seq<U>, nl: Newline, utf: bool, pos: int, end: int) -> bool {
    pos == end || (newline_at_spec(s, nl, utf, pos) matches Some(n) && pos + n == end)
}

/// What `Machine::anchor_holds` answers for `anchor` at `pos` of the
/// window `s`, with the whole subject `whole` (for a multiline `^`, which
/// reads it as upstream does), the true end `true_end`, the flags and the
/// caller's start offset.
pub(crate) open spec fn anchor_spec<U: CodeUnit>(
    anchor: Anchor,
    s: Seq<U>,
    whole: Seq<U>,
    true_end: int,
    notbol: bool,
    noteol: bool,
    start_offset: int,
    nl: Newline,
    utf: bool,
    pos: int,
) -> bool {
    match anchor {
        Anchor::SubjectStart => pos == 0,
        Anchor::SubjectEnd => pos == true_end,
        Anchor::SubjectEndOrNewline => final_newline_spec(s, nl, utf, pos, true_end),
        Anchor::Circ => pos == 0 && !notbol,
        Anchor::CircMultiline { alt_circumflex } => if pos == 0 {
            !notbol
        } else if pos == s.len() && !alt_circumflex {
            false
        } else {
            was_newline_spec(whole, pos, nl, utf)
        },
        Anchor::Dollar { endonly } => !noteol && if endonly {
            pos == true_end
        } else {
            final_newline_spec(s, nl, utf, pos, true_end)
        },
        Anchor::DollarMultiline => if pos < s.len() {
            newline_at_spec(s, nl, utf, pos) is Some
        } else {
            !noteol
        },
        Anchor::MatchStart => pos == start_offset,
    }
}

/// An anchor is local in UTF mode: at a position inside a valid stretch
/// `[floor, f)` that ends where no character starts, the window cut at
/// `f` answers as the window does, where the cut window carries `NOTEOL`
/// unless `f` is the true end (as a fragment but the last does). A `$`
/// before the cut sees no newline that ends the subject, since a newline
/// there ends by `f`.
pub(crate) proof fn lemma_anchor_local<U: CodeUnit>(
    anchor: Anchor,
    w: Seq<U>,
    whole: Seq<U>,
    floor: int,
    f: int,
    true_end: int,
    notbol: bool,
    noteol: bool,
    start_offset: int,
    nl: Newline,
    pos: int,
)
    requires
        0 <= floor <= pos < f <= w.len() <= true_end,
        first_bad(w.subrange(floor, f)) == f - floor,
        f == w.len() || !U::spec_char_at(w, f),
    ensures
        anchor_spec(anchor, w.subrange(0, f), whole, true_end, notbol, noteol || f < true_end, start_offset, nl, true, pos)
            == anchor_spec(anchor, w, whole, true_end, notbol, noteol, start_offset, nl, true, pos),
{
    lemma_newline_at_local(w, floor, f, nl, pos);
    lemma_newline_at_within(w, floor, f, nl, pos);
}

/// `Machine::is_word`: `c` is a word character by the character tables
/// `t` (below 256 only).
pub(crate) open spec fn word_spec(t: Tables, c: u32) -> bool {
    c < 256 && t@[CTYPES_OFFSET + c] & CTYPE_WORD != 0
}

/// What `\b` (or `\B`, `negated`) answers at `pos` of the window `s` with
/// floor `floor`: whether the characters before and at `pos` differ in
/// being word characters. Where `pos` is inside a character, the one
/// before `pos` is that character ([`boundary_char_before_spec`]) and the
/// one at `pos` is the unit there ([`split_unit_spec`]).
pub(crate) open spec fn boundary_spec<U: CodeUnit>(
    t: Tables,
    s: Seq<U>,
    floor: int,
    utf: bool,
    pos: int,
    negated: bool,
) -> bool {
    let before = match boundary_char_before_spec(s, floor, utf, pos) {
        Some((c, _)) => word_spec(t, c),
        None => false,
    };
    let after = match char_at_spec(s, utf, pos) {
        Some((c, _)) => word_spec(t, c),
        None => match split_unit_spec(s, floor, utf, pos) {
            Some(c) => word_spec(t, c),
            None => false,
        },
    };
    (before != after) != negated
}

/// `\b` is local: at a position inside a valid stretch `[floor, f)`, the
/// window cut at `f` answers as the window does.
pub(crate) proof fn lemma_boundary_local<U: CodeUnit>(
    t: Tables,
    w: Seq<U>,
    floor: int,
    f: int,
    utf: bool,
    pos: int,
    negated: bool,
)
    requires
        0 <= floor <= pos < f <= w.len(),
        first_bad(w.subrange(floor, f)) == f - floor,
    ensures
        boundary_spec(t, w.subrange(0, f), floor, utf, pos, negated) == boundary_spec(t, w, floor, utf, pos, negated),
{
    reveal(char_before_spec);
    reveal(boundary_char_before_spec);
    lemma_char_at_local(w, floor, f, utf, pos);
    reveal(split_unit_spec);
    if floor < pos {
        lemma_char_before_local(w, floor, f, utf, pos);
        let c = w.subrange(0, f);
        assert(c[pos] == w[pos]);
        let tw = w.subrange(floor, w.len() as int);
        assert(c.subrange(floor, c.len() as int) =~= tw.subrange(0, f - floor));
        assert(tw.subrange(0, f - floor) =~= w.subrange(floor, f));
        lemma_split_char_local(tw, f - floor, pos - floor, 1);
    }
}

/// UCP's `\b`: [`boundary_spec`]'s reads, with `\p{Xwd}` as the word test
/// (letters, numbers, Mn and Pc; upstream's `OP_UCP_WORD_BOUNDARY`).
pub(crate) open spec fn ucp_boundary_spec<U: CodeUnit>(s: Seq<U>, floor: int, utf: bool, pos: int, negated: bool) -> bool {
    let before = match boundary_char_before_spec(s, floor, utf, pos) {
        Some((c, _)) => xwd_spec(c),
        None => false,
    };
    let after = match char_at_spec(s, utf, pos) {
        Some((c, _)) => xwd_spec(c),
        None => match split_unit_spec(s, floor, utf, pos) {
            Some(c) => xwd_spec(c),
            None => false,
        },
    };
    (before != after) != negated
}

/// `c` has `\p{Xwd}`, the word test of UCP's `\b`.
pub(crate) open spec fn xwd_spec(c: u32) -> bool {
    super::unicode::has_prop(c, cg_pcre2_unicode::Property::Xwd)
}

/// UCP's `\b` is local as `\b` is ([`lemma_boundary_local`]): it reads
/// the same characters.
pub(crate) proof fn lemma_ucp_boundary_local<U: CodeUnit>(
    w: Seq<U>,
    floor: int,
    f: int,
    utf: bool,
    pos: int,
    negated: bool,
)
    requires
        0 <= floor <= pos < f <= w.len(),
        first_bad(w.subrange(floor, f)) == f - floor,
    ensures
        ucp_boundary_spec(w.subrange(0, f), floor, utf, pos, negated) == ucp_boundary_spec(w, floor, utf, pos, negated),
{
    reveal(char_before_spec);
    reveal(boundary_char_before_spec);
    lemma_char_at_local(w, floor, f, utf, pos);
    reveal(split_unit_spec);
    if floor < pos {
        lemma_char_before_local(w, floor, f, utf, pos);
        let c = w.subrange(0, f);
        assert(c[pos] == w[pos]);
        let tw = w.subrange(floor, w.len() as int);
        assert(c.subrange(floor, c.len() as int) =~= tw.subrange(0, f - floor));
        assert(tw.subrange(0, f - floor) =~= w.subrange(floor, f));
        lemma_split_char_local(tw, f - floor, pos - floor, 1);
    }
}

/// The step lemma for the specified steps (VS3): in UTF mode, at a
/// position inside a valid stretch `[floor, f)` that ends where no
/// character starts, a local item that fails or ends by `f`, an anchor
/// and a word boundary each step the same way in the window cut at `f`
/// (with NOTEOL unless `f` is the true end) as in the window.
/// A `RepeatOne` at `pc` whose reads stay within `f` (`rep_start_within`)
/// steps the same way too; backtracking onto its choice point is
/// [`lemma_rep_back_local`].
pub(crate) proof fn lemma_step_local<U: CodeUnit>(
    prog: Program<U>,
    inst: Inst,
    pc: int,
    w: Seq<U>,
    whole: Seq<U>,
    floor: int,
    f: int,
    true_end: int,
    notbol: bool,
    noteol: bool,
    start_offset: int,
    pos: int,
)
    requires
        prog.utf,
        0 <= floor <= pos < f <= w.len() <= true_end,
        first_bad(w.subrange(floor, f)) == f - floor,
        f == w.len() || !U::spec_char_at(w, f),
        local_item(inst) ==> (local_item_spec(prog, w, pos, inst) matches Some(e) ==> e <= f),
        inst matches Inst::RepeatOne { min, max, mode } ==> rep_start_within(prog, w, pc, pos, min, max, mode, f),
    ensures
        local_item(inst) ==> local_item_spec(prog, w.subrange(0, f), pos, inst) == local_item_spec(prog, w, pos, inst),
        inst matches Inst::Assert(a) ==> anchor_spec(
            a,
            w.subrange(0, f),
            whole,
            true_end,
            notbol,
            noteol || f < true_end,
            start_offset,
            prog.newline,
            true,
            pos,
        ) == anchor_spec(a, w, whole, true_end, notbol, noteol, start_offset, prog.newline, true, pos),
        inst matches Inst::WordBoundary { negated } ==> boundary_spec(prog.tables, w.subrange(0, f), floor, true, pos, negated)
            == boundary_spec(prog.tables, w, floor, true, pos, negated),
        inst matches Inst::UcpWordBoundary { negated } ==> ucp_boundary_spec(w.subrange(0, f), floor, true, pos, negated)
            == ucp_boundary_spec(w, floor, true, pos, negated),
        inst matches Inst::RepeatOne { min, max, mode } ==> rep_start(prog, w.subrange(0, f), pc, pos, min, max, mode)
            == rep_start(prog, w, pc, pos, min, max, mode),
{
    if let Inst::UcpWordBoundary { negated } = inst {
        lemma_ucp_boundary_local(w, floor, f, true, pos, negated);
    }
    if local_item(inst) {
        lemma_local_item(prog, w, floor, f, pos, inst);
    }
    if let Inst::RepeatOne { min, max, mode } = inst {
        lemma_rep_start_local(prog, w, floor, f, pc, pos, min, max, mode);
    }
    if let Inst::Assert(a) = inst {
        lemma_anchor_local(a, w, whole, floor, f, true_end, notbol, noteol, start_offset, prog.newline, pos);
    }
    if let Inst::WordBoundary { negated } = inst {
        lemma_boundary_local(prog.tables, w, floor, f, true, pos, negated);
    }
}

/// What an attempt reads of the subject and of the call: the window, the
/// whole subject, the floor, the true end, the flags, the caller's start
/// offset and where the match starts.
#[allow(dead_code)]
pub(crate) ghost struct AttemptView<U> {
    pub(crate) s: Seq<U>,
    pub(crate) whole: Seq<U>,
    pub(crate) floor: int,
    pub(crate) true_end: int,
    pub(crate) notbol: bool,
    pub(crate) noteol: bool,
    pub(crate) notempty: bool,
    pub(crate) notempty_atstart: bool,
    pub(crate) endanchored: bool,
    pub(crate) start_offset: int,
    pub(crate) start: int,
    /// The view is a `(*scan_substring:)` assertion's scanned group
    /// (`Machine::in_scs`; VS-scs, `spec_scs`), so the true end is its end.
    pub(crate) in_scs: bool,
    /// The attempt's end (`Machine::attempt_end`), which a scanned group
    /// must not pass (SW1; VS-scs).
    pub(crate) end: int,
}

/// A choice point on [`vm_run`]'s stack, as the spec sees a backtracking
/// frame. `At(pc, pos)` resumes at instruction `pc` and position `pos`
/// (`Frame::Choice`). `Rep(pc, pos, aux)` tries the next count of the
/// `RepeatOne` at `pc` whose run ends at `pos` (`Frame::Repeat`): `aux` is
/// the floor a greedy repeat gives back to, or the counts a lazy one has
/// left.
#[allow(dead_code)]
pub(crate) ghost enum Choice {
    At(int, int),
    Rep(int, int, int),
}

/// What a `RepeatOne`'s step, or backtracking onto its choice point, does:
/// fail on to the choice point below, go on after the repeat at a position
/// with the choice point (if any) for the next count, or leave what the
/// spec covers (where the exec code returns `PCRE2_ERROR_INTERNAL`).
#[allow(dead_code)]
pub(crate) ghost enum RepNext {
    Fail,
    Go(int, Option<Choice>),
    Stuck,
}

/// `stack` with `c` pushed, if there is one.
pub(crate) open spec fn push_opt(stack: Seq<Choice>, c: Option<Choice>) -> Seq<Choice> {
    match c {
        Some(c) => stack.push(c),
        None => stack,
    }
}

/// Every byte of `bits` is `b` (`exec::all_bytes`).
pub(crate) open spec fn bytes_all(bits: [u8; 32], b: u8) -> bool {
    forall|k: int| 0 <= k < 32 ==> #[trigger] bits[k] == b
}

/// `Machine::any_unit_item`: the items whose repeat checks its minimum
/// against the units left before taking any (#280). In UTF mode `\C`
/// outside the 32-bit library; otherwise `\C`, `.` with DOTALL, `\p{Any}`
/// and a class of every code unit.
#[verifier::opaque]
pub(crate) open spec fn any_unit_spec<U: CodeUnit>(prog: Program<U>, item: Inst) -> bool {
    if prog.utf {
        item is AnyUnit && U::WIDTH != Width::W32
    } else {
        match item {
            Inst::AnyUnit => true,
            Inst::Any => true,
            Inst::Prop { prop, negated } => prop.kind == PropKind::Any && !negated,
            Inst::Class(i) => i < prog.classes@.len() && {
                let c = prog.classes@[i as int];
                &&& c.ranges@.len() == 0
                &&& c.props@.len() == 0
                &&& ((!c.negated && bytes_all(c.bits, 0xff) && U::WIDTH == Width::W8) || (c.negated && bytes_all(c.bits, 0)))
            },
            _ => false,
        }
    }
}

/// A `RepeatOne`'s maximum as the exec code counts to it: `u32::MAX` is
/// no bound (`usize::MAX`).
pub(crate) open spec fn rep_max(max: u32) -> int {
    if max == u32::MAX {
        usize::MAX as int
    } else {
        max as int
    }
}

/// The count a `RepeatOne`'s step takes up to: the minimum when lazy,
/// else the maximum.
pub(crate) open spec fn rep_want(min: u32, max: u32, mode: RepeatMode) -> nat {
    if mode == RepeatMode::Lazy {
        min as nat
    } else {
        rep_max(max) as nat
    }
}

/// `item` is a local item that moves the position on when it matches: a
/// literal is not empty.
pub(crate) open spec fn moves<U>(prog: Program<U>, item: Inst) -> bool {
    &&& local_item(item)
    &&& (item matches Inst::Literal(i) ==> i < prog.literals@.len() && prog.literals@[i as int]@.len() > 0)
}

/// The `RepeatOne` at `pc` is one the spec covers: its item, at `pc + 1`,
/// is a local item that moves the position on.
#[verifier::opaque]
pub(crate) open spec fn rep_local<U>(prog: Program<U>, pc: int) -> bool {
    &&& 0 <= pc
    &&& pc + 1 < prog.insts@.len()
    &&& pc + 2 <= usize::MAX
    &&& prog.insts@[pc] is RepeatOne
    &&& moves(prog, prog.insts@[pc + 1])
}

/// A covered `RepeatOne`'s item moves.
pub(crate) proof fn lemma_rep_local_moves<U>(prog: Program<U>, pc: int)
    requires
        rep_local(prog, pc),
    ensures
        moves(prog, prog.insts@[pc + 1]),
{
    reveal(rep_local);
}

/// [`rep_local`] unfolded.
pub(crate) proof fn lemma_rep_local_is<U>(prog: Program<U>, pc: int)
    ensures
        rep_local(prog, pc) == (0 <= pc && pc + 1 < prog.insts@.len() && pc + 2 <= usize::MAX && prog.insts@[pc] is RepeatOne && moves(
            prog,
            prog.insts@[pc + 1],
        )),
{
    reveal(rep_local);
}

/// A local item that moves does: where it matches, it ends past `pos`.
pub(crate) proof fn lemma_item_moves<U: CodeUnit>(prog: Program<U>, s: Seq<U>, pos: int, item: Inst)
    requires
        moves(prog, item),
    ensures
        local_item_spec(prog, s, pos, item) matches Some(e) ==> pos < e,
{
    reveal(char_at_spec);
    match item {
        Inst::AnyUnit => {},
        Inst::Literal(_) => {},
        Inst::Any => {
            if prog.utf {
                lemma_across_ge(s, pos + 1);
            }
        },
        Inst::AnyNotNewline => {
            if prog.utf {
                lemma_across_ge(s, pos + 1);
            }
        },
        _ => {
            // VS-propw: a `PropWide` reads as in UTF mode.
            if 0 <= pos < s.len() && (prog.utf || item is PropWide) && !s[pos].spec_single() {
                if U::spec_char_at(s, pos) {
                    U::lemma_char_shape(s, pos);
                } else {
                    U::lemma_unchecked_bounds(s, pos);
                }
            }
        },
    }
}

/// A run's count is at most what it wanted, and it ends at or past where
/// it started, past it when it took any.
pub(crate) proof fn lemma_take_bounds<U: CodeUnit>(prog: Program<U>, s: Seq<U>, item: Inst, pos: int, want: nat)
    requires
        moves(prog, item),
    ensures
        take_run(prog, s, item, pos, want).0 <= want,
        pos <= take_run(prog, s, item, pos, want).1,
        take_run(prog, s, item, pos, want).0 == 0 ==> take_run(prog, s, item, pos, want).1 == pos,
    decreases want,
{
    reveal_with_fuel(take_run, 2);
    if want > 0 {
        lemma_item_moves(prog, s, pos, item);
        if let Some(e) = local_item_spec(prog, s, pos, item) {
            lemma_take_bounds(prog, s, item, e, (want - 1) as nat);
        }
    }
}

/// A shorter run is a prefix of a longer one: wanting `m <= want` takes
/// `m` items ending by the longer run's end when the longer one took that
/// many, and is the longer run when it took fewer.
pub(crate) proof fn lemma_take_prefix<U: CodeUnit>(prog: Program<U>, s: Seq<U>, item: Inst, pos: int, m: nat, want: nat)
    requires
        moves(prog, item),
        m <= want,
    ensures
        take_run(prog, s, item, pos, want).0 >= m ==> take_run(prog, s, item, pos, m).0 == m && take_run(prog, s, item, pos, m).1
            <= take_run(prog, s, item, pos, want).1,
        take_run(prog, s, item, pos, want).0 < m ==> take_run(prog, s, item, pos, m) == take_run(prog, s, item, pos, want),
    decreases m,
{
    reveal_with_fuel(take_run, 2);
    if m > 0 {
        lemma_item_moves(prog, s, pos, item);
        if let Some(e) = local_item_spec(prog, s, pos, item) {
            lemma_take_prefix(prog, s, item, e, (m - 1) as nat, (want - 1) as nat);
        }
    } else {
        lemma_take_bounds(prog, s, item, pos, want);
    }
}

/// `\C`'s run takes every unit left, up to what it wants.
pub(crate) proof fn lemma_take_any_unit<U: CodeUnit>(prog: Program<U>, s: Seq<U>, pos: int, want: nat)
    requires
        0 <= pos <= s.len(),
    ensures
        take_run(prog, s, Inst::AnyUnit, pos, want).0 == if want <= s.len() - pos {
            want as int
        } else {
            s.len() - pos
        },
        take_run(prog, s, Inst::AnyUnit, pos, want).1 == pos + take_run(prog, s, Inst::AnyUnit, pos, want).0,
    decreases want,
{
    reveal_with_fuel(take_run, 2);
    if want > 0 && pos < s.len() {
        lemma_take_any_unit(prog, s, pos + 1, (want - 1) as nat);
    }
}

/// A run is local: in a valid stretch `[floor, f)` that ends where no
/// character starts, a run from `pos` that ends below `f`, or by `f` when
/// it took all it wanted, takes the same items in the window cut at `f`.
pub(crate) proof fn lemma_take_local<U: CodeUnit>(
    prog: Program<U>,
    w: Seq<U>,
    floor: int,
    f: int,
    item: Inst,
    pos: int,
    want: nat,
)
    requires
        prog.utf,
        0 <= floor <= pos,
        f <= w.len(),
        first_bad(w.subrange(floor, f)) == f - floor,
        f == w.len() || !U::spec_char_at(w, f),
        moves(prog, item),
        take_run(prog, w, item, pos, want).1 < f || (take_run(prog, w, item, pos, want).0 == want
            && take_run(prog, w, item, pos, want).1 <= f),
    ensures
        take_run(prog, w.subrange(0, f), item, pos, want) == take_run(prog, w, item, pos, want),
    decreases want,
{
    reveal_with_fuel(take_run, 2);
    if want > 0 {
        lemma_item_moves(prog, w, pos, item);
        if let Some(e) = local_item_spec(prog, w, pos, item) {
            lemma_take_bounds(prog, w, item, e, (want - 1) as nat);
        }
        lemma_local_item(prog, w, floor, f, pos, item);
        if let Some(e) = local_item_spec(prog, w, pos, item) {
            lemma_take_local(prog, w, floor, f, item, e, (want - 1) as nat);
        }
    }
}

/// Where `Machine::repeat_one`'s loop stands in the run of `item` from
/// `pos0`: `count` items taken, ending at `end`, are the start of the
/// run that wants `want` (and of the one that wants `min`, until it has
/// them), and `floor` is where the minimum ended once it was reached
/// (`pos0` before).
#[verifier::opaque]
pub(crate) open spec fn run_so_far<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    item: Inst,
    pos0: int,
    want: nat,
    min: nat,
    count: nat,
    end: int,
    floor: int,
) -> bool {
    let w = take_run(prog, s, item, end, (want - count) as nat);
    let m = take_run(prog, s, item, end, (min - count) as nat);
    &&& count <= want
    &&& take_run(prog, s, item, pos0, want) == ((count + w.0) as nat, w.1)
    &&& (count <= min ==> take_run(prog, s, item, pos0, min) == ((count + m.0) as nat, m.1))
    &&& (count >= min ==> floor == take_run(prog, s, item, pos0, min).1)
    &&& (count < min ==> floor == pos0)
}

/// [`run_so_far`] before the loop takes any.
pub(crate) proof fn lemma_run_begin<U: CodeUnit>(prog: Program<U>, s: Seq<U>, item: Inst, pos0: int, want: nat, min: nat)
    ensures
        run_so_far(prog, s, item, pos0, want, min, 0, pos0, pos0),
{
    reveal_with_fuel(take_run, 2);
    reveal(run_so_far);
}

/// [`run_so_far`] after one more item, which ends at `e`.
pub(crate) proof fn lemma_run_next<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    item: Inst,
    pos0: int,
    want: nat,
    min: nat,
    count: nat,
    end: int,
    floor: int,
    e: int,
)
    requires
        run_so_far(prog, s, item, pos0, want, min, count, end, floor),
        count < want,
        local_item_spec(prog, s, end, item) == Some(e),
    ensures
        run_so_far(prog, s, item, pos0, want, min, count + 1, e, if count + 1 == min {
            e
        } else {
            floor
        }),
{
    reveal_with_fuel(take_run, 2);
    reveal(run_so_far);
    if count + 1 <= min {
        assert(take_run(prog, s, item, e, 0) == (0nat, e));
    }
}

/// [`run_so_far`] at the run's end, where the loop took all it wanted or
/// the item fails: the run is what the loop took.
pub(crate) proof fn lemma_run_end<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    item: Inst,
    pos0: int,
    want: nat,
    min: nat,
    count: nat,
    end: int,
    floor: int,
)
    requires
        run_so_far(prog, s, item, pos0, want, min, count, end, floor),
        count == want || local_item_spec(prog, s, end, item) is None,
    ensures
        take_run(prog, s, item, pos0, want) == (count, end),
        count >= min ==> floor == take_run(prog, s, item, pos0, min).1,
{
    reveal_with_fuel(take_run, 2);
    reveal(run_so_far);
}

/// The run of a class item outside UTF mode over `[a, b)`, units all in
/// the class: wanting `w` takes them one unit each.
pub(crate) proof fn lemma_take_class<U: CodeUnit>(prog: Program<U>, s: Seq<U>, k: u32, a: int, b: int, w: nat)
    requires
        !prog.utf,
        0 <= a <= b <= s.len(),
        (k as int) < prog.classes@.len(),
        forall|j: int| a <= j < b ==> class_member(prog.classes@[k as int], #[trigger] s[j].spec_value()),
    ensures
        w <= b - a ==> take_run(prog, s, Inst::Class(k), a, w) == (w, a + w),
        w > b - a ==> take_run(prog, s, Inst::Class(k), a, w) == ((b - a + take_run(prog, s, Inst::Class(k), b, (w - (b - a)) as nat).0) as nat, take_run(prog, s, Inst::Class(k), b, (w - (b - a)) as nat).1),
    decreases w,
{
    reveal(char_at_spec);
    reveal_with_fuel(take_run, 2);
    if w > 0 && a < b {
        lemma_take_class(prog, s, k, a + 1, b, (w - 1) as nat);
    }
}

/// [`run_so_far`] after a class run outside UTF mode takes the units of
/// `[end, b)`, fewer than it still wants, at once.
pub(crate) proof fn lemma_run_class<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    k: u32,
    pos0: int,
    want: nat,
    min: nat,
    count: nat,
    end: int,
    floor: int,
    b: int,
)
    requires
        !prog.utf,
        run_so_far(prog, s, Inst::Class(k), pos0, want, min, count, end, floor),
        0 <= end <= b <= s.len(),
        b - end < want - count,
        (k as int) < prog.classes@.len(),
        forall|j: int| end <= j < b ==> class_member(prog.classes@[k as int], #[trigger] s[j].spec_value()),
    ensures
        run_so_far(prog, s, Inst::Class(k), pos0, want, min, (count + (b - end)) as nat, b, if count < min && count + (b - end) >= min {
            end + (min - count)
        } else {
            floor
        }),
{
    reveal_with_fuel(take_run, 2);
    reveal(run_so_far);
    lemma_take_class(prog, s, k, end, b, (want - count) as nat);
    if count <= min {
        lemma_take_class(prog, s, k, end, b, (min - count) as nat);
    }
}

/// A run takes no more than it wants.
pub(crate) proof fn lemma_take_le<U: CodeUnit>(prog: Program<U>, s: Seq<U>, item: Inst, a: int, k: nat)
    ensures
        take_run(prog, s, item, a, k).0 <= k,
    decreases k,
{
    reveal_with_fuel(take_run, 2);
    if k > 0 {
        if let Some(e) = local_item_spec(prog, s, a, item) {
            lemma_take_le(prog, s, item, e, (k - 1) as nat);
        }
    }
}

/// A run that took all `n` it wanted, from `a` to `b`, goes on from `b`:
/// wanting `m` more takes what a run from `b` wanting `m` takes (#407).
pub(crate) proof fn lemma_take_split<U: CodeUnit>(prog: Program<U>, s: Seq<U>, item: Inst, a: int, b: int, n: nat, m: nat)
    requires
        take_run(prog, s, item, a, n) == (n, b),
    ensures
        ({
            let t = take_run(prog, s, item, b, m);
            take_run(prog, s, item, a, n + m) == ((n + t.0) as nat, t.1)
        }),
    decreases n,
{
    reveal_with_fuel(take_run, 2);
    if n > 0 {
        let e = local_item_spec(prog, s, a, item)->0;
        lemma_take_split(prog, s, item, e, b, (n - 1) as nat, m);
        assert((n - 1) as nat + m == (n + m - 1) as nat);
    }
}

/// A run is what a run wanting just as many as it took takes.
pub(crate) proof fn lemma_take_cut<U: CodeUnit>(prog: Program<U>, s: Seq<U>, item: Inst, a: int, w: nat)
    ensures
        take_run(prog, s, item, a, take_run(prog, s, item, a, w).0) == take_run(prog, s, item, a, w),
    decreases w,
{
    reveal_with_fuel(take_run, 2);
    if w > 0 {
        if let Some(e) = local_item_spec(prog, s, a, item) {
            lemma_take_cut(prog, s, item, e, (w - 1) as nat);
        }
    }
}

/// A run that took fewer than it wanted stopped: wanting more takes the
/// same.
pub(crate) proof fn lemma_take_short<U: CodeUnit>(prog: Program<U>, s: Seq<U>, item: Inst, a: int, k: nat, m: nat)
    requires
        take_run(prog, s, item, a, k).0 < k,
    ensures
        take_run(prog, s, item, a, k + m) == take_run(prog, s, item, a, k),
    decreases k,
{
    reveal_with_fuel(take_run, 2);
    if let Some(e) = local_item_spec(prog, s, a, item) {
        lemma_take_short(prog, s, item, e, (k - 1) as nat, m);
        assert((k - 1) as nat + m == (k + m - 1) as nat);
    }
}

/// The run past the minimum (#407): a run wanting `want` that took at
/// least `min` items takes the rest of them from where the first `min`
/// end, wanting just as many.
pub(crate) proof fn lemma_take_rest<U: CodeUnit>(prog: Program<U>, s: Seq<U>, item: Inst, a: int, want: nat, min: nat)
    requires
        min <= take_run(prog, s, item, a, want).0,
    ensures
        ({
            let t = take_run(prog, s, item, a, want);
            let f = take_run(prog, s, item, a, min).1;
            take_run(prog, s, item, f, (t.0 - min) as nat) == ((t.0 - min) as nat, t.1)
        }),
{
    let t = take_run(prog, s, item, a, want);
    let m = take_run(prog, s, item, a, min);
    lemma_take_le(prog, s, item, a, want);
    lemma_take_le(prog, s, item, a, min);
    if m.0 < min {
        lemma_take_short(prog, s, item, a, min, (want - min) as nat);
        assert(min + (want - min) as nat == want);
    }
    assert(m.0 == min);
    lemma_take_split(prog, s, item, a, m.1, min, (want - min) as nat);
    assert(min + (want - min) as nat == want);
    lemma_take_cut(prog, s, item, m.1, (want - min) as nat);
}

/// [`run_so_far`] past its minimum after it takes a run of `n` items, no
/// more than it still wants, from `end` to `b` at once (#407).
pub(crate) proof fn lemma_run_jump<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    item: Inst,
    pos0: int,
    want: nat,
    min: nat,
    count: nat,
    end: int,
    floor: int,
    n: nat,
    b: int,
)
    requires
        run_so_far(prog, s, item, pos0, want, min, count, end, floor),
        count >= min,
        count + n <= want,
        take_run(prog, s, item, end, n) == (n, b),
    ensures
        run_so_far(prog, s, item, pos0, want, min, count + n, b, floor),
{
    reveal(run_so_far);
    lemma_take_split(prog, s, item, end, b, n, (want - count - n) as nat);
    assert(n + (want - count - n) as nat == (want - count) as nat);
    if n == 0 {
        reveal_with_fuel(take_run, 1);
        assert(b == end);
    }
}

/// A `RepeatOne`'s step is local: at a position inside a valid stretch
/// `[floor, f)` that ends where no character starts, a step whose reads
/// stay within `f` (`rep_start_within`) answers the same in the window cut
/// at `f`.
pub(crate) proof fn lemma_rep_start_local<U: CodeUnit>(
    prog: Program<U>,
    w: Seq<U>,
    floor: int,
    f: int,
    pc: int,
    pos: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
)
    requires
        prog.utf,
        0 <= floor <= pos < f <= w.len(),
        first_bad(w.subrange(floor, f)) == f - floor,
        f == w.len() || !U::spec_char_at(w, f),
        rep_start_within(prog, w, pc, pos, min, max, mode, f),
    ensures
        rep_start(prog, w.subrange(0, f), pc, pos, min, max, mode) == rep_start(prog, w, pc, pos, min, max, mode),
{
    reveal_with_fuel(take_run, 2);
    reveal(rep_quick_fail);
    reveal(any_unit_spec);
    reveal(rep_local);
    if rep_local(prog, pc) {
        let c = w.subrange(0, f);
        let item = prog.insts@[pc + 1];
        let want = rep_want(min, max, mode);
        if item is AnyUnit {
            lemma_take_any_unit(prog, w, pos, want);
            lemma_take_any_unit(prog, c, pos, want);
            lemma_take_any_unit(prog, w, pos, min as nat);
            lemma_take_any_unit(prog, c, pos, min as nat);
        } else if !rep_quick_fail(prog, w, pos, min, item) {
            lemma_take_local(prog, w, floor, f, item, pos, want);
            let r = take_run(prog, w, item, pos, want);
            lemma_take_bounds(prog, w, item, pos, want);
            if r.0 >= min {
                lemma_take_prefix(prog, w, item, pos, min as nat, want);
                lemma_take_local(prog, w, floor, f, item, pos, min as nat);
            }
        }
    }
}

/// `back_char_spec` reads nothing at or past `pos + 1`.
pub(crate) proof fn lemma_back_char_local<U: CodeUnit>(w: Seq<U>, f: int, pos: int, floor: int)
    requires
        pos < f <= w.len(),
    ensures
        back_char_spec(w.subrange(0, f), pos, floor) == back_char_spec(w, pos, floor),
    decreases pos - floor,
{
    if 0 <= pos {
        assert(w.subrange(0, f)[pos] == w[pos]);
        if pos > floor && w[pos].spec_continuation() && U::WIDTH == Width::W8 {
            lemma_back_char_local(w, f, pos - 1, floor);
        }
    }
}

/// Backtracking onto a repeat's choice point is local: at a run's end
/// `pos` inside a valid stretch `[floor, f)`, where a lazy repeat's next
/// item ends by `f`, it answers the same in the window cut at `f`.
pub(crate) proof fn lemma_rep_back_local<U: CodeUnit>(
    prog: Program<U>,
    w: Seq<U>,
    floor: int,
    f: int,
    pc: int,
    pos: int,
    aux: int,
)
    requires
        prog.utf,
        0 <= floor <= pos < f <= w.len(),
        first_bad(w.subrange(floor, f)) == f - floor,
        f == w.len() || !U::spec_char_at(w, f),
        rep_back_within(prog, w, pc, pos, f),
    ensures
        rep_back(prog, w.subrange(0, f), pc, pos, aux) == rep_back(prog, w, pc, pos, aux),
{
    reveal(rep_local);
    if rep_local(prog, pc) {
        let item = prog.insts@[pc + 1];
        if pos >= 1 {
            lemma_back_char_local(w, f, pos - 1, aux);
        }
        if let Inst::RepeatOne { mode, .. } = prog.insts@[pc] {
            if mode == RepeatMode::Lazy {
                lemma_local_item(prog, w, floor, f, pos, item);
            }
        }
    }
}

/// [`rep_quick_fail`] unfolded.
pub(crate) proof fn lemma_quick_fail_is<U: CodeUnit>(prog: Program<U>, s: Seq<U>, pos: int, min: u32, item: Inst)
    ensures
        rep_quick_fail(prog, s, pos, min, item) == (min > (if pos <= s.len() {
            s.len() - pos
        } else {
            0
        }) && any_unit_spec(prog, item)),
{
    reveal(rep_quick_fail);
}

/// The run of the local item `item` from `pos` of the window `s`, taken
/// while it matches and at most `want` times: how many it took, and where
/// the last ends.
#[verifier::opaque]
pub(crate) open spec fn take_run<U: CodeUnit>(prog: Program<U>, s: Seq<U>, item: Inst, pos: int, want: nat) -> (nat, int)
    decreases want,
{
    if want == 0 {
        (0, pos)
    } else {
        match local_item_spec(prog, s, pos, item) {
            Some(e) => {
                let r = take_run(prog, s, item, e, (want - 1) as nat);
                ((r.0 + 1) as nat, r.1)
            },
            None => (0, pos),
        }
    }
}

/// A repeat of an [`any_unit_spec`] item fails at once at `pos`: fewer
/// units are left than its minimum.
#[verifier::opaque]
pub(crate) open spec fn rep_quick_fail<U: CodeUnit>(prog: Program<U>, s: Seq<U>, pos: int, min: u32, item: Inst) -> bool {
    let left = if pos <= s.len() {
        s.len() - pos
    } else {
        0
    };
    min > left && any_unit_spec(prog, item)
}

/// What the `RepeatOne { min, max, mode }` at `pc` does at `pos` of the
/// window `s` (`Machine::repeat_one`): unless it fails at once, it takes
/// the run of its item, and fails short of `min`. Else it goes on after
/// the item at the run's end. A greedy repeat with counts to give back
/// pushes them as one choice point with the floor where the minimum ended;
/// a lazy one with counts left pushes one with how many.
pub(crate) open spec fn rep_start<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    pc: int,
    pos: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
) -> RepNext {
    if !rep_local(prog, pc) {
        RepNext::Stuck
    } else {
        let item = prog.insts@[pc + 1];
        if rep_quick_fail(prog, s, pos, min, item) {
            RepNext::Fail
        } else {
            let r = take_run(prog, s, item, pos, rep_want(min, max, mode));
            if r.0 < min {
                RepNext::Fail
            } else {
                RepNext::Go(r.1, rep_choice(pc, r.1, take_run(prog, s, item, pos, min as nat).1, min, max, mode))
            }
        }
    }
}

/// The choice point a `RepeatOne { min, max, mode }` at `pc` pushes for
/// the counts it has not tried, when its run ends at `end` and its
/// minimum ended at `floor`: a greedy repeat's when it can give back, with
/// the floor; a lazy one's while counts are left, with how many.
pub(crate) open spec fn rep_choice(pc: int, end: int, floor: int, min: u32, max: u32, mode: RepeatMode) -> Option<Choice> {
    match mode {
        RepeatMode::Greedy => if end > floor {
            Some(Choice::Rep(pc, end, floor))
        } else {
            None
        },
        RepeatMode::Lazy => if rep_max(max) > min {
            Some(
                Choice::Rep(
                    pc,
                    end,
                    if rep_max(max) == usize::MAX {
                        usize::MAX as int
                    } else {
                        rep_max(max) - min
                    },
                ),
            )
        } else {
            None
        },
        RepeatMode::Possessive => None,
    }
}

/// Where a greedy repeat's run of `item` ending at `pos` ends with one
/// item fewer, never below `floor` (`Machine::give_back`): the item's
/// fixed width back (one unit outside UTF mode, for `\C`, the literal's
/// length), or one UTF character back (`back_char_spec`). Nothing where
/// the exec code returns an internal error.
pub(crate) open spec fn give_back_spec<U: CodeUnit>(prog: Program<U>, s: Seq<U>, item: Inst, pos: int, floor: int) -> Option<
    int,
> {
    let width: Option<int> = match item {
        Inst::AnyUnit => Some(1),
        Inst::Literal(i) => if i < prog.literals@.len() {
            Some(prog.literals@[i as int]@.len() as int)
        } else {
            Some(-1)
        },
        // VS-propw: one character back, as in UTF mode, whatever the mode.
        Inst::PropWide { .. } => None,
        _ => if !prog.utf {
            Some(1)
        } else {
            None
        },
    };
    match width {
        Some(w) => if w < 0 || pos - w < floor {
            None
        } else {
            Some(pos - w)
        },
        None => if pos < 1 {
            None
        } else {
            let b = back_char_spec(s, pos - 1, floor);
            Some(
                if b < floor {
                    floor
                } else {
                    b
                },
            )
        },
    }
}

/// Backtracking onto the choice point `Rep(pc, pos, aux)` of the
/// `RepeatOne` at `pc` (`Machine::greedy_back`, `Machine::repeat_back`):
/// a greedy repeat gives back one item and goes on there, with the choice
/// point kept while the run is above its floor `aux`; a lazy one takes one
/// more item, failing on when it does not match, and goes on after it,
/// with the choice point kept while `aux - 1` counts are left.
pub(crate) open spec fn rep_back<U: CodeUnit>(prog: Program<U>, s: Seq<U>, pc: int, pos: int, aux: int) -> RepNext {
    if !rep_local(prog, pc) {
        RepNext::Stuck
    } else {
        let item = prog.insts@[pc + 1];
        match prog.insts@[pc] {
            Inst::RepeatOne { mode, .. } => match mode {
                RepeatMode::Greedy => if pos <= aux {
                    RepNext::Stuck
                } else {
                    match give_back_spec(prog, s, item, pos, aux) {
                        Some(b) => RepNext::Go(
                            b,
                            if b > aux {
                                Some(Choice::Rep(pc, b, aux))
                            } else {
                                None
                            },
                        ),
                        None => RepNext::Stuck,
                    }
                },
                RepeatMode::Lazy => match local_item_spec(prog, s, pos, item) {
                    None => RepNext::Fail,
                    Some(e) => if aux < 1 {
                        RepNext::Stuck
                    } else {
                        let more = if aux == usize::MAX {
                            aux
                        } else {
                            aux - 1
                        };
                        RepNext::Go(
                            e,
                            if more > 0 {
                                Some(Choice::Rep(pc, e, more))
                            } else {
                                None
                            },
                        )
                    },
                },
                RepeatMode::Possessive => RepNext::Stuck,
            },
            _ => RepNext::Stuck,
        }
    }
}

/// What a `RepeatOne`'s step at `pos` reads stays within `f`: unless it
/// fails at once on the units left, its run ends below `f`, or by `f`
/// when it took every count it wanted (no try past the run then).
pub(crate) open spec fn rep_start_within<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    pc: int,
    pos: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
    f: int,
) -> bool {
    rep_local(prog, pc) && !rep_quick_fail(prog, s, pos, min, prog.insts@[pc + 1]) ==> {
        let r = take_run(prog, s, prog.insts@[pc + 1], pos, rep_want(min, max, mode));
        r.1 < f || (r.0 == rep_want(min, max, mode) && r.1 <= f)
    }
}

/// What backtracking onto `Rep(pc, pos, _)` reads stays within `f`: a lazy
/// repeat's next item, if it matches, ends by `f`. (The try stands at
/// `pos`, below `f`, and a greedy repeat reads only units before `pos`.)
pub(crate) open spec fn rep_back_within<U: CodeUnit>(prog: Program<U>, s: Seq<U>, pc: int, pos: int, f: int) -> bool {
    rep_local(prog, pc) && (prog.insts@[pc] matches Inst::RepeatOne { mode, .. } && mode == RepeatMode::Lazy) ==> (
    local_item_spec(prog, s, pos, prog.insts@[pc + 1]) matches Some(e) ==> e <= f)
}

/// The instructions the VM spec covers so far (VS3): the local items,
/// anchors, word boundaries (UCP's too), the control items without memoization, and
/// `RepeatOne` over a local item ([`rep_local`]).
pub(crate) open spec fn specified_inst(inst: Inst) -> bool {
    local_item(inst) || inst is Assert || inst is WordBoundary || inst is UcpWordBoundary || inst is Jump || inst is Split
        || inst is Fail || inst is Match || inst is RepeatOne
}

/// Every instruction of `prog` is specified, and every `RepeatOne`
/// repeats a local item.
#[verifier::opaque]
pub(crate) open spec fn specified<U>(prog: Program<U>) -> bool {
    forall|i: int|
        0 <= i < prog.insts@.len() ==> specified_inst(#[trigger] prog.insts@[i]) && (prog.insts@[i] is RepeatOne ==> rep_local(prog, i))
}

/// `Machine::on_match`'s test: a match ending at `pos` stands, unless it
/// is empty where `NOTEMPTY` or `NOTEMPTY_ATSTART` forbid it, or does not
/// end at the window's end under `ENDANCHORED`.
pub(crate) open spec fn match_ok<U>(v: AttemptView<U>, pos: int) -> bool {
    !(v.start == pos && (v.notempty || (v.notempty_atstart && v.start == v.start_offset))) && !(v.endanchored
        && pos != v.s.len())
}

/// The attempt's run from instruction `pc` at `pos` with the choice
/// points `stack` (instruction, position), with `fuel` steps: `None` when
/// the fuel runs out or the program counter leaves the program, else the
/// match's span or no match. Each step is the specified one; a step that
/// fails backtracks to the last choice point ([`vm_back`]).
#[verifier::opaque]
pub(crate) open spec fn vm_run<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    pc: int,
    pos: int,
    stack: Seq<Choice>,
    fuel: nat,
) -> Option<Option<(int, int)>>
    decreases fuel, 0nat,
{
    if fuel == 0 || !(0 <= pc < prog.insts@.len()) {
        None
    } else {
        let f = (fuel - 1) as nat;
        let inst = prog.insts@[pc];
        match inst {
            Inst::Jump(t) => vm_run(prog, v, t as int, pos, stack, f),
            Inst::Split { first, second } => vm_run(prog, v, first as int, pos, stack.push(Choice::At(second as int, pos)), f),
            Inst::Fail => vm_back(prog, v, stack, f),
            Inst::Match => if match_ok(v, pos) {
                Some(Some((v.start, pos)))
            } else {
                vm_back(prog, v, stack, f)
            },
            Inst::Assert(a) => if anchor_spec(
                a,
                v.s,
                v.whole,
                v.true_end,
                v.notbol,
                v.noteol,
                v.start_offset,
                prog.newline,
                prog.utf,
                pos,
            ) {
                vm_run(prog, v, pc + 1, pos, stack, f)
            } else {
                vm_back(prog, v, stack, f)
            },
            Inst::WordBoundary { negated } => if boundary_spec(prog.tables, v.s, v.floor, prog.utf, pos, negated) {
                vm_run(prog, v, pc + 1, pos, stack, f)
            } else {
                vm_back(prog, v, stack, f)
            },
            Inst::UcpWordBoundary { negated } => if ucp_boundary_spec(v.s, v.floor, prog.utf, pos, negated) {
                vm_run(prog, v, pc + 1, pos, stack, f)
            } else {
                vm_back(prog, v, stack, f)
            },
            Inst::RepeatOne { min, max, mode } => vm_rep(prog, v, pc, rep_start(prog, v.s, pc, pos, min, max, mode), stack, f),
            _ => if local_item(inst) {
                match local_item_spec(prog, v.s, pos, inst) {
                    Some(e) => vm_run(prog, v, pc + 1, e, stack, f),
                    None => vm_back(prog, v, stack, f),
                }
            } else {
                None
            },
        }
    }
}

/// Backtracking in [`vm_run`]: no match with no choice point left, else
/// the run from the last one. A repeat's choice point takes a step of its
/// own ([`rep_back`]).
#[verifier::opaque]
pub(crate) open spec fn vm_back<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, stack: Seq<Choice>, fuel: nat) -> Option<
    Option<(int, int)>,
>
    decreases fuel, 1nat,
{
    if stack.len() == 0 {
        Some(None)
    } else {
        match stack.last() {
            Choice::At(pc, pos) => vm_run(prog, v, pc, pos, stack.drop_last(), fuel),
            Choice::Rep(pc, pos, aux) => if fuel == 0 {
                None
            } else {
                vm_rep(prog, v, pc, rep_back(prog, v.s, pc, pos, aux), stack.drop_last(), (fuel - 1) as nat)
            },
        }
    }
}

/// [`vm_run`] after the `RepeatOne` at `pc` answered `r`: on after the
/// item (`pc + 2`) with the next count's choice point pushed, or
/// backtracking.
#[verifier::opaque]
pub(crate) open spec fn vm_rep<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    pc: int,
    r: RepNext,
    stack: Seq<Choice>,
    fuel: nat,
) -> Option<Option<(int, int)>>
    decreases fuel, 2nat,
{
    match r {
        RepNext::Go(e, c) => vm_run(prog, v, pc + 2, e, push_opt(stack, c), fuel),
        RepNext::Fail => vm_back(prog, v, stack, fuel),
        RepNext::Stuck => None,
    }
}

/// The run of [`vm_run`] stays inside `[floor, f)` of the window `w`:
/// every step but a match stands at a position in it, a local item ends
/// by `f`, and a match ends by `f`. This is what a lazy attempt that
/// recorded nothing past the first fragment's end `f` did (LZ1, VS7).
#[verifier::opaque]
pub(crate) open spec fn run_within<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    pc: int,
    pos: int,
    stack: Seq<Choice>,
    fuel: nat,
    f: int,
) -> bool
    decreases fuel, 0nat,
{
    if fuel == 0 || !(0 <= pc < prog.insts@.len()) {
        true
    } else {
        let g = (fuel - 1) as nat;
        let inst = prog.insts@[pc];
        &&& v.floor <= pos
        &&& (if inst is Match {
            pos <= f
        } else {
            pos < f
        })
        &&& match inst {
            Inst::Jump(t) => run_within(prog, v, t as int, pos, stack, g, f),
            Inst::Split { first, second } => run_within(prog, v, first as int, pos, stack.push(Choice::At(second as int, pos)), g, f),
            Inst::Fail => back_within(prog, v, stack, g, f),
            Inst::Match => match_ok(v, pos) || back_within(prog, v, stack, g, f),
            Inst::Assert(a) => if anchor_spec(
                a,
                v.s,
                v.whole,
                v.true_end,
                v.notbol,
                v.noteol,
                v.start_offset,
                prog.newline,
                prog.utf,
                pos,
            ) {
                run_within(prog, v, pc + 1, pos, stack, g, f)
            } else {
                back_within(prog, v, stack, g, f)
            },
            Inst::WordBoundary { negated } => if boundary_spec(prog.tables, v.s, v.floor, prog.utf, pos, negated) {
                run_within(prog, v, pc + 1, pos, stack, g, f)
            } else {
                back_within(prog, v, stack, g, f)
            },
            Inst::UcpWordBoundary { negated } => if ucp_boundary_spec(v.s, v.floor, prog.utf, pos, negated) {
                run_within(prog, v, pc + 1, pos, stack, g, f)
            } else {
                back_within(prog, v, stack, g, f)
            },
            Inst::RepeatOne { min, max, mode } => rep_start_within(prog, v.s, pc, pos, min, max, mode, f) && rep_within(
                prog,
                v,
                pc,
                rep_start(prog, v.s, pc, pos, min, max, mode),
                stack,
                g,
                f,
            ),
            _ => local_item(inst) ==> match local_item_spec(prog, v.s, pos, inst) {
                Some(e) => e <= f && run_within(prog, v, pc + 1, e, stack, g, f),
                None => back_within(prog, v, stack, g, f),
            },
        }
    }
}

/// [`run_within`] after backtracking. Backtracking onto a repeat's choice
/// point stands at its run's end, inside `[floor, f)`.
#[verifier::opaque]
pub(crate) open spec fn back_within<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    stack: Seq<Choice>,
    fuel: nat,
    f: int,
) -> bool
    decreases fuel, 1nat,
{
    stack.len() == 0 || match stack.last() {
        Choice::At(pc, pos) => run_within(prog, v, pc, pos, stack.drop_last(), fuel, f),
        Choice::Rep(pc, pos, aux) => fuel == 0 || {
            &&& v.floor <= pos < f
            &&& rep_back_within(prog, v.s, pc, pos, f)
            &&& rep_within(prog, v, pc, rep_back(prog, v.s, pc, pos, aux), stack.drop_last(), (fuel - 1) as nat, f)
        },
    }
}

/// [`run_within`] after the `RepeatOne` at `pc` answered `r`.
#[verifier::opaque]
pub(crate) open spec fn rep_within<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    pc: int,
    r: RepNext,
    stack: Seq<Choice>,
    fuel: nat,
    f: int,
) -> bool
    decreases fuel, 2nat,
{
    match r {
        RepNext::Go(e, c) => run_within(prog, v, pc + 2, e, push_opt(stack, c), fuel, f),
        RepNext::Fail => back_within(prog, v, stack, fuel, f),
        RepNext::Stuck => true,
    }
}

/// The eager view of a lazy one: the window cut at the first fragment's
/// end `f`, with NOTEOL unless `f` is the true end, and the attempt's end
/// there when it cuts the window (VS-scs).
pub(crate) open spec fn cut_view<U>(v: AttemptView<U>, f: int) -> AttemptView<U> {
    AttemptView {
        s: v.s.subrange(0, f),
        noteol: v.noteol || f < v.true_end,
        end: if f < v.s.len() {
            f
        } else {
            v.end
        },
        ..v
    }
}

/// The run lemma (VS3): in UTF mode without ENDANCHORED, a run that stays
/// inside a valid stretch `[floor, f)` of the window, which ends where no
/// character starts, runs the same in the window cut at `f`. With the
/// exec run's refinement of [`vm_run`] (next), that is S-lz1-1 for
/// programs whose instructions are all [`specified`].
pub(crate) proof fn lemma_run_local<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    pc: int,
    pos: int,
    stack: Seq<Choice>,
    fuel: nat,
    f: int,
)
    requires
        prog.utf,
        !v.endanchored,
        0 <= v.floor <= f <= v.s.len() <= v.true_end,
        first_bad(v.s.subrange(v.floor, f)) == f - v.floor,
        f == v.s.len() || !U::spec_char_at(v.s, f),
        run_within(prog, v, pc, pos, stack, fuel, f),
    ensures
        vm_run(prog, cut_view(v, f), pc, pos, stack, fuel) == vm_run(prog, v, pc, pos, stack, fuel),
    decreases fuel, 0nat,
{
    reveal_with_fuel(vm_run, 1);
    reveal_with_fuel(vm_back, 1);
    reveal_with_fuel(vm_rep, 1);
    reveal_with_fuel(run_within, 1);
    reveal_with_fuel(back_within, 1);
    reveal_with_fuel(rep_within, 1);
    if fuel == 0 || !(0 <= pc < prog.insts@.len()) {
    } else {
        let g = (fuel - 1) as nat;
        let c = cut_view(v, f);
        let inst = prog.insts@[pc];
        match inst {
            Inst::Jump(t) => {
                lemma_run_local(prog, v, t as int, pos, stack, g, f);
            },
            Inst::Split { first, second } => {
                lemma_run_local(prog, v, first as int, pos, stack.push(Choice::At(second as int, pos)), g, f);
            },
            Inst::Fail => {
                lemma_back_local(prog, v, stack, g, f);
            },
            Inst::Match => {
                if !match_ok(v, pos) {
                    lemma_back_local(prog, v, stack, g, f);
                }
            },
            Inst::Assert(a) => {
                lemma_anchor_local(a, v.s, v.whole, v.floor, f, v.true_end, v.notbol, v.noteol, v.start_offset, prog.newline, pos);
                if anchor_spec(a, v.s, v.whole, v.true_end, v.notbol, v.noteol, v.start_offset, prog.newline, prog.utf, pos) {
                    lemma_run_local(prog, v, pc + 1, pos, stack, g, f);
                } else {
                    lemma_back_local(prog, v, stack, g, f);
                }
            },
            Inst::WordBoundary { negated } => {
                lemma_boundary_local(prog.tables, v.s, v.floor, f, true, pos, negated);
                if boundary_spec(prog.tables, v.s, v.floor, prog.utf, pos, negated) {
                    lemma_run_local(prog, v, pc + 1, pos, stack, g, f);
                } else {
                    lemma_back_local(prog, v, stack, g, f);
                }
            },
            Inst::UcpWordBoundary { negated } => {
                lemma_ucp_boundary_local(v.s, v.floor, f, true, pos, negated);
                if ucp_boundary_spec(v.s, v.floor, prog.utf, pos, negated) {
                    lemma_run_local(prog, v, pc + 1, pos, stack, g, f);
                } else {
                    lemma_back_local(prog, v, stack, g, f);
                }
            },
            Inst::RepeatOne { min, max, mode } => {
                lemma_rep_start_local(prog, v.s, v.floor, f, pc, pos, min, max, mode);
                lemma_rep_local(prog, v, pc, rep_start(prog, v.s, pc, pos, min, max, mode), stack, g, f);
            },
            _ => {
                if local_item(inst) {
                    lemma_local_item(prog, v.s, v.floor, f, pos, inst);
                    match local_item_spec(prog, v.s, pos, inst) {
                        Some(e) => {
                            lemma_run_local(prog, v, pc + 1, e, stack, g, f);
                        },
                        None => {
                            lemma_back_local(prog, v, stack, g, f);
                        },
                    }
                }
            },
        }
    }
}

/// [`lemma_run_local`] after backtracking.
pub(crate) proof fn lemma_back_local<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, stack: Seq<Choice>, fuel: nat, f: int)
    requires
        prog.utf,
        !v.endanchored,
        0 <= v.floor <= f <= v.s.len() <= v.true_end,
        first_bad(v.s.subrange(v.floor, f)) == f - v.floor,
        f == v.s.len() || !U::spec_char_at(v.s, f),
        back_within(prog, v, stack, fuel, f),
    ensures
        vm_back(prog, cut_view(v, f), stack, fuel) == vm_back(prog, v, stack, fuel),
    decreases fuel, 1nat,
{
    reveal_with_fuel(vm_run, 1);
    reveal_with_fuel(vm_back, 1);
    reveal_with_fuel(vm_rep, 1);
    reveal_with_fuel(run_within, 1);
    reveal_with_fuel(back_within, 1);
    reveal_with_fuel(rep_within, 1);
    if stack.len() > 0 {
        match stack.last() {
            Choice::At(pc, pos) => {
                lemma_run_local(prog, v, pc, pos, stack.drop_last(), fuel, f);
            },
            Choice::Rep(pc, pos, aux) => {
                if fuel > 0 {
                    lemma_rep_back_local(prog, v.s, v.floor, f, pc, pos, aux);
                    lemma_rep_local(prog, v, pc, rep_back(prog, v.s, pc, pos, aux), stack.drop_last(), (fuel - 1) as nat, f);
                }
            },
        }
    }
}

/// [`lemma_run_local`] after a `RepeatOne`'s answer.
pub(crate) proof fn lemma_rep_local<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    pc: int,
    r: RepNext,
    stack: Seq<Choice>,
    fuel: nat,
    f: int,
)
    requires
        prog.utf,
        !v.endanchored,
        0 <= v.floor <= f <= v.s.len() <= v.true_end,
        first_bad(v.s.subrange(v.floor, f)) == f - v.floor,
        f == v.s.len() || !U::spec_char_at(v.s, f),
        rep_within(prog, v, pc, r, stack, fuel, f),
    ensures
        vm_rep(prog, cut_view(v, f), pc, r, stack, fuel) == vm_rep(prog, v, pc, r, stack, fuel),
    decreases fuel, 2nat,
{
    reveal_with_fuel(vm_run, 1);
    reveal_with_fuel(vm_back, 1);
    reveal_with_fuel(vm_rep, 1);
    reveal_with_fuel(run_within, 1);
    reveal_with_fuel(back_within, 1);
    reveal_with_fuel(rep_within, 1);
    match r {
        RepNext::Go(e, c) => {
            lemma_run_local(prog, v, pc + 2, e, push_opt(stack, c), fuel, f);
        },
        RepNext::Fail => {
            lemma_back_local(prog, v, stack, fuel, f);
        },
        RepNext::Stuck => {},
    }
}

/// A backtracking frame as `vm_run` sees it: a choice point's instruction
/// and position, and a repeat's frame as its choice point (`Choice::Rep`).
pub(crate) open spec fn choice_of(f: Frame) -> Choice {
    match f {
        Frame::Choice { pc, pos, .. } => Choice::At(pc as int, pos as int),
        Frame::Repeat { pc, pos, aux, .. } => Choice::Rep(pc as int, pos as int, aux as int),
        _ => Choice::At(0, 0),
    }
}

/// The choice points of a backtracking stack as `vm_run` sees them
/// ([`choice_of`] of each frame).
#[verifier::opaque]
pub(crate) open spec fn choices(stack: Seq<Frame>) -> Seq<Choice> {
    Seq::new(stack.len(), |i: int| choice_of(stack[i]))
}

/// The trail mark of a frame a specified program's run pushes: a choice
/// point's or a repeat's.
pub(crate) open spec fn choice_mark(f: Frame) -> Option<int> {
    match f {
        Frame::Choice { trail, .. } => Some(trail as int),
        Frame::Repeat { trail, .. } => Some(trail as int),
        _ => None,
    }
}

/// Every frame of `stack` is a choice point or a repeat's frame with the
/// trail mark `t`.
#[verifier::opaque]
pub(crate) open spec fn all_choices(stack: Seq<Frame>, t: int) -> bool {
    forall|i: int| 0 <= i < stack.len() ==> choice_mark(#[trigger] stack[i]) == Some(t)
}

/// Every repeat's frame on `stack` has its run's end at or below `u`.
#[verifier::opaque]
pub(crate) open spec fn reps_used(stack: Seq<Frame>, u: int) -> bool {
    forall|i: int| 0 <= i < stack.len() ==> (#[trigger] stack[i] matches Frame::Repeat { pos, .. } ==> pos <= u)
}

/// `all_choices` and `reps_used` survive pushing a frame that keeps them,
/// popping, replacing the top and raising `u`.
pub(crate) proof fn lemma_all_choices_push_pop(stack: Seq<Frame>, f: Frame, t: int, u: int, u2: int)
    requires
        all_choices(stack, t),
    ensures
        stack.len() > 0 ==> choice_mark(stack.last()) == Some(t),
        choice_mark(f) == Some(t) ==> all_choices(stack.push(f), t),
        stack.len() > 0 ==> all_choices(stack.drop_last(), t),
        stack.len() > 0 && choice_mark(f) == Some(t) ==> all_choices(stack.drop_last().push(f), t),
        reps_used(stack, u) && u <= u2 ==> reps_used(stack, u2),
        reps_used(stack, u) && (f matches Frame::Repeat { pos, .. } ==> pos <= u) ==> reps_used(stack.push(f), u),
        reps_used(stack, u) && stack.len() > 0 ==> reps_used(stack.drop_last(), u),
        reps_used(stack, u) && stack.len() > 0 ==> (stack.last() matches Frame::Repeat { pos, .. } ==> pos <= u),
        reps_used(stack, u) && stack.len() > 0 && (f matches Frame::Repeat { pos, .. } ==> pos <= u) ==> reps_used(
            stack.drop_last().push(f),
            u,
        ),
{
    reveal(all_choices);
    reveal(reps_used);
    let p = stack.push(f);
    assert forall|i: int| 0 <= i < stack.len() implies p[i] == stack[i] by {}
    if stack.len() > 0 {
        let d = stack.drop_last();
        let q = d.push(f);
        assert forall|i: int| 0 <= i < d.len() implies d[i] == stack[i] && q[i] == stack[i] by {}
        assert(stack[stack.len() - 1] == stack.last());
    }
}

/// Pushing and popping frames is pushing and popping `choices`.
pub(crate) proof fn lemma_choices_push_frame(stack: Seq<Frame>, f: Frame)
    ensures
        choices(stack.push(f)) == choices(stack).push(choice_of(f)),
        stack.len() > 0 ==> choices(stack.drop_last()) == choices(stack).drop_last(),
        stack.len() > 0 ==> choices(stack).last() == choice_of(stack.last()),
        choices(stack).len() == stack.len(),
{
    reveal(choices);
    assert(choices(stack.push(f)) =~= choices(stack).push(choice_of(f)));
    if stack.len() > 0 {
        assert(choices(stack.drop_last()) =~= choices(stack).drop_last());
    }
}

/// Pushing and popping choice points is pushing and popping `choices`.
pub(crate) proof fn lemma_choices_push_pop(stack: Seq<Frame>, pc: u32, pos: usize, trail: usize)
    ensures
        choices(stack.push(Frame::Choice { pc, pos, trail })) == choices(stack).push(Choice::At(pc as int, pos as int)),
        stack.len() > 0 ==> choices(stack.drop_last()) == choices(stack).drop_last(),
        stack.len() > 0 ==> choices(stack).last() == choice_of(stack.last()),
        choices(stack).len() == stack.len(),
{
    lemma_choices_push_frame(stack, Frame::Choice { pc, pos, trail });
}

/// An instruction of a specified program is specified.
pub(crate) proof fn lemma_specified_at<U>(prog: Program<U>, i: int)
    requires
        specified(prog),
        0 <= i < prog.insts@.len(),
    ensures
        specified_inst(prog.insts@[i]),
        prog.insts@[i] is RepeatOne ==> rep_local(prog, i),
{
    reveal(specified);
}

/// An empty stack has no choice points, and all of them (none) carry any
/// trail mark.
pub(crate) proof fn lemma_choices_empty(s: Seq<Frame>, t: int, u: int)
    requires
        s.len() == 0,
    ensures
        choices(s) == Seq::<Choice>::empty(),
        all_choices(s, t),
        reps_used(s, u),
{
    reveal(choices);
    reveal(all_choices);
    reveal(reps_used);
    assert(choices(s) =~= Seq::<Choice>::empty());
}

/// Backtracking with no choice point left: no match, within any `f`.
pub(crate) proof fn lemma_back_empty<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, st: Seq<Choice>)
    requires
        st.len() == 0,
    ensures
        forall|k: nat| #[trigger] vm_back(prog, v, st, k) == Some(None::<(int, int)>),
        forall|k: nat, f: int| #[trigger] back_within(prog, v, st, k, f),
{
    reveal_with_fuel(vm_run, 1);
    reveal_with_fuel(vm_back, 1);
    reveal_with_fuel(vm_rep, 1);
    reveal_with_fuel(run_within, 1);
    reveal_with_fuel(back_within, 1);
    reveal_with_fuel(rep_within, 1);
}

/// Backtracking onto the choice point `At(pc, pos)` on top resumes there.
pub(crate) proof fn lemma_back_at<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, st: Seq<Choice>, pc: int, pos: int)
    requires
        st.len() > 0,
        st.last() == Choice::At(pc, pos),
    ensures
        forall|k: nat| #[trigger] vm_back(prog, v, st, k) == vm_run(prog, v, pc, pos, st.drop_last(), k),
        forall|k: nat, f: int| #[trigger] run_within(prog, v, pc, pos, st.drop_last(), k, f) ==> back_within(prog, v, st, k, f),
{
    reveal_with_fuel(vm_run, 1);
    reveal_with_fuel(vm_back, 1);
    reveal_with_fuel(vm_rep, 1);
    reveal_with_fuel(run_within, 1);
    reveal_with_fuel(back_within, 1);
    reveal_with_fuel(rep_within, 1);
}

/// Backtracking onto a repeat's choice point `Rep(pc, pos, aux)` on top,
/// whose next count goes on at `e` with the choice point `c`: one step,
/// and within `f` when it stands inside `[floor, f)`, its read is within
/// `f` and the run from `e` is.
pub(crate) proof fn lemma_back_rep_go<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    st: Seq<Choice>,
    pc: int,
    pos: int,
    aux: int,
    e: int,
    c: Option<Choice>,
)
    requires
        st.len() > 0,
        st.last() == Choice::Rep(pc, pos, aux),
        rep_back(prog, v.s, pc, pos, aux) == RepNext::Go(e, c),
    ensures
        forall|k: nat| #[trigger] vm_back(prog, v, st, k + 1) == vm_run(prog, v, pc + 2, e, push_opt(st.drop_last(), c), k),
        forall|k: nat, f: int|
            v.floor <= pos < f && rep_back_within(prog, v.s, pc, pos, f) && #[trigger] run_within(
                prog,
                v,
                pc + 2,
                e,
                push_opt(st.drop_last(), c),
                k,
                f,
            ) ==> back_within(prog, v, st, k + 1, f),
{
    reveal_with_fuel(vm_run, 1);
    reveal_with_fuel(vm_back, 1);
    reveal_with_fuel(vm_rep, 1);
    reveal_with_fuel(run_within, 1);
    reveal_with_fuel(back_within, 1);
    reveal_with_fuel(rep_within, 1);
    assert forall|k: nat| #[trigger] vm_back(prog, v, st, k + 1) == vm_run(prog, v, pc + 2, e, push_opt(st.drop_last(), c), k) by {}
    assert forall|k: nat, f: int|
        v.floor <= pos < f && rep_back_within(prog, v.s, pc, pos, f) && #[trigger] run_within(prog, v, pc + 2, e, push_opt(st.drop_last(), c), k, f)
            implies back_within(prog, v, st, k + 1, f) by {}
}

/// Backtracking onto a repeat's choice point `Rep(pc, pos, aux)` on top,
/// with no count left that matches: one step, and on to the choice point
/// below.
pub(crate) proof fn lemma_back_rep_fail<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    st: Seq<Choice>,
    pc: int,
    pos: int,
    aux: int,
)
    requires
        st.len() > 0,
        st.last() == Choice::Rep(pc, pos, aux),
        rep_back(prog, v.s, pc, pos, aux) == RepNext::Fail,
    ensures
        forall|k: nat| #[trigger] vm_back(prog, v, st, k + 1) == vm_back(prog, v, st.drop_last(), k),
        forall|k: nat, f: int|
            v.floor <= pos < f && rep_back_within(prog, v.s, pc, pos, f) && #[trigger] back_within(prog, v, st.drop_last(), k, f)
                ==> back_within(prog, v, st, k + 1, f),
{
    reveal_with_fuel(vm_run, 1);
    reveal_with_fuel(vm_back, 1);
    reveal_with_fuel(vm_rep, 1);
    reveal_with_fuel(run_within, 1);
    reveal_with_fuel(back_within, 1);
    reveal_with_fuel(rep_within, 1);
    assert forall|k: nat| #[trigger] vm_back(prog, v, st, k + 1) == vm_back(prog, v, st.drop_last(), k) by {}
    assert forall|k: nat, f: int|
        v.floor <= pos < f && rep_back_within(prog, v.s, pc, pos, f) && #[trigger] back_within(prog, v, st.drop_last(), k, f)
            implies back_within(prog, v, st, k + 1, f) by {}
}

/// A local item that fails at `pos` backtracks: one step.
pub(crate) proof fn lemma_item_fails<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, pc: int, pos: int, st: Seq<Choice>)
    requires
        0 <= pc < prog.insts@.len(),
        local_item(prog.insts@[pc]),
        local_item_spec(prog, v.s, pos, prog.insts@[pc]) is None,
    ensures
        forall|k: nat| #[trigger] vm_run(prog, v, pc, pos, st, k + 1) == vm_back(prog, v, st, k),
        forall|k: nat, f: int| v.floor <= pos < f && #[trigger] back_within(prog, v, st, k, f) ==> run_within(prog, v, pc, pos, st, k + 1, f),
{
    reveal_with_fuel(vm_run, 1);
    reveal_with_fuel(vm_back, 1);
    reveal_with_fuel(vm_rep, 1);
    reveal_with_fuel(run_within, 1);
    reveal_with_fuel(back_within, 1);
    reveal_with_fuel(rep_within, 1);
    assert forall|k: nat| #[trigger] vm_run(prog, v, pc, pos, st, k + 1) == vm_back(prog, v, st, k) by {}
    assert forall|k: nat, f: int| v.floor <= pos < f && #[trigger] back_within(prog, v, st, k, f) implies run_within(prog, v, pc, pos, st, k + 1, f) by {}
}

/// More fuel does not change a run that ended: `vm_run` with `n` steps
/// that reached an answer reaches the same one with any `m >= n`.
pub(crate) proof fn lemma_vm_run_mono<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    pc: int,
    pos: int,
    stack: Seq<Choice>,
    n: nat,
    m: nat,
)
    requires
        vm_run(prog, v, pc, pos, stack, n) is Some,
        n <= m,
    ensures
        vm_run(prog, v, pc, pos, stack, m) == vm_run(prog, v, pc, pos, stack, n),
    decreases n, 0nat,
{
    reveal_with_fuel(vm_run, 1);
    reveal_with_fuel(vm_back, 1);
    reveal_with_fuel(vm_rep, 1);
    if n == 0 || !(0 <= pc < prog.insts@.len()) {
    } else {
        let f = (n - 1) as nat;
        let g = (m - 1) as nat;
        let inst = prog.insts@[pc];
        match inst {
            Inst::Jump(t) => {
                lemma_vm_run_mono(prog, v, t as int, pos, stack, f, g);
            },
            Inst::Split { first, second } => {
                lemma_vm_run_mono(prog, v, first as int, pos, stack.push(Choice::At(second as int, pos)), f, g);
            },
            Inst::Fail => {
                lemma_vm_back_mono(prog, v, stack, f, g);
            },
            Inst::Match => {
                if !match_ok(v, pos) {
                    lemma_vm_back_mono(prog, v, stack, f, g);
                }
            },
            Inst::Assert(a) => {
                if anchor_spec(a, v.s, v.whole, v.true_end, v.notbol, v.noteol, v.start_offset, prog.newline, prog.utf, pos) {
                    lemma_vm_run_mono(prog, v, pc + 1, pos, stack, f, g);
                } else {
                    lemma_vm_back_mono(prog, v, stack, f, g);
                }
            },
            Inst::WordBoundary { negated } => {
                if boundary_spec(prog.tables, v.s, v.floor, prog.utf, pos, negated) {
                    lemma_vm_run_mono(prog, v, pc + 1, pos, stack, f, g);
                } else {
                    lemma_vm_back_mono(prog, v, stack, f, g);
                }
            },
            Inst::UcpWordBoundary { negated } => {
                if ucp_boundary_spec(v.s, v.floor, prog.utf, pos, negated) {
                    lemma_vm_run_mono(prog, v, pc + 1, pos, stack, f, g);
                } else {
                    lemma_vm_back_mono(prog, v, stack, f, g);
                }
            },
            Inst::RepeatOne { min, max, mode } => {
                lemma_vm_rep_mono(prog, v, pc, rep_start(prog, v.s, pc, pos, min, max, mode), stack, f, g);
            },
            _ => {
                if local_item(inst) {
                    match local_item_spec(prog, v.s, pos, inst) {
                        Some(e) => {
                            lemma_vm_run_mono(prog, v, pc + 1, e, stack, f, g);
                        },
                        None => {
                            lemma_vm_back_mono(prog, v, stack, f, g);
                        },
                    }
                }
            },
        }
    }
}

/// [`lemma_vm_run_mono`] after backtracking.
pub(crate) proof fn lemma_vm_back_mono<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    stack: Seq<Choice>,
    n: nat,
    m: nat,
)
    requires
        vm_back(prog, v, stack, n) is Some,
        n <= m,
    ensures
        vm_back(prog, v, stack, m) == vm_back(prog, v, stack, n),
    decreases n, 1nat,
{
    reveal_with_fuel(vm_run, 1);
    reveal_with_fuel(vm_back, 1);
    reveal_with_fuel(vm_rep, 1);
    if stack.len() > 0 {
        match stack.last() {
            Choice::At(pc, pos) => {
                lemma_vm_run_mono(prog, v, pc, pos, stack.drop_last(), n, m);
            },
            Choice::Rep(pc, pos, aux) => {
                if n > 0 {
                    lemma_vm_rep_mono(prog, v, pc, rep_back(prog, v.s, pc, pos, aux), stack.drop_last(), (n - 1) as nat, (m - 1) as nat);
                }
            },
        }
    }
}

/// [`lemma_vm_run_mono`] after a `RepeatOne`'s answer.
pub(crate) proof fn lemma_vm_rep_mono<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    pc: int,
    r: RepNext,
    stack: Seq<Choice>,
    n: nat,
    m: nat,
)
    requires
        vm_rep(prog, v, pc, r, stack, n) is Some,
        n <= m,
    ensures
        vm_rep(prog, v, pc, r, stack, m) == vm_rep(prog, v, pc, r, stack, n),
    decreases n, 2nat,
{
    reveal_with_fuel(vm_run, 1);
    reveal_with_fuel(vm_back, 1);
    reveal_with_fuel(vm_rep, 1);
    match r {
        RepNext::Go(e, c) => {
            lemma_vm_run_mono(prog, v, pc + 2, e, push_opt(stack, c), n, m);
        },
        RepNext::Fail => {
            lemma_vm_back_mono(prog, v, stack, n, m);
        },
        RepNext::Stuck => {},
    }
}

/// A run's answer does not depend on the fuel that reached it.
pub(crate) proof fn lemma_vm_run_det<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    pc: int,
    pos: int,
    stack: Seq<Choice>,
    n1: nat,
    n2: nat,
)
    requires
        vm_run(prog, v, pc, pos, stack, n1) is Some,
        vm_run(prog, v, pc, pos, stack, n2) is Some,
    ensures
        vm_run(prog, v, pc, pos, stack, n1) == vm_run(prog, v, pc, pos, stack, n2),
{
    if n1 <= n2 {
        lemma_vm_run_mono(prog, v, pc, pos, stack, n1, n2);
    } else {
        lemma_vm_run_mono(prog, v, pc, pos, stack, n2, n1);
    }
}

/// An attempt decides as the eager one (S-lz1-1 for one attempt of a
/// specified program): if the lazy attempt's run reached `x` and stayed
/// within any `f` past `right` (`exec_attempt`'s guarantee), `right` is
/// below the first fragment's end `f0`, and the eager attempt's run on
/// the cut view reached `y`, then `x == y`. The premises on the window are
/// LZ1's: `[floor, f0)` is valid and no character starts at `f0`.
pub(crate) proof fn lemma_attempt_as_eager<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    at: int,
    f0: int,
    right: int,
    x: Option<(int, int)>,
    y: Option<(int, int)>,
)
    requires
        prog.utf,
        !v.endanchored,
        0 <= v.floor <= f0 <= v.s.len() <= v.true_end,
        first_bad(v.s.subrange(v.floor, f0)) == f0 - v.floor,
        f0 == v.s.len() || !U::spec_char_at(v.s, f0),
        right < f0,
        exists|n: nat|
            vm_run(prog, v, 0, at, Seq::<Choice>::empty(), n) == Some(x) && forall|f: int|
                right < f ==> #[trigger] run_within(prog, v, 0, at, Seq::<Choice>::empty(), n, f),
        exists|n: nat| vm_run(prog, cut_view(v, f0), 0, at, Seq::<Choice>::empty(), n) == Some(y),
    ensures
        x == y,
{
    let e = Seq::<Choice>::empty();
    let n1 = choose|n: nat|
        vm_run(prog, v, 0, at, e, n) == Some(x) && forall|f: int| right < f ==> #[trigger] run_within(prog, v, 0, at, e, n, f);
    let n2 = choose|n: nat| vm_run(prog, cut_view(v, f0), 0, at, e, n) == Some(y);
    assert(run_within(prog, v, 0, at, e, n1, f0));
    lemma_run_local(prog, v, 0, at, e, n1, f0);
    lemma_vm_run_det(prog, cut_view(v, f0), 0, at, e, n1, n2);
}

/// The attempt view `v` for an attempt at `at` (the match's start).
pub(crate) open spec fn view_at<U>(v: AttemptView<U>, at: int) -> AttemptView<U> {
    AttemptView { start: at, ..v }
}

/// What an attempt at `at` over `v` answers, if its run ends: a match's
/// span or no match.
pub(crate) open spec fn attempt_answer<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, at: int) -> Option<
    Option<(int, int)>,
> {
    if exists|n: nat| #[trigger] vm_run(prog, v, 0, at, Seq::<Choice>::empty(), n) is Some {
        vm_run(
            prog,
            v,
            0,
            at,
            Seq::<Choice>::empty(),
            choose|n: nat| #[trigger] vm_run(prog, v, 0, at, Seq::<Choice>::empty(), n) is Some,
        )
    } else {
        None
    }
}

/// Where the search tries next after a failed attempt at `at` of the
/// window `s`: past the character there (`Search::next_char`).
pub(crate) open spec fn next_start<U: CodeUnit>(s: Seq<U>, utf: bool, at: int) -> int {
    match next_char_end_spec(s, utf, at) {
        Some(e) => e,
        None => at + 1,
    }
}

/// The plain start-position search over the attempt view `v` (no start
/// optimizations, unanchored, no FIRSTLINE, no CRLF advance): each start
/// from `at` to `end` in turn, moving past one character after an
/// attempt with no match, until one matches. `None` when an attempt's run
/// does not end.
pub(crate) open spec fn search_spec<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, at: int, end: int) -> Option<
    Option<(int, int)>,
>
    decreases end + 1 - at,
{
    if at > end || at < 0 {
        Some(None)
    } else {
        match attempt_answer(prog, view_at(v, at), at) {
            Some(Some(m)) => Some(Some(m)),
            Some(None) => if next_start(v.s, prog.utf, at) > end {
                Some(None)
            } else if next_start(v.s, prog.utf, at) > at {
                search_spec(prog, v, next_start(v.s, prog.utf, at), end)
            } else {
                None
            },
            None => None,
        }
    }
}

/// An attempt at `at` over `v` stands within `f`: its run ends, and stays
/// inside `f` on the way (`run_within`).
pub(crate) open spec fn stands<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, at: int, f: int) -> bool {
    exists|n: nat|
        #[trigger] vm_run(prog, v, 0, at, Seq::<Choice>::empty(), n) is Some && run_within(
            prog,
            v,
            0,
            at,
            Seq::<Choice>::empty(),
            n,
            f,
        )
}

/// Every attempt [`search_spec`] makes from `at` until it decides stands
/// within `f`.
pub(crate) open spec fn stands_along<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, at: int, end: int, f: int) -> bool
    decreases end + 1 - at,
{
    if at > end || at < 0 {
        true
    } else {
        &&& stands(prog, view_at(v, at), at, f)
        &&& (attempt_answer(prog, view_at(v, at), at) == Some(None::<(int, int)>) && next_start(v.s, prog.utf, at) > at
            && next_start(v.s, prog.utf, at) <= end ==> stands_along(prog, v, next_start(v.s, prog.utf, at), end, f))
    }
}

/// An attempt that stands within `f` answers the same on the view cut at
/// `f`.
pub(crate) proof fn lemma_attempt_answer_local<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, at: int, f: int)
    requires
        prog.utf,
        !v.endanchored,
        0 <= v.floor <= f <= v.s.len() <= v.true_end,
        first_bad(v.s.subrange(v.floor, f)) == f - v.floor,
        f == v.s.len() || !U::spec_char_at(v.s, f),
        stands(prog, view_at(v, at), at, f),
    ensures
        attempt_answer(prog, view_at(cut_view(v, f), at), at) == attempt_answer(prog, view_at(v, at), at),
        attempt_answer(prog, view_at(v, at), at) is Some,
{
    let e = Seq::<Choice>::empty();
    let w = view_at(v, at);
    let c = view_at(cut_view(v, f), at);
    assert(c == cut_view(w, f));
    let n = choose|n: nat| #[trigger] vm_run(prog, w, 0, at, e, n) is Some && run_within(prog, w, 0, at, e, n, f);
    lemma_run_local(prog, w, 0, at, e, n, f);
    assert(vm_run(prog, c, 0, at, e, n) is Some);
    let nw = choose|n: nat| #[trigger] vm_run(prog, w, 0, at, e, n) is Some;
    let nc = choose|n: nat| #[trigger] vm_run(prog, c, 0, at, e, n) is Some;
    lemma_vm_run_det(prog, w, 0, at, e, n, nw);
    lemma_vm_run_det(prog, c, 0, at, e, n, nc);
}

/// An attempt that stands within `f` starts at or below `f`.
pub(crate) proof fn lemma_stands_at<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, at: int, f: int)
    requires
        stands(prog, v, at, f),
    ensures
        at <= f,
{
    let e = Seq::<Choice>::empty();
    let n = choose|n: nat| #[trigger] vm_run(prog, v, 0, at, e, n) is Some && run_within(prog, v, 0, at, e, n, f);
    reveal_with_fuel(vm_run, 1);
    reveal_with_fuel(run_within, 1);
    assert(n > 0);
}

/// The search lemma (VS7): in UTF mode without ENDANCHORED, a search over
/// the lazy view whose attempts all stand within the first fragment's end
/// `f` until it finds a match finds the same match as the search over the
/// eager view (`cut_view`) from the same start to `f`.
pub(crate) proof fn lemma_search_as_eager<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, at: int, end: int, f: int)
    requires
        prog.utf,
        !v.endanchored,
        0 <= v.floor <= f <= v.s.len() <= v.true_end,
        f <= end,
        first_bad(v.s.subrange(v.floor, f)) == f - v.floor,
        f == v.s.len() || !U::spec_char_at(v.s, f),
        stands_along(prog, v, at, end, f),
        search_spec(prog, v, at, end) matches Some(Some(_)),
    ensures
        search_spec(prog, cut_view(v, f), at, f) == search_spec(prog, v, at, end),
    decreases end + 1 - at,
{
    if at > end || at < 0 {
    } else {
        lemma_stands_at(prog, view_at(v, at), at, f);
        lemma_attempt_answer_local(prog, v, at, f);
        let c = cut_view(v, f);
        match attempt_answer(prog, view_at(v, at), at) {
            Some(Some(m)) => {},
            Some(None) => {
                let nx = next_start(v.s, prog.utf, at);
                if nx > at {
                    // The next attempt stands too, so it starts by `f`, and
                    // the character at `at` ends there in both windows.
                    if nx <= end {
                        assert(stands_along(prog, v, nx, end, f));
                        assert(stands(prog, view_at(v, nx), nx, f));
                        lemma_stands_at(prog, view_at(v, nx), nx, f);
                    }
                    if at < f && nx <= end {
                        lemma_across_local(v.s, f, at + 1);
                        assert(next_start(c.s, prog.utf, at) == nx);
                    }
                    if nx <= end {
                        lemma_search_as_eager(prog, v, nx, end, f);
                    }
                }
            },
            None => {},
        }
    }
}


/// The first success of an attempt in priority order (VS3b): the end of
/// the first path from `pc` at `pos` that reaches a standing `Match`,
/// trying a `Split`'s first branch before its second; `Some(None)` when
/// no path matches; `None` when the fuel (the depth of a path) runs out
/// or the program counter leaves the program. It is `vm_run` without the
/// backtracking stack: [`lemma_first_run`] and [`lemma_run_first`] relate
/// the two.
#[verifier::opaque]
pub(crate) open spec fn vm_first<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, pc: int, pos: int, fuel: nat) -> Option<
    Option<int>,
>
    decreases fuel, 0nat,
{
    if fuel == 0 || !(0 <= pc < prog.insts@.len()) {
        None
    } else {
        let f = (fuel - 1) as nat;
        let inst = prog.insts@[pc];
        match inst {
            Inst::Jump(t) => vm_first(prog, v, t as int, pos, f),
            Inst::Split { first, second } => match vm_first(prog, v, first as int, pos, f) {
                Some(Some(e)) => Some(Some(e)),
                Some(None) => vm_first(prog, v, second as int, pos, f),
                None => None,
            },
            Inst::Fail => Some(None),
            Inst::Match => if match_ok(v, pos) {
                Some(Some(pos))
            } else {
                Some(None)
            },
            Inst::Assert(a) => if anchor_spec(
                a,
                v.s,
                v.whole,
                v.true_end,
                v.notbol,
                v.noteol,
                v.start_offset,
                prog.newline,
                prog.utf,
                pos,
            ) {
                vm_first(prog, v, pc + 1, pos, f)
            } else {
                Some(None)
            },
            Inst::WordBoundary { negated } => if boundary_spec(prog.tables, v.s, v.floor, prog.utf, pos, negated) {
                vm_first(prog, v, pc + 1, pos, f)
            } else {
                Some(None)
            },
            Inst::UcpWordBoundary { negated } => if ucp_boundary_spec(v.s, v.floor, prog.utf, pos, negated) {
                vm_first(prog, v, pc + 1, pos, f)
            } else {
                Some(None)
            },
            Inst::RepeatOne { min, max, mode } => vm_first_rep(prog, v, pc, rep_start(prog, v.s, pc, pos, min, max, mode), f),
            _ => if local_item(inst) {
                match local_item_spec(prog, v.s, pos, inst) {
                    Some(e) => vm_first(prog, v, pc + 1, e, f),
                    None => Some(None),
                }
            } else {
                None
            },
        }
    }
}

/// [`vm_first`] after the `RepeatOne` at `pc` answered `r` (VS3b): the
/// first success after the repeat (`pc + 2`) at the count it took, and if
/// there is none, the next count's, from its choice point; no match when
/// the repeat fails.
#[verifier::opaque]
pub(crate) open spec fn vm_first_rep<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, pc: int, r: RepNext, fuel: nat) -> Option<
    Option<int>,
>
    decreases fuel, 1nat,
{
    match r {
        RepNext::Stuck => None,
        RepNext::Fail => Some(None),
        RepNext::Go(e, ch) => match vm_first(prog, v, pc + 2, e, fuel) {
            Some(Some(x)) => Some(Some(x)),
            None => None,
            Some(None) => match ch {
                None => Some(None),
                Some(Choice::At(p, b)) => vm_first(prog, v, p, b, fuel),
                Some(Choice::Rep(p, b, aux)) => if fuel == 0 {
                    None
                } else {
                    vm_first_rep(prog, v, p, rep_back(prog, v.s, p, b, aux), (fuel - 1) as nat)
                },
            },
        },
    }
}

/// [`lemma_vm_first_mono`] for a repeat's answer.
pub(crate) proof fn lemma_vm_first_rep_mono<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, pc: int, r: RepNext, n: nat, m: nat)
    requires
        vm_first_rep(prog, v, pc, r, n) is Some,
        n <= m,
    ensures
        vm_first_rep(prog, v, pc, r, m) == vm_first_rep(prog, v, pc, r, n),
    decreases n, 1nat,
{
    reveal_with_fuel(vm_first_rep, 1);
    reveal_with_fuel(vm_first, 1);
    match r {
        RepNext::Go(e, ch) => {
            lemma_vm_first_mono(prog, v, pc + 2, e, n, m);
            if vm_first(prog, v, pc + 2, e, n) == Some(None::<int>) {
                match ch {
                    Some(Choice::At(p, b)) => {
                        lemma_vm_first_mono(prog, v, p, b, n, m);
                    },
                    Some(Choice::Rep(p, b, aux)) => {
                        if n > 0 {
                            lemma_vm_first_rep_mono(
                                prog,
                                v,
                                p,
                                rep_back(prog, v.s, p, b, aux),
                                (n - 1) as nat,
                                (m - 1) as nat,
                            );
                        }
                    },
                    None => {},
                }
            }
        },
        _ => {},
    }
}

/// More fuel does not change a first success that ended.
pub(crate) proof fn lemma_vm_first_mono<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, pc: int, pos: int, n: nat, m: nat)
    requires
        vm_first(prog, v, pc, pos, n) is Some,
        n <= m,
    ensures
        vm_first(prog, v, pc, pos, m) == vm_first(prog, v, pc, pos, n),
    decreases n, 0nat,
{
    reveal_with_fuel(vm_first, 1);
    reveal_with_fuel(vm_first_rep, 1);
    if n == 0 || !(0 <= pc < prog.insts@.len()) {
    } else {
        let f = (n - 1) as nat;
        let g = (m - 1) as nat;
        let inst = prog.insts@[pc];
        match inst {
            Inst::Jump(t) => {
                lemma_vm_first_mono(prog, v, t as int, pos, f, g);
            },
            Inst::Split { first, second } => {
                lemma_vm_first_mono(prog, v, first as int, pos, f, g);
                if vm_first(prog, v, first as int, pos, f) == Some(None::<int>) {
                    lemma_vm_first_mono(prog, v, second as int, pos, f, g);
                }
            },
            Inst::Assert(a) => {
                if anchor_spec(a, v.s, v.whole, v.true_end, v.notbol, v.noteol, v.start_offset, prog.newline, prog.utf, pos) {
                    lemma_vm_first_mono(prog, v, pc + 1, pos, f, g);
                }
            },
            Inst::WordBoundary { negated } => {
                if boundary_spec(prog.tables, v.s, v.floor, prog.utf, pos, negated) {
                    lemma_vm_first_mono(prog, v, pc + 1, pos, f, g);
                }
            },
            Inst::UcpWordBoundary { negated } => {
                if ucp_boundary_spec(v.s, v.floor, prog.utf, pos, negated) {
                    lemma_vm_first_mono(prog, v, pc + 1, pos, f, g);
                }
            },
            Inst::RepeatOne { min, max, mode } => {
                lemma_vm_first_rep_mono(prog, v, pc, rep_start(prog, v.s, pc, pos, min, max, mode), f, g);
            },
            _ => {
                if local_item(inst) {
                    if let Some(e) = local_item_spec(prog, v.s, pos, inst) {
                        lemma_vm_first_mono(prog, v, pc + 1, e, f, g);
                    }
                }
            },
        }
    }
}

/// What `vm_run` does with a first success `x` over the stack `stack`,
/// with `rest` fuel left past the steps the attempt's own paths take:
/// the match's span, or backtracking into `stack`.
pub(crate) open spec fn first_then<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    x: Option<int>,
    stack: Seq<Choice>,
    rest: nat,
) -> Option<Option<(int, int)>> {
    match x {
        Some(e) => Some(Some((v.start, e))),
        None => vm_back(prog, v, stack, rest),
    }
}

/// `vm_run` from `pc` at `pos` over `stack` takes `k` steps on the
/// attempt's own paths to its first success `x`: with less fuel it ends
/// nowhere, and with `F >= k` it is [`first_then`] with `F - k` left.
pub(crate) open spec fn ends_after<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    pc: int,
    pos: int,
    stack: Seq<Choice>,
    x: Option<int>,
    k: nat,
) -> bool {
    &&& forall|F: nat| F < k ==> #[trigger] vm_run(prog, v, pc, pos, stack, F) is None
    &&& forall|F: nat| F >= k ==> #[trigger] vm_run(prog, v, pc, pos, stack, F) == first_then(prog, v, x, stack, (F - k) as nat)
}

/// A backtracking stack machine is depth-first search (VS3b): if the first
/// success from `pc` at `pos` is `x`, then `vm_run` from there over any
/// stack takes some `k` steps on the attempt's own paths before it gives
/// `x`'s span or, when `x` is no match, backtracks into the stack.
pub(crate) proof fn lemma_first_run<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    pc: int,
    pos: int,
    stack: Seq<Choice>,
    f: nat,
)
    requires
        vm_first(prog, v, pc, pos, f) is Some,
    ensures
        exists|k: nat| #[trigger] ends_after(prog, v, pc, pos, stack, vm_first(prog, v, pc, pos, f)->0, k),
    decreases f, 1nat,
{
    reveal_with_fuel(vm_first, 1);
    reveal_with_fuel(vm_run, 1);
    reveal_with_fuel(vm_back, 1);
    reveal_with_fuel(vm_first_rep, 1);
    reveal_with_fuel(vm_rep, 1);
    let g = (f - 1) as nat;
    let inst = prog.insts@[pc];
    let x = vm_first(prog, v, pc, pos, f)->0;
    match inst {
        Inst::Jump(t) => {
            lemma_first_run_next(prog, v, pc, pos, t as int, pos, stack, f);
        },
        Inst::RepeatOne { min, max, mode } => {
            let rs = rep_start(prog, v.s, pc, pos, min, max, mode);
            lemma_first_rep(prog, v, pc, rs, stack, g);
            let k1 = choose|k: nat| #[trigger] ends_after_rep(prog, v, pc, rs, stack, x, k);
            assert forall|F: nat| F < k1 + 1 implies #[trigger] vm_run(prog, v, pc, pos, stack, F) is None by {
                if F > 0 {
                    assert(vm_rep(prog, v, pc, rs, stack, (F - 1) as nat) is None);
                }
            }
            assert forall|F: nat| F >= k1 + 1 implies #[trigger] vm_run(prog, v, pc, pos, stack, F) == first_then(
                prog,
                v,
                x,
                stack,
                (F - (k1 + 1)) as nat,
            ) by {
                assert(vm_rep(prog, v, pc, rs, stack, (F - 1) as nat) == first_then(prog, v, x, stack, ((F - 1) - k1) as nat));
            }
            assert(ends_after(prog, v, pc, pos, stack, x, k1 + 1));
        },
        Inst::Split { first, second } => {
            let st1 = stack.push(Choice::At(second as int, pos));
            lemma_first_run(prog, v, first as int, pos, st1, g);
            let x1 = vm_first(prog, v, first as int, pos, g)->0;
            let k1 = choose|k: nat| #[trigger] ends_after(prog, v, first as int, pos, st1, x1, k);
            assert(st1.last() == Choice::At(second as int, pos) && st1.drop_last() =~= stack);
            if x1 is Some {
                assert forall|F: nat| F < k1 + 1 implies #[trigger] vm_run(prog, v, pc, pos, stack, F) is None by {
                    if F > 0 {
                        assert(vm_run(prog, v, first as int, pos, st1, (F - 1) as nat) is None);
                    }
                }
                assert forall|F: nat| F >= k1 + 1 implies #[trigger] vm_run(prog, v, pc, pos, stack, F) == first_then(
                    prog,
                    v,
                    x,
                    stack,
                    (F - (k1 + 1)) as nat,
                ) by {
                    assert(vm_run(prog, v, first as int, pos, st1, (F - 1) as nat) == first_then(
                        prog,
                        v,
                        x1,
                        st1,
                        ((F - 1) - k1) as nat,
                    ));
                }
                assert(ends_after(prog, v, pc, pos, stack, x, k1 + 1));
            } else {
                lemma_first_run(prog, v, second as int, pos, stack, g);
                let x2 = vm_first(prog, v, second as int, pos, g)->0;
                let k2 = choose|k: nat| #[trigger] ends_after(prog, v, second as int, pos, stack, x2, k);
                let k = k1 + k2 + 1;
                assert forall|F: nat| F < k implies #[trigger] vm_run(prog, v, pc, pos, stack, F) is None by {
                    if F > 0 {
                        let G = (F - 1) as nat;
                        if G >= k1 {
                            assert(vm_run(prog, v, first as int, pos, st1, G) == vm_back(prog, v, st1, (G - k1) as nat));
                            assert(vm_run(prog, v, second as int, pos, stack, (G - k1) as nat) is None);
                        } else {
                            assert(vm_run(prog, v, first as int, pos, st1, G) is None);
                        }
                    }
                }
                assert forall|F: nat| F >= k implies #[trigger] vm_run(prog, v, pc, pos, stack, F) == first_then(
                    prog,
                    v,
                    x,
                    stack,
                    (F - k) as nat,
                ) by {
                    let G = (F - 1) as nat;
                    assert(vm_run(prog, v, first as int, pos, st1, G) == vm_back(prog, v, st1, (G - k1) as nat));
                    assert(vm_run(prog, v, second as int, pos, stack, (G - k1) as nat) == first_then(
                        prog,
                        v,
                        x2,
                        stack,
                        ((G - k1) - k2) as nat,
                    ));
                }
                assert(ends_after(prog, v, pc, pos, stack, x, k));
            }
        },
        Inst::Assert(a) => {
            if anchor_spec(a, v.s, v.whole, v.true_end, v.notbol, v.noteol, v.start_offset, prog.newline, prog.utf, pos) {
                lemma_first_run_next(prog, v, pc, pos, pc + 1, pos, stack, f);
            } else {
                lemma_first_run_fail(prog, v, pc, pos, stack, f);
            }
        },
        Inst::WordBoundary { negated } => {
            if boundary_spec(prog.tables, v.s, v.floor, prog.utf, pos, negated) {
                lemma_first_run_next(prog, v, pc, pos, pc + 1, pos, stack, f);
            } else {
                lemma_first_run_fail(prog, v, pc, pos, stack, f);
            }
        },
        Inst::UcpWordBoundary { negated } => {
            if ucp_boundary_spec(v.s, v.floor, prog.utf, pos, negated) {
                lemma_first_run_next(prog, v, pc, pos, pc + 1, pos, stack, f);
            } else {
                lemma_first_run_fail(prog, v, pc, pos, stack, f);
            }
        },
        Inst::Fail => {
            lemma_first_run_fail(prog, v, pc, pos, stack, f);
        },
        Inst::Match => {
            if match_ok(v, pos) {
                assert forall|F: nat| F < 1 implies #[trigger] vm_run(prog, v, pc, pos, stack, F) is None by {}
                assert forall|F: nat| F >= 1 implies #[trigger] vm_run(prog, v, pc, pos, stack, F) == first_then(
                    prog,
                    v,
                    x,
                    stack,
                    (F - 1) as nat,
                ) by {}
                assert(ends_after(prog, v, pc, pos, stack, x, 1));
            } else {
                lemma_first_run_fail(prog, v, pc, pos, stack, f);
            }
        },
        _ => {
            match local_item_spec(prog, v.s, pos, inst) {
                Some(e) => {
                    lemma_first_run_next(prog, v, pc, pos, pc + 1, e, stack, f);
                },
                None => {
                    lemma_first_run_fail(prog, v, pc, pos, stack, f);
                },
            }
        },
    }
}

/// [`lemma_first_run`] for an instruction at `pc` that goes on to
/// `(npc, npos)` in both `vm_first` and `vm_run`.
proof fn lemma_first_run_next<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    pc: int,
    pos: int,
    npc: int,
    npos: int,
    stack: Seq<Choice>,
    f: nat,
)
    requires
        f > 0,
        vm_first(prog, v, pc, pos, f) == vm_first(prog, v, npc, npos, (f - 1) as nat),
        vm_first(prog, v, pc, pos, f) is Some,
        forall|F: nat| F > 0 ==> #[trigger] vm_run(prog, v, pc, pos, stack, F) == vm_run(prog, v, npc, npos, stack, (F - 1) as nat),
        vm_run(prog, v, pc, pos, stack, 0) is None,
    ensures
        exists|k: nat| #[trigger] ends_after(prog, v, pc, pos, stack, vm_first(prog, v, pc, pos, f)->0, k),
    decreases f, 0nat,
{
    let g = (f - 1) as nat;
    let x = vm_first(prog, v, pc, pos, f)->0;
    lemma_first_run(prog, v, npc, npos, stack, g);
    let k1 = choose|k: nat| #[trigger] ends_after(prog, v, npc, npos, stack, x, k);
    assert forall|F: nat| F < k1 + 1 implies #[trigger] vm_run(prog, v, pc, pos, stack, F) is None by {
        if F > 0 {
            assert(vm_run(prog, v, npc, npos, stack, (F - 1) as nat) is None);
        }
    }
    assert forall|F: nat| F >= k1 + 1 implies #[trigger] vm_run(prog, v, pc, pos, stack, F) == first_then(
        prog,
        v,
        x,
        stack,
        (F - (k1 + 1)) as nat,
    ) by {
        assert(vm_run(prog, v, npc, npos, stack, (F - 1) as nat) == first_then(prog, v, x, stack, ((F - 1) - k1) as nat));
    }
    assert(ends_after(prog, v, pc, pos, stack, x, k1 + 1));
}

/// [`lemma_first_run`] for an instruction at `pc` that fails: no match in
/// one step, and `vm_run` backtracks.
proof fn lemma_first_run_fail<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, pc: int, pos: int, stack: Seq<Choice>, f: nat)
    requires
        vm_first(prog, v, pc, pos, f) == Some(None::<int>),
        forall|F: nat| F > 0 ==> #[trigger] vm_run(prog, v, pc, pos, stack, F) == vm_back(prog, v, stack, (F - 1) as nat),
        vm_run(prog, v, pc, pos, stack, 0) is None,
    ensures
        exists|k: nat| #[trigger] ends_after(prog, v, pc, pos, stack, vm_first(prog, v, pc, pos, f)->0, k),
{
    let x = vm_first(prog, v, pc, pos, f)->0;
    assert forall|F: nat| F < 1 implies #[trigger] vm_run(prog, v, pc, pos, stack, F) is None by {}
    assert forall|F: nat| F >= 1 implies #[trigger] vm_run(prog, v, pc, pos, stack, F) == first_then(
        prog,
        v,
        x,
        stack,
        (F - 1) as nat,
    ) by {}
    assert(ends_after(prog, v, pc, pos, stack, x, 1));
}

/// [`ends_after`] for a `RepeatOne`'s answer `r` at `pc`.
pub(crate) open spec fn ends_after_rep<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    pc: int,
    r: RepNext,
    stack: Seq<Choice>,
    x: Option<int>,
    k: nat,
) -> bool {
    &&& forall|F: nat| F < k ==> #[trigger] vm_rep(prog, v, pc, r, stack, F) is None
    &&& forall|F: nat| F >= k ==> #[trigger] vm_rep(prog, v, pc, r, stack, F) == first_then(prog, v, x, stack, (F - k) as nat)
}

/// [`lemma_first_run`] for a repeat (VS3b): from the first success over a
/// `RepeatOne`'s counts, `vm_rep` over any stack takes some steps, then
/// gives its span or backtracks into the stack.
pub(crate) proof fn lemma_first_rep<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    pc: int,
    r: RepNext,
    stack: Seq<Choice>,
    f: nat,
)
    requires
        vm_first_rep(prog, v, pc, r, f) is Some,
    ensures
        exists|k: nat| #[trigger] ends_after_rep(prog, v, pc, r, stack, vm_first_rep(prog, v, pc, r, f)->0, k),
    decreases f, 2nat,
{
    reveal_with_fuel(vm_first_rep, 1);
    reveal_with_fuel(vm_first, 1);
    reveal_with_fuel(vm_rep, 1);
    reveal_with_fuel(vm_run, 1);
    reveal_with_fuel(vm_back, 1);
    let x = vm_first_rep(prog, v, pc, r, f)->0;
    match r {
        RepNext::Fail => {
            assert forall|F: nat| F >= 0 implies #[trigger] vm_rep(prog, v, pc, r, stack, F) == first_then(
                prog,
                v,
                x,
                stack,
                (F - 0) as nat,
            ) by {}
            assert(ends_after_rep(prog, v, pc, r, stack, x, 0));
        },
        RepNext::Stuck => {},
        RepNext::Go(e, ch) => {
            let st = push_opt(stack, ch);
            lemma_first_run(prog, v, pc + 2, e, st, f);
            let x1 = vm_first(prog, v, pc + 2, e, f)->0;
            let k1 = choose|k: nat| #[trigger] ends_after(prog, v, pc + 2, e, st, x1, k);
            assert forall|F: nat| #[trigger] vm_rep(prog, v, pc, r, stack, F) == vm_run(prog, v, pc + 2, e, st, F) by {}
            if x1 is Some || ch is None {
                assert forall|F: nat| F < k1 implies #[trigger] vm_rep(prog, v, pc, r, stack, F) is None by {
                    assert(vm_run(prog, v, pc + 2, e, st, F) is None);
                }
                assert forall|F: nat| F >= k1 implies #[trigger] vm_rep(prog, v, pc, r, stack, F) == first_then(
                    prog,
                    v,
                    x,
                    stack,
                    (F - k1) as nat,
                ) by {
                    assert(vm_run(prog, v, pc + 2, e, st, F) == first_then(prog, v, x1, st, (F - k1) as nat));
                }
                assert(ends_after_rep(prog, v, pc, r, stack, x, k1));
            } else {
                match ch {
                    Some(Choice::At(p, b)) => {
                        assert(st.last() == Choice::At(p, b) && st.drop_last() =~= stack);
                        lemma_first_run(prog, v, p, b, stack, f);
                        let x2 = vm_first(prog, v, p, b, f)->0;
                        let k2 = choose|k: nat| #[trigger] ends_after(prog, v, p, b, stack, x2, k);
                        let k = k1 + k2;
                        assert forall|F: nat| F < k implies #[trigger] vm_rep(prog, v, pc, r, stack, F) is None by {
                            if F >= k1 {
                                assert(vm_run(prog, v, pc + 2, e, st, F) == vm_back(prog, v, st, (F - k1) as nat));
                                assert(vm_run(prog, v, p, b, stack, (F - k1) as nat) is None);
                            } else {
                                assert(vm_run(prog, v, pc + 2, e, st, F) is None);
                            }
                        }
                        assert forall|F: nat| F >= k implies #[trigger] vm_rep(prog, v, pc, r, stack, F) == first_then(
                            prog,
                            v,
                            x,
                            stack,
                            (F - k) as nat,
                        ) by {
                            assert(vm_run(prog, v, pc + 2, e, st, F) == vm_back(prog, v, st, (F - k1) as nat));
                            assert(vm_run(prog, v, p, b, stack, (F - k1) as nat) == first_then(
                                prog,
                                v,
                                x2,
                                stack,
                                ((F - k1) - k2) as nat,
                            ));
                        }
                        assert(ends_after_rep(prog, v, pc, r, stack, x, k));
                    },
                    Some(Choice::Rep(p, b, aux)) => {
                        assert(st.last() == Choice::Rep(p, b, aux) && st.drop_last() =~= stack);
                        let rb = rep_back(prog, v.s, p, b, aux);
                        let g = (f - 1) as nat;
                        lemma_first_rep(prog, v, p, rb, stack, g);
                        let x2 = vm_first_rep(prog, v, p, rb, g)->0;
                        let k2 = choose|k: nat| #[trigger] ends_after_rep(prog, v, p, rb, stack, x2, k);
                        let k = k1 + 1 + k2;
                        assert forall|F: nat| F < k implies #[trigger] vm_rep(prog, v, pc, r, stack, F) is None by {
                            if F > k1 {
                                assert(vm_run(prog, v, pc + 2, e, st, F) == vm_back(prog, v, st, (F - k1) as nat));
                                assert(vm_rep(prog, v, p, rb, stack, (F - k1 - 1) as nat) is None);
                            } else if F == k1 {
                                assert(vm_run(prog, v, pc + 2, e, st, F) == vm_back(prog, v, st, 0));
                            } else {
                                assert(vm_run(prog, v, pc + 2, e, st, F) is None);
                            }
                        }
                        assert forall|F: nat| F >= k implies #[trigger] vm_rep(prog, v, pc, r, stack, F) == first_then(
                            prog,
                            v,
                            x,
                            stack,
                            (F - k) as nat,
                        ) by {
                            assert(vm_run(prog, v, pc + 2, e, st, F) == vm_back(prog, v, st, (F - k1) as nat));
                            assert(vm_rep(prog, v, p, rb, stack, (F - k1 - 1) as nat) == first_then(
                                prog,
                                v,
                                x2,
                                stack,
                                ((F - k1 - 1) - k2) as nat,
                            ));
                        }
                        assert(ends_after_rep(prog, v, pc, r, stack, x, k));
                    },
                    None => {},
                }
            }
        },
    }
}

/// [`lemma_run_first`] for a repeat's answer: a `vm_rep` that ends has a
/// first success over the repeat's counts within as much fuel.
pub(crate) proof fn lemma_rep_first<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    pc: int,
    r: RepNext,
    stack: Seq<Choice>,
    fuel: nat,
)
    requires
        vm_rep(prog, v, pc, r, stack, fuel) is Some,
    ensures
        vm_first_rep(prog, v, pc, r, fuel) is Some,
    decreases fuel, 1nat,
{
    reveal_with_fuel(vm_first_rep, 1);
    reveal_with_fuel(vm_first, 1);
    reveal_with_fuel(vm_rep, 1);
    reveal_with_fuel(vm_run, 1);
    reveal_with_fuel(vm_back, 1);
    match r {
        RepNext::Go(e, ch) => {
            let st = push_opt(stack, ch);
            assert(vm_rep(prog, v, pc, r, stack, fuel) == vm_run(prog, v, pc + 2, e, st, fuel));
            lemma_run_first(prog, v, pc + 2, e, st, fuel);
            if vm_first(prog, v, pc + 2, e, fuel) == Some(None::<int>) {
                lemma_first_run(prog, v, pc + 2, e, st, fuel);
                let k1 = choose|k: nat| #[trigger] ends_after(prog, v, pc + 2, e, st, None::<int>, k);
                assert(fuel >= k1);
                assert(vm_run(prog, v, pc + 2, e, st, fuel) == vm_back(prog, v, st, (fuel - k1) as nat));
                match ch {
                    Some(Choice::At(p, b)) => {
                        assert(st.last() == Choice::At(p, b) && st.drop_last() =~= stack);
                        lemma_run_first(prog, v, p, b, stack, (fuel - k1) as nat);
                        lemma_vm_first_mono(prog, v, p, b, (fuel - k1) as nat, fuel);
                    },
                    Some(Choice::Rep(p, b, aux)) => {
                        assert(st.last() == Choice::Rep(p, b, aux) && st.drop_last() =~= stack);
                        let rb = rep_back(prog, v.s, p, b, aux);
                        assert(fuel - k1 > 0);
                        lemma_rep_first(prog, v, p, rb, stack, (fuel - k1 - 1) as nat);
                        lemma_vm_first_rep_mono(prog, v, p, rb, (fuel - k1 - 1) as nat, (fuel - 1) as nat);
                    },
                    None => {},
                }
            }
        },
        _ => {},
    }
}

/// The converse of [`lemma_first_run`] (VS3b): a run that ends from `pc`
/// at `pos` within `fuel` steps has a first success within as much
/// depth, since no path it takes is longer than its steps.
pub(crate) proof fn lemma_run_first<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    pc: int,
    pos: int,
    stack: Seq<Choice>,
    fuel: nat,
)
    requires
        vm_run(prog, v, pc, pos, stack, fuel) is Some,
    ensures
        vm_first(prog, v, pc, pos, fuel) is Some,
    decreases fuel, 0nat,
{
    reveal_with_fuel(vm_first, 1);
    reveal_with_fuel(vm_run, 1);
    reveal_with_fuel(vm_back, 1);
    reveal_with_fuel(vm_first_rep, 1);
    reveal_with_fuel(vm_rep, 1);
    let g = (fuel - 1) as nat;
    let inst = prog.insts@[pc];
    match inst {
        Inst::RepeatOne { min, max, mode } => {
            lemma_rep_first(prog, v, pc, rep_start(prog, v.s, pc, pos, min, max, mode), stack, g);
        },
        Inst::Jump(t) => {
            lemma_run_first(prog, v, t as int, pos, stack, g);
        },
        Inst::Split { first, second } => {
            let st1 = stack.push(Choice::At(second as int, pos));
            lemma_run_first(prog, v, first as int, pos, st1, g);
            if vm_first(prog, v, first as int, pos, g) == Some(None::<int>) {
                // The run backtracks into `second` after the first
                // branch's own steps, with no more than `g` left.
                lemma_first_run(prog, v, first as int, pos, st1, g);
                let k1 = choose|k: nat| #[trigger] ends_after(prog, v, first as int, pos, st1, None::<int>, k);
                assert(st1.last() == Choice::At(second as int, pos) && st1.drop_last() =~= stack);
                assert(g >= k1);
                let r = (g - k1) as nat;
                assert(vm_run(prog, v, first as int, pos, st1, g) == vm_back(prog, v, st1, r));
                lemma_run_first(prog, v, second as int, pos, stack, r);
                lemma_vm_first_mono(prog, v, second as int, pos, r, g);
            }
        },
        Inst::Assert(a) => {
            if anchor_spec(a, v.s, v.whole, v.true_end, v.notbol, v.noteol, v.start_offset, prog.newline, prog.utf, pos) {
                lemma_run_first(prog, v, pc + 1, pos, stack, g);
            }
        },
        Inst::WordBoundary { negated } => {
            if boundary_spec(prog.tables, v.s, v.floor, prog.utf, pos, negated) {
                lemma_run_first(prog, v, pc + 1, pos, stack, g);
            }
        },
        Inst::UcpWordBoundary { negated } => {
            if ucp_boundary_spec(v.s, v.floor, prog.utf, pos, negated) {
                lemma_run_first(prog, v, pc + 1, pos, stack, g);
            }
        },
        _ => {
            if local_item(inst) {
                if let Some(e) = local_item_spec(prog, v.s, pos, inst) {
                    lemma_run_first(prog, v, pc + 1, e, stack, g);
                }
            }
        },
    }
}

/// With no choice point below it (VS3b), a run from `pc` at `pos` that
/// ends gives the first success: its span, or no match.
pub(crate) proof fn lemma_run_first_empty<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, pc: int, pos: int, fuel: nat)
    requires
        vm_run(prog, v, pc, pos, Seq::empty(), fuel) is Some,
    ensures
        vm_first(prog, v, pc, pos, fuel) is Some,
        vm_run(prog, v, pc, pos, Seq::empty(), fuel) == first_then(
            prog,
            v,
            vm_first(prog, v, pc, pos, fuel)->0,
            Seq::empty(),
            0,
        ),
{
    let s = Seq::<Choice>::empty();
    lemma_run_first(prog, v, pc, pos, s, fuel);
    lemma_first_run(prog, v, pc, pos, s, fuel);
    let x = vm_first(prog, v, pc, pos, fuel)->0;
    let k = choose|k: nat| #[trigger] ends_after(prog, v, pc, pos, s, x, k);
    reveal_with_fuel(vm_back, 1);
    assert(fuel >= k);
    assert(vm_run(prog, v, pc, pos, s, fuel) == first_then(prog, v, x, s, (fuel - k) as nat));
}

/// The other way with no choice point below it (VS3b): a first success
/// within some depth is what a run from `pc` at `pos` ends with.
pub(crate) proof fn lemma_first_run_empty<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, pc: int, pos: int, f: nat)
    requires
        vm_first(prog, v, pc, pos, f) is Some,
    ensures
        exists|fuel: nat|
            #[trigger] vm_run(prog, v, pc, pos, Seq::empty(), fuel) == first_then(
                prog,
                v,
                vm_first(prog, v, pc, pos, f)->0,
                Seq::empty(),
                0,
            ),
{
    let s = Seq::<Choice>::empty();
    let x = vm_first(prog, v, pc, pos, f)->0;
    lemma_first_run(prog, v, pc, pos, s, f);
    let k = choose|k: nat| #[trigger] ends_after(prog, v, pc, pos, s, x, k);
    reveal_with_fuel(vm_back, 1);
    assert(vm_run(prog, v, pc, pos, s, k) == first_then(prog, v, x, s, 0));
}


/// The machine's state as the VM spec's state model sees it (VS3c): the
/// instruction, the position, the registers, the capture slots (a pair
/// per group, group 0 first), the reported match start and the current
/// mark (VS-mark, VS4r): 0 for none, which it is until a mark-setting
/// step sets one, else a verb name's index plus one; every step keeps it
/// so far. An `int` rather than an `Option<int>`, and none 0 rather than
/// -1: either of those raised the cost of the machine's backtracking
/// proofs (`Machine::run`, `repeat_back`, `greedy_keep`). A choice point
/// snapshots all of it, so the spec has no undo trail.
#[allow(dead_code)]
pub(crate) ghost struct Config {
    pub(crate) pc: int,
    pub(crate) pos: int,
    pub(crate) regs: Seq<int>,
    pub(crate) slots: Seq<Option<int>>,
    pub(crate) start: int,
    pub(crate) mark: int,
}

/// What a match reports in the state model (VS3c): its start, its end and
/// the capture slots.
#[allow(dead_code)]
pub(crate) type Found = (int, int, Seq<Option<int>>);

/// The state items (VS3c): the instructions that write a register, a
/// slot or the match start and go on.
pub(crate) open spec fn state_inst(inst: Inst) -> bool {
    inst is RegSet || inst is RegIncr || inst is RegSavePos || inst is Save || inst is Capture || inst is SetStart
}

/// A state item's step from `c` (VS3c), as `Machine::step` takes it:
/// `RegSet` and `RegIncr` write a count, `RegSavePos` the position,
/// `Save` a slot, `Capture` its group's pair (the start from its
/// register, the end at the position) and `SetStart` the match start.
/// `None` for a register or slot past the tables, which the machine
/// refuses, and for any other instruction.
pub(crate) open spec fn state_step(inst: Inst, c: Config) -> Option<Config> {
    let next = |regs: Seq<int>, slots: Seq<Option<int>>, start: int|
        Config { pc: c.pc + 1, pos: c.pos, regs, slots, start, mark: c.mark };
    match inst {
        Inst::RegSet { reg, value } => if (reg as int) < c.regs.len() {
            Some(next(c.regs.update(reg as int, value as int), c.slots, c.start))
        } else {
            None
        },
        Inst::RegIncr { reg } => if (reg as int) < c.regs.len() {
            Some(next(c.regs.update(reg as int, c.regs[reg as int] + 1), c.slots, c.start))
        } else {
            None
        },
        Inst::RegSavePos { reg } => if (reg as int) < c.regs.len() {
            Some(next(c.regs.update(reg as int, c.pos), c.slots, c.start))
        } else {
            None
        },
        Inst::Save(slot) => if (slot as int) < c.slots.len() {
            Some(next(c.regs, c.slots.update(slot as int, Some(c.pos)), c.start))
        } else {
            None
        },
        Inst::Capture { group, reg } => if (reg as int) < c.regs.len() && 2 * (group as int) + 1 < c.slots.len() {
            Some(
                next(
                    c.regs,
                    c.slots.update(2 * (group as int), Some(c.regs[reg as int])).update(
                        2 * (group as int) + 1,
                        Some(c.pos),
                    ),
                    c.start,
                ),
            )
        } else {
            None
        },
        Inst::SetStart => Some(next(c.regs, c.slots, c.pos)),
        _ => None,
    }
}

/// A state item's step moves on to the next instruction at the same
/// position and keeps the tables' sizes.
pub(crate) proof fn lemma_state_step_shape(inst: Inst, c: Config)
    requires
        state_step(inst, c) is Some,
    ensures
        state_inst(inst),
        state_step(inst, c)->0.pc == c.pc + 1,
        state_step(inst, c)->0.pos == c.pos,
        state_step(inst, c)->0.regs.len() == c.regs.len(),
        state_step(inst, c)->0.slots.len() == c.slots.len(),
{
}


/// The view a step from `c` sees (VS3c): the attempt's, with the match
/// start the state model carries.
pub(crate) open spec fn state_view<U>(v: AttemptView<U>, c: Config) -> AttemptView<U> {
    AttemptView { start: c.start, ..v }
}

/// `c` moved to instruction `pc` at position `pos`, its state kept.
pub(crate) open spec fn moved(c: Config, pc: int, pos: int) -> Config {
    Config { pc, pos, ..c }
}

/// A choice point of the state model (VS3c): a [`Choice`] with the whole
/// state it snapshotted. `At(c)` resumes at `c`; `Rep(c, aux)` tries the
/// next count of the `RepeatOne` at `c.pc` whose run ends at `c.pos`.
/// `Mark(c, kind)` is a group's start (VS-group, a `Frame::Group`): the
/// `AtomicStart` or `LookStart` at `c.pc`, entered at `c.pos` with `c`'s
/// state. Backtracking onto it means the group's body failed
/// ([`vm_back_c`]), and the group's end cuts the stack back to below it.
/// `Verb(c)` is an unnamed backtracking verb's choice point (VS-verbs, a
/// `Frame::Group` of `GroupKind::Verb`): the verb at `c.pc`, run at
/// `c.pos` with `c`'s state. Which verb it is, is its instruction's
/// ([`verb_kind`]), as a mark's sign is ([`mark_neg`]), so that a frame's
/// choice point needs no program. Only [`vm_run_cv`] pushes one, and
/// [`vm_back_c`] specifies nothing past it. `Rec(c)` is a recursion's
/// mark (VS-recurse, a `Frame::Group` of `GroupKind::Recurse`): a call's
/// at its `Recurse`, or a return's at the `GroupEnd` it returned from
/// ([`calls_c`]), with `c`'s state. Backtracking onto one drops it and
/// goes on; the innermost recursion is read off the stack
/// ([`rec_open`]). Only [`vm_run_cv`] pushes one.
#[allow(dead_code)]
pub(crate) ghost enum ChoiceC {
    At(Config),
    Rep(Config, int),
    Mark(Config, MarkKind),
    Verb(Config),
    Rec(Config),
}

/// What a group's mark (VS-group) stands for, as a `Frame::Group`'s
/// `kind` does: an atomic group, or a lookaround the state model runs as
/// a group ([`look_g_at`]). Whether a lookaround is positive or negative
/// is its `LookStart`'s, at the mark's `pc` ([`mark_neg`]), so that a
/// frame's mark ([`snap_of`]) needs no program.
#[allow(dead_code)]
pub(crate) ghost enum MarkKind {
    Atomic,
    Look,
}

/// The mark of `x` and `k` is a negative lookaround's: backtracking onto
/// it means the lookaround holds.
pub(crate) open spec fn mark_neg<U>(prog: Program<U>, x: Config, k: MarkKind) -> bool {
    &&& k is Look
    &&& 0 <= x.pc < prog.insts@.len()
    &&& prog.insts@[x.pc] matches Inst::LookStart { look, .. }
    &&& look.negated
}

/// The state a choice point snapshotted.
pub(crate) open spec fn snap(ch: ChoiceC) -> Config {
    match ch {
        ChoiceC::At(c) => c,
        ChoiceC::Rep(c, _) => c,
        ChoiceC::Mark(c, _) => c,
        ChoiceC::Verb(c) => c,
        ChoiceC::Rec(c) => c,
    }
}

/// `vm_run`'s choice point for a state-model one: its place. `vm_run`
/// has no group, so a mark's is only a placeholder; the plain bridge
/// ([`lemma_run_c_plain`]) runs over stacks without marks
/// ([`stack_state`]).
pub(crate) open spec fn place(ch: ChoiceC) -> Choice {
    match ch {
        ChoiceC::At(c) => Choice::At(c.pc, c.pos),
        ChoiceC::Rep(c, aux) => Choice::Rep(c.pc, c.pos, aux),
        ChoiceC::Mark(c, _) => Choice::At(c.pc, c.pos),
        ChoiceC::Verb(c) => Choice::At(c.pc, c.pos),
        ChoiceC::Rec(c) => Choice::At(c.pc, c.pos),
    }
}

/// `vm_run`'s choice point `ch`, snapshotting `c`'s state.
pub(crate) open spec fn lift(ch: Choice, c: Config) -> ChoiceC {
    match ch {
        Choice::At(pc, pos) => ChoiceC::At(moved(c, pc, pos)),
        Choice::Rep(pc, pos, aux) => ChoiceC::Rep(moved(c, pc, pos), aux),
    }
}

/// `stack` with `ch` lifted at `c` pushed, if there is one.
pub(crate) open spec fn push_lift(stack: Seq<ChoiceC>, ch: Option<Choice>, c: Config) -> Seq<ChoiceC> {
    match ch {
        Some(ch) => stack.push(lift(ch, c)),
        None => stack,
    }
}

/// The attempt's run in the state model (VS3c): [`vm_run`] over a
/// [`Config`], whose choice points snapshot the whole state, so
/// backtracking restores the registers, slots and match start as well as
/// the place. A state item steps as [`state_step`] says, a `RepeatOne`
/// as [`vm_rep`] does (it moves only the place), a case-sensitive
/// backreference as [`ref_next_c`] says (VS-ref), and a match reports what
/// it found: its start, its end and the slots.
#[verifier::opaque]
pub(crate) open spec fn vm_run_c<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    fuel: nat,
) -> Option<Option<Found>>
    decreases fuel, 0nat,
{
    if fuel == 0 || !(0 <= c.pc < prog.insts@.len()) {
        None
    } else {
        let f = (fuel - 1) as nat;
        let inst = prog.insts@[c.pc];
        let pos = c.pos;
        match inst {
            Inst::Jump(t) => vm_run_c(prog, v, moved(c, t as int, pos), stack, f),
            Inst::Split { first, second } => vm_run_c(
                prog,
                v,
                moved(c, first as int, pos),
                stack.push(ChoiceC::At(moved(c, second as int, pos))),
                f,
            ),
            Inst::Fail => vm_back_c(prog, v, stack, f),
            Inst::Match => if match_ok(state_view(v, c), pos) {
                Some(Some((c.start, pos, c.slots)))
            } else {
                vm_back_c(prog, v, stack, f)
            },
            Inst::Assert(a) => if anchor_spec(
                a,
                v.s,
                v.whole,
                v.true_end,
                v.notbol,
                v.noteol,
                v.start_offset,
                prog.newline,
                prog.utf,
                pos,
            ) {
                vm_run_c(prog, v, moved(c, c.pc + 1, pos), stack, f)
            } else {
                vm_back_c(prog, v, stack, f)
            },
            Inst::WordBoundary { negated } => if boundary_spec(prog.tables, v.s, v.floor, prog.utf, pos, negated) {
                vm_run_c(prog, v, moved(c, c.pc + 1, pos), stack, f)
            } else {
                vm_back_c(prog, v, stack, f)
            },
            Inst::UcpWordBoundary { negated } => if ucp_boundary_spec(v.s, v.floor, prog.utf, pos, negated) {
                vm_run_c(prog, v, moved(c, c.pc + 1, pos), stack, f)
            } else {
                vm_back_c(prog, v, stack, f)
            },
            // A case-sensitive backreference (VS-ref): on past the group's
            // text where it is there, backtracking where not ([`ref_next_c`]).
            Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } | Inst::BackrefCaseless { .. } => match ref_next_c(prog, v, c, inst) {
                Some(Some(e)) => vm_run_c(prog, v, moved(c, c.pc + 1, e), stack, f),
                Some(None) => vm_back_c(prog, v, stack, f),
                None => None,
            },
            Inst::RepeatOne { min, max, mode } => vm_rep_c(
                prog,
                v,
                c,
                rep_start(prog, v.s, c.pc, pos, min, max, mode),
                stack,
                f,
            ),
            // The native view's `LiteralAlt` (BT-wide, `spec_lalt`): on past
            // the first of its literals there, else backtracking.
            Inst::LiteralAlt { first, count } => match super::spec_lalt::lalt_spec(prog.literals@, v.s, pos, first, count) {
                Some(e) => vm_run_c(prog, v, moved(c, c.pc + 1, e), stack, f),
                None => vm_back_c(prog, v, stack, f),
            },
            // The native view's mode-free `.` (VS-wany, [`wany_spec`]): on
            // past the character there as in UTF mode, else backtracking.
            Inst::AnyWide { nl } => match wany_spec(prog, v.s, pos, nl) {
                Some(e) => vm_run_c(prog, v, moved(c, c.pc + 1, e), stack, f),
                None => vm_back_c(prog, v, stack, f),
            },
            // The native view's mode-free `\R` (VS-nlw, [`nlw_next`]): on
            // past the newline there as in UTF mode, else backtracking.
            Inst::NlWide => match nlw_next(prog, v, pos) {
                Some(e) => vm_run_c(prog, v, moved(c, c.pc + 1, e), stack, f),
                None => vm_back_c(prog, v, stack, f),
            },
            _ => if local_item(inst) {
                match local_item_spec(prog, v.s, pos, inst) {
                    Some(e) => vm_run_c(prog, v, moved(c, c.pc + 1, e), stack, f),
                    None => vm_back_c(prog, v, stack, f),
                }
            } else if state_inst(inst) {
                match state_step(inst, c) {
                    Some(n) => vm_run_c(prog, v, n, stack, f),
                    None => None,
                }
            } else if look1_at(prog, c.pc) {
                // A one-step lookaround (VS-look): decided here, on past
                // its `LookEnd` at the same position or backtracking.
                if look1_holds(prog, v, c.pc, pos) {
                    vm_run_c(prog, v, moved(c, c.pc + 3, pos), stack, f)
                } else {
                    vm_back_c(prog, v, stack, f)
                }
            } else {
                // A group's start or end (VS-group), as [`group_step`] says.
                match group_step(prog, v, c, stack) {
                    GroupNext::Go(n, st) => vm_run_c(prog, v, n, st, f),
                    GroupNext::Back(st) => vm_back_c(prog, v, st, f),
                    GroupNext::Stuck => None,
                }
            },
        }
    }
}

/// What a group's start or end does in the state model (VS-group): go on
/// from a configuration with a stack, backtrack onto a stack, or nothing
/// the model specifies.
#[allow(dead_code)]
pub(crate) ghost enum GroupNext {
    Go(Config, Seq<ChoiceC>),
    Back(Seq<ChoiceC>),
    Stuck,
}

/// The index of the topmost mark of `stack`, passing over atomic groups'
/// marks when `look` is set (a `LookEnd`'s search, as `assert::find_open`
/// makes it for `GroupKind::Look`), or -1 when there is none.
pub(crate) open spec fn top_mark(stack: Seq<ChoiceC>, look: bool) -> int
    decreases stack.len(),
{
    if stack.len() == 0 {
        -1
    } else {
        match stack.last() {
            // VS-scs: a restore marker is passed over, as `passed` says.
            ChoiceC::Mark(x, k) => if look && k is Atomic || k is Look && super::spec_scs::restore_pc(x.pc) {
                top_mark(stack.drop_last(), look)
            } else {
                stack.len() - 1
            },
            _ => top_mark(stack.drop_last(), look),
        }
    }
}

/// A mark [`top_mark`] passes over: none, or with `look` set an atomic
/// group's. Any other choice point is passed over, a recursion's
/// (VS-recurse) among them, as `assert::find_open` passes over its frame.
pub(crate) open spec fn passed(ch: ChoiceC, look: bool) -> bool {
    match ch {
        // VS-scs: and a restore marker (`spec_scs::is_restore`), as
        // `assert::find_open` passes over a restore frame.
        ChoiceC::Mark(x, k) => look && k is Atomic || k is Look && super::spec_scs::restore_pc(x.pc),
        _ => true,
    }
}

/// What [`top_mark`] finds: -1, or the index of a mark it does not pass
/// over, with every choice point above it one it passes over.
pub(crate) proof fn lemma_top_mark(stack: Seq<ChoiceC>, look: bool)
    ensures
        -1 <= top_mark(stack, look) < stack.len(),
        top_mark(stack, look) >= 0 ==> stack[top_mark(stack, look)] is Mark && !passed(
            stack[top_mark(stack, look)],
            look,
        ),
        forall|j: int| top_mark(stack, look) < j < stack.len() ==> passed(#[trigger] stack[j], look),
    decreases stack.len(),
{
    if stack.len() > 0 {
        let d = stack.drop_last();
        lemma_top_mark(d, look);
        assert forall|j: int| 0 <= j < d.len() implies #[trigger] d[j] == stack[j] by {}
        let t = top_mark(stack, look);
        assert(stack.last() == stack[stack.len() - 1]);
        if t != stack.len() - 1 {
            assert(t == top_mark(d, look));
            assert(passed(stack[stack.len() - 1], look));
            assert forall|j: int| t < j < stack.len() implies passed(#[trigger] stack[j], look) by {
                if j < stack.len() - 1 {
                    assert(d[j] == stack[j]);
                }
            }
        }
    }
}

/// [`top_mark`] is the one index it can be: a mark it does not pass over,
/// with only choice points it passes over above.
pub(crate) proof fn lemma_top_mark_is(stack: Seq<ChoiceC>, look: bool, i: int)
    requires
        0 <= i < stack.len(),
        stack[i] is Mark && !passed(stack[i], look),
        forall|j: int| i < j < stack.len() ==> passed(#[trigger] stack[j], look),
    ensures
        top_mark(stack, look) == i,
{
    lemma_top_mark(stack, look);
    let t = top_mark(stack, look);
    if t < i {
        assert(passed(stack[i], look));
    } else if t > i {
        assert(passed(stack[t], look));
    }
}

/// The frames of a backtracking stack whose snapshots a group's end
/// passes over (VS-group, as `assert::find_open` scans): any but a
/// group's frame, and with `look` set an atomic group's.
pub(crate) open spec fn frame_passed(f: Frame, look: bool) -> bool {
    match f {
        // A verb's frame (VS-verbs) is passed over, as its choice point is,
        // and so is a recursion's (VS-recurse-b), as its mark is.
        // VS-scs: a scan-substring restore frame too, as its restore
        // marker is. VS-vlb: and a retry frame, as its retry choice
        // point is.
        Frame::Group { kind, aux, .. } => kind_passed(kind, look) || kind == GroupKind::Look && super::assert::scs_frame(aux)
            || (kind == GroupKind::Look && aux >= 6),
        _ => true,
    }
}

/// The kinds of group frame [`frame_passed`] passes over: a verb's
/// (VS-verbs), a recursion's (VS-recurse-b) and, with `look` set, an
/// atomic group's.
pub(crate) open spec fn kind_passed(kind: GroupKind, look: bool) -> bool {
    kind == GroupKind::Verb || kind == GroupKind::Recurse || look && kind == GroupKind::Atomic
}

/// A frame's snapshot is passed over as the frame is.
pub(crate) proof fn lemma_snap_passed(f: Frame, tr: Seq<Undo>, c: Config, look: bool)
    ensures
        passed(snap_of(f, tr, c), look) == frame_passed(f, look),
        (snap_of(f, tr, c) is Mark) == (f matches Frame::Group { kind, aux, .. } && kind != GroupKind::Verb && kind
            != GroupKind::Recurse && !(kind == GroupKind::Look && aux >= 6)),
        // VS-vlb: a retry frame's is a retry choice point.
        (snap_of(f, tr, c) is Rep) == (f is Repeat || (f matches Frame::Group { kind, aux, .. } && kind == GroupKind::Look
            && aux >= 6)),
        (snap_of(f, tr, c) is Rec) == (f matches Frame::Group { kind, .. } && kind == GroupKind::Recurse),
        (snap_of(f, tr, c) is Verb) == (f matches Frame::Group { kind, .. } && kind == GroupKind::Verb),
{
}

/// [`top_mark`] of a stack's snapshots, where frame `i` is a group's frame
/// not passed over and every frame above it is passed over.
pub(crate) proof fn lemma_top_mark_snaps(stack: Seq<Frame>, tr: Seq<Undo>, c: Config, look: bool, i: int)
    requires
        0 <= i < stack.len(),
        stack[i] is Group && !frame_passed(stack[i], look),
        forall|j: int| i < j < stack.len() ==> frame_passed(#[trigger] stack[j], look),
    ensures
        top_mark(snaps(stack, tr, c), look) == i,
{
    let sn = snaps(stack, tr, c);
    lemma_snap_passed(stack[i], tr, c, look);
    assert forall|j: int| i < j < sn.len() implies passed(#[trigger] sn[j], look) by {
        lemma_snap_passed(stack[j], tr, c, look);
    }
    lemma_top_mark_is(sn, look, i);
}

/// A stack with no mark has no [`top_mark`].
pub(crate) proof fn lemma_top_mark_none(stack: Seq<ChoiceC>, look: bool)
    requires
        forall|i: int| 0 <= i < stack.len() ==> !(#[trigger] stack[i] is Mark),
    ensures
        top_mark(stack, look) == -1,
{
    lemma_top_mark(stack, look);
}

/// A lookaround the state model runs as a group (VS-group): at `pc`, a
/// `LookStart` that is atomic or negative and not a condition, ahead, or
/// behind by one length outside UTF mode and by one of at most
/// `btlookn::LOOKN_MAX` characters in it (`spec_lbu::behind_ok`, VS-lbu,
/// VS-lbu-c), whose `LookEnd` is past it, and
/// that is not a one-step lookaround ([`look1_at`]), which `vm_run_c`
/// decides in its step.
pub(crate) open spec fn look_g_at<U>(prog: Program<U>, pc: int) -> bool {
    &&& 0 <= pc < prog.insts@.len()
    &&& !look1_at(prog, pc)
    &&& match prog.insts@[pc] {
        Inst::LookStart { look, end, cond_no } => cond_no is None && (look.atomic || look.negated) && pc < end
            < prog.insts@.len() && prog.insts@[end as int] is LookEnd && match look.kind {
            LookKind::Ahead => true,
            LookKind::Behind { min, max } => min == max && (!prog.utf || crate::vm::spec_lbu::behind_ok(prog, max)),
            _ => false,
        },
        _ => false,
    }
}

/// A group's step from `c` over `stack` (VS-group):
///
/// - `AtomicStart` pushes an atomic mark and goes on.
/// - `AtomicEnd` cuts the stack to below its topmost mark, which must be
///   an atomic group's, and goes on.
/// - The `LookStart` of a [`look_g_at`] lookaround pushes a mark that
///   holds where it started, and goes on into its body; a lookbehind
///   first moves back by its length, and with fewer units than that above
///   the floor its body cannot match: a negative one goes on past its
///   `LookEnd`, a positive one backtracks.
/// - A `LookEnd` finds the topmost lookaround's mark, whose `LookStart`
///   must be a [`look_g_at`] one that it ends, and cuts the stack to
///   below it: a positive lookaround goes on past the `LookEnd` at the
///   mark's position, a negative one backtracks. A lookbehind's body is
///   not checked to end at the mark's position, as upstream's
///   `OP_REVERSE` does not check a fixed length (`assert::look_end`,
///   #408). A program of [`specified_cl`] has no [`look_g_at`]
///   lookaround, so its only group step is `Stuck`.
pub(crate) open spec fn group_step<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>) -> GroupNext {
    match prog.insts@[c.pc] {
        Inst::AtomicStart => GroupNext::Go(moved(c, c.pc + 1, c.pos), stack.push(ChoiceC::Mark(c, MarkKind::Atomic))),
        Inst::AtomicEnd => {
            let i = top_mark(stack, false);
            if 0 <= i && (stack[i] matches ChoiceC::Mark(_, k) && k is Atomic) {
                GroupNext::Go(moved(c, c.pc + 1, c.pos), stack.subrange(0, i))
            } else {
                GroupNext::Stuck
            }
        },
        Inst::LookStart { look, end, .. } => if look_g_at(prog, c.pc) {
            match look.kind {
                // VS-lbu-c: in UTF mode a walk back of characters (#1826).
                LookKind::Behind { max, .. } => if prog.utf && max > 0 {
                    crate::vm::spec_lbu::behind_u(prog, v, c, stack, max, look.negated, end as int)
                } else if c.pos - v.floor >= max as int {
                    GroupNext::Go(moved(c, c.pc + 1, c.pos - max as int), stack.push(ChoiceC::Mark(c, MarkKind::Look)))
                } else if look.negated {
                    GroupNext::Go(moved(c, end as int + 1, c.pos), stack)
                } else {
                    GroupNext::Back(stack)
                },
                _ => GroupNext::Go(moved(c, c.pc + 1, c.pos), stack.push(ChoiceC::Mark(c, MarkKind::Look))),
            }
        } else {
            GroupNext::Stuck
        },
        Inst::LookEnd => {
            let i = top_mark(stack, true);
            if 0 <= i < stack.len() {
                match stack[i] {
                    ChoiceC::Mark(m, _) => if look_g_at(prog, m.pc) && prog.insts@[m.pc]->end as int == c.pc {
                        if mark_neg(prog, m, MarkKind::Look) {
                            GroupNext::Back(stack.subrange(0, i))
                        } else {
                            GroupNext::Go(moved(c, c.pc + 1, m.pos), stack.subrange(0, i))
                        }
                    } else {
                        GroupNext::Stuck
                    },
                    _ => GroupNext::Stuck,
                }
            } else {
                GroupNext::Stuck
            }
        },
        _ => GroupNext::Stuck,
    }
}

/// An assertion condition the state model runs as a group (VS-look-cond,
/// #1530): the `LookStart` of `(?(?=..)`, `(?(?!..)`, `(?(?<=..)` or
/// `(?(?<!..)`, its `cond_no` set, whose `LookEnd` is past it, a
/// lookahead or, outside UTF mode, a lookbehind of one length, as
/// [`look_g_at`] asks of a lookaround that is not a condition. The VM
/// runs every condition as an atomic lookaround
/// (`assert::Assertion::atomic`), whatever its own flag says.
pub(crate) open spec fn look_c_at<U>(prog: Program<U>, pc: int) -> bool {
    &&& 0 <= pc < prog.insts@.len()
    &&& match prog.insts@[pc] {
        Inst::LookStart { look, end, cond_no } => cond_no is Some && pc < end < prog.insts@.len()
            && prog.insts@[end as int] is LookEnd && match look.kind {
            LookKind::Ahead => true,
            LookKind::Behind { min, max } => min == max && !prog.utf,
            _ => false,
        },
        _ => false,
    }
}

/// Where the assertion condition at `pc` goes on (`assert::verdict`):
/// past its `LookEnd` when its assertion holds, else its "no" branch.
pub(crate) open spec fn cond_target<U>(prog: Program<U>, pc: int, holds: bool) -> int {
    match prog.insts@[pc] {
        Inst::LookStart { end, cond_no, .. } => if holds {
            end as int + 1
        } else {
            match cond_no {
                Some(t) => t as int,
                None => -1,
            }
        },
        _ => -1,
    }
}

/// The mark `x`, `k` is a positive assertion condition's (VS-look-cond):
/// backtracking onto it means its body failed, so the condition goes to
/// its "no" branch. A negative one's is [`mark_neg`]'s, whose body
/// failing means the assertion holds.
pub(crate) open spec fn mark_cond<U>(prog: Program<U>, x: Config, k: MarkKind) -> bool {
    &&& k is Look
    &&& look_c_at(prog, x.pc)
    &&& !mark_neg(prog, x, k)
}

/// An assertion condition's step from `c` over `stack` (VS-look-cond), as
/// a [`look_g_at`] lookaround's ([`group_step`]) but for where it goes:
///
/// - The `LookStart` of a [`look_c_at`] condition pushes a mark that
///   holds where it started, and goes on into its body; a lookbehind
///   first moves back by its length, and with fewer units than that above
///   the floor its body cannot match: the condition goes on at once where
///   a failed body sends it ([`cond_target`]), past the `LookEnd` if it
///   is negative, else to its "no" branch, with the stack as it was.
/// - A `LookEnd` whose topmost lookaround's mark is a [`look_c_at`]
///   condition's that it ends cuts the stack to below it and goes on at
///   the mark's position where a matched body sends it: past the
///   `LookEnd` if it is positive, else to its "no" branch. What the body
///   set stays, but the match start is put back to the mark's
///   (`assert::put_back`, upstream's copy of the captures and the mark
///   but not the start out of a condition).
/// - Anything else is `Stuck`: [`group_step`] runs it, or nothing.
pub(crate) open spec fn cond_step<U>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>) -> GroupNext {
    match prog.insts@[c.pc] {
        Inst::LookStart { look, .. } => if look_c_at(prog, c.pc) {
            match look.kind {
                LookKind::Behind { max, .. } => if c.pos - v.floor >= max as int {
                    GroupNext::Go(moved(c, c.pc + 1, c.pos - max as int), stack.push(ChoiceC::Mark(c, MarkKind::Look)))
                } else {
                    GroupNext::Go(moved(c, cond_target(prog, c.pc, look.negated), c.pos), stack)
                },
                _ => GroupNext::Go(moved(c, c.pc + 1, c.pos), stack.push(ChoiceC::Mark(c, MarkKind::Look))),
            }
        } else {
            GroupNext::Stuck
        },
        Inst::LookEnd => {
            let i = top_mark(stack, true);
            if 0 <= i < stack.len() {
                match stack[i] {
                    ChoiceC::Mark(m, _) => if look_c_at(prog, m.pc) && prog.insts@[m.pc]->end as int == c.pc {
                        GroupNext::Go(
                            Config {
                                pc: cond_target(prog, m.pc, !mark_neg(prog, m, MarkKind::Look)),
                                pos: m.pos,
                                start: m.start,
                                ..c
                            },
                            stack.subrange(0, i),
                        )
                    } else {
                        GroupNext::Stuck
                    },
                    _ => GroupNext::Stuck,
                }
            } else {
                GroupNext::Stuck
            }
        },
        _ => GroupNext::Stuck,
    }
}

/// `prog` has no assertion condition the state model runs (VS-look-cond):
/// [`vm_run_cv`] steps and backtracks over it as before it had them
/// ([`lemma_no_look_c`]), so [`vm_run_c`] and [`vm_run_cs`] run it as
/// [`vm_run_cv`] does under their other premises.
pub(crate) open spec fn no_look_c<U>(prog: Program<U>) -> bool {
    forall|k: int| 0 <= k < prog.insts@.len() ==> !#[trigger] look_c_at(prog, k)
}

/// A lookaround's `LookStart` whose mark the state model pushes
/// (VS-look-cond): a [`look_g_at`] lookaround's or a [`look_c_at`]
/// condition's. The VM's frame for either is an open look frame.
pub(crate) open spec fn look_gc_at<U>(prog: Program<U>, pc: int) -> bool {
    look_g_at(prog, pc) || look_c_at(prog, pc)
}

/// An assertion condition [`specified_cv`] admits (VS-look-cond, #1530's
/// second slice): a [`look_c_at`] one, in a program with no recursion's
/// instruction, so that the calls' levels (`levels::chained`) need not
/// know a condition's frame. None of the census's programs has both. Its
/// "no" branch is past it, as the compiler lays it out after the "yes"
/// branch, so that a condition decided at once (a lookbehind too near
/// the floor), which charges nothing, jumps forward.
pub(crate) open spec fn look_c_inst<U>(prog: Program<U>, i: int) -> bool {
    &&& look_c_at(prog, i)
    &&& no_recurse(prog)
    &&& prog.insts@[i] matches Inst::LookStart { cond_no: Some(t), .. } && i < t
}

/// With [`no_look_c`], a condition's step is `Stuck` and no mark is a
/// condition's.
pub(crate) proof fn lemma_no_look_c<U>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>)
    requires
        no_look_c(prog),
    ensures
        0 <= c.pc < prog.insts@.len() ==> cond_step(prog, v, c, stack) is Stuck,
        forall|x: Config, k: MarkKind| !#[trigger] mark_cond(prog, x, k),
{
    if 0 <= c.pc < prog.insts@.len() {
        assert(!look_c_at(prog, c.pc));
        if prog.insts@[c.pc] is LookEnd {
            let i = top_mark(stack, true);
            if 0 <= i < stack.len() {
                if let ChoiceC::Mark(m, _) = stack[i] {
                    if look_c_at(prog, m.pc) {
                        assert(!look_c_at(prog, m.pc));
                    }
                }
            }
        }
    }
    assert forall|x: Config, k: MarkKind| !#[trigger] mark_cond(prog, x, k) by {
        if look_c_at(prog, x.pc) {
            assert(!look_c_at(prog, x.pc));
        }
    }
}

/// An unnamed `(*ACCEPT)` at `pc` (VS-accept, #1558). A named one sets
/// the mark, which the state model does not hold.
pub(crate) open spec fn accept_at<U>(prog: Program<U>, pc: int) -> bool {
    &&& 0 <= pc < prog.insts@.len()
    &&& prog.insts@[pc] matches Inst::Verb { verb, name }
    &&& verb == Verb::Accept
    &&& name is None
}

/// Where `(*ACCEPT)` at `pc` ends over `stack` (VS-accept), as
/// `verbs::accept_to` scans for it from the top down: the index of the
/// topmost lookaround's mark that encloses `pc` ([`look_encl`]) outside
/// every returned recursion, or of the open call's mark ([`calls_c`])
/// that no return's mark above it pairs with, whichever is nearer, `rets`
/// counting the returns not yet paired, as [`rec_open`] counts them; -1
/// when there is none, where it ends the match. Every other choice point
/// is passed over: an atomic group's mark, a verb's, a place.
pub(crate) open spec fn accept_to<U>(prog: Program<U>, stack: Seq<ChoiceC>, pc: int, rets: nat) -> int
    decreases stack.len(),
{
    if stack.len() == 0 {
        -1
    } else {
        let d = stack.drop_last();
        match stack.last() {
            ChoiceC::Mark(y, k) => if rets == 0 && k is Look && look_encl(prog, y.pc, pc) {
                stack.len() - 1
            } else {
                accept_to(prog, d, pc, rets)
            },
            ChoiceC::Rec(y) => if !calls_c(prog, y) {
                accept_to(prog, d, pc, rets + 1)
            } else if rets == 0 {
                stack.len() - 1
            } else {
                accept_to(prog, d, pc, (rets - 1) as nat)
            },
            _ => accept_to(prog, d, pc, rets),
        }
    }
}

/// What [`accept_to`] finds: -1, or the index of a lookaround's mark that
/// encloses `pc`, or of a call's mark.
pub(crate) proof fn lemma_accept_to<U>(prog: Program<U>, stack: Seq<ChoiceC>, pc: int, rets: nat)
    ensures
        -1 <= accept_to(prog, stack, pc, rets) < stack.len(),
        ({
            let i = accept_to(prog, stack, pc, rets);
            i >= 0 ==> match stack[i] {
                ChoiceC::Mark(y, k) => k is Look && look_encl(prog, y.pc, pc),
                ChoiceC::Rec(y) => calls_c(prog, y),
                _ => false,
            }
        }),
    decreases stack.len(),
{
    if stack.len() > 0 {
        let d = stack.drop_last();
        assert(stack.last() == stack[stack.len() - 1]);
        lemma_accept_to(prog, d, pc, rets);
        lemma_accept_to(prog, d, pc, rets + 1);
        if rets > 0 {
            lemma_accept_to(prog, d, pc, (rets - 1) as nat);
        }
        let i = accept_to(prog, stack, pc, rets);
        if i >= 0 && i < stack.len() - 1 {
            assert(d[i] == stack[i]);
        }
    }
}

/// What [`accept_to`] finds against the innermost call ([`rec_open`],
/// VS-accept-c): its scan pairs returns with calls as [`rec_open`]'s
/// does, so a call's mark it finds is the innermost call, and a
/// lookaround's mark it finds is above the innermost call.
pub(crate) proof fn lemma_accept_to_open<U>(prog: Program<U>, stack: Seq<ChoiceC>, pc: int, rets: nat)
    ensures
        ({
            let i = accept_to(prog, stack, pc, rets);
            &&& 0 <= i < stack.len() && stack[i] is Rec ==> rec_open(prog, stack, rets) == i
            &&& 0 <= i < stack.len() && stack[i] is Mark ==> rec_open(prog, stack, rets) < i
        }),
    decreases stack.len(),
{
    if stack.len() > 0 {
        let d = stack.drop_last();
        let n = stack.len() - 1;
        assert(stack.last() == stack[n]);
        lemma_accept_to(prog, d, pc, rets);
        lemma_accept_to(prog, d, pc, rets + 1);
        lemma_accept_to_open(prog, d, pc, rets);
        lemma_accept_to_open(prog, d, pc, rets + 1);
        lemma_rec_open(prog, d, rets);
        if rets > 0 {
            lemma_accept_to(prog, d, pc, (rets - 1) as nat);
            lemma_accept_to_open(prog, d, pc, (rets - 1) as nat);
        }
        let i = accept_to(prog, stack, pc, rets);
        if 0 <= i < n {
            assert(d[i] == stack[i]);
        }
    }
}

/// `stack` holds no recursion's mark (BT-accept): the stacks of a
/// program with no recursion's instruction.
pub(crate) open spec fn no_rec_stack(stack: Seq<ChoiceC>) -> bool {
    forall|i: int| 0 <= i < stack.len() ==> !(#[trigger] stack[i] is Rec)
}

/// Over a stack with no recursion's mark, [`accept_to`] finds the
/// topmost lookaround's mark ([`top_mark`]) when it encloses `pc`
/// (BT-accept): every choice point above it is one the scan passes over.
pub(crate) proof fn lemma_accept_to_top<U>(prog: Program<U>, stack: Seq<ChoiceC>, pc: int)
    requires
        no_rec_stack(stack),
        0 <= top_mark(stack, true),
        stack[top_mark(stack, true)] matches ChoiceC::Mark(m, _) && look_encl(prog, m.pc, pc),
    ensures
        accept_to(prog, stack, pc, 0) == top_mark(stack, true),
    decreases stack.len(),
{
    lemma_top_mark(stack, true);
    let d = stack.drop_last();
    assert(stack.last() == stack[stack.len() - 1]);
    if top_mark(stack, true) < stack.len() - 1 {
        assert(passed(stack.last(), true));
        assert(top_mark(d, true) == top_mark(stack, true));
        assert(d[top_mark(d, true)] == stack[top_mark(stack, true)]);
        assert forall|i: int| 0 <= i < d.len() implies !(#[trigger] d[i] is Rec) by {
            assert(d[i] == stack[i]);
        }
        lemma_accept_to_top(prog, d, pc);
    } else {
        assert(stack.last() matches ChoiceC::Mark(_, k) && !(k is Atomic));
    }
}

/// [`accept_to`] in a program with no recursion's instruction
/// (BT-accept): -1, or a lookaround's mark that encloses `pc`.
pub(crate) proof fn lemma_accept_to_norec<U>(prog: Program<U>, stack: Seq<ChoiceC>, pc: int)
    requires
        no_recurse(prog),
    ensures
        -1 <= accept_to(prog, stack, pc, 0) < stack.len(),
        accept_to(prog, stack, pc, 0) >= 0 ==> (stack[accept_to(prog, stack, pc, 0)] matches ChoiceC::Mark(y, k) && k is Look
            && look_encl(prog, y.pc, pc)),
{
    lemma_accept_to(prog, stack, pc, 0);
    let i = accept_to(prog, stack, pc, 0);
    if i >= 0 {
        if let ChoiceC::Rec(y) = stack[i] {
            assert(calls_c(prog, y));
            assert(!recurse_inst(prog.insts@[y.pc]));
        }
    }
}

/// The first `GroupEnd` of `group` at or after `k`, or -1, as
/// `verbs::group_end_from` scans for it.
pub(crate) open spec fn end_from<U>(prog: Program<U>, k: int, group: u32) -> int
    decreases prog.insts@.len() - k,
{
    if !(0 <= k < prog.insts@.len()) {
        -1
    } else if prog.insts@[k] == (Inst::GroupEnd { group }) {
        k
    } else {
        end_from(prog, k + 1, group)
    }
}

/// [`end_from`] is -1 or a `GroupEnd` of `group` at or after `k`.
pub(crate) proof fn lemma_end_from<U>(prog: Program<U>, k: int, group: u32)
    ensures
        -1 <= end_from(prog, k, group) < prog.insts@.len(),
        end_from(prog, k, group) >= 0 ==> k <= end_from(prog, k, group) && prog.insts@[end_from(prog, k, group)] == (
        Inst::GroupEnd { group }),
    decreases prog.insts@.len() - k,
{
    if 0 <= k < prog.insts@.len() && prog.insts@[k] != (Inst::GroupEnd { group }) {
        lemma_end_from(prog, k + 1, group);
    }
}

/// Where `(*ACCEPT)` returns from the call at `pc` (VS-accept): the
/// called group's `GroupEnd`, the first one at or after the group's start,
/// else the first one anywhere (`verbs::group_end`); -1 for none.
pub(crate) open spec fn accept_ret<U>(prog: Program<U>, pc: int) -> int {
    if 0 <= pc < prog.insts@.len() {
        match prog.insts@[pc] {
            Inst::Recurse { group, target, .. } => if end_from(prog, target as int, group) >= 0 {
                end_from(prog, target as int, group)
            } else {
                end_from(prog, 0, group)
            },
            _ => -1,
        }
    } else {
        -1
    }
}

/// `(*ACCEPT)`'s step from `c` over `stack` (VS-accept), as
/// `verbs::accept` runs it, where it goes on:
///
/// - Inside a lookaround ([`accept_to`] finds its mark): the topmost
///   lookaround's mark ([`top_mark`], whose frame `assert::look_end(m,
///   true)` ends, found through `find_open`; in a compiled program the
///   one [`accept_to`] found) ends as [`accept_look`] says.
/// - Inside an open recursion ([`accept_to`] finds its call's mark): the
///   stack cut to just above the call's mark, which stays for the return
///   to pair with, and on at the called group's `GroupEnd`
///   ([`accept_ret`]), at the same place with the same state.
/// - At the top level, an empty match where `NOTEMPTY` or
///   `NOTEMPTY_ATSTART` forbid it backtracks (`accept_match`'s first
///   test, [`match_ok`]'s first half).
/// - Anything else is `Stuck`, or ends the attempt ([`accept_end`]).
pub(crate) open spec fn accept_step<U>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>) -> GroupNext {
    let i = accept_to(prog, stack, c.pc, 0);
    if 0 <= i < stack.len() {
        match stack[i] {
            ChoiceC::Mark(_, _) => accept_look(prog, c, stack, top_mark(stack, true)),
            ChoiceC::Rec(x) => if accept_ret(prog, x.pc) >= 0 {
                GroupNext::Go(moved(c, accept_ret(prog, x.pc), c.pos), stack.subrange(0, i + 1))
            } else {
                GroupNext::Stuck
            },
            _ => GroupNext::Stuck,
        }
    } else if empty_barred(state_view(v, c), c.pos) {
        GroupNext::Back(stack)
    } else {
        GroupNext::Stuck
    }
}

/// How `(*ACCEPT)` ends the lookaround whose mark is at `t` of `stack`
/// (VS-accept), as its `LookEnd` would (`assert::look_end(m, true)`), the
/// stack cut to below the mark, but the match start put back to the
/// mark's (`put_back(.., true, ..)`): a positive lookaround goes on past
/// its `LookEnd` at the mark's position, a negative one backtracks, and
/// an assertion condition goes where a matched body sends it
/// ([`cond_target`]), with the mark's mark put back too (VS-mark-b:
/// `put_back`'s `mark` is `condition && accept`). The lookbehind end
/// check is skipped, which the
/// state model's `LookEnd` does not make either.
pub(crate) open spec fn accept_look<U>(prog: Program<U>, c: Config, stack: Seq<ChoiceC>, t: int) -> GroupNext {
    if 0 <= t < stack.len() {
        match stack[t] {
            ChoiceC::Mark(m, _) => if look_c_at(prog, m.pc) {
                GroupNext::Go(
                    Config {
                        pc: cond_target(prog, m.pc, !mark_neg(prog, m, MarkKind::Look)),
                        pos: m.pos,
                        start: m.start,
                        mark: m.mark,
                        ..c
                    },
                    stack.subrange(0, t),
                )
            } else if look_g_at(prog, m.pc) {
                if mark_neg(prog, m, MarkKind::Look) {
                    GroupNext::Back(stack.subrange(0, t))
                } else {
                    GroupNext::Go(
                        Config { pc: prog.insts@[m.pc]->end as int + 1, pos: m.pos, start: m.start, ..c },
                        stack.subrange(0, t),
                    )
                }
            } else if super::spec_napl::look_n_at(prog, m.pc) {
                super::spec_napl::accept_n(prog, c, m, stack, t)
            } else {
                GroupNext::Stuck
            },
            _ => GroupNext::Stuck,
        }
    } else {
        GroupNext::Stuck
    }
}

/// [`match_ok`]'s first half: an empty match where `NOTEMPTY` or
/// `NOTEMPTY_ATSTART` forbid it.
pub(crate) open spec fn empty_barred<U>(v: AttemptView<U>, pos: int) -> bool {
    v.start == pos && (v.notempty || (v.notempty_atstart && v.start == v.start_offset))
}

/// How `(*ACCEPT)` at the top level ends the attempt (VS-accept,
/// `verbs::accept_match`), where no lookaround or recursion encloses it
/// ([`accept_to`] is -1) and the match is not an empty one barred
/// ([`empty_barred`], where it backtracks instead): under `ENDANCHORED`,
/// short of the subject's end, with no match and no backtracking (where
/// `Match` backtracks); else with the match from the match start to the
/// position.
pub(crate) open spec fn accept_end<U>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>) -> Option<Ended> {
    if accept_to(prog, stack, c.pc, 0) >= 0 || empty_barred(state_view(v, c), c.pos) {
        None
    } else if v.endanchored && c.pos != v.s.len() {
        Some(Ended::NoMatch)
    } else {
        Some(Ended::Match((c.start, c.pos, c.slots)))
    }
}

/// `prog` has no `(*ACCEPT)` the state model runs (VS-accept):
/// [`vm_run_cv`] steps over it as before it had them, so [`vm_run_c`] and
/// [`vm_run_cs`] run it as [`vm_run_cv`] does under their other premises.
pub(crate) open spec fn no_accept<U>(prog: Program<U>) -> bool {
    forall|k: int| 0 <= k < prog.insts@.len() ==> !#[trigger] accept_at(prog, k)
}

/// An unnamed `(*ACCEPT)` [`specified_cv`] admits (VS-accept-b, #1558):
/// every one, since VS-accept-c (#1769) also in a program with
/// recursion, where one inside a called group returns through the call's
/// mark ([`accept_step`]'s `Rec` case): the calls' levels carry it, as a
/// call's rule in `levels::chain_moves` puts the called group's
/// [`accept_ret`] in the group's body.
pub(crate) open spec fn accept_inst<U>(prog: Program<U>, i: int) -> bool {
    accept_at(prog, i)
}

/// A script run's check at `c` (VS-sr, #1600), as `script_run::step`
/// takes the `ScriptRun` naming register `reg`: `Some(true)` to go on
/// past it, `Some(false)` to backtrack into the body, `None` where the VM
/// answers `ERROR_INTERNAL` (a register past the table, a negative start,
/// or a position past the window). A start at or past the position
/// passes without reading; otherwise the run from the start to the
/// position passes as SC1's `sr_pass` says, over the attempt's window
/// (the VM's check over the whole subject reads nothing past the
/// position, `script_run::lemma_sr_pass_window`).
pub(crate) open spec fn sr_next<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, reg: u32) -> Option<bool> {
    if !((reg as int) < c.regs.len()) {
        None
    } else if c.regs[reg as int] >= c.pos {
        Some(true)
    } else if c.regs[reg as int] < 0 || c.pos > v.s.len() {
        None
    } else {
        Some(super::script_run::sr_pass(v.s, prog.utf, c.regs[reg as int], c.pos))
    }
}

/// The fuel a script run's check at `c` takes (VS-sr-b, #1600): one for
/// the step, and one for each unit from the start in register `reg` to
/// the position, since `script_run::step` charges a match call for each
/// character it reads (ABI-004), at most one a unit. A start at or past
/// the position reads nothing.
pub(crate) open spec fn sr_cost(c: Config, reg: u32) -> nat {
    if (reg as int) < c.regs.len() && c.regs[reg as int] < c.pos {
        (c.pos - c.regs[reg as int] + 1) as nat
    } else {
        1
    }
}

/// A `ScriptRun` at `k` (VS-sr).
pub(crate) open spec fn sr_at<U>(prog: Program<U>, k: int) -> bool {
    0 <= k < prog.insts@.len() && prog.insts@[k] is ScriptRun
}

/// A script run's check [`specified_cv`] admits (VS-sr-b, #1600): one in
/// a program with no recursion's instruction, so that its register is
/// never one a return restores and the calls' levels
/// (`levels::lv_sn`) hold at once.
pub(crate) open spec fn sr_inst<U>(prog: Program<U>, i: int) -> bool {
    sr_at(prog, i) && no_recurse(prog)
}

/// `prog` has no script run's check (VS-sr): [`vm_run_cv`] steps over it
/// as before it had them, so [`vm_run_c`] and [`vm_run_cs`], which do not
/// step one, run it as [`vm_run_cv`] does under their other premises.
pub(crate) open spec fn no_sr<U>(prog: Program<U>) -> bool {
    forall|k: int| 0 <= k < prog.insts@.len() ==> !#[trigger] sr_at(prog, k)
}

/// The script-run arm on an empty run (VS-sr): `(*sr:)` as `RegSavePos
/// 0; ScriptRun 0; Match`, at any position. The check's start is the
/// position, so it passes without reading, and the attempt matches empty
/// there. An arm that failed an empty run answers no match.
pub(crate) proof fn lemma_sr_empty<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, at: int)
    requires
        prog.insts@ == seq![Inst::RegSavePos { reg: 0 }, Inst::ScriptRun { reg: 0 }, Inst::Match],
        !v.notempty,
        !v.notempty_atstart,
        !v.endanchored,
    ensures
        ({
            let n = None::<int>;
            let c0 = Config { pc: 0, pos: at, regs: seq![0int], slots: seq![n, n], start: at, mark: 0 };
            vm_run_cv(prog, v, c0, Seq::<ChoiceC>::empty(), 4) == Some(Ended::Match((at, at, seq![n, n])))
        }),
{
    let n = None::<int>;
    let e = Seq::<ChoiceC>::empty();
    let c0 = Config { pc: 0, pos: at, regs: seq![0int], slots: seq![n, n], start: at, mark: 0 };
    let c1 = Config { pc: 1, pos: at, regs: seq![at], slots: seq![n, n], start: at, mark: 0 };
    assert(state_step(Inst::RegSavePos { reg: 0 }, c0) == Some(c1)) by {
        assert(seq![0int].update(0, at) =~= seq![at]);
    }
    assert(vm_run_cv(prog, v, c0, e, 4) == vm_run_cv(prog, v, c1, e, 3)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    assert(sr_next(prog, v, c1, 0) == Some(true));
    assert(vm_run_cv(prog, v, c1, e, 3) == vm_run_cv(prog, v, moved(c1, 2, at), e, 2)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    assert(match_ok(state_view(v, moved(c1, 2, at)), at));
    assert(vm_run_cv(prog, v, moved(c1, 2, at), e, 2) == Some(Ended::Match((at, at, seq![n, n])))) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
}

/// The script-run arm as one lemma (VS-sr), for the run induction's turn
/// (VS-sr-b): on past the check where it passes, backtracking where it
/// fails, nothing the model specifies where the VM refuses the step,
/// each for the check's cost in fuel ([`sr_cost`], VS-sr-b); with less
/// fuel the run has not ended.
pub(crate) proof fn lemma_run_cv_sr<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, f: nat)
    requires
        sr_at(prog, c.pc),
    ensures
        sr_cost(c, prog.insts@[c.pc]->ScriptRun_reg) >= 1,
        vm_run_cv(prog, v, c, stack, f + sr_cost(c, prog.insts@[c.pc]->ScriptRun_reg)) == match sr_next(
            prog,
            v,
            c,
            prog.insts@[c.pc]->ScriptRun_reg,
        ) {
            Some(ok) => if ok {
                vm_run_cv(prog, v, moved(c, c.pc + 1, c.pos), stack, f)
            } else {
                vm_back_cv(prog, v, stack, f)
            },
            None => None,
        },
        vm_run_cv(prog, v, c, stack, (sr_cost(c, prog.insts@[c.pc]->ScriptRun_reg) - 1) as nat) is None,
{
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
}

/// The script-run arm when the check fails (VS-sr): `.(*sr:..|.)` as
/// `AnyUnit; RegSavePos 0; Split 3, 6; AnyUnit; AnyUnit; Jump 7; AnyUnit;
/// ScriptRun 0; Match`, over three units whose run from 1 to 3 is not a
/// script run (in either mode: in UTF mode, say, `a` then a Greek letter
/// in 16-bit units). The first branch's check, from the register (1, not
/// the match start 0) to 3, fails, so the run backtracks into the body;
/// the second branch's run, one unit, passes, and the attempt matches
/// `(0, 2)`. An arm that went on after a failed check answers `(0, 3)`;
/// one that ended the attempt, or read the run from the match start,
/// answers otherwise or not as Verus can show.
pub(crate) proof fn lemma_sr_back<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>)
    requires
        prog.insts@ == seq![
            Inst::AnyUnit,
            Inst::RegSavePos { reg: 0 },
            Inst::Split { first: 3, second: 6 },
            Inst::AnyUnit,
            Inst::AnyUnit,
            Inst::Jump(7),
            Inst::AnyUnit,
            Inst::ScriptRun { reg: 0 },
            Inst::Match,
        ],
        v.s.len() == 3,
        !super::script_run::sr_pass(v.s, prog.utf, 1, 3),
        !v.notempty,
        !v.notempty_atstart,
        !v.endanchored,
    ensures
        ({
            let n = None::<int>;
            let c0 = Config { pc: 0, pos: 0, regs: seq![0int], slots: seq![n, n], start: 0, mark: 0 };
            vm_run_cv(prog, v, c0, Seq::<ChoiceC>::empty(), 20) == Some(Ended::Match((0, 2, seq![n, n])))
        }),
{
    let n = None::<int>;
    let e = Seq::<ChoiceC>::empty();
    let c0 = Config { pc: 0, pos: 0, regs: seq![0int], slots: seq![n, n], start: 0, mark: 0 };
    let c1 = moved(c0, 1, 1);
    let c2 = Config { pc: 2, pos: 1, regs: seq![1int], slots: seq![n, n], start: 0, mark: 0 };
    let st = e.push(ChoiceC::At(moved(c2, 6, 1)));
    assert(local_item_spec(prog, v.s, 0, Inst::AnyUnit) == Some(1int));
    assert(vm_run_cv(prog, v, c0, e, 20) == vm_run_cv(prog, v, c1, e, 19)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    assert(state_step(Inst::RegSavePos { reg: 0 }, c1) == Some(c2)) by {
        assert(seq![0int].update(0, 1) =~= seq![1int]);
    }
    assert(vm_run_cv(prog, v, c1, e, 19) == vm_run_cv(prog, v, c2, e, 18)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    assert(vm_run_cv(prog, v, c2, e, 18) == vm_run_cv(prog, v, moved(c2, 3, 1), st, 17)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    assert(local_item_spec(prog, v.s, 1, Inst::AnyUnit) == Some(2int));
    assert(local_item_spec(prog, v.s, 2, Inst::AnyUnit) == Some(3int));
    assert(vm_run_cv(prog, v, moved(c2, 3, 1), st, 17) == vm_run_cv(prog, v, moved(c2, 4, 2), st, 16)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    assert(vm_run_cv(prog, v, moved(c2, 4, 2), st, 16) == vm_run_cv(prog, v, moved(c2, 5, 3), st, 15)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    assert(vm_run_cv(prog, v, moved(c2, 5, 3), st, 15) == vm_run_cv(prog, v, moved(c2, 7, 3), st, 14)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    // The first branch's check fails: backtrack into the body.
    assert(sr_next(prog, v, moved(c2, 7, 3), 0) == Some(false)) by {
        assert(moved(c2, 7, 3).regs[0] == 1);
    }
    // The check from 1 to 3 takes three of fuel (`sr_cost`, VS-sr-b).
    assert(vm_run_cv(prog, v, moved(c2, 7, 3), st, 14) == vm_back_cv(prog, v, st, 11)) by {
        reveal_with_fuel(vm_run_cv, 1);
        reveal_with_fuel(vm_back_cv, 1);
        reveal_with_fuel(vm_rep_cv, 1);
    }
    assert(st.drop_last() =~= e);
    assert(st.last() == ChoiceC::At(moved(c2, 6, 1)));
    assert(vm_back_cv(prog, v, st, 11) == vm_run_cv(prog, v, moved(c2, 6, 1), e, 11)) by {
        reveal_with_fuel(vm_run_cv, 1);
        reveal_with_fuel(vm_back_cv, 1);
        reveal_with_fuel(vm_rep_cv, 1);
    }
    assert(vm_run_cv(prog, v, moved(c2, 6, 1), e, 11) == vm_run_cv(prog, v, moved(c2, 7, 2), e, 10)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    // The second branch's check, one unit, passes, for two of fuel.
    super::script_run::lemma_sr_pass_one(v.s, prog.utf, 1);
    assert(sr_next(prog, v, moved(c2, 7, 2), 0) == Some(true));
    assert(vm_run_cv(prog, v, moved(c2, 7, 2), e, 10) == vm_run_cv(prog, v, moved(c2, 8, 2), e, 8)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    assert(match_ok(state_view(v, moved(c2, 8, 2)), 2));
    assert(vm_run_cv(prog, v, moved(c2, 8, 2), e, 8) == Some(Ended::Match((0, 2, seq![n, n])))) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
}

/// Where `\X` (`ExtGrapheme`, VS-X, #1668) at `pos` ends, as
/// `unicode::ext_grapheme` matches it (GB1): the end of the extended
/// grapheme cluster that starts there, `cluster::cluster_end` over the
/// attempt's window from its floor (a Regional_Indicator pair's count
/// reads back no further than the floor), or nothing where none starts
/// (at or past the window's end, or at a sequence that decodes to no
/// character), where the VM backtracks. The step reads the mode only
/// through `char_at_spec` and `char_before_spec`, as every character
/// test does. It charges no match call of its own (`unicode::step`
/// keeps the budget, `Machine::same_run`), so the arm takes a step's
/// fuel, as a local item's does.
pub(crate) open spec fn xg_next<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, pos: int) -> Option<int> {
    super::cluster::cluster_end(v.s, v.floor, prog.utf, pos)
}

/// An `ExtGrapheme` at `k` (VS-X): a `\X` of its own, or a `RepeatOne`'s
/// item.
pub(crate) open spec fn xg_at<U>(prog: Program<U>, k: int) -> bool {
    0 <= k < prog.insts@.len() && prog.insts@[k] is ExtGrapheme
}

/// `prog` has no `\X` (VS-X): [`vm_run_cv`] steps over it as before it
/// had them, so [`vm_run_c`], which does not step one, runs it as
/// [`vm_run_cv`] does under its other premises. [`vm_run_cs`] steps a
/// lone `\X` and a `\X` repeat as [`vm_run_cv`] does (VS-X-c, #2019,
/// `spec_xg`; BT-X-rep, #2292, `spec_xrep_cs`); the `cs` family still
/// asks for it in its first alternative.
pub(crate) open spec fn no_xg<U>(prog: Program<U>) -> bool {
    forall|k: int| 0 <= k < prog.insts@.len() ==> !#[trigger] xg_at(prog, k)
}

/// [`no_xg`] as `bt::bt_scan` ensures it (VS-X-b): opaque, so that the
/// scan's loop, whose returns all refuse, does not weigh the program's
/// instructions against it. [`lemma_no_xg_hidden`] opens it.
#[verifier::opaque]
pub(crate) open spec fn no_xg_hidden<U>(prog: Program<U>) -> bool {
    no_xg(prog)
}

/// [`no_xg_hidden`] is [`no_xg`].
pub(crate) proof fn lemma_no_xg_hidden<U>(prog: Program<U>)
    ensures
        no_xg_hidden(prog) == no_xg(prog),
{
    reveal(no_xg_hidden);
}

/// A lone `\X` [`specified_cv`] admits (VS-X-b, #1668): one in a program
/// with no recursion's instruction, as a script run's check
/// ([`sr_inst`]), so that the calls' levels (`levels::lv_sn`) hold at
/// once and the witness bridge (`witness::lemma_run_v_matched`) takes
/// it. A repeated one is a `RepeatOne`'s item, which `rep_local` does
/// not admit.
#[verifier::opaque]
pub(crate) open spec fn xg_inst<U>(prog: Program<U>, i: int) -> bool {
    xg_at(prog, i) && no_recurse(prog)
}

/// A cluster ends past where it starts and within the window (VS-X-b):
/// what the witness bridge needs of [`xg_next`] for a move of `A`.
pub(crate) proof fn lemma_xg_next_within<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, pos: int)
    requires
        xg_next(prog, v, pos) is Some,
    ensures
        pos < xg_next(prog, v, pos)->0 <= v.s.len(),
{
    let w = super::cluster::walk_start(v.s, prog.utf, pos)->0;
    lemma_walk_last_within(v.s, v.floor, prog.utf, w);
}

/// The walk's last state ends at or past where `w` does, within `s`.
proof fn lemma_walk_last_within<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, w: super::cluster::Walk)
    requires
        w.end <= s.len(),
    ensures
        w.end <= super::cluster::walk_last(s, wf, utf, w).end <= s.len(),
    decreases s.len() - w.end,
{
    if let Some(n) = super::cluster::walk_next(s, wf, utf, w) {
        if w.end < n.end <= s.len() {
            lemma_walk_last_within(s, wf, utf, n);
        }
    }
}

/// The `\X` arm as one lemma (VS-X), for the run induction's turn
/// (VS-X-b): on past it at the end of the cluster that starts at the
/// position, backtracking where none does, for a step's fuel. Stated over
/// `cluster::cluster_end` itself, so that [`xg_next`] reading another
/// window, floor or mode is one Verus refuses here.
pub(crate) proof fn lemma_run_cv_xg<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, f: nat)
    requires
        xg_at(prog, c.pc),
    ensures
        vm_run_cv(prog, v, c, stack, f + 1) == match super::cluster::cluster_end(v.s, v.floor, prog.utf, c.pos) {
            Some(e) => vm_run_cv(prog, v, moved(c, c.pc + 1, e), stack, f),
            None => vm_back_cv(prog, v, stack, f),
        },
{
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
}

/// A cluster ends past its first character (VS-X): `\X` as `ExtGrapheme;
/// Match` over a window of CR, LF and `a`, in either mode. CR joins the
/// LF after it (`GB_TABLE`'s CR row), and LF joins nothing, so the
/// cluster at 0 ends at 2 and the attempt matches `(0, 2)` in two steps.
/// An arm that took one character answers `(0, 1)`; one that stayed at
/// the position answers `(0, 0)`; one that took more fuel than a step
/// runs out.
pub(crate) proof fn lemma_xg_crlf<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>)
    requires
        prog.insts@ == seq![Inst::ExtGrapheme, Inst::Match],
        v.s.len() == 3,
        v.s[0].spec_value() == 13,
        v.s[1].spec_value() == 10,
        v.s[2].spec_value() == 0x61,
        !v.endanchored,
    ensures
        ({
            let n = None::<int>;
            let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
            vm_run_cv(prog, v, c0, Seq::<ChoiceC>::empty(), 2) == Some(Ended::Match((0, 2, seq![n, n])))
        }),
{
    use super::cluster::{Walk, gb_of, joins_spec, walk_last, walk_next, walk_start};
    use cg_pcre2_unicode::props::GraphemeBreak;
    let n = None::<int>;
    let e = Seq::<ChoiceC>::empty();
    let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
    let s = v.s;
    let utf = prog.utf;
    let wf = v.floor;
    U::lemma_unit_ascii(s[0]);
    U::lemma_unit_ascii(s[1]);
    U::lemma_unit_ascii(s[2]);
    reveal(char_at_spec);
    assert(char_at_spec(s, utf, 0) == Some((13u32, 1int)));
    assert(char_at_spec(s, utf, 1) == Some((10u32, 1int)));
    assert(char_at_spec(s, utf, 2) == Some((0x61u32, 1int)));
    lemma_gb_crlf();
    let w0 = Walk { left: 0, end: 1, lgb: GraphemeBreak::Cr, wez: false };
    let w1 = Walk { left: 1, end: 2, lgb: GraphemeBreak::Lf, wez: false };
    assert(walk_start(s, utf, 0) == Some(w0));
    assert(joins_spec(GraphemeBreak::Cr, GraphemeBreak::Lf)) by {
        assert((1u32 << 1u32) & (1u32 << 1u32) != 0) by (bit_vector);
    }
    assert(walk_next(s, wf, utf, w0) == Some(w1));
    assert(!joins_spec(GraphemeBreak::Lf, gb_of(0x61))) by {
        let b = 1u32 << (gb_of(0x61) as u32);
        assert(0u32 & b == 0) by (bit_vector);
    }
    assert(walk_next(s, wf, utf, w1) is None);
    assert(walk_last(s, wf, utf, w1) == w1);
    assert(walk_last(s, wf, utf, w0) == w1);
    assert(xg_next(prog, v, 0) == Some(2int));
    assert(vm_run_cv(prog, v, c0, e, 2) == vm_run_cv(prog, v, moved(c0, 1, 2), e, 1)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    assert(match_ok(state_view(v, moved(c0, 1, 2)), 2));
    assert(vm_run_cv(prog, v, moved(c0, 1, 2), e, 1) == Some(Ended::Match((0, 2, seq![n, n])))) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
}

/// CR and LF have their own grapheme break properties (VS-X's example).
proof fn lemma_gb_crlf()
    ensures
        super::cluster::gb_of(13) == cg_pcre2_unicode::props::GraphemeBreak::Cr,
        super::cluster::gb_of(10) == cg_pcre2_unicode::props::GraphemeBreak::Lf,
{
    cg_pcre2_unicode::props::lemma_ascii_props(13);
    cg_pcre2_unicode::props::lemma_ascii_props(10);
    assert(cg_pcre2_unicode::props::ascii_record(13).grapheme_break == cg_pcre2_unicode::props::GraphemeBreak::Cr)
        by (compute_only);
    assert(cg_pcre2_unicode::props::ascii_record(10).grapheme_break == cg_pcre2_unicode::props::GraphemeBreak::Lf)
        by (compute_only);
}

/// No cluster starts at the window's end (VS-X): `(?:\X|)` with the empty
/// branch's place saved, as `Split 1, 3; ExtGrapheme; Match; Save 2;
/// Match`, at the end of any window. The cluster fails, so the run
/// backtracks to the second branch, which saves slot 2 and matches empty
/// there. An arm that went on at the position answers with slot 2
/// unset; one that ended the attempt answers no match.
pub(crate) proof fn lemma_xg_back<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>)
    requires
        prog.insts@ == seq![
            Inst::Split { first: 1, second: 3 },
            Inst::ExtGrapheme,
            Inst::Match,
            Inst::Save(2),
            Inst::Match,
        ],
        !v.notempty,
        !v.notempty_atstart,
    ensures
        ({
            let n = None::<int>;
            let at = v.s.len() as int;
            let c0 = Config { pc: 0, pos: at, regs: Seq::<int>::empty(), slots: seq![n, n, n, n], start: at, mark: 0 };
            vm_run_cv(prog, v, c0, Seq::<ChoiceC>::empty(), 4) == Some(
                Ended::Match((at, at, seq![n, n, Some(at), n])),
            )
        }),
{
    let n = None::<int>;
    let at = v.s.len() as int;
    let e = Seq::<ChoiceC>::empty();
    let c0 = Config { pc: 0, pos: at, regs: Seq::<int>::empty(), slots: seq![n, n, n, n], start: at, mark: 0 };
    let st = e.push(ChoiceC::At(moved(c0, 3, at)));
    assert(vm_run_cv(prog, v, c0, e, 4) == vm_run_cv(prog, v, moved(c0, 1, at), st, 3)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    assert(xg_next(prog, v, at) is None) by {
        reveal(char_at_spec);
    }
    assert(vm_run_cv(prog, v, moved(c0, 1, at), st, 3) == vm_back_cv(prog, v, st, 2)) by {
        reveal_with_fuel(vm_run_cv, 1);
        reveal_with_fuel(vm_back_cv, 1);
        reveal_with_fuel(vm_rep_cv, 1);
    }
    assert(st.drop_last() =~= e);
    assert(st.last() == ChoiceC::At(moved(c0, 3, at)));
    assert(vm_back_cv(prog, v, st, 2) == vm_run_cv(prog, v, moved(c0, 3, at), e, 2)) by {
        reveal_with_fuel(vm_run_cv, 1);
        reveal_with_fuel(vm_back_cv, 1);
        reveal_with_fuel(vm_rep_cv, 1);
    }
    let c4 = Config { pc: 4, pos: at, regs: Seq::<int>::empty(), slots: seq![n, n, Some(at), n], start: at, mark: 0 };
    assert(state_step(Inst::Save(2), moved(c0, 3, at)) == Some(c4)) by {
        assert(seq![n, n, n, n].update(2, Some(at)) =~= seq![n, n, Some(at), n]);
    }
    assert(vm_run_cv(prog, v, moved(c0, 3, at), e, 2) == vm_run_cv(prog, v, c4, e, 1)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    assert(match_ok(state_view(v, c4), at));
    assert(vm_run_cv(prog, v, c4, e, 1) == Some(Ended::Match((at, at, seq![n, n, Some(at), n])))) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
}

/// Where `\R` (`AnyNewline`, VS-R, #1783) at `pos` of the window `s`
/// ends, as `unicode::any_newline` matches it: a CR with an LF after it
/// as one unit pair, else a CR or an LF, and under `PCRE2_BSR_UNICODE`
/// also VT, FF, NEL, LS and PS (`bsr`); nothing at or past the window's
/// end, at a sequence that decodes to no character, or at any other
/// character, where the VM backtracks. The step reads the mode only
/// through `char_at_spec`, as every character test does. (The CR at the
/// window's end is upstream's partial check, `Machine::end_reached`,
/// which changes nothing with partial matching off, as every clause over
/// the state model has it.)
pub(crate) open spec fn nl_end<U: CodeUnit>(s: Seq<U>, utf: bool, bsr: Bsr, pos: int) -> Option<int> {
    match char_at_spec(s, utf, pos) {
        Some((c, n)) => if c == 0x0d {
            if pos + n < s.len() && s[pos + n].spec_value() == 0x0a {
                Some(pos + n + 1)
            } else {
                Some(pos + n)
            }
        } else if c == 0x0a {
            Some(pos + n)
        } else if bsr == Bsr::Unicode && (c == 0x0b || c == 0x0c || c == 0x85 || c == 0x2028 || c == 0x2029) {
            Some(pos + n)
        } else {
            None
        },
        None => None,
    }
}

/// [`nl_end`] over the attempt's window, in the program's mode and with
/// its `\R` convention (VS-R). It charges no match call of its own
/// (`unicode::step` keeps the budget), so the arm takes a step's fuel,
/// as a local item's does.
pub(crate) open spec fn nl_next<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, pos: int) -> Option<int> {
    nl_end(v.s, prog.utf, prog.bsr, pos)
}

/// Where the native view's `NlWide` ends (VS-nlw, #2132): [`nl_end`]
/// over the attempt's window as in UTF mode, whatever `prog.utf` is,
/// with the program's `\R` convention, so that the view's program
/// outside UTF mode (the native code's, `btsim::nonutf`) steps it as the
/// program steps its `\R` in UTF mode ([`lemma_nlw_utf`]).
pub(crate) open spec fn nlw_next<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, pos: int) -> Option<int> {
    nl_end(v.s, true, prog.bsr, pos)
}

/// VS-nlw: in UTF mode `NlWide` steps as `\R` ([`nl_next`]).
pub(crate) proof fn lemma_nlw_utf<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, pos: int)
    requires
        prog.utf,
    ensures
        nlw_next(prog, v, pos) == nl_next(prog, v, pos),
{
}

/// VS-nlw: `NlWide` steps the same in either mode: its step reads
/// `prog.bsr` and not `prog.utf`.
pub(crate) proof fn lemma_nlw_mode<U: CodeUnit>(p: Program<U>, q: Program<U>, v: AttemptView<U>, pos: int)
    requires
        p.bsr == q.bsr,
    ensures
        nlw_next(p, v, pos) == nlw_next(q, v, pos),
{
}

/// VS-nlw: `NlWide`'s step moves forward, by at least one unit, and stays
/// in the window.
pub(crate) proof fn lemma_nlw_moves<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, pos: int)
    ensures
        nlw_next(prog, v, pos) matches Some(e) ==> 0 <= pos < e <= v.s.len(),
{
    if nlw_next(prog, v, pos) is Some {
        lemma_nl_end_within(v.s, true, prog.bsr, pos);
    }
}

/// An `AnyNewline` at `k` (VS-R): a `\R` of its own, or a `RepeatOne`'s
/// item.
pub(crate) open spec fn nl_at<U>(prog: Program<U>, k: int) -> bool {
    0 <= k < prog.insts@.len() && prog.insts@[k] is AnyNewline
}

/// `prog` has no `\R` (VS-R): [`vm_run_cv`] steps over it as before it
/// had them, so [`vm_run_c`], which does not step one, runs it as
/// [`vm_run_cv`] does under its other premises. [`vm_run_cs`] steps a `\R`
/// as [`vm_run_cv`] does (VS-R-c, #1797), so the `cs` family does not ask
/// for it.
pub(crate) open spec fn no_nl<U>(prog: Program<U>) -> bool {
    forall|k: int| 0 <= k < prog.insts@.len() ==> !#[trigger] nl_at(prog, k)
}

/// [`no_nl`] as `bt::bt_scan` ensures it (VS-R): opaque, as
/// [`no_xg_hidden`] is. [`lemma_no_nl_hidden`] opens it.
#[verifier::opaque]
pub(crate) open spec fn no_nl_hidden<U>(prog: Program<U>) -> bool {
    no_nl(prog)
}

/// [`no_nl_hidden`] is [`no_nl`].
pub(crate) proof fn lemma_no_nl_hidden<U>(prog: Program<U>)
    ensures
        no_nl_hidden(prog) == no_nl(prog),
{
    reveal(no_nl_hidden);
}

/// A lone `\R` [`specified_cv`] admits (VS-R, #1783): one in a program
/// with no recursion's instruction, as a lone `\X` ([`xg_inst`]), so that
/// the calls' levels (`levels::lv_sn`) hold at once and the witness bridge
/// (`witness::lemma_run_v_matched`) takes it. A repeated one is a
/// `RepeatOne`'s item, which `rep_local` does not admit (#1783's second
/// part).
#[verifier::opaque]
pub(crate) open spec fn nl_inst<U>(prog: Program<U>, i: int) -> bool {
    nl_at(prog, i) && no_recurse(prog)
}

/// A `\R` ends past where it starts and within the window (VS-R): what
/// the witness bridge needs of [`nl_next`] for a move of `A`.
pub(crate) proof fn lemma_nl_end_within<U: CodeUnit>(s: Seq<U>, utf: bool, bsr: Bsr, pos: int)
    requires
        nl_end(s, utf, bsr, pos) is Some,
    ensures
        0 <= pos < nl_end(s, utf, bsr, pos)->0 <= s.len(),
{
    lemma_char_len(s, utf, pos);
    reveal(char_at_spec);
}

/// The `\R` arm as one lemma (VS-R), for the run induction's turn: on
/// past it where [`nl_end`] ends, backtracking where it ends nowhere, for
/// a step's fuel. Stated over [`nl_end`] itself, so that [`nl_next`]
/// reading another window, mode or convention is one Verus refuses here.
pub(crate) proof fn lemma_run_cv_nl<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, f: nat)
    requires
        nl_at(prog, c.pc),
    ensures
        vm_run_cv(prog, v, c, stack, f + 1) == match nl_end(v.s, prog.utf, prog.bsr, c.pos) {
            Some(e) => vm_run_cv(prog, v, moved(c, c.pc + 1, e), stack, f),
            None => vm_back_cv(prog, v, stack, f),
        },
{
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
}

/// A CRLF is one `\R` (VS-R): `\R` as `AnyNewline; Match` over a window
/// of CR, LF and `a`, in either mode and under either convention. The
/// `\R` at 0 ends at 2, so the attempt matches `(0, 2)` in two steps. An
/// arm that took the CR alone answers `(0, 1)`; one that stayed at the
/// position answers `(0, 0)`; one that took more fuel than a step runs
/// out.
pub(crate) proof fn lemma_nl_crlf<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>)
    requires
        prog.insts@ == seq![Inst::AnyNewline, Inst::Match],
        v.s.len() == 3,
        v.s[0].spec_value() == 13,
        v.s[1].spec_value() == 10,
        v.s[2].spec_value() == 0x61,
        !v.endanchored,
    ensures
        ({
            let n = None::<int>;
            let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
            vm_run_cv(prog, v, c0, Seq::<ChoiceC>::empty(), 2) == Some(Ended::Match((0, 2, seq![n, n])))
        }),
{
    let n = None::<int>;
    let e = Seq::<ChoiceC>::empty();
    let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
    let s = v.s;
    U::lemma_unit_ascii(s[0]);
    reveal(char_at_spec);
    assert(char_at_spec(s, prog.utf, 0) == Some((13u32, 1int)));
    assert(nl_next(prog, v, 0) == Some(2int));
    assert(vm_run_cv(prog, v, c0, e, 2) == vm_run_cv(prog, v, moved(c0, 1, 2), e, 1)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    assert(match_ok(state_view(v, moved(c0, 1, 2)), 2));
    assert(vm_run_cv(prog, v, moved(c0, 1, 2), e, 1) == Some(Ended::Match((0, 2, seq![n, n])))) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
}

/// `PCRE2_BSR_ANYCRLF` leaves VT out of `\R` (VS-R): `(?:\R|)` with the
/// empty branch's place saved, as `Split 1, 3; AnyNewline; Match; Save 2;
/// Match`, over a window whose first unit is VT, under that convention.
/// The `\R` fails, so the run backtracks to the second branch, which
/// saves slot 2 and matches empty at 0. An arm that took VT answers
/// `(0, 1)` with slot 2 unset; one that ended the attempt answers no
/// match.
pub(crate) proof fn lemma_nl_anycrlf_back<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>)
    requires
        prog.insts@ == seq![
            Inst::Split { first: 1, second: 3 },
            Inst::AnyNewline,
            Inst::Match,
            Inst::Save(2),
            Inst::Match,
        ],
        prog.bsr == Bsr::AnyCrLf,
        v.s.len() >= 1,
        v.s[0].spec_value() == 0x0b,
        !v.notempty,
        !v.notempty_atstart,
        !v.endanchored,
    ensures
        ({
            let n = None::<int>;
            let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n, n, n], start: 0, mark: 0 };
            vm_run_cv(prog, v, c0, Seq::<ChoiceC>::empty(), 4) == Some(
                Ended::Match((0, 0, seq![n, n, Some(0), n])),
            )
        }),
{
    let n = None::<int>;
    let e = Seq::<ChoiceC>::empty();
    let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n, n, n], start: 0, mark: 0 };
    let st = e.push(ChoiceC::At(moved(c0, 3, 0)));
    let s = v.s;
    U::lemma_unit_ascii(s[0]);
    assert(vm_run_cv(prog, v, c0, e, 4) == vm_run_cv(prog, v, moved(c0, 1, 0), st, 3)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    assert(nl_next(prog, v, 0) is None) by {
        reveal(char_at_spec);
        assert(char_at_spec(s, prog.utf, 0) == Some((0x0bu32, 1int)));
    }
    assert(vm_run_cv(prog, v, moved(c0, 1, 0), st, 3) == vm_back_cv(prog, v, st, 2)) by {
        reveal_with_fuel(vm_run_cv, 1);
        reveal_with_fuel(vm_back_cv, 1);
        reveal_with_fuel(vm_rep_cv, 1);
    }
    assert(st.drop_last() =~= e);
    assert(st.last() == ChoiceC::At(moved(c0, 3, 0)));
    assert(vm_back_cv(prog, v, st, 2) == vm_run_cv(prog, v, moved(c0, 3, 0), e, 2)) by {
        reveal_with_fuel(vm_run_cv, 1);
        reveal_with_fuel(vm_back_cv, 1);
        reveal_with_fuel(vm_rep_cv, 1);
    }
    let c4 = Config { pc: 4, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n, Some(0), n], start: 0, mark: 0 };
    assert(state_step(Inst::Save(2), moved(c0, 3, 0)) == Some(c4)) by {
        assert(seq![n, n, n, n].update(2, Some(0)) =~= seq![n, n, Some(0), n]);
    }
    assert(vm_run_cv(prog, v, moved(c0, 3, 0), e, 2) == vm_run_cv(prog, v, c4, e, 1)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    assert(match_ok(state_view(v, c4), 0));
    assert(vm_run_cv(prog, v, c4, e, 1) == Some(Ended::Match((0, 0, seq![n, n, Some(0), n])))) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
}

/// A callout point at `k` (VS-callout, #1831).
pub(crate) open spec fn co_at<U>(prog: Program<U>, k: int) -> bool {
    0 <= k < prog.insts@.len() && prog.insts@[k] is Callout
}

/// `prog` has no callout point (VS-callout): [`vm_run_cv`] steps over one
/// as a callout with no callout function does, [`vm_run_c`] does not, so
/// it runs a program as [`vm_run_cv`] does under its other premises only
/// with none. [`vm_run_cs`] steps one as [`vm_run_cv`] does
/// (BT-callout-nop, #1831), so the `cs` family needs it no more; its
/// lemmas still carry it in their first alternative, which stays true.
pub(crate) open spec fn no_co<U>(prog: Program<U>) -> bool {
    forall|k: int| 0 <= k < prog.insts@.len() ==> !#[trigger] co_at(prog, k)
}

/// [`no_co`], opaque, as [`no_xg_hidden`] is (VS-callout).
/// [`lemma_no_co_hidden`] opens it. `bt::bt_scan` ensured it until
/// BT-callout-nop (#1831's second slice), which lets native code take a
/// callout point outside UTF mode; nothing ensures or reads it now.
#[verifier::opaque]
pub(crate) open spec fn no_co_hidden<U>(prog: Program<U>) -> bool {
    no_co(prog)
}

/// [`no_co_hidden`] is [`no_co`].
pub(crate) proof fn lemma_no_co_hidden<U>(prog: Program<U>)
    ensures
        no_co_hidden(prog) == no_co(prog),
{
    reveal(no_co_hidden);
}

/// A callout point [`specified_cv`] admits (VS-callout, #1831): one that
/// names a callout point of the program (`vm::callout::step` answers
/// `PCRE2_ERROR_INTERNAL` for any other), since VS-callout-c (#2287) in a
/// program with recursion too, whose call levels it keeps. The state
/// model runs it as a callout with no callout function: a step on at the
/// same position, the state kept, for a step's fuel ([`vm_run_cv`]). The
/// machine's run is proved to answer so only with no callout function
/// (`exec::co_on`); with one the state model says nothing.
#[verifier::opaque]
pub(crate) open spec fn co_inst<U>(prog: Program<U>, i: int) -> bool {
    &&& co_at(prog, i)
    &&& prog.insts@[i] matches Inst::Callout(n) && (n as int) < prog.callouts@.len()
}

/// The callout arm as one lemma (VS-callout), for the run induction's
/// turn: on at the same position, for a step's fuel.
pub(crate) proof fn lemma_run_cv_co<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, f: nat)
    requires
        co_at(prog, c.pc),
    ensures
        vm_run_cv(prog, v, c, stack, f + 1) == vm_run_cv(prog, v, moved(c, c.pc + 1, c.pos), stack, f),
{
    reveal_with_fuel(vm_run_cv, 1);
}

/// A callout point on an example (VS-callout), so that a change to its
/// arm is one Verus refuses: `Callout(0); AnyUnit; Match` over one unit
/// matches `(0, 1)` within three steps. An arm that backtracked answers no
/// match; one that moved the position runs past the window and answers
/// no match; one that took more than a step's fuel runs out.
pub(crate) proof fn lemma_co_example<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>)
    requires
        prog.insts@ == seq![Inst::Callout(0), Inst::AnyUnit, Inst::Match],
        v.s.len() == 1,
        !v.endanchored,
    ensures
        ({
            let n = None::<int>;
            let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
            vm_run_cv(prog, v, c0, Seq::<ChoiceC>::empty(), 3) == Some(Ended::Match((0, 1, seq![n, n])))
        }),
{
    let n = None::<int>;
    let e = Seq::<ChoiceC>::empty();
    let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
    assert(co_at(prog, 0));
    lemma_run_cv_co(prog, v, c0, e, 2);
    assert(local_item_spec(prog, v.s, 0, Inst::AnyUnit) == Some(1int));
    assert(vm_run_cv(prog, v, moved(c0, 1, 0), e, 2) == vm_run_cv(prog, v, moved(c0, 2, 1), e, 1)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    assert(match_ok(state_view(v, moved(c0, 2, 1)), 1));
    assert(vm_run_cv(prog, v, moved(c0, 2, 1), e, 1) == Some(Ended::Match((0, 1, seq![n, n])))) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
}

/// `(*ACCEPT)` at the top level on an example (VS-accept), so that a
/// change to how it ends the attempt is one Verus refuses: `(?:.(*ACCEPT)|..)`
/// as `Split 1, 4; AnyUnit; Accept; Fail; AnyUnit; AnyUnit; Match`, over
/// two units. The first branch takes a unit and accepts at 1: the match
/// `(0, 1)`, or under `ENDANCHORED` the end of the attempt with no match,
/// though the second branch would match `(0, 2)`. An `(*ACCEPT)` that
/// backtracked under `ENDANCHORED` as `Match` does answers that match.
pub(crate) proof fn lemma_accept_top<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>)
    requires
        prog.insts@ == seq![
            Inst::Split { first: 1, second: 4 },
            Inst::AnyUnit,
            Inst::Verb { verb: Verb::Accept, name: None },
            Inst::Fail,
            Inst::AnyUnit,
            Inst::AnyUnit,
            Inst::Match,
        ],
        v.s.len() == 2,
    ensures
        ({
            let n = None::<int>;
            let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
            vm_run_cv(prog, v, c0, Seq::<ChoiceC>::empty(), 10) == if v.endanchored {
                Some(Ended::NoMatch)
            } else {
                Some(Ended::Match((0, 1, seq![n, n])))
            }
        }),
{
    let n = None::<int>;
    let e = Seq::<ChoiceC>::empty();
    let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
    let st = e.push(ChoiceC::At(moved(c0, 4, 0)));
    assert(vm_run_cv(prog, v, c0, e, 10) == vm_run_cv(prog, v, moved(c0, 1, 0), st, 9)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    assert(vm_run_cv(prog, v, moved(c0, 1, 0), st, 9) == vm_run_cv(prog, v, moved(c0, 2, 1), st, 8)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    // The `(*ACCEPT)`: no lookaround or recursion encloses it.
    let c2 = moved(c0, 2, 1);
    assert(accept_at(prog, 2));
    assert(accept_to(prog, st, 2, 0) == -1) by {
        reveal_with_fuel(accept_to, 2);
    }
    assert(!empty_barred(state_view(v, c2), 1));
    assert(vm_run_cv(prog, v, c2, st, 8) == accept_end(prog, v, c2, st)) by {
        reveal_with_fuel(vm_run_cv, 1);
        assert(verb_kind(prog, 2) is None);
        assert(!look1_at(prog, 2));
    }
}

/// `(*ACCEPT)`'s empty-match rule on an example (VS-accept):
/// `(?:(*ACCEPT)|.)` as `Split 1, 3; Accept; Fail; AnyUnit; Match` under
/// `NOTEMPTY`, over one unit. The `(*ACCEPT)` would match empty at 0,
/// which `NOTEMPTY` forbids, so it backtracks, and the second branch
/// matches `(0, 1)`. One that ignored the rule answers `(0, 0)`.
pub(crate) proof fn lemma_accept_empty<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>)
    requires
        prog.insts@ == seq![
            Inst::Split { first: 1, second: 3 },
            Inst::Verb { verb: Verb::Accept, name: None },
            Inst::Fail,
            Inst::AnyUnit,
            Inst::Match,
        ],
        v.s.len() == 1,
        v.notempty,
        !v.endanchored,
    ensures
        ({
            let n = None::<int>;
            let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
            vm_run_cv(prog, v, c0, Seq::<ChoiceC>::empty(), 10) == Some(Ended::Match((0, 1, seq![n, n])))
        }),
{
    let n = None::<int>;
    let e = Seq::<ChoiceC>::empty();
    let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
    let st = e.push(ChoiceC::At(moved(c0, 3, 0)));
    let c1 = moved(c0, 1, 0);
    assert(vm_run_cv(prog, v, c0, e, 10) == vm_run_cv(prog, v, c1, st, 9)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    // The `(*ACCEPT)` would match empty: it backtracks.
    assert(accept_at(prog, 1));
    assert(accept_to(prog, st, 1, 0) == -1) by {
        reveal_with_fuel(accept_to, 2);
    }
    assert(empty_barred(state_view(v, c1), 0));
    assert(accept_end(prog, v, c1, st) is None);
    assert(accept_step(prog, v, c1, st) == GroupNext::Back(st));
    assert(vm_run_cv(prog, v, c1, st, 9) == vm_back_cv(prog, v, st, 8)) by {
        reveal_with_fuel(vm_run_cv, 1);
        reveal_with_fuel(vm_back_cv, 1);
        reveal_with_fuel(vm_rep_cv, 1);
        assert(verb_kind(prog, 1) is None);
        assert(!look1_at(prog, 1));
    }
    assert(st.drop_last() =~= e);
    assert(st.last() == ChoiceC::At(moved(c0, 3, 0)));
    assert(vm_back_cv(prog, v, st, 8) == vm_run_cv(prog, v, moved(c0, 3, 0), e, 8)) by {
        reveal_with_fuel(vm_run_cv, 1);
        reveal_with_fuel(vm_back_cv, 1);
        reveal_with_fuel(vm_rep_cv, 1);
    }
    assert(vm_run_cv(prog, v, moved(c0, 3, 0), e, 8) == vm_run_cv(prog, v, moved(c0, 4, 1), e, 7)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    assert(vm_run_cv(prog, v, moved(c0, 4, 1), e, 7) == Some(Ended::Match((0, 1, seq![n, n])))) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
}

/// `(*ACCEPT)` in a positive lookahead on an example (VS-accept):
/// `(?=.\K(*ACCEPT))` then `.`, as `LookStart` (ahead, its `LookEnd` at
/// 4); `AnyUnit; SetStart; Accept; LookEnd; AnyUnit; Match`, over one
/// unit. The body takes the unit, moves the match start and accepts: the
/// lookahead holds, and the run goes on past its `LookEnd` back at 0 with
/// the match start put back, so it matches `(0, 1)`. One that kept the
/// body's `\K` answers `(1, 1)`; one that went on where the body ended
/// answers no match.
pub(crate) proof fn lemma_accept_look<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>)
    requires
        prog.insts@ == seq![
            Inst::LookStart {
                look: super::prog::Look { kind: LookKind::Ahead, negated: false, atomic: true },
                end: 4,
                cond_no: None,
            },
            Inst::AnyUnit,
            Inst::SetStart,
            Inst::Verb { verb: Verb::Accept, name: None },
            Inst::LookEnd,
            Inst::AnyUnit,
            Inst::Match,
        ],
        v.s.len() == 1,
        !v.endanchored,
    ensures
        ({
            let n = None::<int>;
            let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
            vm_run_cv(prog, v, c0, Seq::<ChoiceC>::empty(), 10) == Some(Ended::Match((0, 1, seq![n, n])))
        }),
{
    let n = None::<int>;
    let e = Seq::<ChoiceC>::empty();
    let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
    assert(look_g_at(prog, 0));
    assert(!look1_at(prog, 0));
    let st = e.push(ChoiceC::Mark(c0, MarkKind::Look));
    assert(group_step(prog, v, c0, e) == GroupNext::Go(moved(c0, 1, 0), st));
    assert(vm_run_cv(prog, v, c0, e, 10) == vm_run_cv(prog, v, moved(c0, 1, 0), st, 9)) by {
        lemma_run_cv_group(prog, v, c0, e, 9);
    }
    assert(vm_run_cv(prog, v, moved(c0, 1, 0), st, 9) == vm_run_cv(prog, v, moved(c0, 2, 1), st, 8)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    let c3 = Config { pc: 3, pos: 1, start: 1, ..c0 };
    assert(vm_run_cv(prog, v, moved(c0, 2, 1), st, 8) == vm_run_cv(prog, v, c3, st, 7)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    // The `(*ACCEPT)` ends the lookahead: past its `LookEnd`, back at 0,
    // the match start put back.
    assert(accept_at(prog, 3));
    assert(look_encl(prog, 0, 3));
    assert(accept_to(prog, st, 3, 0) == 0) by {
        reveal_with_fuel(accept_to, 1);
    }
    assert(st.subrange(0, 0) =~= e);
    assert(!look_c_at(prog, 0));
    let c5 = Config { pc: 5, pos: 0, start: 0, ..c3 };
    assert(accept_end(prog, v, c3, st) is None);
    assert(accept_step(prog, v, c3, st) == GroupNext::Go(c5, e));
    assert(vm_run_cv(prog, v, c3, st, 7) == vm_run_cv(prog, v, c5, e, 6)) by {
        reveal_with_fuel(vm_run_cv, 1);
        assert(verb_kind(prog, 3) is None);
        assert(!look1_at(prog, 3));
    }
    assert(vm_run_cv(prog, v, c5, e, 6) == vm_run_cv(prog, v, moved(c5, 6, 1), e, 5)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    assert(vm_run_cv(prog, v, moved(c5, 6, 1), e, 5) == Some(Ended::Match((0, 1, seq![n, n])))) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
}

/// `(*ACCEPT)` in a negative lookahead on an example (VS-accept):
/// `(?!.(*ACCEPT))` as `LookStart` (ahead, negative, its `LookEnd` at 3);
/// `AnyUnit; Accept; LookEnd; Match`, over one unit. The body matches by
/// the `(*ACCEPT)`, so the lookahead fails, and with nothing to backtrack
/// to the attempt answers no match. One that went on past the `LookEnd`
/// answers a match.
pub(crate) proof fn lemma_accept_look_neg<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>)
    requires
        prog.insts@ == seq![
            Inst::LookStart {
                look: super::prog::Look { kind: LookKind::Ahead, negated: true, atomic: true },
                end: 3,
                cond_no: None,
            },
            Inst::AnyUnit,
            Inst::Verb { verb: Verb::Accept, name: None },
            Inst::LookEnd,
            Inst::Match,
        ],
        v.s.len() == 1,
    ensures
        ({
            let n = None::<int>;
            let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
            vm_run_cv(prog, v, c0, Seq::<ChoiceC>::empty(), 10) == Some(Ended::NoMatch)
        }),
{
    let n = None::<int>;
    let e = Seq::<ChoiceC>::empty();
    let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
    assert(look_g_at(prog, 0));
    assert(!look1_at(prog, 0));
    let st = e.push(ChoiceC::Mark(c0, MarkKind::Look));
    assert(group_step(prog, v, c0, e) == GroupNext::Go(moved(c0, 1, 0), st));
    assert(vm_run_cv(prog, v, c0, e, 10) == vm_run_cv(prog, v, moved(c0, 1, 0), st, 9)) by {
        lemma_run_cv_group(prog, v, c0, e, 9);
    }
    let c2 = moved(c0, 2, 1);
    assert(vm_run_cv(prog, v, moved(c0, 1, 0), st, 9) == vm_run_cv(prog, v, c2, st, 8)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    // The `(*ACCEPT)` ends the negative lookahead, which fails.
    assert(accept_at(prog, 2));
    assert(look_encl(prog, 0, 2));
    assert(accept_to(prog, st, 2, 0) == 0) by {
        reveal_with_fuel(accept_to, 1);
    }
    assert(st.subrange(0, 0) =~= e);
    assert(!look_c_at(prog, 0));
    assert(mark_neg(prog, c0, MarkKind::Look));
    assert(accept_end(prog, v, c2, st) is None);
    assert(accept_step(prog, v, c2, st) == GroupNext::Back(e));
    assert(vm_run_cv(prog, v, c2, st, 8) == vm_back_cv(prog, v, e, 7)) by {
        reveal_with_fuel(vm_run_cv, 1);
        reveal_with_fuel(vm_back_cv, 1);
        reveal_with_fuel(vm_rep_cv, 1);
        assert(verb_kind(prog, 2) is None);
        assert(!look1_at(prog, 2));
    }
    assert(vm_back_cv(prog, v, e, 7) == Some(Ended::NoMatch)) by {
        reveal_with_fuel(vm_back_cv, 1);
    }
}

/// [`accept_to`] passes over a lookaround's mark that does not enclose
/// the `(*ACCEPT)` (VS-accept), as `verbs::accept_to` passes a frame
/// `verbs::encloses` refuses: with `LookStart` at 0 (its `LookEnd` at 2)
/// and the `(*ACCEPT)` at 3, past it, the scan finds nothing.
pub(crate) proof fn lemma_accept_to_outside<U>(prog: Program<U>, x: Config)
    requires
        prog.insts@.len() == 4,
        prog.insts@[0] matches Inst::LookStart { end, .. } && end == 2,
        x.pc == 0,
    ensures
        accept_to(prog, seq![ChoiceC::Mark(x, MarkKind::Look)], 3, 0) == -1,
{
    let st = seq![ChoiceC::Mark(x, MarkKind::Look)];
    assert(!look_encl(prog, 0, 3));
    assert(st.drop_last() =~= Seq::<ChoiceC>::empty());
    reveal_with_fuel(accept_to, 2);
}

/// `(*ACCEPT)` in a recursion on an example (VS-accept): `Recurse 1 (3);
/// AnyUnit; Match; Split 4, 7; AnyUnit; Accept; Fail; GroupEnd 1` over
/// one unit. The call's first branch takes the unit and accepts: the
/// branch's choice point is cut, the run returns through the group's
/// `GroupEnd` at 1, and the `AnyUnit` after the call fails there. The
/// only choice point left is the call's own mark, so the attempt answers
/// no match. An `(*ACCEPT)` that kept the recursion's choice point would
/// backtrack into the second branch, return at 0 and match `(0, 1)`; one
/// that went past the `GroupEnd`, or failed, answers otherwise.
pub(crate) proof fn lemma_accept_rec<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>)
    requires
        prog.insts@ == seq![
            Inst::Recurse { group: 1, target: 3, returns: None },
            Inst::AnyUnit,
            Inst::Match,
            Inst::Split { first: 4, second: 7 },
            Inst::AnyUnit,
            Inst::Verb { verb: Verb::Accept, name: None },
            Inst::Fail,
            Inst::GroupEnd { group: 1 },
        ],
        v.s.len() == 1,
    ensures
        ({
            let n = None::<int>;
            let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
            vm_run_cv(prog, v, c0, Seq::<ChoiceC>::empty(), 100) == Some(Ended::NoMatch)
        }),
{
    let n = None::<int>;
    let e = Seq::<ChoiceC>::empty();
    let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
    // The call: its mark pushed, into the group (13 units of fuel).
    let st1 = e.push(ChoiceC::Rec(c0));
    assert(call_cost(c0, 1) == 13);
    assert(vm_run_cv(prog, v, c0, e, 100) == vm_run_cv(prog, v, moved(c0, 3, 0), st1, 87)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    let st2 = st1.push(ChoiceC::At(moved(c0, 7, 0)));
    assert(vm_run_cv(prog, v, moved(c0, 3, 0), st1, 87) == vm_run_cv(prog, v, moved(c0, 4, 0), st2, 86)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    let c5 = moved(c0, 5, 1);
    assert(vm_run_cv(prog, v, moved(c0, 4, 0), st2, 86) == vm_run_cv(prog, v, c5, st2, 85)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    // The `(*ACCEPT)`: the call's mark is the nearest, the branch's choice
    // point cut, on at the `GroupEnd`.
    assert(accept_at(prog, 5));
    assert(calls_c(prog, c0));
    assert(st2.drop_last() == st1);
    assert(st1.drop_last() =~= e);
    assert(accept_to(prog, st2, 5, 0) == 0) by {
        reveal_with_fuel(accept_to, 2);
    }
    assert(end_from(prog, 3, 1) == 7) by {
        reveal_with_fuel(end_from, 5);
    }
    assert(accept_ret(prog, 0) == 7);
    assert(st2.subrange(0, 1) =~= st1);
    let c7 = moved(c0, 7, 1);
    assert(accept_end(prog, v, c5, st2) is None);
    assert(accept_step(prog, v, c5, st2) == GroupNext::Go(c7, st1));
    assert(vm_run_cv(prog, v, c5, st2, 85) == vm_run_cv(prog, v, c7, st1, 84)) by {
        reveal_with_fuel(vm_run_cv, 1);
        assert(verb_kind(prog, 5) is None);
        assert(!look1_at(prog, 5));
    }
    // The return, to the `AnyUnit` after the call, at 1.
    assert(rec_open(prog, st1, 0) == 0) by {
        reveal_with_fuel(rec_open, 2);
    }
    assert(returns_list(prog, None) == Some(Seq::<u32>::empty()));
    assert(ret_step(prog, st1, 1) == Some(Some((c0, Seq::<u32>::empty()))));
    assert(ret_cost(c7, Seq::<u32>::empty()) == 4);
    let b = ret_config(c0, c7, Seq::<u32>::empty());
    assert(ret_slots(c0.slots, c7.slots, Seq::<u32>::empty()) =~= c0.slots);
    assert(b == moved(c0, 1, 1));
    let st3 = st1.push(ChoiceC::Rec(c7));
    assert(vm_run_cv(prog, v, c7, st1, 84) == vm_run_cv(prog, v, b, st3, 80)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    // The `AnyUnit` fails at the end; backtracking drops both marks.
    assert(vm_run_cv(prog, v, b, st3, 80) == vm_back_cv(prog, v, st3, 79)) by {
        assert(prog.insts@[1] == Inst::AnyUnit);
        reveal_with_fuel(vm_run_cv, 1);
        reveal_with_fuel(vm_back_cv, 1);
        reveal_with_fuel(vm_rep_cv, 1);
    }
    assert(st3.drop_last() == st1);
    assert(vm_back_cv(prog, v, st3, 79) == vm_back_cv(prog, v, st1, 78)) by {
        reveal_with_fuel(vm_back_cv, 1);
    }
    assert(vm_back_cv(prog, v, st1, 78) == vm_back_cv(prog, v, e, 77)) by {
        reveal_with_fuel(vm_back_cv, 1);
    }
    assert(vm_back_cv(prog, v, e, 77) == Some(Ended::NoMatch)) by {
        reveal_with_fuel(vm_back_cv, 1);
    }
}

/// The assertion-condition arms on an example (VS-look-cond), so that a
/// change to what a matched body does is one Verus refuses:
/// `(?(?=.\K)..)` and `(?(?!.\K)(*FAIL)|..)`, positive (`neg` unset) as
/// `LookStart` (ahead, its `LookEnd` at 3, "no" at 6); `AnyUnit;
/// SetStart; LookEnd; AnyUnit; Match; Fail`, negative as `LookStart`
/// ("no" at 5); `AnyUnit; SetStart; LookEnd; Fail; AnyUnit; Match`, over
/// one unit. The body takes the unit and moves the match start; a
/// positive condition holds, so the run goes on past the `LookEnd`, and a
/// negative one does not, so it goes to its "no" branch; either goes on
/// back at the start, with the match start put back, and matches the unit
/// from 0. A condition that kept the body's `\K`, went on where the body
/// ended, or took the wrong branch, answers otherwise.
pub(crate) proof fn lemma_look_cond_example<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, neg: bool)
    requires
        prog.insts@ == if neg {
            seq![
                Inst::LookStart {
                    look: super::prog::Look { kind: LookKind::Ahead, negated: true, atomic: true },
                    end: 3,
                    cond_no: Some(5),
                },
                Inst::AnyUnit,
                Inst::SetStart,
                Inst::LookEnd,
                Inst::Fail,
                Inst::AnyUnit,
                Inst::Match,
            ]
        } else {
            seq![
                Inst::LookStart {
                    look: super::prog::Look { kind: LookKind::Ahead, negated: false, atomic: true },
                    end: 3,
                    cond_no: Some(6),
                },
                Inst::AnyUnit,
                Inst::SetStart,
                Inst::LookEnd,
                Inst::AnyUnit,
                Inst::Match,
                Inst::Fail,
            ]
        },
        v.s.len() == 1,
        !v.endanchored,
    ensures
        ({
            let n = None::<int>;
            let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
            vm_run_cv(prog, v, c0, Seq::<ChoiceC>::empty(), 10) == Some(Ended::Match((0, 1, seq![n, n])))
        }),
{
    let n = None::<int>;
    let e = Seq::<ChoiceC>::empty();
    let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
    assert(look_c_at(prog, 0));
    // Into the body, the condition's mark pushed.
    let st = e.push(ChoiceC::Mark(c0, MarkKind::Look));
    lemma_run_cv_cond(prog, v, c0, e, 9);
    assert(vm_run_cv(prog, v, c0, e, 10) == vm_run_cv(prog, v, moved(c0, 1, 0), st, 9));
    // The unit, then `\K`.
    assert(vm_run_cv(prog, v, moved(c0, 1, 0), st, 9) == vm_run_cv(prog, v, moved(c0, 2, 1), st, 8)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    let c3 = Config { pc: 3, pos: 1, start: 1, ..c0 };
    assert(vm_run_cv(prog, v, moved(c0, 2, 1), st, 8) == vm_run_cv(prog, v, c3, st, 7)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    // The `LookEnd`: back at the start, the match start put back, past
    // the `LookEnd` (positive) or to the "no" branch (negative).
    assert(top_mark(st, true) == 0) by {
        reveal_with_fuel(top_mark, 2);
    }
    assert(st.subrange(0, 0) =~= e);
    assert(!look_g_at(prog, 0));
    assert(group_step(prog, v, c3, st) is Stuck);
    let t = if neg {
        5int
    } else {
        4int
    };
    let c4 = Config { pc: t, pos: 0, start: 0, ..c3 };
    assert(cond_step(prog, v, c3, st) == GroupNext::Go(c4, e));
    assert(vm_run_cv(prog, v, c3, st, 7) == vm_run_cv(prog, v, c4, e, 6)) by {
        lemma_run_cv_group(prog, v, c3, st, 6);
    }
    // The unit again, from 0, and the match.
    assert(vm_run_cv(prog, v, c4, e, 6) == vm_run_cv(prog, v, moved(c4, t + 1, 1), e, 5)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    assert(vm_run_cv(prog, v, moved(c4, t + 1, 1), e, 5) == Some(Ended::Match((0, 1, seq![n, n])))) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
}

/// A failed body on an example (VS-look-cond): `(?(?=(*FAIL))(*FAIL)|.)`
/// and `(?(?!(*FAIL)).|(*FAIL))`, positive (`neg` unset) as `LookStart`
/// (ahead, its `LookEnd` at 2, "no" at 4); `Fail; LookEnd; Fail; AnyUnit;
/// Match`, negative as `LookStart` ("no" at 5); `Fail; LookEnd; AnyUnit;
/// Match; Fail`, over one unit. The body fails at once: a positive
/// condition goes to its "no" branch, a negative one past its `LookEnd`,
/// and either matches the unit. A positive one that backtracked instead,
/// or a negative one that went to its "no" branch, answers no match.
pub(crate) proof fn lemma_look_cond_failed<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, neg: bool)
    requires
        prog.insts@ == if neg {
            seq![
                Inst::LookStart {
                    look: super::prog::Look { kind: LookKind::Ahead, negated: true, atomic: true },
                    end: 2,
                    cond_no: Some(5),
                },
                Inst::Fail,
                Inst::LookEnd,
                Inst::AnyUnit,
                Inst::Match,
                Inst::Fail,
            ]
        } else {
            seq![
                Inst::LookStart {
                    look: super::prog::Look { kind: LookKind::Ahead, negated: false, atomic: true },
                    end: 2,
                    cond_no: Some(4),
                },
                Inst::Fail,
                Inst::LookEnd,
                Inst::Fail,
                Inst::AnyUnit,
                Inst::Match,
            ]
        },
        v.s.len() == 1,
        !v.endanchored,
    ensures
        ({
            let n = None::<int>;
            let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
            vm_run_cv(prog, v, c0, Seq::<ChoiceC>::empty(), 10) == Some(Ended::Match((0, 1, seq![n, n])))
        }),
{
    let n = None::<int>;
    let e = Seq::<ChoiceC>::empty();
    let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
    assert(look_c_at(prog, 0));
    let st = e.push(ChoiceC::Mark(c0, MarkKind::Look));
    lemma_run_cv_cond(prog, v, c0, e, 9);
    assert(vm_run_cv(prog, v, c0, e, 10) == vm_run_cv(prog, v, moved(c0, 1, 0), st, 9));
    // The body fails: back onto the mark.
    assert(vm_run_cv(prog, v, moved(c0, 1, 0), st, 9) == vm_back_cv(prog, v, st, 8)) by {
        assert(prog.insts@[1] == Inst::Fail);
        reveal_with_fuel(vm_run_cv, 1);
        reveal_with_fuel(vm_back_cv, 1);
        reveal_with_fuel(vm_rep_cv, 1);
    }
    assert(st.drop_last() =~= e);
    let t = if neg {
        3int
    } else {
        4int
    };
    if neg {
        assert(mark_neg(prog, c0, MarkKind::Look));
    } else {
        assert(mark_cond(prog, c0, MarkKind::Look));
    }
    lemma_back_cv_mark(prog, v, st, 8);
    assert(vm_back_cv(prog, v, st, 8) == vm_run_cv(prog, v, moved(c0, t, 0), e, 8));
    // The unit, and the match.
    assert(vm_run_cv(prog, v, moved(c0, t, 0), e, 8) == vm_run_cv(prog, v, moved(c0, t + 1, 1), e, 7)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    assert(vm_run_cv(prog, v, moved(c0, t + 1, 1), e, 7) == Some(Ended::Match((0, 1, seq![n, n])))) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
}

/// A lookbehind condition too near the floor on an example
/// (VS-look-cond): `(?(?<=.)(*FAIL)|.)` and `(?(?<!.).|(*FAIL))`,
/// positive (`neg` unset) as `LookStart` (behind by one unit, its
/// `LookEnd` at 2, "no" at 4); `AnyUnit; LookEnd; Fail; AnyUnit; Match`,
/// negative as `LookStart` ("no" at 5); `AnyUnit; LookEnd; AnyUnit;
/// Match; Fail`, at the floor over one unit, outside UTF mode. No unit
/// lies behind, so the body cannot match: a positive condition goes to
/// its "no" branch and a negative one past its `LookEnd`, with no mark
/// pushed, and either matches the unit. One that backtracked instead, or
/// took the other branch, answers no match.
pub(crate) proof fn lemma_look_cond_short<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, neg: bool)
    requires
        prog.insts@ == if neg {
            seq![
                Inst::LookStart {
                    look: super::prog::Look { kind: LookKind::Behind { min: 1, max: 1 }, negated: true, atomic: true },
                    end: 2,
                    cond_no: Some(5),
                },
                Inst::AnyUnit,
                Inst::LookEnd,
                Inst::AnyUnit,
                Inst::Match,
                Inst::Fail,
            ]
        } else {
            seq![
                Inst::LookStart {
                    look: super::prog::Look { kind: LookKind::Behind { min: 1, max: 1 }, negated: false, atomic: true },
                    end: 2,
                    cond_no: Some(4),
                },
                Inst::AnyUnit,
                Inst::LookEnd,
                Inst::Fail,
                Inst::AnyUnit,
                Inst::Match,
            ]
        },
        !prog.utf,
        v.s.len() == 1,
        v.floor == 0,
        !v.endanchored,
    ensures
        ({
            let n = None::<int>;
            let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
            vm_run_cv(prog, v, c0, Seq::<ChoiceC>::empty(), 10) == Some(Ended::Match((0, 1, seq![n, n])))
        }),
{
    let n = None::<int>;
    let e = Seq::<ChoiceC>::empty();
    let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
    assert(look_c_at(prog, 0));
    let t = if neg {
        3int
    } else {
        4int
    };
    assert(cond_step(prog, v, c0, e) == GroupNext::Go(moved(c0, t, 0), e));
    lemma_run_cv_cond(prog, v, c0, e, 9);
    assert(vm_run_cv(prog, v, c0, e, 10) == vm_run_cv(prog, v, moved(c0, t, 0), e, 9));
    assert(vm_run_cv(prog, v, moved(c0, t, 0), e, 9) == vm_run_cv(prog, v, moved(c0, t + 1, 1), e, 8)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    assert(vm_run_cv(prog, v, moved(c0, t + 1, 1), e, 8) == Some(Ended::Match((0, 1, seq![n, n])))) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
}

/// A lookbehind condition entered exactly its length above the floor
/// (VS-look-cond): `(?(?<=.)|(*FAIL))` as `LookStart` (behind by one
/// unit, positive, its `LookEnd` at 2, "no" at 4); `AnyUnit; LookEnd;
/// Match; Fail`, at position 1 over one unit with the floor at 0,
/// outside UTF mode. The body runs one unit back, takes the unit, and the
/// condition holds: back at 1, the empty match `(1, 1)`. A lookbehind
/// that entered its body where it stands, or that took one unit above the
/// floor as too few, answers no match.
pub(crate) proof fn lemma_look_cond_behind<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>)
    requires
        prog.insts@ == seq![
            Inst::LookStart {
                look: super::prog::Look { kind: LookKind::Behind { min: 1, max: 1 }, negated: false, atomic: true },
                end: 2,
                cond_no: Some(4),
            },
            Inst::AnyUnit,
            Inst::LookEnd,
            Inst::Match,
            Inst::Fail,
        ],
        !prog.utf,
        v.s.len() == 1,
        v.floor == 0,
        !v.endanchored,
        !v.notempty,
        !v.notempty_atstart,
    ensures
        ({
            let n = None::<int>;
            let c0 = Config { pc: 0, pos: 1, regs: Seq::<int>::empty(), slots: seq![n, n], start: 1, mark: 0 };
            vm_run_cv(prog, v, c0, Seq::<ChoiceC>::empty(), 10) == Some(Ended::Match((1, 1, seq![n, n])))
        }),
{
    let n = None::<int>;
    let e = Seq::<ChoiceC>::empty();
    let c0 = Config { pc: 0, pos: 1, regs: Seq::<int>::empty(), slots: seq![n, n], start: 1, mark: 0 };
    assert(look_c_at(prog, 0));
    // One unit back, the condition's mark pushed.
    let st = e.push(ChoiceC::Mark(c0, MarkKind::Look));
    assert(cond_step(prog, v, c0, e) == GroupNext::Go(moved(c0, 1, 0), st));
    lemma_run_cv_cond(prog, v, c0, e, 9);
    assert(vm_run_cv(prog, v, c0, e, 10) == vm_run_cv(prog, v, moved(c0, 1, 0), st, 9));
    // The unit behind.
    assert(vm_run_cv(prog, v, moved(c0, 1, 0), st, 9) == vm_run_cv(prog, v, moved(c0, 2, 1), st, 8)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    // The `LookEnd`: back at 1, past it.
    let c2 = moved(c0, 2, 1);
    assert(top_mark(st, true) == 0) by {
        reveal_with_fuel(top_mark, 2);
    }
    assert(st.subrange(0, 0) =~= e);
    assert(!look_g_at(prog, 0));
    assert(group_step(prog, v, c2, st) is Stuck);
    let c3 = Config { pc: 3, pos: 1, start: 1, ..c2 };
    assert(cond_step(prog, v, c2, st) == GroupNext::Go(c3, e));
    assert(vm_run_cv(prog, v, c2, st, 8) == vm_run_cv(prog, v, c3, e, 7)) by {
        lemma_run_cv_group(prog, v, c2, st, 7);
    }
    assert(vm_run_cv(prog, v, c3, e, 7) == Some(Ended::Match((1, 1, seq![n, n])))) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
}

/// A lookbehind condition one unit short of its length above a floor
/// that is not 0 (VS-look-cond): `(?(?<=..)(*FAIL)|.)` as `LookStart`
/// (behind by two units, positive, its `LookEnd` at 3, "no" at 5);
/// `AnyUnit; AnyUnit; LookEnd; Fail; AnyUnit; Match`, at position 2 over
/// three units with the floor at 1, outside UTF mode. One unit lies
/// between the floor and the position, so the body cannot match: the
/// condition goes to its "no" branch with no mark pushed and matches the
/// last unit, `(2, 3)`. A lookbehind that measured from 0 rather than the
/// floor would enter its body, match it and fail on the "yes" branch.
pub(crate) proof fn lemma_look_cond_short_floor<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>)
    requires
        prog.insts@ == seq![
            Inst::LookStart {
                look: super::prog::Look { kind: LookKind::Behind { min: 2, max: 2 }, negated: false, atomic: true },
                end: 3,
                cond_no: Some(5),
            },
            Inst::AnyUnit,
            Inst::AnyUnit,
            Inst::LookEnd,
            Inst::Fail,
            Inst::AnyUnit,
            Inst::Match,
        ],
        !prog.utf,
        v.s.len() == 3,
        v.floor == 1,
        !v.endanchored,
    ensures
        ({
            let n = None::<int>;
            let c0 = Config { pc: 0, pos: 2, regs: Seq::<int>::empty(), slots: seq![n, n], start: 2, mark: 0 };
            vm_run_cv(prog, v, c0, Seq::<ChoiceC>::empty(), 10) == Some(Ended::Match((2, 3, seq![n, n])))
        }),
{
    let n = None::<int>;
    let e = Seq::<ChoiceC>::empty();
    let c0 = Config { pc: 0, pos: 2, regs: Seq::<int>::empty(), slots: seq![n, n], start: 2, mark: 0 };
    assert(look_c_at(prog, 0));
    assert(cond_step(prog, v, c0, e) == GroupNext::Go(moved(c0, 5, 2), e));
    lemma_run_cv_cond(prog, v, c0, e, 9);
    assert(vm_run_cv(prog, v, c0, e, 10) == vm_run_cv(prog, v, moved(c0, 5, 2), e, 9));
    assert(vm_run_cv(prog, v, moved(c0, 5, 2), e, 9) == vm_run_cv(prog, v, moved(c0, 6, 3), e, 8)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    assert(vm_run_cv(prog, v, moved(c0, 6, 3), e, 8) == Some(Ended::Match((2, 3, seq![n, n])))) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
}

/// An unnamed `(*SKIP)` in a condition's body (VS-look-cond), as
/// testinput2's `(?(?=b(*SKIP)a)bn|bnn)` and testinput1's negative ones
/// have: `(?(?=(*SKIP)(*FAIL))(*FAIL)|.)` and
/// `(?(?!(*SKIP)(*FAIL)).|(*FAIL))`, positive (`neg` unset) as
/// `LookStart` (its `LookEnd` at 3, "no" at 5); `Verb(SKIP); Fail;
/// LookEnd; Fail; AnyUnit; Match`, negative as `LookStart` ("no" at 6);
/// `Verb(SKIP); Fail; LookEnd; AnyUnit; Match; Fail`, over one unit.
/// Backtracking onto the verb stops at the condition's mark
/// ([`verb_boundary`], as `verbs::look_stops` stops at a condition's
/// frame of either sign), so the body fails and either condition goes
/// where a failed body goes, matching the unit. A verb that went through
/// the mark answers `Skip(0)`.
pub(crate) proof fn lemma_look_cond_verb<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, neg: bool)
    requires
        prog.insts@ == if neg {
            seq![
                Inst::LookStart {
                    look: super::prog::Look { kind: LookKind::Ahead, negated: true, atomic: true },
                    end: 3,
                    cond_no: Some(6),
                },
                Inst::Verb { verb: Verb::Skip, name: None },
                Inst::Fail,
                Inst::LookEnd,
                Inst::AnyUnit,
                Inst::Match,
                Inst::Fail,
            ]
        } else {
            seq![
                Inst::LookStart {
                    look: super::prog::Look { kind: LookKind::Ahead, negated: false, atomic: true },
                    end: 3,
                    cond_no: Some(5),
                },
                Inst::Verb { verb: Verb::Skip, name: None },
                Inst::Fail,
                Inst::LookEnd,
                Inst::Fail,
                Inst::AnyUnit,
                Inst::Match,
            ]
        },
        v.s.len() == 1,
        !v.endanchored,
    ensures
        ({
            let n = None::<int>;
            let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
            vm_run_cv(prog, v, c0, Seq::<ChoiceC>::empty(), 10) == Some(Ended::Match((0, 1, seq![n, n])))
        }),
{
    let n = None::<int>;
    let e = Seq::<ChoiceC>::empty();
    let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
    assert(look_c_at(prog, 0));
    let st = e.push(ChoiceC::Mark(c0, MarkKind::Look));
    lemma_run_cv_cond(prog, v, c0, e, 9);
    assert(vm_run_cv(prog, v, c0, e, 10) == vm_run_cv(prog, v, moved(c0, 1, 0), st, 9));
    // The verb's choice point.
    let c1 = moved(c0, 1, 0);
    assert(verb_kind(prog, 1) == Some(VerbKind::Skip));
    let st2 = st.push(ChoiceC::Verb(c1));
    lemma_run_cv_verb(prog, v, c1, st, 8);
    assert(vm_run_cv(prog, v, c1, st, 9) == vm_run_cv(prog, v, moved(c1, 2, 0), st2, 8));
    // The body fails: back onto the verb.
    assert(vm_run_cv(prog, v, moved(c1, 2, 0), st2, 8) == vm_back_cv(prog, v, st2, 7)) by {
        assert(prog.insts@[2] == Inst::Fail);
        reveal_with_fuel(vm_run_cv, 1);
        reveal_with_fuel(vm_back_cv, 1);
        reveal_with_fuel(vm_rep_cv, 1);
    }
    // Its boundary is the condition's mark.
    assert(st2.drop_last() =~= st);
    if neg {
        assert(mark_neg(prog, c0, MarkKind::Look));
    } else {
        assert(mark_cond(prog, c0, MarkKind::Look));
    }
    assert(look_encl(prog, 0, 1));
    assert(verb_boundary(prog, st, false, 1, 0) == 0) by {
        reveal_with_fuel(verb_boundary, 1);
    }
    lemma_back_cv_verb(prog, v, st2, 6);
    assert(st.subrange(0, 1) =~= st);
    assert(vm_back_cv(prog, v, st2, 7) == vm_back_cv(prog, v, st, 6));
    // Back onto the mark: where a failed body goes.
    assert(st.drop_last() =~= e);
    let t = if neg {
        4int
    } else {
        5int
    };
    lemma_back_cv_mark(prog, v, st, 6);
    assert(vm_back_cv(prog, v, st, 6) == vm_run_cv(prog, v, moved(c0, t, 0), e, 6));
    // The unit, and the match.
    assert(vm_run_cv(prog, v, moved(c0, t, 0), e, 6) == vm_run_cv(prog, v, moved(c0, t + 1, 1), e, 5)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    assert(vm_run_cv(prog, v, moved(c0, t + 1, 1), e, 5) == Some(Ended::Match((0, 1, seq![n, n])))) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
}

/// A [`look_g_at`] lookaround, or a one-step one, is no condition.
pub(crate) proof fn lemma_look_g_not_c<U>(prog: Program<U>, pc: int)
    ensures
        look_g_at(prog, pc) ==> !look_c_at(prog, pc),
        look1_at(prog, pc) ==> !look_c_at(prog, pc),
{
}

/// The part of a group ([`group_step`]) the instruction at `i` is: an
/// `AtomicStart` or `AtomicEnd`, the `LookStart` of a [`look_g_at`]
/// lookaround, or a `LookEnd`.
pub(crate) open spec fn group_inst<U>(prog: Program<U>, i: int) -> bool {
    prog.insts@[i] is AtomicStart || prog.insts@[i] is AtomicEnd || prog.insts@[i] is LookEnd || look_g_at(prog, i)
}

/// `prog` has no group the state model runs (VS-group): no `AtomicStart`,
/// no `AtomicEnd`, no [`look_g_at`] lookaround and (VS-napl) no
/// non-atomic one (`spec_napl::look_n_at`), so every [`group_step`] of it
/// is `Stuck` ([`lemma_no_group_stuck`]), whatever the stack, and so is
/// every `spec_napl::napl_step`, and (VS-vlb) no variable-length
/// lookbehind (`spec_vlb::look_v_at`), nor every `spec_vlb::vlb_step`,
/// and (VS-scs) no scan_substring (`spec_scs::scs_at`), so no
/// `spec_scs::scs_step` either.
pub(crate) open spec fn no_group<U>(prog: Program<U>) -> bool {
    forall|k: int|
        0 <= k < prog.insts@.len() ==> !(#[trigger] prog.insts@[k] is AtomicStart) && !(prog.insts@[k] is AtomicEnd)
            && !look_g_at(prog, k) && !super::spec_napl::look_n_at(prog, k) && !super::spec_vlb::look_v_at(prog, k)
            && !super::spec_scs::scs_at(prog, k)
}

/// A program with no group steps as no group.
pub(crate) proof fn lemma_no_group_stuck<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>)
    requires
        no_group(prog),
        0 <= c.pc < prog.insts@.len(),
    ensures
        group_step(prog, v, c, stack) is Stuck,
        // VS-napl: and so is a non-atomic lookaround's step.
        super::spec_napl::napl_step(prog, v, c, stack) is Stuck,
        // VS-vlb: and a variable-length lookbehind's, with no retry.
        super::spec_vlb::vlb_step(prog, v, c, stack) is Stuck,
        super::spec_vlb::no_vlb(prog),
        // VS-scs: and so is a scan_substring's.
        super::spec_scs::scs_step(prog, v, c, stack) is Stuck,
{
    super::spec_napl::lemma_napl_no_group(prog, v, c, stack);
    super::spec_vlb::lemma_no_group_vlb(prog, v, c, stack);
    assert(super::spec_scs::no_scs(prog)) by {
        assert forall|k: int| 0 <= k < prog.insts@.len() implies !#[trigger] super::spec_scs::scs_at(prog, k) by {
            assert(!(prog.insts@[k] is AtomicStart));
        }
    }
    super::spec_scs::lemma_scs_stuck(prog, v, c, stack);
    assert(!(prog.insts@[c.pc] is AtomicStart) && !(prog.insts@[c.pc] is AtomicEnd) && !look_g_at(prog, c.pc));
    if prog.insts@[c.pc] is LookEnd {
        let i = top_mark(stack, true);
        lemma_top_mark(stack, true);
        if 0 <= i < stack.len() {
            if let ChoiceC::Mark(m, _) = stack[i] {
                if look_g_at(prog, m.pc) {
                    assert(!look_g_at(prog, m.pc));
                }
            }
        }
    }
}

/// A `specified_cl` program has no group.
pub(crate) proof fn lemma_specified_cl_no_group<U>(prog: Program<U>)
    requires
        specified_cl(prog),
    ensures
        no_group(prog),
{
    reveal(specified_cl);
    assert forall|k: int| 0 <= k < prog.insts@.len() implies !(#[trigger] prog.insts@[k] is AtomicStart) && !(
    prog.insts@[k] is AtomicEnd) && !look_g_at(prog, k) by {
        if prog.insts@[k] is LookStart {
            assert(look1_inst(prog, k));
        }
    }
}

/// [`specified_cl`] with atomic groups and the lookarounds the state
/// model runs as groups (VS-group): every instruction specified, a state
/// item, a case-sensitive backreference, part of a one-step lookaround or
/// part of a group, and every `RepeatOne` over a local item.
#[verifier::opaque]
pub(crate) open spec fn specified_cg<U>(prog: Program<U>) -> bool {
    forall|i: int|
        0 <= i < prog.insts@.len() ==> (specified_inst(#[trigger] prog.insts@[i]) || state_inst(prog.insts@[i])
            || ref_inst(prog.insts@[i]) || look1_inst(prog, i) || group_inst(prog, i)) && (prog.insts@[i] is RepeatOne
            ==> rep_local(prog, i))
}

/// A `specified_cl` program is `specified_cg`.
pub(crate) proof fn lemma_specified_cl_cg<U>(prog: Program<U>)
    requires
        specified_cl(prog),
    ensures
        specified_cg(prog),
{
    reveal(specified_cl);
    reveal(specified_cg);
}

/// What [`specified_cg`] says of the instruction at `i`.
pub(crate) proof fn lemma_specified_cg_at<U>(prog: Program<U>, i: int)
    requires
        specified_cg(prog),
        0 <= i < prog.insts@.len(),
    ensures
        specified_inst(prog.insts@[i]) || state_inst(prog.insts@[i]) || ref_inst(prog.insts@[i]) || look1_inst(prog, i)
            || group_inst(prog, i),
        look1_inst(prog, i) || group_inst(prog, i) ==> !(specified_inst(prog.insts@[i]) || state_inst(prog.insts@[i])
            || ref_inst(prog.insts@[i])) && (prog.insts@[i] is LookStart || prog.insts@[i] is LookEnd
            || prog.insts@[i] is AtomicStart || prog.insts@[i] is AtomicEnd),
        prog.insts@[i] is LookStart && look1_inst(prog, i) ==> look1_at(prog, i),
        prog.insts@[i] is RepeatOne ==> rep_local(prog, i),
        prog.insts@[i] is LookStart ==> look1_at(prog, i) || look_g_at(prog, i),
        look_g_at(prog, i) ==> !look1_at(prog, i),
{
    reveal(specified_cg);
}

/// UTF mode: where the VM's walk back from `p`, `n` characters taken so
/// far, ends, and how many characters it took (`assert::step_back`): up to
/// `max` characters, each a unit and the continuation units before it
/// (`back_char_spec`), never below `floor`; with `invalid`
/// (`PCRE2_MATCH_INVALID_UTF`) it also stops before a character that does
/// not decode to the place it stepped from.
pub(crate) open spec fn back_spec<U: CodeUnit>(s: Seq<U>, floor: int, p: int, n: int, max: int, invalid: bool) -> (
    int,
    int,
)
    decreases max - n,
{
    if n < max && p > floor {
        let q = back_char_spec(s, p - 1, floor);
        if invalid && !(U::spec_char_at(s, q) && U::spec_step(s, q) == p) {
            (p, n)
        } else {
            back_spec(s, floor, q, n + 1, max, invalid)
        }
    } else {
        (p, n)
    }
}

/// UTF mode: [`back_spec`] from `pos` over the view, up to `max`
/// characters: where the VM's lookbehind of length `max` starts its body,
/// and how many characters it stepped back.
pub(crate) open spec fn back_from<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, pos: int, max: int) -> (int, int) {
    back_spec(
        v.s,
        if v.floor <= pos {
            v.floor
        } else {
            pos
        },
        pos,
        0,
        max,
        prog.compile_options & crate::options::MATCH_INVALID_UTF != 0,
    )
}

/// A UTF lookbehind's body the native code can test over the units
/// before a place (VS-look-U, #1350): an ASCII literal of `max` units, or
/// any one-character item when `max` is 1. Where the unit before the
/// place is below 0x80, the VM's walk back lands `max` units back exactly
/// when the body can match there ([`lemma_back_ascii`]).
pub(crate) open spec fn look1_utf_body<U: CodeUnit>(prog: Program<U>, body: Inst, max: int) -> bool {
    match body {
        Inst::Literal(i) => i < prog.literals@.len() && prog.literals@[i as int]@.len() == max && forall|j: int|
            0 <= j < max ==> (#[trigger] prog.literals@[i as int]@[j]).spec_value() < 0x80,
        // A property's body (VS-prop) or a caseless set's (VS-cset) runs as a
        // group, as in `look1_at`.
        _ => max == 1 && unit_item(body) && !(body is Prop) && !(body is CaselessSet) && !(body is PropWide),
    }
}

/// A one-step lookaround at `pc` (VS-look), the form
/// `vm::assert::simple_step` decides in one step: a `LookStart` that is
/// atomic or negative, not a condition, ahead or behind by one length,
/// whose body is one local item and whose `LookEnd` follows it. A
/// property's (VS-prop) or a caseless set's (VS-cset) is not one: it
/// runs as a group, as before.
pub(crate) open spec fn look1_at<U>(prog: Program<U>, pc: int) -> bool {
    &&& 0 <= pc
    &&& pc + 2 < prog.insts@.len()
    &&& local_item(prog.insts@[pc + 1]) && !(prog.insts@[pc + 1] is Prop) && !(prog.insts@[pc + 1] is CaselessSet)
        && !(prog.insts@[pc + 1] is PropWide)
    &&& prog.insts@[pc + 2] is LookEnd
    &&& match prog.insts@[pc] {
        Inst::LookStart { look, end, cond_no } => cond_no is None && (look.atomic || look.negated) && end as int
            == pc + 2 && match look.kind {
            LookKind::Ahead => true,
            LookKind::Behind { min, max } => min == max,
            _ => false,
        },
        _ => false,
    }
}

/// Whether the one-step lookaround at `pc` ([`look1_at`]) holds at `pos`:
/// its body matches there (ahead) or `len` units back, above the floor
/// (behind), negated for a negative one. A lookbehind with fewer than
/// `len` units above the floor does not match (`look_behind`'s verdict
/// with no frame). In UTF mode a lookbehind's body runs where the VM's
/// walk back of `len` characters ends ([`back_from`]), and does not
/// match where the walk stops short (VS-look-U).
pub(crate) open spec fn look1_holds<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, pc: int, pos: int) -> bool {
    match prog.insts@[pc] {
        Inst::LookStart { look, .. } => {
            let body = prog.insts@[pc + 1];
            let matched = match look.kind {
                LookKind::Behind { max, .. } => if prog.utf {
                    let (p, n) = back_from(prog, v, pos, max as int);
                    n == max as int && local_item_spec(prog, v.s, p, body) is Some
                } else {
                    pos - v.floor >= max as int && local_item_spec(prog, v.s, pos - max as int, body) is Some
                },
                _ => local_item_spec(prog, v.s, pos, body) is Some,
            };
            matched != look.negated
        },
        _ => false,
    }
}

/// The instructions a one-step lookaround ([`look1_at`]) is made of: its
/// `LookStart` at `i`, or its `LookEnd` at `i` (its body is a local item,
/// which [`specified_inst`] admits).
pub(crate) open spec fn look1_inst<U>(prog: Program<U>, i: int) -> bool {
    look1_at(prog, i) || (prog.insts@[i] is LookEnd && look1_at(prog, i - 2))
}

/// [`specified_c`] with one-step lookarounds (VS-look): every instruction
/// specified, a state item, a case-sensitive backreference or part of a
/// one-step lookaround, and every `RepeatOne` over a local item.
#[verifier::opaque]
pub(crate) open spec fn specified_cl<U>(prog: Program<U>) -> bool {
    forall|i: int|
        0 <= i < prog.insts@.len() ==> (specified_inst(#[trigger] prog.insts@[i]) || state_inst(prog.insts@[i])
            || ref_inst(prog.insts@[i]) || look1_inst(prog, i)) && (prog.insts@[i] is RepeatOne ==> rep_local(prog, i))
}

/// A `specified_c` program is `specified_cl`.
pub(crate) proof fn lemma_specified_c_cl<U>(prog: Program<U>)
    requires
        specified_c(prog),
    ensures
        specified_cl(prog),
{
    reveal(specified_c);
    reveal(specified_cl);
}

/// What [`specified_cl`] says of the instruction at `i`: specified, a
/// state item, a case-sensitive backreference or part of a one-step
/// lookaround, which is none of those; and a `RepeatOne` repeats a local
/// item.
pub(crate) proof fn lemma_specified_cl_at<U>(prog: Program<U>, i: int)
    requires
        specified_cl(prog),
        0 <= i < prog.insts@.len(),
    ensures
        specified_inst(prog.insts@[i]) || state_inst(prog.insts@[i]) || ref_inst(prog.insts@[i]) || look1_inst(prog, i),
        look1_inst(prog, i) ==> !(specified_inst(prog.insts@[i]) || state_inst(prog.insts@[i]) || ref_inst(
            prog.insts@[i],
        )) && (prog.insts@[i] is LookStart || prog.insts@[i] is LookEnd),
        prog.insts@[i] is LookStart && look1_inst(prog, i) ==> look1_at(prog, i),
        prog.insts@[i] is RepeatOne ==> rep_local(prog, i),
{
    reveal(specified_cl);
}

/// A `specified_c` program has no part of a one-step lookaround.
pub(crate) proof fn lemma_specified_c_no_look1<U>(prog: Program<U>, i: int)
    requires
        specified_c(prog),
        0 <= i < prog.insts@.len(),
    ensures
        !look1_inst(prog, i),
{
    reveal(specified_c);
    if i >= 2 && prog.insts@[i] is LookEnd {
        assert(look1_at(prog, i - 2) ==> prog.insts@[i - 2] is LookStart);
    }
}

/// Backtracking in [`vm_run_c`]: no match with no choice point left, else
/// the run from the last snapshot; a repeat's choice point takes a step of
/// its own ([`rep_back`]) from its snapshot.
#[verifier::opaque]
pub(crate) open spec fn vm_back_c<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, stack: Seq<ChoiceC>, fuel: nat) -> Option<
    Option<Found>,
>
    decreases fuel, 1nat,
{
    if stack.len() == 0 {
        Some(None)
    } else {
        match stack.last() {
            ChoiceC::At(x) => vm_run_c(prog, v, x, stack.drop_last(), fuel),
            ChoiceC::Rep(x, aux) => if fuel == 0 {
                None
            } else {
                vm_rep_c(prog, v, x, rep_back(prog, v.s, x.pc, x.pos, aux), stack.drop_last(), (fuel - 1) as nat)
            },
            // A group's body failed (VS-group): a negative lookaround holds,
            // so the run goes on past its `LookEnd` from the mark; an atomic
            // group or a positive lookaround fails, a step of its own.
            ChoiceC::Mark(x, k) => if mark_neg(prog, x, k) {
                vm_run_c(prog, v, moved(x, prog.insts@[x.pc]->end as int + 1, x.pos), stack.drop_last(), fuel)
            } else if fuel == 0 {
                None
            } else {
                vm_back_c(prog, v, stack.drop_last(), (fuel - 1) as nat)
            },
            // `vm_run_c` pushes no verb's choice point (VS-verbs:
            // [`vm_back_cv`] backtracks onto one), nor a recursion's mark
            // (VS-recurse).
            ChoiceC::Verb(_) | ChoiceC::Rec(_) => None,
        }
    }
}

/// [`vm_run_c`] after the `RepeatOne` at `c.pc` answered `r`: on after the
/// item with the next count's choice point (snapshotting `c`'s state)
/// pushed, or backtracking.
#[verifier::opaque]
pub(crate) open spec fn vm_rep_c<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    r: RepNext,
    stack: Seq<ChoiceC>,
    fuel: nat,
) -> Option<Option<Found>>
    decreases fuel, 2nat,
{
    match r {
        RepNext::Go(e, ch) => vm_run_c(prog, v, moved(c, c.pc + 2, e), push_lift(stack, ch, c), fuel),
        RepNext::Fail => vm_back_c(prog, v, stack, fuel),
        RepNext::Stuck => None,
    }
}

/// The places of the snapshots `stack`, as [`vm_run`]'s stack holds them.
pub(crate) open spec fn places(stack: Seq<ChoiceC>) -> Seq<Choice> {
    stack.map_values(|x: ChoiceC| place(x))
}

/// `a` and `b` hold the same registers, slots, match start and mark.
pub(crate) open spec fn same_state(a: Config, b: Config) -> bool {
    a.regs == b.regs && a.slots == b.slots && a.start == b.start && a.mark == b.mark
}

/// Every snapshot of `stack` holds `r`'s state, and none is a group's
/// mark (VS-group) or a verb's choice point (VS-verbs), which `vm_run`
/// has no counterpart of.
pub(crate) open spec fn stack_state(stack: Seq<ChoiceC>, r: Config) -> bool {
    forall|i: int| 0 <= i < stack.len() ==> same_state(snap(#[trigger] stack[i]), r) && !(stack[i] is Mark) && !(stack[i] is Verb)
        && !(stack[i] is Rec)
}

/// [`vm_run`]'s answer with the slots `slots` reported beside a match.
pub(crate) open spec fn with_slots(x: Option<Option<(int, int)>>, slots: Seq<Option<int>>) -> Option<Option<Found>> {
    match x {
        Some(Some((s, e))) => Some(Some((s, e, slots))),
        Some(None) => Some(None),
        None => None,
    }
}

/// Pushing a choice point that holds `r`'s state keeps the stack in it,
/// and pushes its place.
proof fn lemma_push_state(stack: Seq<ChoiceC>, ch: ChoiceC, r: Config)
    requires
        stack_state(stack, r),
        same_state(snap(ch), r),
        !(ch is Mark),
        !(ch is Verb),
        !(ch is Rec),
    ensures
        stack_state(stack.push(ch), r),
        places(stack.push(ch)) == places(stack).push(place(ch)),
{
    let st = stack.push(ch);
    assert forall|i: int| 0 <= i < st.len() implies same_state(snap(#[trigger] st[i]), r) && !(st[i] is Mark) && !(
    st[i] is Verb) && !(st[i] is Rec) by {
        if i < stack.len() {
            assert(st[i] == stack[i]);
        }
    }
    assert(places(st) =~= places(stack).push(place(ch)));
}

/// The state model is [`vm_run`] where nothing writes the state (VS3c): for
/// a specified program, which has no state item, from a configuration and
/// snapshots that all hold one state `r` whose match start is the view's,
/// `vm_run_c` gives `vm_run`'s answer, with `r`'s slots beside a match.
/// `RepeatOne`s included: a repeat moves only the place.
pub(crate) proof fn lemma_run_c_plain<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    r: Config,
    fuel: nat,
)
    requires
        specified(prog),
        same_state(c, r),
        stack_state(stack, r),
        r.start == v.start,
    ensures
        vm_run_c(prog, v, c, stack, fuel) == with_slots(vm_run(prog, v, c.pc, c.pos, places(stack), fuel), r.slots),
    decreases fuel, 0nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_run, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_back, 1);
    reveal_with_fuel(vm_rep_c, 1);
    reveal_with_fuel(vm_rep, 1);
    if fuel == 0 || !(0 <= c.pc < prog.insts@.len()) {
    } else {
        let f = (fuel - 1) as nat;
        let inst = prog.insts@[c.pc];
        let pos = c.pos;
        lemma_specified_at(prog, c.pc);
        assert(state_view(v, c) == v);
        match inst {
            Inst::Jump(t) => {
                lemma_run_c_plain(prog, v, moved(c, t as int, pos), stack, r, f);
            },
            Inst::Split { first, second } => {
                lemma_push_state(stack, ChoiceC::At(moved(c, second as int, pos)), r);
                lemma_run_c_plain(prog, v, moved(c, first as int, pos), stack.push(ChoiceC::At(moved(c, second as int, pos))), r, f);
            },
            Inst::Fail => {
                lemma_back_c_plain(prog, v, stack, r, f);
            },
            Inst::Match => {
                lemma_back_c_plain(prog, v, stack, r, f);
            },
            Inst::Assert(a) => {
                lemma_run_c_plain(prog, v, moved(c, c.pc + 1, pos), stack, r, f);
                lemma_back_c_plain(prog, v, stack, r, f);
            },
            Inst::WordBoundary { negated } => {
                lemma_run_c_plain(prog, v, moved(c, c.pc + 1, pos), stack, r, f);
                lemma_back_c_plain(prog, v, stack, r, f);
            },
            Inst::UcpWordBoundary { negated } => {
                lemma_run_c_plain(prog, v, moved(c, c.pc + 1, pos), stack, r, f);
                lemma_back_c_plain(prog, v, stack, r, f);
            },
            Inst::RepeatOne { min, max, mode } => {
                lemma_rep_c_plain(prog, v, c, rep_start(prog, v.s, c.pc, pos, min, max, mode), stack, r, f);
            },
            _ => {
                lemma_back_c_plain(prog, v, stack, r, f);
                if let Some(e) = local_item_spec(prog, v.s, pos, inst) {
                    lemma_run_c_plain(prog, v, moved(c, c.pc + 1, e), stack, r, f);
                }
            },
        }
    }
}

/// [`lemma_run_c_plain`] for backtracking.
pub(crate) proof fn lemma_back_c_plain<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, stack: Seq<ChoiceC>, r: Config, fuel: nat)
    requires
        specified(prog),
        stack_state(stack, r),
        r.start == v.start,
    ensures
        vm_back_c(prog, v, stack, fuel) == with_slots(vm_back(prog, v, places(stack), fuel), r.slots),
    decreases fuel, 1nat,
{
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_back, 1);
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_run, 1);
    reveal_with_fuel(vm_rep_c, 1);
    reveal_with_fuel(vm_rep, 1);
    assert(places(stack).len() == stack.len());
    if stack.len() > 0 {
        let d = stack.drop_last();
        assert(stack_state(d, r)) by {
            assert forall|i: int| 0 <= i < d.len() implies same_state(snap(#[trigger] d[i]), r) && !(d[i] is Mark) && !(
            d[i] is Verb) && !(d[i] is Rec) by {
                assert(d[i] == stack[i]);
            }
        }
        let x = stack.last();
        assert(same_state(snap(stack[stack.len() - 1]), r) && !(stack[stack.len() - 1] is Mark) && !(stack[stack.len()
            - 1] is Verb) && !(stack[stack.len() - 1] is Rec));
        assert(places(d) =~= places(stack).drop_last());
        assert(places(stack).last() == place(x));
        match x {
            ChoiceC::At(c) => {
                lemma_run_c_plain(prog, v, c, d, r, fuel);
            },
            ChoiceC::Rep(c, aux) => {
                if fuel > 0 {
                    lemma_rep_c_plain(prog, v, c, rep_back(prog, v.s, c.pc, c.pos, aux), d, r, (fuel - 1) as nat);
                }
            },
            ChoiceC::Mark(..) => {},
            ChoiceC::Verb(..) | ChoiceC::Rec(..) => {},
        }
    }
}

/// [`lemma_run_c_plain`] for a `RepeatOne`'s answer.
pub(crate) proof fn lemma_rep_c_plain<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    rn: RepNext,
    stack: Seq<ChoiceC>,
    r: Config,
    fuel: nat,
)
    requires
        specified(prog),
        same_state(c, r),
        stack_state(stack, r),
        r.start == v.start,
    ensures
        vm_rep_c(prog, v, c, rn, stack, fuel) == with_slots(vm_rep(prog, v, c.pc, rn, places(stack), fuel), r.slots),
    decreases fuel, 2nat,
{
    reveal_with_fuel(vm_rep_c, 1);
    reveal_with_fuel(vm_rep, 1);
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_run, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_back, 1);
    match rn {
        RepNext::Go(e, ch) => {
            match ch {
                Some(x) => {
                    lemma_push_state(stack, lift(x, c), r);
                    assert(place(lift(x, c)) == x);
                },
                None => {},
            }
            assert(places(push_lift(stack, ch, c)) == push_opt(places(stack), ch));
            assert(stack_state(push_lift(stack, ch, c), r));
            lemma_run_c_plain(prog, v, moved(c, c.pc + 2, e), push_lift(stack, ch, c), r, fuel);
        },
        RepNext::Fail => {
            lemma_back_c_plain(prog, v, stack, r, fuel);
        },
        RepNext::Stuck => {},
    }
}

/// The state model's run is monotone in its fuel (VS8): a run that ended
/// within fuel `n` ends with the same answer at any `m >= n`. Each step
/// spends one unit of fuel whatever is left, so more fuel only lets a run
/// that had not ended go on.
pub(crate) proof fn lemma_run_c_fuel<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    n: nat,
    m: nat,
)
    requires
        n <= m,
        vm_run_c(prog, v, c, stack, n) is Some,
    ensures
        vm_run_c(prog, v, c, stack, m) == vm_run_c(prog, v, c, stack, n),
    decreases n, 0nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    if n == 0 || !(0 <= c.pc < prog.insts@.len()) {
    } else {
        let f = (n - 1) as nat;
        let g = (m - 1) as nat;
        let inst = prog.insts@[c.pc];
        let pos = c.pos;
        match inst {
            Inst::Jump(t) => {
                lemma_run_c_fuel(prog, v, moved(c, t as int, pos), stack, f, g);
            },
            Inst::Split { first, second } => {
                lemma_run_c_fuel(prog, v, moved(c, first as int, pos), stack.push(ChoiceC::At(moved(c, second as int, pos))), f, g);
            },
            Inst::Fail => {
                lemma_back_c_fuel(prog, v, stack, f, g);
            },
            Inst::Match => {
                if !match_ok(state_view(v, c), pos) {
                    lemma_back_c_fuel(prog, v, stack, f, g);
                }
            },
            Inst::Assert(a) => {
                if anchor_spec(
                    a,
                    v.s,
                    v.whole,
                    v.true_end,
                    v.notbol,
                    v.noteol,
                    v.start_offset,
                    prog.newline,
                    prog.utf,
                    pos,
                ) {
                    lemma_run_c_fuel(prog, v, moved(c, c.pc + 1, pos), stack, f, g);
                } else {
                    lemma_back_c_fuel(prog, v, stack, f, g);
                }
            },
            Inst::WordBoundary { negated } => {
                if boundary_spec(prog.tables, v.s, v.floor, prog.utf, pos, negated) {
                    lemma_run_c_fuel(prog, v, moved(c, c.pc + 1, pos), stack, f, g);
                } else {
                    lemma_back_c_fuel(prog, v, stack, f, g);
                }
            },
            Inst::UcpWordBoundary { negated } => {
                if ucp_boundary_spec(v.s, v.floor, prog.utf, pos, negated) {
                    lemma_run_c_fuel(prog, v, moved(c, c.pc + 1, pos), stack, f, g);
                } else {
                    lemma_back_c_fuel(prog, v, stack, f, g);
                }
            },
            Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } | Inst::BackrefCaseless { .. } => {
                match ref_next_c(prog, v, c, inst) {
                    Some(Some(e)) => {
                        lemma_run_c_fuel(prog, v, moved(c, c.pc + 1, e), stack, f, g);
                    },
                    Some(None) => {
                        lemma_back_c_fuel(prog, v, stack, f, g);
                    },
                    None => {},
                }
            },
            Inst::RepeatOne { min, max, mode } => {
                lemma_rep_c_fuel(prog, v, c, rep_start(prog, v.s, c.pc, pos, min, max, mode), stack, f, g);
            },
            // BT-wide.
            Inst::LiteralAlt { first, count } => match super::spec_lalt::lalt_spec(prog.literals@, v.s, pos, first, count) {
                Some(e) => lemma_run_c_fuel(prog, v, moved(c, c.pc + 1, e), stack, f, g),
                None => lemma_back_c_fuel(prog, v, stack, f, g),
            },
            // VS-wany.
            Inst::AnyWide { nl } => match wany_spec(prog, v.s, pos, nl) {
                Some(e) => lemma_run_c_fuel(prog, v, moved(c, c.pc + 1, e), stack, f, g),
                None => lemma_back_c_fuel(prog, v, stack, f, g),
            },
            // VS-nlw.
            Inst::NlWide => match nlw_next(prog, v, pos) {
                Some(e) => lemma_run_c_fuel(prog, v, moved(c, c.pc + 1, e), stack, f, g),
                None => lemma_back_c_fuel(prog, v, stack, f, g),
            },
            _ => {
                if local_item(inst) {
                    match local_item_spec(prog, v.s, pos, inst) {
                        Some(e) => {
                            lemma_run_c_fuel(prog, v, moved(c, c.pc + 1, e), stack, f, g);
                        },
                        None => {
                            lemma_back_c_fuel(prog, v, stack, f, g);
                        },
                    }
                } else if state_inst(inst) {
                    if let Some(x) = state_step(inst, c) {
                        lemma_run_c_fuel(prog, v, x, stack, f, g);
                    }
                } else if look1_at(prog, c.pc) {
                    if look1_holds(prog, v, c.pc, pos) {
                        lemma_run_c_fuel(prog, v, moved(c, c.pc + 3, pos), stack, f, g);
                    } else {
                        lemma_back_c_fuel(prog, v, stack, f, g);
                    }
                } else {
                    match group_step(prog, v, c, stack) {
                        GroupNext::Go(x, st) => {
                            lemma_run_c_fuel(prog, v, x, st, f, g);
                        },
                        GroupNext::Back(st) => {
                            lemma_back_c_fuel(prog, v, st, f, g);
                        },
                        GroupNext::Stuck => {},
                    }
                }
            },
        }
    }
}

/// [`lemma_run_c_fuel`] for backtracking.
pub(crate) proof fn lemma_back_c_fuel<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, stack: Seq<ChoiceC>, n: nat, m: nat)
    requires
        n <= m,
        vm_back_c(prog, v, stack, n) is Some,
    ensures
        vm_back_c(prog, v, stack, m) == vm_back_c(prog, v, stack, n),
    decreases n, 1nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    if stack.len() > 0 {
        match stack.last() {
            ChoiceC::At(x) => {
                lemma_run_c_fuel(prog, v, x, stack.drop_last(), n, m);
            },
            ChoiceC::Rep(x, aux) => {
                if n > 0 {
                    lemma_rep_c_fuel(
                        prog,
                        v,
                        x,
                        rep_back(prog, v.s, x.pc, x.pos, aux),
                        stack.drop_last(),
                        (n - 1) as nat,
                        (m - 1) as nat,
                    );
                }
            },
            ChoiceC::Mark(x, k) => {
                if mark_neg(prog, x, k) {
                    lemma_run_c_fuel(prog, v, moved(x, prog.insts@[x.pc]->end as int + 1, x.pos), stack.drop_last(), n, m);
                } else if n > 0 {
                    lemma_back_c_fuel(prog, v, stack.drop_last(), (n - 1) as nat, (m - 1) as nat);
                }
            },
            ChoiceC::Verb(..) | ChoiceC::Rec(..) => {},
        }
    }
}

/// [`lemma_run_c_fuel`] for a `RepeatOne`'s answer.
pub(crate) proof fn lemma_rep_c_fuel<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    rn: RepNext,
    stack: Seq<ChoiceC>,
    n: nat,
    m: nat,
)
    requires
        n <= m,
        vm_rep_c(prog, v, c, rn, stack, n) is Some,
    ensures
        vm_rep_c(prog, v, c, rn, stack, m) == vm_rep_c(prog, v, c, rn, stack, n),
    decreases n, 2nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    match rn {
        RepNext::Go(e, ch) => {
            lemma_run_c_fuel(prog, v, moved(c, c.pc + 2, e), push_lift(stack, ch, c), n, m);
        },
        RepNext::Fail => {
            lemma_back_c_fuel(prog, v, stack, n, m);
        },
        RepNext::Stuck => {},
    }
}

/// The state model's run has one answer (VS8): runs that ended within
/// any two fuels ended alike.
pub(crate) proof fn lemma_run_c_unique<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    n: nat,
    m: nat,
)
    requires
        vm_run_c(prog, v, c, stack, n) is Some,
        vm_run_c(prog, v, c, stack, m) is Some,
    ensures
        vm_run_c(prog, v, c, stack, n) == vm_run_c(prog, v, c, stack, m),
{
    if n <= m {
        lemma_run_c_fuel(prog, v, c, stack, n, m);
    } else {
        lemma_run_c_fuel(prog, v, c, stack, m, n);
    }
}

/// A run that had not ended within fuel `m` had not ended within any
/// fuel `n <= m` either (VS8): so one that ended within `big` and had not
/// within `n` spent more than `n`.
pub(crate) proof fn lemma_run_c_none_fuel<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    n: nat,
    big: nat,
)
    requires
        vm_run_c(prog, v, c, stack, n) is None,
        vm_run_c(prog, v, c, stack, big) is Some,
    ensures
        n < big,
        forall|k: nat| k <= n ==> #[trigger] vm_run_c(prog, v, c, stack, k) is None,
{
    if big <= n {
        lemma_run_c_fuel(prog, v, c, stack, big, n);
    }
    assert forall|k: nat| k <= n implies #[trigger] vm_run_c(prog, v, c, stack, k) is None by {
        if vm_run_c(prog, v, c, stack, k) is Some {
            lemma_run_c_fuel(prog, v, c, stack, k, n);
        }
    }
}

/// A `MatchState::mark` as the state model's [`Config::mark`] (VS-mark-b,
/// VS4r2): 0 for none, else the verb name's index plus one. Opaque, so
/// that a machine's [`Config`] costs the run's proofs no case split on
/// the mark ([`lemma_enc`] states its values).
#[verifier::opaque]
pub(crate) open spec fn enc(m: Option<u32>) -> int {
    match m {
        Some(n) => n as int + 1,
        None => 0,
    }
}

/// [`enc`]'s values: 0 for none, `n + 1` for `Some(n)`.
pub(crate) proof fn lemma_enc(m: Option<u32>)
    ensures
        enc(m) == match m {
            Some(n) => n as int + 1,
            None => 0,
        },
        enc(None) == 0,
{
    reveal(enc);
}

/// One undo entry put back on the state model's tables (VS3c): a slot, a
/// register, the match start or (VS-mark-b) the mark takes its old value;
/// the entry for the open assertion leaves the tables.
pub(crate) open spec fn undo_one(c: Config, u: Undo) -> Config {
    match u {
        Undo::Slot { slot, old, .. } => Config {
            slots: c.slots.update(
                slot as int,
                match old {
                    Some(x) => Some(x as int),
                    None => None,
                },
            ),
            ..c
        },
        Undo::Reg { reg, old } => Config { regs: c.regs.update(reg as int, old as int), ..c },
        Undo::Start { old } => Config { start: old as int, ..c },
        Undo::Mark { old } => Config { mark: enc(old), ..c },
        _ => c,
    }
}

/// The trail `tr` undone down to length `len` from `c`, the newest entry
/// first, as `Machine::undo_to` does: the state a choice point whose trail
/// mark is `len` snapshotted.
pub(crate) open spec fn undo_spec(c: Config, tr: Seq<Undo>, len: int) -> Config
    decreases tr.len(),
{
    if tr.len() <= len || tr.len() == 0 {
        c
    } else {
        undo_spec(undo_one(c, tr.last()), tr.drop_last(), len)
    }
}

/// VS-mark (VS4r): the config's mark is kept by a state item's step, a
/// move, a recursion's return and undoing one trail entry other than a
/// mark's, which (VS-mark-b) puts back the mark it recorded.
pub(crate) proof fn lemma_mark_kept(c: Config, x: Config, inst: Inst, u: Undo, list: Seq<u32>, pc: int, pos: int)
    ensures
        moved(c, pc, pos).mark == c.mark,
        state_step(inst, c) is Some ==> state_step(inst, c)->0.mark == c.mark,
        ret_config(x, c, list).mark == c.mark,
        undo_one(c, u).mark == match u {
            Undo::Mark { old } => enc(old),
            _ => c.mark,
        },
{
}


/// The trail mark of a frame the state model snapshots: a choice
/// point's or a repeat's (VS3c), or a group's mark (VS-group), an atomic
/// group's frame or an open look frame (`aux` 0), a verb's frame as its
/// verb pushed it (`aux` 0, VS-verbs) or made inert (`aux` 1, VS-skipname
/// part 2), or a recursion's frame, a call's or
/// a return's (VS-recurse), or (VS-napl) a non-atomic lookaround's closed
/// frame (`aux` 1).
pub(crate) open spec fn snap_mark(f: Frame) -> Option<int> {
    match f {
        Frame::Group { kind, trail, aux, .. } => match kind {
            GroupKind::Atomic | GroupKind::Recurse => Some(trail as int),
            GroupKind::Look => if aux == 0 || aux == 1 || super::assert::scs_frame(aux) || aux >= 6 {
                Some(trail as int)
            } else {
                None
            },
            GroupKind::Verb => if aux == 0 || aux == 1 {
                Some(trail as int)
            } else {
                None
            },
        },
        _ => choice_mark(f),
    }
}

/// The trail mark of a frame [`snap_mark`] names, as an `int` (0 for any
/// other frame).
pub(crate) open spec fn mark_of(f: Frame) -> int {
    match snap_mark(f) {
        Some(t) => t,
        None => 0,
    }
}

/// The instruction of a verb's frame's choice point (VS-skipname, part
/// 2): its own, or for an inert frame (`aux` 1) [`inert_pc`] of it.
/// Opaque, so that a prover that lifts frames does not split on `aux`
/// ([`lemma_verb_pc`]): open in [`lift_frame`], `Machine::run` rose from
/// 31.2M to 37.6M of its 90M.
#[verifier::opaque]
pub(crate) open spec fn verb_pc(pc: int, aux: usize) -> int {
    if aux == 1 {
        inert_pc(pc)
    } else {
        pc
    }
}

/// What [`verb_pc`] says (VS-skipname, part 2).
pub(crate) proof fn lemma_verb_pc(pc: int, aux: usize)
    ensures
        verb_pc(pc, aux) == if aux == 1 {
            inert_pc(pc)
        } else {
            pc
        },
{
    reveal(verb_pc);
}

/// The state-model choice point a frame stands for at the state `c`: a
/// group's frame is a mark (VS-group) at its `pc` and `pos`, a verb's
/// frame a verb's choice point there (VS-verbs), a recursion's frame a
/// recursion's mark there (VS-recurse), any other a lifted [`choice_of`].
/// A closed look frame (VS-napl, `aux` 1) is a closed marker
/// (`spec_napl::closed_mark`): a lookaround's mark at instruction -1 whose
/// position is the frame's, its open frame's index.
pub(crate) open spec fn lift_frame(f: Frame, c: Config) -> ChoiceC {
    match f {
        Frame::Group { kind, pc, pos, aux, .. } => if kind == GroupKind::Verb {
            // VS-skipname, part 2: an inert frame at `spec::inert_pc` of its
            // instruction ([`verb_pc`]).
            ChoiceC::Verb(moved(c, verb_pc(pc as int, aux), pos as int))
        } else if kind == GroupKind::Recurse {
            ChoiceC::Rec(moved(c, pc as int, pos as int))
        } else if kind == GroupKind::Look && super::assert::scs_frame(aux) {
            // VS-scs: a restore frame is a restore marker, its position
            // the subject length it puts back, its instruction its bits.
            super::spec_scs::restore_mark(c, pos as int, aux == 3 || aux == 5, aux >= 4)
        } else if kind == GroupKind::Look && aux >= 6 {
            // VS-vlb: a retry frame, the retry choice point of its
            // `LookStart` (`spec_vlb::retry_c`).
            ChoiceC::Rep(moved(c, -2 - pc as int, pos as int), aux - 6)
        } else if kind == GroupKind::Look && aux == 1 {
            ChoiceC::Mark(moved(c, -1, pos as int), MarkKind::Look)
        } else {
            ChoiceC::Mark(
                moved(c, pc as int, pos as int),
                match kind {
                    GroupKind::Atomic => MarkKind::Atomic,
                    _ => MarkKind::Look,
                },
            )
        },
        _ => lift(choice_of(f), c),
    }
}

/// The state-model choice point a frame stands for (VS3c): its place, and
/// the state the machine had when it pushed the frame, which is the
/// current state `c` with the trail `tr` undone down to the frame's mark.
pub(crate) open spec fn snap_of(f: Frame, tr: Seq<Undo>, c: Config) -> ChoiceC {
    lift_frame(f, undo_spec(c, tr, mark_of(f)))
}

/// The state-model choice points of a backtracking stack (VS3c), each
/// frame's [`snap_of`].
pub(crate) open spec fn snaps(stack: Seq<Frame>, tr: Seq<Undo>, c: Config) -> Seq<ChoiceC> {
    Seq::new(stack.len(), |i: int| snap_of(stack[i], tr, c))
}

/// Every frame of `stack` is a choice point, a repeat's frame or a
/// group's mark ([`snap_mark`], VS-group), with marks that never fall
/// going up the stack and none past the trail's length `len`: the stack a
/// program with state items builds, where each push marks the trail as it
/// then is.
pub(crate) open spec fn marks_sorted(stack: Seq<Frame>, len: int) -> bool {
    &&& forall|i: int| 0 <= i < stack.len() ==> #[trigger] snap_mark(stack[i]) is Some && 0 <= mark_of(stack[i]) <= len
    &&& forall|i: int, j: int| 0 <= i < j < stack.len() ==> mark_of(#[trigger] stack[i]) <= mark_of(#[trigger] stack[j])
}

/// Undoing down to a match start's entry puts back the start it recorded
/// (VS-look-cond): the entry at `m` is the last one undone.
pub(crate) proof fn lemma_undo_spec_start(c: Config, tr: Seq<Undo>, m: int)
    requires
        0 <= m < tr.len(),
        tr[m] is Start,
    ensures
        undo_spec(c, tr, m).start == tr[m]->Start_old as int,
    decreases tr.len(),
{
    if tr.len() == m + 1 {
        assert(tr.last() == tr[m]);
        assert(undo_spec(undo_one(c, tr.last()), tr.drop_last(), m) == undo_one(c, tr.last()));
    } else {
        assert(tr.drop_last()[m] == tr[m]);
        lemma_undo_spec_start(undo_one(c, tr.last()), tr.drop_last(), m);
    }
}

/// Undoing down to a match start's entry with a mark's entry right after
/// it (an assertion's, `assert::open`) puts back the mark that entry
/// recorded (VS-mark-b): it is the last mark's entry undone.
pub(crate) proof fn lemma_undo_spec_mark(c: Config, tr: Seq<Undo>, m: int)
    requires
        0 <= m,
        m + 1 < tr.len(),
        tr[m] is Start,
        tr[m + 1] is Mark,
    ensures
        undo_spec(c, tr, m).mark == enc(tr[m + 1]->Mark_old),
    decreases tr.len(),
{
    if tr.len() == m + 2 {
        let c1 = undo_one(c, tr.last());
        assert(tr.last() == tr[m + 1]);
        let d = tr.drop_last();
        assert(d.last() == tr[m]);
        assert(undo_spec(c1, d, m) == undo_spec(undo_one(c1, d.last()), d.drop_last(), m));
        assert(undo_spec(undo_one(c1, d.last()), d.drop_last(), m) == undo_one(c1, d.last()));
    } else {
        assert(tr.drop_last()[m] == tr[m]);
        assert(tr.drop_last()[m + 1] == tr[m + 1]);
        lemma_undo_spec_mark(undo_one(c, tr.last()), tr.drop_last(), m);
    }
}

/// Undoing down to a mark's entry puts back the mark it recorded
/// (VS-mark-b, part 2): the entry at `m` is the last one undone. So a
/// mark set inside a negative assertion, whose trail is undone to the
/// assertion's mark (`assert::discard`), goes with it.
pub(crate) proof fn lemma_undo_spec_mark_at(c: Config, tr: Seq<Undo>, m: int)
    requires
        0 <= m < tr.len(),
        tr[m] is Mark,
    ensures
        undo_spec(c, tr, m).mark == enc(tr[m]->Mark_old),
    decreases tr.len(),
{
    if tr.len() == m + 1 {
        assert(tr.last() == tr[m]);
        let c1 = undo_one(c, tr.last());
        assert(undo_spec(c1, tr.drop_last(), m) == c1);
    } else {
        assert(tr.drop_last()[m] == tr[m]);
        lemma_undo_spec_mark_at(undo_one(c, tr.last()), tr.drop_last(), m);
    }
}

/// Undoing commutes with moving the place: `undo_spec` reads and writes
/// only the state.
pub(crate) proof fn lemma_undo_state(c: Config, d: Config, tr: Seq<Undo>, m: int)
    requires
        same_state(c, d),
    ensures
        same_state(undo_spec(c, tr, m), undo_spec(d, tr, m)),
        undo_spec(c, tr, m).pc == c.pc && undo_spec(c, tr, m).pos == c.pos,
    decreases tr.len(),
{
    if tr.len() <= m || tr.len() == 0 {
    } else {
        lemma_undo_state(undo_one(c, tr.last()), undo_one(d, tr.last()), tr.drop_last(), m);
    }
}

/// A lifted choice point depends only on the state it snapshots.
pub(crate) proof fn lemma_lift_state(ch: Choice, c: Config, d: Config)
    requires
        same_state(c, d),
    ensures
        lift(ch, c) == lift(ch, d),
{
}

/// A frame's choice point ([`lift_frame`]) depends only on the state it
/// snapshots.
pub(crate) proof fn lemma_lift_frame_state(f: Frame, c: Config, d: Config)
    requires
        same_state(c, d),
    ensures
        lift_frame(f, c) == lift_frame(f, d),
{
}

/// Undoing to a mark and then, on what is left of the trail, to a lower
/// mark is undoing to the lower mark.
pub(crate) proof fn lemma_undo_compose(c: Config, tr: Seq<Undo>, m: int, m2: int)
    requires
        0 <= m2 <= m <= tr.len(),
    ensures
        undo_spec(undo_spec(c, tr, m), tr.subrange(0, m), m2) == undo_spec(c, tr, m2),
    decreases tr.len(),
{
    if tr.len() <= m {
        assert(tr.subrange(0, m) =~= tr);
    } else {
        let c1 = undo_one(c, tr.last());
        let d = tr.drop_last();
        lemma_undo_compose(c1, d, m, m2);
        assert(d.subrange(0, m) =~= tr.subrange(0, m));
    }
}

/// Recording `u` and then making the write it undoes keeps the undo to any
/// mark at or below the old trail's length.
pub(crate) proof fn lemma_undo_push(c: Config, c2: Config, tr: Seq<Undo>, u: Undo, m: int)
    requires
        same_state(undo_one(c2, u), c),
        0 <= m <= tr.len(),
    ensures
        same_state(undo_spec(c2, tr.push(u), m), undo_spec(c, tr, m)),
{
    assert(tr.push(u).drop_last() =~= tr);
    assert(tr.push(u).last() == u);
    lemma_undo_state(undo_one(c2, u), c, tr, m);
}

/// The snapshots ignore the current place.
pub(crate) proof fn lemma_snaps_state(stack: Seq<Frame>, tr: Seq<Undo>, c: Config, d: Config)
    requires
        same_state(c, d),
    ensures
        snaps(stack, tr, c) == snaps(stack, tr, d),
{
    assert forall|i: int| 0 <= i < stack.len() implies snap_of(stack[i], tr, c) == snap_of(stack[i], tr, d) by {
        lemma_undo_state(c, d, tr, mark_of(stack[i]));
        lemma_lift_frame_state(stack[i], undo_spec(c, tr, mark_of(stack[i])), undo_spec(d, tr, mark_of(stack[i])));
    }
    assert(snaps(stack, tr, c) =~= snaps(stack, tr, d));
}

/// A state item that records `u` and writes what `u` undoes keeps every
/// snapshot (VS3c): record-then-write.
pub(crate) proof fn lemma_snaps_record(stack: Seq<Frame>, tr: Seq<Undo>, c: Config, c2: Config, u: Undo)
    requires
        marks_sorted(stack, tr.len() as int),
        same_state(undo_one(c2, u), c),
    ensures
        snaps(stack, tr.push(u), c2) == snaps(stack, tr, c),
        marks_sorted(stack, tr.push(u).len() as int),
{
    assert forall|i: int| 0 <= i < stack.len() implies snap_of(stack[i], tr.push(u), c2) == snap_of(stack[i], tr, c) by {
        assert(snap_mark(stack[i]) is Some && 0 <= mark_of(stack[i]) <= tr.len());
        lemma_undo_push(c, c2, tr, u, mark_of(stack[i]));
        lemma_lift_frame_state(
            stack[i],
            undo_spec(c2, tr.push(u), mark_of(stack[i])),
            undo_spec(c, tr, mark_of(stack[i])),
        );
    }
    assert(snaps(stack, tr.push(u), c2) =~= snaps(stack, tr, c));
}

/// A write with nothing recorded, because no frame is open, keeps the
/// (empty) snapshots.
pub(crate) proof fn lemma_snaps_empty(stack: Seq<Frame>, tr: Seq<Undo>, c: Config, d: Config)
    requires
        stack.len() == 0,
    ensures
        snaps(stack, tr, c) == snaps(stack, tr, d),
{
    assert(snaps(stack, tr, c) =~= snaps(stack, tr, d));
}

/// Pushing a frame that marks the trail as it is pushes the current
/// state with the frame's place (VS3c): a `Split`'s or a repeat's push,
/// or a group's mark (VS-group).
pub(crate) proof fn lemma_snaps_push(stack: Seq<Frame>, tr: Seq<Undo>, c: Config, f: Frame)
    requires
        marks_sorted(stack, tr.len() as int),
        snap_mark(f) == Some(tr.len() as int),
    ensures
        snaps(stack.push(f), tr, c) == snaps(stack, tr, c).push(lift_frame(f, c)),
        !(f is Group) ==> snaps(stack.push(f), tr, c) == snaps(stack, tr, c).push(lift(choice_of(f), c)),
        marks_sorted(stack.push(f), tr.len() as int),
{
    let st = stack.push(f);
    assert(undo_spec(c, tr, tr.len() as int) == c);
    assert(snaps(st, tr, c) =~= snaps(stack, tr, c).push(lift_frame(f, c))) by {
        assert forall|i: int| 0 <= i < st.len() implies #[trigger] snaps(st, tr, c)[i] == snaps(stack, tr, c).push(
            lift_frame(f, c),
        )[i] by {
            if i < stack.len() {
                assert(st[i] == stack[i]);
            }
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < st.len() implies mark_of(#[trigger] st[i]) <= mark_of(#[trigger] st[j]) by {
        if j < stack.len() {
            assert(st[i] == stack[i] && st[j] == stack[j]);
        } else {
            assert(st[i] == stack[i]);
        }
    }
    assert forall|i: int| 0 <= i < st.len() implies #[trigger] snap_mark(st[i]) is Some && 0 <= mark_of(st[i]) <= tr.len() by {
        if i < stack.len() {
            assert(st[i] == stack[i]);
        }
    }
}

/// Popping the top frame and undoing the trail to its mark leaves the
/// state its snapshot holds and the snapshots below it (VS3c): what
/// backtracking onto a choice point, or a group's mark, does.
pub(crate) proof fn lemma_snaps_pop(stack: Seq<Frame>, tr: Seq<Undo>, c: Config)
    requires
        marks_sorted(stack, tr.len() as int),
        stack.len() > 0,
    ensures
        ({
            let m = mark_of(stack.last());
            let c2 = undo_spec(c, tr, m);
            &&& snaps(stack, tr, c).last() == lift_frame(stack.last(), c2)
            &&& !(stack.last() is Group) ==> snaps(stack, tr, c).last() == lift(choice_of(stack.last()), c2)
            &&& snaps(stack.drop_last(), tr.subrange(0, m), c2) == snaps(stack, tr, c).drop_last()
            &&& marks_sorted(stack.drop_last(), m)
        }),
{
    let m = mark_of(stack.last());
    let c2 = undo_spec(c, tr, m);
    let d = stack.drop_last();
    let n = stack.len() - 1;
    assert(stack.last() == stack[n]);
    assert(snap_mark(stack[n]) is Some && 0 <= m <= tr.len());
    assert forall|i: int| 0 <= i < d.len() implies #[trigger] snaps(d, tr.subrange(0, m), c2)[i] == snaps(stack, tr, c).drop_last()[i] by {
        assert(d[i] == stack[i]);
        assert(mark_of(stack[i]) <= mark_of(stack[n]));
        assert(snap_mark(stack[i]) is Some && 0 <= mark_of(stack[i]));
        lemma_undo_compose(c, tr, m, mark_of(stack[i]));
    }
    assert(snaps(d, tr.subrange(0, m), c2) =~= snaps(stack, tr, c).drop_last());
    assert forall|i: int| 0 <= i < d.len() implies #[trigger] snap_mark(d[i]) is Some && 0 <= mark_of(d[i]) <= m by {
        assert(d[i] == stack[i]);
        assert(mark_of(stack[i]) <= mark_of(stack[n]));
    }
    assert forall|i: int, j: int| 0 <= i < j < d.len() implies mark_of(#[trigger] d[i]) <= mark_of(#[trigger] d[j]) by {
        assert(d[i] == stack[i] && d[j] == stack[j]);
    }
}

/// Cutting the stack to its first `i` frames (VS-group: a group's end)
/// keeps the snapshots below the cut, with the trail as it is or undone
/// to the mark `m` of frame `i`.
pub(crate) proof fn lemma_snaps_cut(stack: Seq<Frame>, tr: Seq<Undo>, c: Config, i: int)
    requires
        marks_sorted(stack, tr.len() as int),
        0 <= i < stack.len(),
    ensures
        snaps(stack.subrange(0, i), tr, c) == snaps(stack, tr, c).subrange(0, i),
        marks_sorted(stack.subrange(0, i), tr.len() as int),
        ({
            let m = mark_of(stack[i]);
            &&& 0 <= m <= tr.len()
            &&& snaps(stack.subrange(0, i), tr.subrange(0, m), undo_spec(c, tr, m)) == snaps(stack, tr, c).subrange(0, i)
            &&& marks_sorted(stack.subrange(0, i), m)
        }),
{
    let d = stack.subrange(0, i);
    let m = mark_of(stack[i]);
    assert(snap_mark(stack[i]) is Some && 0 <= m <= tr.len());
    assert forall|k: int| 0 <= k < d.len() implies #[trigger] snaps(d, tr, c)[k] == snaps(stack, tr, c).subrange(0, i)[k] by {
        assert(d[k] == stack[k]);
    }
    assert(snaps(d, tr, c) =~= snaps(stack, tr, c).subrange(0, i));
    assert forall|k: int| 0 <= k < d.len() implies #[trigger] snaps(d, tr.subrange(0, m), undo_spec(c, tr, m))[k] == snaps(
        stack,
        tr,
        c,
    ).subrange(0, i)[k] by {
        assert(d[k] == stack[k]);
        assert(mark_of(stack[k]) <= mark_of(stack[i]));
        assert(snap_mark(stack[k]) is Some && 0 <= mark_of(stack[k]));
        lemma_undo_compose(c, tr, m, mark_of(stack[k]));
    }
    assert(snaps(d, tr.subrange(0, m), undo_spec(c, tr, m)) =~= snaps(stack, tr, c).subrange(0, i));
    assert forall|k: int| 0 <= k < d.len() implies #[trigger] snap_mark(d[k]) is Some && 0 <= mark_of(d[k]) <= m by {
        assert(d[k] == stack[k]);
        assert(mark_of(stack[k]) <= mark_of(stack[i]));
    }
    assert forall|k: int, j: int| 0 <= k < j < d.len() implies mark_of(#[trigger] d[k]) <= mark_of(#[trigger] d[j]) by {
        assert(d[k] == stack[k] && d[j] == stack[j]);
    }
}

/// The verb at `pc` is one the run with marks takes (VS-mark-b, part 2b):
/// [`verb_kind_m`] names its kind. Opaque, so that a prover that carries
/// [`marks_ok`] does not unfold the kinds ([`lemma_verb_ok_m`]): open,
/// `Machine::run` rose from 38.5% to 43.5% of its rlimit. VS-skipname,
/// part 2: or a `(*SKIP:NAME)`'s ([`skip_named`]), active or inert
/// ([`inert_at`]); with these in `mark_ok` beside it, open, and
/// [`verb_pc`] open too, `Machine::run` rose from 31.2M to 82.8M of its
/// 90M.
#[verifier::opaque]
pub(crate) open spec fn verb_ok_m<U>(prog: Program<U>, pc: int) -> bool {
    verb_kind_m(prog, pc) is Some || skip_named(prog, pc) is Some || inert_at(prog, pc)
}

/// What [`verb_ok_m`] says (VS-mark-b, part 2b; VS-skipname, part 2).
pub(crate) proof fn lemma_verb_ok_m<U>(prog: Program<U>, pc: int)
    ensures
        verb_ok_m(prog, pc) == (verb_kind_m(prog, pc) is Some || skip_named(prog, pc) is Some || inert_at(prog, pc)),
{
    reveal(verb_ok_m);
}

/// The mark `ch` stands for a group of `prog` (VS-group): an atomic
/// group's at an `AtomicStart`, a lookaround's at the `LookStart` of a
/// [`look_g_at`] lookaround or (VS-look-cond) of a [`look_c_at`]
/// condition ([`look_gc_at`]). Any other choice point is.
pub(crate) open spec fn mark_ok<U>(prog: Program<U>, ch: ChoiceC) -> bool {
    match ch {
        ChoiceC::Mark(x, k) => match k {
            MarkKind::Atomic => 0 <= x.pc < prog.insts@.len() && prog.insts@[x.pc] is AtomicStart,
            // VS-napl: or a non-atomic lookaround's, or a closed marker, in
            // a program `spec_napl::napl_prog` admits them in.
            // VS-scs: or a scan_substring's, a restore marker or a closed
            // marker, in a program `spec_scs::scs_prog` admits them in.
            // VS-vlb part 2: or a variable-length lookbehind's.
            MarkKind::Look => look_gc_at(prog, x.pc) || super::spec_napl::napl_mark(prog, x) || super::spec_scs::scs_mark(prog, x)
                || super::spec_vlb::vlb_mark(prog, x),
        },
        // VS-verbs: a verb's choice point is an unnamed verb's, or
        // (VS-mark-b, part 2b) a mark-setting verb's ([`verb_ok_m`]).
        // VS-skipname, part 2: or a `(*SKIP:NAME)`'s, active or inert
        // ([`inert_at`]), inside `verb_ok_m`.
        ChoiceC::Verb(x) => verb_ok_m(prog, x.pc),
        // VS-recurse: a recursion's mark is at a call or a called group's
        // end.
        ChoiceC::Rec(x) => 0 <= x.pc < prog.insts@.len() && recurse_inst(prog.insts@[x.pc]),
        // VS-vlb part 2: a retry (`spec_vlb::retry_x`) is a variable-length
        // lookbehind's (`spec_vlb::rep_ok`).
        ChoiceC::Rep(x, _) => super::spec_vlb::rep_ok(prog, x),
        _ => true,
    }
}

/// Every mark of `stack` stands for a group of `prog` ([`mark_ok`]).
pub(crate) open spec fn marks_ok<U>(prog: Program<U>, stack: Seq<ChoiceC>) -> bool {
    forall|i: int| 0 <= i < stack.len() ==> mark_ok(prog, #[trigger] stack[i])
}

/// [`marks_ok`] holds of an empty stack, and is kept by a push of a
/// choice point that is not a mark or is one of a group, by dropping the
/// top and by cutting the stack.
pub(crate) proof fn lemma_marks_ok<U>(prog: Program<U>, stack: Seq<ChoiceC>)
    ensures
        marks_ok(prog, Seq::<ChoiceC>::empty()),
        marks_ok(prog, stack) && stack.len() > 0 ==> marks_ok(prog, stack.drop_last()) && mark_ok(prog, stack.last()),
        forall|i: int| 0 <= i <= stack.len() && #[trigger] marks_ok(prog, stack) ==> marks_ok(prog, stack.subrange(0, i)),
        forall|ch: ChoiceC| marks_ok(prog, stack) && mark_ok(prog, ch) ==> #[trigger] marks_ok(prog, stack.push(ch)),
{
    if marks_ok(prog, stack) && stack.len() > 0 {
        assert(stack.last() == stack[stack.len() - 1]);
        assert forall|i: int| 0 <= i < stack.drop_last().len() implies mark_ok(prog, #[trigger] stack.drop_last()[i]) by {
            assert(stack.drop_last()[i] == stack[i]);
        }
    }
    assert forall|i: int| 0 <= i <= stack.len() && #[trigger] marks_ok(prog, stack) implies marks_ok(prog, stack.subrange(0, i)) by {
        assert forall|k: int| 0 <= k < stack.subrange(0, i).len() implies mark_ok(prog, #[trigger] stack.subrange(0, i)[k]) by {
            assert(stack.subrange(0, i)[k] == stack[k]);
        }
    }
    assert forall|ch: ChoiceC| marks_ok(prog, stack) && mark_ok(prog, ch) implies #[trigger] marks_ok(prog, stack.push(ch)) by {
        assert forall|k: int| 0 <= k < stack.push(ch).len() implies mark_ok(prog, #[trigger] stack.push(ch)[k]) by {
            if k < stack.len() {
                assert(stack.push(ch)[k] == stack[k]);
            }
        }
    }
}

/// A program of [`specified_cl`] has no group, so a stack whose marks
/// are its groups' ([`marks_ok`]) has no mark.
pub(crate) proof fn lemma_marks_ok_cl<U>(prog: Program<U>, stack: Seq<ChoiceC>)
    requires
        specified_cl(prog),
        marks_ok(prog, stack),
    ensures
        forall|i: int| 0 <= i < stack.len() ==> !(#[trigger] stack[i] is Mark),
        forall|i: int| 0 <= i < stack.len() ==> !(#[trigger] stack[i] is Verb),
{
    lemma_specified_cl_no_group(prog);
    lemma_specified_cl_cg(prog);
    lemma_specified_cg_no_verb(prog);
    lemma_specified_no_look_c(prog);
    // VS-napl: nor a non-atomic lookaround, so no mark of one.
    lemma_specified_cg_cv(prog);
    super::spec_napl::lemma_no_napl_prog(prog);
    // VS-mark-b (part 2b): nor a mark-setting verb.
    reveal(verb_ok_m);
    lemma_specified_cv_no_mark(prog);
    lemma_no_mark_kind(prog);
    super::spec_scs::lemma_no_scs_prog(prog);
    // VS-skipname, part 2: nor a `(*SKIP:NAME)`.
    lemma_specified_cv_cm(prog);
    lemma_specified_cm_no_skip(prog);
    assert forall|i: int| 0 <= i < stack.len() implies !(#[trigger] stack[i] is Mark) && !(stack[i] is Verb) by {
        assert(mark_ok(prog, stack[i]));
        if let ChoiceC::Verb(x) = stack[i] {
            assert(skip_named(prog, x.pc) is None);
            assert(skip_named(prog, inert_pc(x.pc)) is None);
        }
        if let ChoiceC::Mark(x, _) = stack[i] {
            if 0 <= x.pc < prog.insts@.len() {
                assert(!(prog.insts@[x.pc] is AtomicStart));
                assert(!look_c_at(prog, x.pc));
            }
        }
    }
}

/// The undo entries the setters record put back what they write (VS3c),
/// the facts [`lemma_snaps_record`] needs: a slot's.
pub(crate) proof fn lemma_undo_slot(c: Config, slot: usize, old: Option<usize>, old_last: u32, w: Option<int>)
    requires
        slot < c.slots.len(),
        c.slots[slot as int] == (match old {
            Some(x) => Some(x as int),
            None => None,
        }),
    ensures
        undo_one(Config { slots: c.slots.update(slot as int, w), ..c }, Undo::Slot { slot, old, old_last }) == c,
{
    assert(c.slots.update(slot as int, w).update(slot as int, c.slots[slot as int]) =~= c.slots);
}

/// [`lemma_undo_slot`] for a register.
pub(crate) proof fn lemma_undo_reg(c: Config, reg: usize, old: usize, w: int)
    requires
        reg < c.regs.len(),
        c.regs[reg as int] == old as int,
    ensures
        undo_one(Config { regs: c.regs.update(reg as int, w), ..c }, Undo::Reg { reg, old }) == c,
{
    assert(c.regs.update(reg as int, w).update(reg as int, c.regs[reg as int]) =~= c.regs);
}

/// [`lemma_undo_slot`] for the match start.
pub(crate) proof fn lemma_undo_start(c: Config, old: usize, w: int)
    requires
        c.start == old as int,
    ensures
        undo_one(Config { start: w, ..c }, Undo::Start { old }) == c,
{
}


/// The programs the state model's refinement covers (VS3c): every
/// instruction specified, a state item or a case-sensitive backreference
/// ([`ref_inst`], VS-ref), and every `RepeatOne` over a local item. A
/// caseless backreference is not covered here; [`specified_cv`] covers it
/// ([`refi_inst`], VS-ref-i; [`refu_inst`], VS-ref-iU).
#[verifier::opaque]
pub(crate) open spec fn specified_c<U>(prog: Program<U>) -> bool {
    forall|i: int|
        0 <= i < prog.insts@.len() ==> (specified_inst(#[trigger] prog.insts@[i]) || state_inst(prog.insts@[i])
            || ref_inst(prog.insts@[i])) && (
        prog.insts@[i] is RepeatOne ==> rep_local(prog, i))
}

/// [`lemma_specified_at`] for [`specified_c`].
pub(crate) proof fn lemma_specified_c_at<U>(prog: Program<U>, i: int)
    requires
        specified_c(prog),
        0 <= i < prog.insts@.len(),
    ensures
        specified_inst(prog.insts@[i]) || state_inst(prog.insts@[i]) || ref_inst(prog.insts@[i]),
        prog.insts@[i] is RepeatOne ==> rep_local(prog, i),
{
    reveal(specified_c);
}

/// Backtracking onto a choice point on top of the state model's stack runs
/// from its snapshot.
pub(crate) proof fn lemma_back_c_at<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, stack: Seq<ChoiceC>, k: nat)
    requires
        stack.len() > 0,
        stack.last() is At,
    ensures
        vm_back_c(prog, v, stack, k) == vm_run_c(prog, v, snap(stack.last()), stack.drop_last(), k),
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
}

/// Backtracking onto a group's mark on top (VS-group): a negative
/// lookaround's goes on past its `LookEnd` from the mark with the same
/// fuel; any other's backtracks on below it, a step of its own.
pub(crate) proof fn lemma_back_c_mark<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, stack: Seq<ChoiceC>, k: nat)
    requires
        stack.len() > 0,
        stack.last() is Mark,
    ensures
        stack.last() matches ChoiceC::Mark(x, kd) ==> (mark_neg(prog, x, kd) ==> vm_back_c(prog, v, stack, k) == vm_run_c(
            prog,
            v,
            moved(x, prog.insts@[x.pc]->end as int + 1, x.pos),
            stack.drop_last(),
            k,
        )),
        stack.last() matches ChoiceC::Mark(x, kd) ==> (!mark_neg(prog, x, kd) ==> vm_back_c(prog, v, stack, k + 1)
            == vm_back_c(prog, v, stack.drop_last(), k)),
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
}

/// Backtracking onto a repeat's choice point on top takes the repeat's next
/// count from its snapshot, a step of its own.
pub(crate) proof fn lemma_back_c_rep<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, stack: Seq<ChoiceC>, k: nat)
    requires
        stack.len() > 0,
        stack.last() matches ChoiceC::Rep(_, _),
    ensures
        vm_back_c(prog, v, stack, 0) is None,
        match stack.last() {
            ChoiceC::Rep(x, aux) => vm_back_c(prog, v, stack, k + 1) == vm_rep_c(
                prog,
                v,
                x,
                rep_back(prog, v.s, x.pc, x.pos, aux),
                stack.drop_last(),
                k,
            ),
            _ => true,
        },
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
}

/// With no choice point left, backtracking finds no match.
pub(crate) proof fn lemma_back_c_empty<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, stack: Seq<ChoiceC>, k: nat)
    requires
        stack.len() == 0,
    ensures
        vm_back_c(prog, v, stack, k) == Some(None::<Found>),
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
}

/// A repeat that goes on runs after its item with the next count's choice
/// point pushed; one that fails backtracks.
pub(crate) proof fn lemma_rep_c_next<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    r: RepNext,
    stack: Seq<ChoiceC>,
    k: nat,
)
    ensures
        r matches RepNext::Go(e, ch) ==> vm_rep_c(prog, v, c, r, stack, k) == vm_run_c(
            prog,
            v,
            moved(c, c.pc + 2, e),
            push_lift(stack, ch, c),
            k,
        ),
        r is Fail ==> vm_rep_c(prog, v, c, r, stack, k) == vm_back_c(prog, v, stack, k),
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
}


/// The first code unit's value a match must have at instruction `i`, past
/// the capture writes a lazy repeat's continuation starts with (`Save`,
/// `Capture` whose register and slots are within `nr` registers and `ns`
/// slots, so their steps go on): a non-empty literal's first unit, or a
/// character that is one unit (any outside UTF mode, ASCII in it), with
/// the instruction it stands at. `None` for anything else.
pub(crate) open spec fn follow_spec<U: CodeUnit>(prog: Program<U>, i: int, nr: int, ns: int) -> Option<(int, u32)>
    decreases prog.insts@.len() - i,
{
    if !(0 <= i < prog.insts@.len()) {
        None
    } else {
        match prog.insts@[i] {
            Inst::Save(slot) => if (slot as int) < ns {
                follow_spec(prog, i + 1, nr, ns)
            } else {
                None
            },
            Inst::Capture { group, reg } => if (reg as int) < nr && 2 * (group as int) + 1 < ns {
                follow_spec(prog, i + 1, nr, ns)
            } else {
                None
            },
            Inst::Literal(k) => if (k as int) < prog.literals@.len() && prog.literals@[k as int]@.len() > 0 {
                Some((i, prog.literals@[k as int]@[0].spec_value()))
            } else {
                None
            },
            Inst::Char(c) => if !prog.utf || c < 0x80 {
                Some((i, c))
            } else {
                None
            },
            _ => None,
        }
    }
}

/// A count of a lazy repeat whose continuation at `next` fails on its
/// first unit: [`follow_spec`] names the unit a match needs at `e`, and
/// the window has another there or ends.
pub(crate) open spec fn ruled_out<U: CodeUnit>(prog: Program<U>, s: Seq<U>, next: int, e: int, nr: int, ns: int) -> bool {
    follow_spec(prog, next, nr, ns) matches Some((_, u)) && 0 <= e && (e >= s.len() || s[e].spec_value() != u)
}

/// The fuel a ruled-out continuation at `next` takes to fail: one step per
/// capture write before the unit's instruction, and that instruction's.
pub(crate) open spec fn follow_fuel<U: CodeUnit>(prog: Program<U>, next: int, nr: int, ns: int) -> nat {
    match follow_spec(prog, next, nr, ns) {
        Some((at, _)) => if at >= next {
            (at - next + 1) as nat
        } else {
            0
        },
        None => 0,
    }
}

/// [`follow_spec`]'s instruction is at or after `i`.
pub(crate) proof fn lemma_follow_at<U: CodeUnit>(prog: Program<U>, i: int, nr: int, ns: int)
    requires
        follow_spec(prog, i, nr, ns) is Some,
    ensures
        (follow_spec(prog, i, nr, ns)->0).0 >= i,
        (follow_spec(prog, i, nr, ns)->0).0 < prog.insts@.len(),
    decreases prog.insts@.len() - i,
{
    match prog.insts@[i] {
        Inst::Save(_) | Inst::Capture { .. } => lemma_follow_at(prog, i + 1, nr, ns),
        _ => {},
    }
}

/// A ruled-out continuation fails in the state model: from `c` at its
/// start, the capture writes step on (they change only the slots), and the
/// unit's instruction fails where the window has another unit or ends, so
/// the run backtracks into `stack` after [`follow_fuel`] steps.
pub(crate) proof fn lemma_follow_fails_c<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, k: nat)
    requires
        ruled_out(prog, v.s, c.pc, c.pos, c.regs.len() as int, c.slots.len() as int),
    ensures
        follow_fuel(prog, c.pc, c.regs.len() as int, c.slots.len() as int) >= 1,
        vm_run_c(prog, v, c, stack, k + follow_fuel(prog, c.pc, c.regs.len() as int, c.slots.len() as int))
            == vm_back_c(prog, v, stack, k),
    decreases prog.insts@.len() - c.pc,
{
    let (nr, ns) = (c.regs.len() as int, c.slots.len() as int);
    lemma_follow_at(prog, c.pc, nr, ns);
    let inst = prog.insts@[c.pc];
    match inst {
        Inst::Save(_) | Inst::Capture { .. } => {
            assert(state_inst(inst));
            assert(state_step(inst, c) is Some);
            let n = state_step(inst, c)->0;
            lemma_state_step_shape(inst, c);
            assert(follow_spec(prog, c.pc, nr, ns) == follow_spec(prog, n.pc, nr, ns));
            lemma_follow_fails_c(prog, v, n, stack, k);
            lemma_follow_at(prog, n.pc, nr, ns);
            let f = k + follow_fuel(prog, n.pc, nr, ns);
            assert(follow_fuel(prog, c.pc, nr, ns) == follow_fuel(prog, n.pc, nr, ns) + 1);
            assert(vm_run_c(prog, v, c, stack, f + 1) == vm_run_c(prog, v, n, stack, f)) by {
                reveal_with_fuel(vm_run_c, 1);
            }
        },
        _ => {
            assert(local_item(inst));
            assert(local_item_spec(prog, v.s, c.pos, inst) is None) by {
                lemma_follow_unit_fails(prog, v.s, c.pos, inst);
            }
            lemma_run_c_fail(prog, v, c, stack, k);
        },
    }
}

/// [`follow_spec`]'s unit at an instruction that is not a capture write:
/// the item fails where the window has another unit or ends.
pub(crate) proof fn lemma_follow_unit_fails<U: CodeUnit>(prog: Program<U>, s: Seq<U>, pos: int, inst: Inst)
    requires
        inst is Literal ==> (inst matches Inst::Literal(k) && (k as int) < prog.literals@.len() && prog.literals@[k as int]@.len() > 0),
        inst is Char ==> (inst matches Inst::Char(c) && (!prog.utf || c < 0x80)),
        inst is Literal || inst is Char,
        0 <= pos,
        pos >= s.len() || s[pos].spec_value() != match inst {
            Inst::Literal(k) => prog.literals@[k as int]@[0].spec_value(),
            Inst::Char(c) => c,
            _ => 0,
        },
    ensures
        local_item_spec(prog, s, pos, inst) is None,
{
    match inst {
        Inst::Literal(k) => {
            reveal(literal_spec);
            let lit = prog.literals@[k as int]@;
            if literal_spec(s, pos, lit) {
                assert(s.subrange(pos, pos + lit.len())[0] == lit[0]);
            }
        },
        Inst::Char(c) => {
            if let Some((x, n)) = char_at_spec(s, prog.utf, pos) {
                if x == c {
                    if prog.utf {
                        lemma_ascii_read(s, prog.utf, pos, c, n);
                    } else {
                        reveal(char_at_spec);
                    }
                }
            }
        },
        _ => {},
    }
}

/// The frames a lazy repeat at `pc` skips from its frame `(pos, aux)`: the
/// `k` next counts, each taken with counts left after it, whose
/// continuation at `pc + 2` is ruled out ([`ruled_out`]), and the frame
/// after them; `None` where one is not.
pub(crate) open spec fn lazy_skips<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    pc: int,
    pos: int,
    aux: int,
    nr: int,
    ns: int,
    k: nat,
) -> Option<(int, int)>
    decreases k,
{
    if k == 0 {
        Some((pos, aux))
    } else {
        match rep_back(prog, s, pc, pos, aux) {
            RepNext::Go(e, Some(Choice::Rep(p2, e2, m))) => if p2 == pc && e2 == e && ruled_out(prog, s, pc + 2, e, nr, ns) {
                lazy_skips(prog, s, pc, e, m, nr, ns, (k - 1) as nat)
            } else {
                None
            },
            _ => None,
        }
    }
}

/// Backtracking onto a lazy repeat's frame whose next `k` counts are ruled
/// out ([`lazy_skips`]) is, `k` times the counts' fuel on, backtracking onto
/// the frame after them, with the same snapshot state.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_skips_c<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    x: Config,
    aux: int,
    stack: Seq<ChoiceC>,
    k: nat,
    n: nat,
)
    requires
        lazy_skips(prog, v.s, x.pc, x.pos, aux, x.regs.len() as int, x.slots.len() as int, k) is Some,
    ensures
        ({
            let (pk, ak) = lazy_skips(prog, v.s, x.pc, x.pos, aux, x.regs.len() as int, x.slots.len() as int, k)->0;
            let w = 1 + follow_fuel(prog, x.pc + 2, x.regs.len() as int, x.slots.len() as int);
            vm_back_c(prog, v, stack.push(ChoiceC::Rep(x, aux)), n + k * w) == vm_back_c(
                prog,
                v,
                stack.push(ChoiceC::Rep(moved(x, x.pc, pk), ak)),
                n,
            )
        }),
    decreases k,
{
    let (nr, ns) = (x.regs.len() as int, x.slots.len() as int);
    let w = 1 + follow_fuel(prog, x.pc + 2, nr, ns);
    if k == 0 {
        assert(moved(x, x.pc, x.pos) == x);
    } else {
        if let RepNext::Go(e, Some(Choice::Rep(p2, e2, m))) = rep_back(prog, v.s, x.pc, x.pos, aux) {
            let st = stack.push(ChoiceC::Rep(x, aux));
            let x2 = moved(x, x.pc, e);
            let c = moved(x, x.pc + 2, e);
            lemma_skips_c(prog, v, x2, m, stack, (k - 1) as nat, n);
            assert(n + k * w == (n + (k - 1) * w) + w) by (nonlinear_arith)
                requires
                    k >= 1,
            ;
            let n2 = (n + (k - 1) * w) as nat;
            lemma_back_c_rep(prog, v, st, n2 + (w - 1) as nat);
            assert(st.drop_last() == stack);
            lemma_rep_c_next(prog, v, x, rep_back(prog, v.s, x.pc, x.pos, aux), stack, n2 + (w - 1) as nat);
            assert(push_lift(stack, Some(Choice::Rep(p2, e2, m)), x) == stack.push(ChoiceC::Rep(x2, m)));
            lemma_follow_fails_c(prog, v, c, stack.push(ChoiceC::Rep(x2, m)), n2);
            assert(lazy_skips(prog, v.s, x2.pc, x2.pos, m, nr, ns, (k - 1) as nat) == lazy_skips(
                prog,
                v.s,
                x.pc,
                x.pos,
                aux,
                nr,
                ns,
                k,
            ));
            assert(moved(x2, x2.pc, (lazy_skips(prog, v.s, x.pc, x.pos, aux, nr, ns, k)->0).0) == moved(
                x,
                x.pc,
                (lazy_skips(prog, v.s, x.pc, x.pos, aux, nr, ns, k)->0).0,
            ));
        }
    }
}

/// In a specified program the continuation of a lazy repeat has no capture
/// write, so [`follow_spec`]'s unit is the instruction at `next` itself,
/// one step of fuel.
pub(crate) proof fn lemma_follow_specified<U: CodeUnit>(prog: Program<U>, next: int, nr: int, ns: int)
    requires
        specified(prog),
        follow_spec(prog, next, nr, ns) is Some,
    ensures
        (follow_spec(prog, next, nr, ns)->0).0 == next,
        follow_fuel(prog, next, nr, ns) == 1,
{
    reveal(specified);
    assert(specified_inst(prog.insts@[next]));
}

/// [`lemma_skips_c`] for [`vm_run`]'s stack of places, in a specified
/// program.
pub(crate) proof fn lemma_skips<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    pc: int,
    pos: int,
    aux: int,
    nr: int,
    ns: int,
    stack: Seq<Choice>,
    k: nat,
    n: nat,
)
    requires
        specified(prog),
        lazy_skips(prog, v.s, pc, pos, aux, nr, ns, k) is Some,
    ensures
        ({
            let (pk, ak) = lazy_skips(prog, v.s, pc, pos, aux, nr, ns, k)->0;
            let w = 1 + follow_fuel(prog, pc + 2, nr, ns);
            vm_back(prog, v, stack.push(Choice::Rep(pc, pos, aux)), n + k * w) == vm_back(
                prog,
                v,
                stack.push(Choice::Rep(pc, pk, ak)),
                n,
            )
        }),
    decreases k,
{
    let w = 1 + follow_fuel(prog, pc + 2, nr, ns);
    if k == 0 {
        assert(n + k * w == n) by (nonlinear_arith)
            requires
                k == 0,
        ;
    } else {
        if let RepNext::Go(e, Some(Choice::Rep(p2, e2, m))) = rep_back(prog, v.s, pc, pos, aux) {
            lemma_follow_specified(prog, pc + 2, nr, ns);
            assert(lazy_skips(prog, v.s, pc, e, m, nr, ns, (k - 1) as nat) == lazy_skips(prog, v.s, pc, pos, aux, nr, ns, k));
            lemma_skips(prog, v, pc, e, m, nr, ns, stack, (k - 1) as nat, n);
            assert(n + k * w == (n + (k - 1) * w) + 2) by (nonlinear_arith)
                requires
                    k >= 1,
                    w == 2,
            ;
            let n2 = (n + (k - 1) * w) as nat;
            let st = stack.push(Choice::Rep(pc, pos, aux));
            let st2 = stack.push(Choice::Rep(pc, e, m));
            let inst = prog.insts@[pc + 2];
            assert(specified_inst(inst)) by {
                reveal(specified);
            }
            assert(inst is Literal || inst is Char);
            assert(local_item(inst));
            assert(local_item_spec(prog, v.s, e, inst) is None) by {
                lemma_follow_unit_fails(prog, v.s, e, inst);
            }
            assert(st.drop_last() == stack);
            assert(vm_back(prog, v, st, n2 + 2) == vm_back(prog, v, st2, n2)) by {
                reveal_with_fuel(vm_back, 2);
                reveal_with_fuel(vm_rep, 2);
                reveal_with_fuel(vm_run, 2);
            }
        }
    }
}

/// One more count skipped: the frame after `k` skipped counts ([`lazy_skips`])
/// whose next count's continuation is ruled out too.
pub(crate) proof fn lemma_skips_snoc<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    pc: int,
    pos: int,
    aux: int,
    nr: int,
    ns: int,
    k: nat,
    e: int,
    m: int,
)
    requires
        lazy_skips(prog, s, pc, pos, aux, nr, ns, k) is Some,
        rep_back(prog, s, pc, (lazy_skips(prog, s, pc, pos, aux, nr, ns, k)->0).0, (lazy_skips(prog, s, pc, pos, aux, nr, ns, k)->0).1)
            == RepNext::Go(e, Some(Choice::Rep(pc, e, m))),
        ruled_out(prog, s, pc + 2, e, nr, ns),
    ensures
        lazy_skips(prog, s, pc, pos, aux, nr, ns, k + 1) == Some((e, m)),
    decreases k,
{
    if k == 0 {
        assert(lazy_skips(prog, s, pc, e, m, nr, ns, 0) == Some((e, m)));
    } else {
        if let RepNext::Go(e1, Some(Choice::Rep(_, _, m1))) = rep_back(prog, s, pc, pos, aux) {
            lemma_skips_snoc(prog, s, pc, e1, m1, nr, ns, (k - 1) as nat, e, m);
        }
    }
}

/// The frame after skipped counts of a lazy repeat stands at or past the
/// first, past it if any was skipped: each count moves the position on.
pub(crate) proof fn lemma_skips_mono<U: CodeUnit>(prog: Program<U>, s: Seq<U>, pc: int, pos: int, aux: int, nr: int, ns: int, k: nat)
    requires
        lazy_skips(prog, s, pc, pos, aux, nr, ns, k) is Some,
        prog.insts@[pc] matches Inst::RepeatOne { mode, .. } && mode == RepeatMode::Lazy,
    ensures
        pos <= (lazy_skips(prog, s, pc, pos, aux, nr, ns, k)->0).0,
        k > 0 ==> pos < (lazy_skips(prog, s, pc, pos, aux, nr, ns, k)->0).0,
    decreases k,
{
    if k > 0 {
        if let RepNext::Go(e, Some(Choice::Rep(_, _, m))) = rep_back(prog, s, pc, pos, aux) {
            lemma_rep_local_moves(prog, pc);
            lemma_item_moves(prog, s, pos, prog.insts@[pc + 1]);
            lemma_skips_mono(prog, s, pc, e, m, nr, ns, (k - 1) as nat);
        }
    }
}

/// The counts left after skipped counts are no more than at the first
/// frame: a count takes one, or none when the repeat is unlimited.
pub(crate) proof fn lemma_skips_aux<U: CodeUnit>(prog: Program<U>, s: Seq<U>, pc: int, pos: int, aux: int, nr: int, ns: int, k: nat)
    requires
        lazy_skips(prog, s, pc, pos, aux, nr, ns, k) is Some,
        0 <= aux,
    ensures
        0 <= (lazy_skips(prog, s, pc, pos, aux, nr, ns, k)->0).1 <= aux,
    decreases k,
{
    if k > 0 {
        if let RepNext::Go(e, Some(Choice::Rep(_, _, m))) = rep_back(prog, s, pc, pos, aux) {
            lemma_skips_aux(prog, s, pc, e, m, nr, ns, (k - 1) as nat);
        }
    }
}

/// [`lemma_skips`] for [`back_within`]: where backtracking onto the frame
/// after the skipped counts stays inside `[floor, f)`, and that frame is
/// inside it, so does backtracking onto the first.
pub(crate) proof fn lemma_skips_within<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    pc: int,
    pos: int,
    aux: int,
    nr: int,
    ns: int,
    stack: Seq<Choice>,
    k: nat,
    n: nat,
    f: int,
)
    requires
        specified(prog),
        prog.insts@[pc] matches Inst::RepeatOne { mode, .. } && mode == RepeatMode::Lazy,
        lazy_skips(prog, v.s, pc, pos, aux, nr, ns, k) is Some,
        v.floor <= pos,
        (lazy_skips(prog, v.s, pc, pos, aux, nr, ns, k)->0).0 < f,
        back_within(
            prog,
            v,
            stack.push(Choice::Rep(pc, (lazy_skips(prog, v.s, pc, pos, aux, nr, ns, k)->0).0, (lazy_skips(prog, v.s, pc, pos, aux, nr, ns, k)->0).1)),
            n,
            f,
        ),
    ensures
        back_within(prog, v, stack.push(Choice::Rep(pc, pos, aux)), n + k * 2, f),
    decreases k,
{
    if k == 0 {
        assert(n + k * 2 == n) by (nonlinear_arith)
            requires
                k == 0,
        ;
    } else {
        if let RepNext::Go(e, Some(Choice::Rep(_, _, m))) = rep_back(prog, v.s, pc, pos, aux) {
            lemma_rep_local_moves(prog, pc);
            lemma_item_moves(prog, v.s, pos, prog.insts@[pc + 1]);
            assert(lazy_skips(prog, v.s, pc, e, m, nr, ns, (k - 1) as nat) == lazy_skips(prog, v.s, pc, pos, aux, nr, ns, k));
            lemma_skips_mono(prog, v.s, pc, e, m, nr, ns, (k - 1) as nat);
            lemma_skips_within(prog, v, pc, e, m, nr, ns, stack, (k - 1) as nat, n, f);
            let n2 = (n + (k - 1) * 2) as nat;
            assert(n + k * 2 == n2 + 2) by (nonlinear_arith)
                requires
                    k >= 1,
                    n2 == n + (k - 1) * 2,
            ;
            lemma_follow_specified(prog, pc + 2, nr, ns);
            lemma_follow_at(prog, pc + 2, nr, ns);
            let inst = prog.insts@[pc + 2];
            assert(specified_inst(inst)) by {
                reveal(specified);
            }
            assert(inst is Literal || inst is Char);
            assert(local_item(inst));
            assert(local_item_spec(prog, v.s, e, inst) is None) by {
                lemma_follow_unit_fails(prog, v.s, e, inst);
            }
            let st = stack.push(Choice::Rep(pc, pos, aux));
            let st2 = stack.push(Choice::Rep(pc, e, m));
            assert(st.drop_last() == stack);
            assert(v.floor <= e < f);
            assert(back_within(prog, v, st2, n2, f));
            lemma_item_fails(prog, v, pc + 2, e, st2);
            assert(run_within(prog, v, pc + 2, e, st2, n2 + 1, f));
            lemma_back_rep_go(prog, v, st, pc, pos, aux, e, Some(Choice::Rep(pc, e, m)));
            assert(push_opt(stack, Some(Choice::Rep(pc, e, m))) == st2);
            assert(rep_back_within(prog, v.s, pc, pos, f));
            assert(back_within(prog, v, st, (n2 + 1) + 1, f));
        }
    }
}

/// A local item that fails at `c`'s place backtracks.
pub(crate) proof fn lemma_run_c_fail<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, k: nat)
    requires
        0 <= c.pc < prog.insts@.len(),
        local_item(prog.insts@[c.pc]),
        local_item_spec(prog, v.s, c.pos, prog.insts@[c.pc]) is None,
    ensures
        vm_run_c(prog, v, c, stack, 0) is None,
        vm_run_c(prog, v, c, stack, k + 1) == vm_back_c(prog, v, stack, k),
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
}

/// A part of a group at `c`'s place ([`group_inst`]) that is not a
/// one-step lookaround takes one step, as [`group_step`] says (VS-group).
pub(crate) proof fn lemma_run_c_group<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, k: nat)
    requires
        0 <= c.pc < prog.insts@.len(),
        group_inst(prog, c.pc),
        !look1_at(prog, c.pc),
    ensures
        vm_run_c(prog, v, c, stack, k + 1) == match group_step(prog, v, c, stack) {
            GroupNext::Go(n, st) => vm_run_c(prog, v, n, st, k),
            GroupNext::Back(st) => vm_back_c(prog, v, st, k),
            GroupNext::Stuck => None,
        },
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
}

/// A one-step lookaround at `c`'s place ([`look1_at`]) takes one step:
/// on past its `LookEnd` at the same position where it holds, else
/// backtracking (VS-look).
pub(crate) proof fn lemma_run_c_look1<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, k: nat)
    requires
        look1_at(prog, c.pc),
    ensures
        vm_run_c(prog, v, c, stack, 0) is None,
        vm_run_c(prog, v, c, stack, k + 1) == if look1_holds(prog, v, c.pc, c.pos) {
            vm_run_c(prog, v, moved(c, c.pc + 3, c.pos), stack, k)
        } else {
            vm_back_c(prog, v, stack, k)
        },
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
}

/// `back_char_spec` never moves forward, and where it moves back from
/// `x` it passed continuation units only: the one at `x` and the one just
/// above where it stops, which is at or above `f`.
pub(crate) proof fn lemma_back_char_moved<U: CodeUnit>(s: Seq<U>, x: int, f: int)
    requires
        0 <= f,
    ensures
        back_char_spec(s, x, f) <= x,
        back_char_spec(s, x, f) < x ==> {
            let r = back_char_spec(s, x, f);
            &&& f <= r
            &&& 0 <= x < s.len()
            &&& s[x].spec_continuation()
            &&& s[r + 1].spec_continuation()
        },
    decreases x - f,
{
    if x > f && 0 <= x < s.len() && s[x].spec_continuation() && U::WIDTH == Width::W8 {
        lemma_back_char_moved(s, x - 1, f);
    }
}

/// [`back_spec`] takes at most a character a unit above the floor: from
/// `p` it adds at most `p - floor` characters to `n`, none from at or
/// below the floor.
pub(crate) proof fn lemma_back_short<U: CodeUnit>(s: Seq<U>, f: int, p: int, n: int, max: int, invalid: bool)
    requires
        0 <= f,
    ensures
        n <= back_spec(s, f, p, n, max, invalid).1,
        n <= max ==> back_spec(s, f, p, n, max, invalid).1 <= max,
        p <= f ==> back_spec(s, f, p, n, max, invalid).1 == n,
        p > f ==> back_spec(s, f, p, n, max, invalid).1 - n <= p - f,
    decreases max - n,
{
    if n < max && p > f {
        let q = back_char_spec(s, p - 1, f);
        lemma_back_char_moved(s, p - 1, f);
        if !(invalid && !(U::spec_char_at(s, q) && U::spec_step(s, q) == p)) {
            lemma_back_short(s, f, q, n + 1, max, invalid);
        }
    }
}

/// [`back_spec`] over `max` units below 0x80 just before `from`, all
/// above the floor, steps back one unit a character: it ends `max` units
/// back, with `max` characters.
pub(crate) proof fn lemma_back_ascii<U: CodeUnit>(s: Seq<U>, f: int, from: int, n: int, max: int, invalid: bool)
    requires
        0 <= f,
        f + max <= from <= s.len(),
        0 <= n <= max,
        forall|j: int| from - max <= j < from ==> (#[trigger] s[j]).spec_value() < 0x80,
    ensures
        back_spec(s, f, from - n, n, max, invalid) == (from - max, max),
    decreases max - n,
{
    if n < max {
        let x = from - n - 1;
        U::lemma_unit_ascii(s[x]);
        U::lemma_ascii_char(s, x);
        assert(back_char_spec(s, x, f) == x);
        lemma_back_ascii(s, f, from, n + 1, max, invalid);
        assert(from - (n + 1) == x);
    }
}

/// Where [`back_spec`], started at `from` (`c` is `None`) or past a
/// continuation unit at `c` it stepped over, ends with units below 0x80
/// between where it ends and the `n` characters back, and the unit just
/// before `from` is below 0x80, it stepped back one unit a character: it
/// ends `n` units before `from`. A step over a continuation unit leaves
/// that unit within the units it counts, or is the first step, over the
/// unit before `from`.
pub(crate) proof fn lemma_back_landed<U: CodeUnit>(
    s: Seq<U>,
    f: int,
    from: int,
    p: int,
    n: int,
    max: int,
    invalid: bool,
    c: Option<int>,
)
    requires
        0 <= f,
        0 <= n,
        0 < from <= s.len(),
        c is None ==> p + n == from,
        c matches Some(c) ==> 0 <= c < s.len() && s[c].spec_continuation() && p < c <= p + n && (c == p + n
            ==> s[from - 1].spec_continuation()),
    ensures
        ({
            let (p2, n2) = back_spec(s, f, p, n, max, invalid);
            (forall|j: int| p2 < j < p2 + n2 ==> (#[trigger] s[j]).spec_value() < 0x80) && s[from - 1].spec_value()
                < 0x80 ==> p2 + n2 == from
        }),
    decreases max - n,
{
    let (p2, n2) = back_spec(s, f, p, n, max, invalid);
    if n < max && p > f {
        let q = back_char_spec(s, p - 1, f);
        lemma_back_char_moved(s, p - 1, f);
        if !(invalid && !(U::spec_char_at(s, q) && U::spec_step(s, q) == p)) {
            if q == p - 1 {
                lemma_back_landed(s, f, from, q, n + 1, max, invalid, c);
            } else {
                lemma_back_landed(s, f, from, q, n + 1, max, invalid, Some(q + 1));
            }
            return;
        }
    }
    assert(p2 == p && n2 == n);
    if (forall|j: int| p2 < j < p2 + n2 ==> (#[trigger] s[j]).spec_value() < 0x80) && s[from - 1].spec_value() < 0x80 {
        U::lemma_unit_ascii(s[from - 1]);
        if let Some(c) = c {
            U::lemma_unit_ascii(s[c]);
            assert(s[c].spec_value() >= 0x80);
            if c < p + n {
                assert(s[c].spec_value() < 0x80);
            }
        }
    }
}

/// VS-look-U's bridge to the native code (#1350): for a body
/// [`look1_utf_body`] admits, a UTF lookbehind of `max` units does not
/// match with fewer than `max` units above the floor, and with the unit
/// before `pos` below 0x80 its body matches where the VM's walk back ends
/// exactly when it matches `max` units back.
pub(crate) proof fn lemma_look1_utf_ascii<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, pos: int, max: int, body: Inst)
    requires
        look1_utf_body(prog, body, max),
        0 <= v.floor <= pos <= v.s.len(),
    ensures
        pos - v.floor < max ==> back_from(prog, v, pos, max).1 < max,
        v.floor + max <= pos && 0 < pos && v.s[pos - 1].spec_value() < 0x80 ==> ({
            let (p, n) = back_from(prog, v, pos, max);
            (n == max && local_item_spec(prog, v.s, p, body) is Some) == (local_item_spec(prog, v.s, pos - max, body) is Some)
        }),
{
    let s = v.s;
    let f = v.floor;
    let inv = prog.compile_options & crate::options::MATCH_INVALID_UTF != 0;
    lemma_back_short(s, f, pos, 0, max, inv);
    if f + max <= pos && 0 < pos && s[pos - 1].spec_value() < 0x80 {
        let (p, n) = back_from(prog, v, pos, max);
        lemma_back_landed(s, f, pos, pos, 0, max, inv, None);
        match body {
            Inst::Literal(i) => {
                reveal(literal_spec);
                let lit = prog.literals@[i as int]@;
                assert(lit.len() == max);
                if local_item_spec(prog, s, pos - max, body) is Some {
                    assert(literal_spec(s, pos - max, lit));
                    assert(s.subrange(pos - max, pos - max + lit.len()) == lit);
                    assert forall|j: int| pos - max <= j < pos implies (#[trigger] s[j]).spec_value() < 0x80 by {
                        assert(s.subrange(pos - max, pos - max + lit.len())[j - (pos - max)] == s[j]);
                        assert(lit[j - (pos - max)].spec_value() < 0x80);
                    }
                    lemma_back_ascii(s, f, pos, 0, max, inv);
                }
                if n == max && local_item_spec(prog, s, p, body) is Some {
                    assert(literal_spec(s, p, lit));
                    assert(s.subrange(p, p + lit.len()) == lit);
                    assert forall|j: int| p < j < p + n implies (#[trigger] s[j]).spec_value() < 0x80 by {
                        assert(s.subrange(p, p + lit.len())[j - p] == s[j]);
                        assert(lit[j - p].spec_value() < 0x80);
                    }
                }
            },
            _ => {
                assert forall|j: int| pos - max <= j < pos implies (#[trigger] s[j]).spec_value() < 0x80 by {
                    assert(j == pos - 1);
                }
                lemma_back_ascii(s, f, pos, 0, max, inv);
            },
        }
    }
}

/// `snap` of a lifted choice point is the state it lifted, at its place.
pub(crate) proof fn lemma_snap_lift(ch: Choice, c: Config)
    ensures
        snap(lift(ch, c)) == match ch {
            Choice::At(pc, pos) => moved(c, pc, pos),
            Choice::Rep(pc, pos, _) => moved(c, pc, pos),
        },
        lift(ch, c) is At <==> ch is At,
{
}


/// The case-sensitive backreferences the state model covers (VS-ref):
/// `Backref` and `BackrefList` compared case-sensitively. The caseless
/// forms outside UTF and UCP mode are [`refi_inst`]'s (VS-ref-i).
pub(crate) open spec fn ref_inst(inst: Inst) -> bool {
    inst matches Inst::Backref { caseless: false, .. } || inst matches Inst::BackrefList { caseless: false, .. }
}

/// A program whose caseless backreferences compare code units through the
/// character tables (VS-ref-i): neither UTF nor UCP mode, where they
/// compare characters through the Unicode case-folding sets instead.
pub(crate) open spec fn ref_fold_ok<U>(prog: Program<U>) -> bool {
    !prog.utf && !prog.ucp
}

/// The caseless backreferences the state model covers (VS-ref-i): `Backref`
/// and `BackrefList` with `caseless` set, in a program [`ref_fold_ok`]
/// holds of. In UTF or UCP mode they are [`refu_inst`]'s (VS-ref-iU); the
/// forms with their own case options (`BackrefCaseless`,
/// `BackrefListCaseless`) are not specified.
pub(crate) open spec fn refi_inst<U>(prog: Program<U>, inst: Inst) -> bool {
    ref_fold_ok(prog) && (inst matches Inst::Backref { caseless: true, .. } || inst matches Inst::BackrefList {
        caseless: true,
        ..
    })
}

/// A program in UTF or UCP mode whose caseless backreferences the state
/// model specifies (VS-ref-iU): every one, with or without
/// `PCRE2_EXTRA_CASELESS_RESTRICT` (#1436), whose restriction
/// [`caseless_eq_spec`] states.
pub(crate) open spec fn refu_ok<U>(prog: Program<U>) -> bool {
    !ref_fold_ok(prog)
}

/// The caseless backreferences in UTF or UCP mode the state model covers
/// (VS-ref-iU): `Backref` and `BackrefList` with `caseless` set, in a
/// program [`refu_ok`] holds of. They compare characters up to Unicode
/// case folding ([`refu_walk`]).
pub(crate) open spec fn refu_inst<U>(prog: Program<U>, inst: Inst) -> bool {
    refu_ok(prog) && (inst matches Inst::Backref { caseless: true, .. } || inst matches Inst::BackrefList {
        caseless: true,
        ..
    })
}

/// A program whose caseless backreferences the state model specifies:
/// through the tables ([`ref_fold_ok`], VS-ref-i) or up to Unicode case
/// folding ([`refu_ok`], VS-ref-iU).
pub(crate) open spec fn ref_case_ok<U>(prog: Program<U>) -> bool {
    ref_fold_ok(prog) || refu_ok(prog)
}

/// Upstream's `UCD_FOLD_I_TURKISH`, as `unicode::fold_turkish_i` computes
/// it: U+0130 folds to `i`, `I` to U+0131.
pub(crate) open spec fn fold_turkish_i_spec(c: u32) -> u32 {
    if c == 0x0130 {
        0x69
    } else if c == 0x49 {
        0x0131
    } else {
        c
    }
}

/// Whether the subject's character `c` matches the reference's character
/// `d` caselessly in UTF or UCP mode under `opts` (VS-ref-iU), as
/// `unicode::caseless_eq` answers (upstream's `match_ref`): under Turkish
/// casing, the dotted and dotless `i`s fold as [`fold_turkish_i_spec`];
/// otherwise `c` is `d`, `d`'s other case or in `d`'s caseless set (the
/// unicode crate's tables, `case::spec_other_case` and
/// `case::spec_caseless_set`), a set that starts with an ASCII character
/// ignored under `CASELESS_RESTRICT`.
pub(crate) open spec fn caseless_eq_spec(c: u32, d: u32, opts: super::unicode::CaseOpts) -> bool {
    if opts.turkish && (d == 0x69 || d == 0x49 || d == 0x0130 || d == 0x0131) {
        fold_turkish_i_spec(c) == fold_turkish_i_spec(d)
    } else {
        c == d || cg_pcre2_unicode::case::spec_other_case(d) == Some(c) || match cg_pcre2_unicode::case::spec_caseless_set(d) {
            Some(set) => !(opts.restrict && set.len() > 0 && set[0] < 128) && set.contains(c),
            None => false,
        }
    }
}

/// The walk of a caseless backreference in UTF or UCP mode (VS-ref-iU),
/// as `unicode::caseless_backref` does it: the reference's text is
/// `whole[p..end]` and the subject's window `s` is read from `e`. Each
/// step reads one character of each ([`char_at_spec`], the units outside
/// UTF mode), so the two lengths can differ; the text's character must
/// end inside the text, and the subject's must match it up to
/// [`caseless_eq_spec`]. A character that does not decode, on either
/// side, never matches. The answer is where the subject's text ends.
/// Opaque, so that the run's proofs, which unfold [`ref_next_c`], do not
/// carry the walk and the case tables.
#[verifier::opaque]
pub(crate) open spec fn refu_walk<U: CodeUnit>(
    utf: bool,
    whole: Seq<U>,
    s: Seq<U>,
    p: int,
    end: int,
    e: int,
    opts: super::unicode::CaseOpts,
) -> Option<int>
    decreases end - p,
{
    if p >= end {
        Some(e)
    } else {
        match char_at_spec(whole, utf, p) {
            None => None,
            // (`dl` is at least 1, `lemma_char_len`; the test keeps the
            // walk's measure without it.)
            Some((d, dl)) => if dl <= 0 || p + dl > end {
                None
            } else {
                match char_at_spec(s, utf, e) {
                    None => None,
                    Some((c, cl)) => if caseless_eq_spec(c, d, opts) {
                        refu_walk(utf, whole, s, p + dl, end, e + cl, opts)
                    } else {
                        None
                    },
                }
            },
        }
    }
}

/// [`refu_walk`] from `e` ends at or after `e`, and in the window when
/// `e` is.
pub(crate) proof fn lemma_refu_walk<U: CodeUnit>(
    utf: bool,
    whole: Seq<U>,
    s: Seq<U>,
    p: int,
    end: int,
    e: int,
    opts: super::unicode::CaseOpts,
)
    ensures
        refu_walk(utf, whole, s, p, end, e, opts) matches Some(x) ==> e <= x && (e <= s.len() ==> x <= s.len()),
    decreases end - p,
{
    reveal(refu_walk);
    if p < end {
        if let Some((d, dl)) = char_at_spec(whole, utf, p) {
            if dl > 0 && p + dl <= end {
                lemma_char_len(s, utf, e);
                if let Some((c, cl)) = char_at_spec(s, utf, e) {
                    lemma_refu_walk(utf, whole, s, p + dl, end, e + cl, opts);
                }
            }
        }
    }
}

/// Where a caseless backreference to group `g`, which has slots, moves
/// the position from `c` in UTF or UCP mode (VS-ref-iU): as
/// [`ref_end_c`] does, but the group's text and the window are compared
/// character by character up to Unicode case folding ([`refu_walk`])
/// under the program's case options, as `unicode::caseless_backref`
/// does.
pub(crate) open spec fn refu_end_c<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, g: int) -> Option<int> {
    match ref_span_c(c.slots, g) {
        None => if prog.compile_options & crate::options::MATCH_UNSET_BACKREF != 0 {
            Some(c.pos)
        } else {
            None
        },
        Some((b, e)) => if 0 <= b <= e <= v.whole.len() {
            refu_walk(prog.utf, v.whole, v.s, b, e, c.pos, super::unicode::CaseOpts::spec_from_extra(prog.extra_options))
        } else {
            None
        },
    }
}

/// A code unit's value through the character tables' lower-case map
/// `lcc` (VS-ref-i), as a caseless backreference outside UTF and UCP mode
/// compares it (upstream's `match_ref`, `TABLE_GET(c, lcc, c)`): a value
/// below 256 maps through the table, any other is itself.
pub(crate) open spec fn lower_unit_spec(t: Seq<u8>, v: u32) -> u32 {
    if v < 256 {
        t[LCC_OFFSET + v as int] as u32
    } else {
        v
    }
}

/// What a caseless compare answers at `pos` of the window `s` (VS-ref-i):
/// as many units as `lit` has are there, each equal to `lit`'s up to the
/// tables `t`'s lower-case map ([`lower_unit_spec`]).
#[verifier::opaque]
pub(crate) open spec fn literal_i_spec<U: CodeUnit>(t: Seq<u8>, s: Seq<U>, pos: int, lit: Seq<U>) -> bool {
    &&& 0 <= pos && pos + lit.len() <= s.len()
    &&& forall|j: int|
        0 <= j < lit.len() ==> lower_unit_spec(t, #[trigger] lit[j].spec_value()) == lower_unit_spec(t, s[pos + j].spec_value())
}

/// Group `g` has both its slots in the state model's `slots`.
pub(crate) open spec fn ref_in(slots: Seq<Option<int>>, g: int) -> bool {
    0 <= g && 2 * g + 1 < slots.len()
}

/// Group `g`'s span in the state model's `slots`, if both its slots are
/// set ([`group_span_spec`] over a [`Config`]'s slots).
pub(crate) open spec fn ref_span_c(slots: Seq<Option<int>>, g: int) -> Option<(int, int)> {
    if ref_in(slots, g) {
        match (slots[2 * g], slots[2 * g + 1]) {
            (Some(b), Some(e)) => Some((b, e)),
            _ => None,
        }
    } else {
        None
    }
}

/// The group a duplicate-name reference compares (upstream's `OP_DNREF`,
/// `assert::first_set`): the first of `groups` from `k` on whose span is
/// set, else the last of them. `None` where a group before it has no slots,
/// or the list is empty, which the VM refuses.
pub(crate) open spec fn ref_first_c(slots: Seq<Option<int>>, groups: Seq<u32>, k: int) -> Option<int>
    decreases groups.len() - k,
{
    if 0 <= k < groups.len() {
        if !ref_in(slots, groups[k] as int) {
            None
        } else if ref_span_c(slots, groups[k] as int) is Some {
            Some(groups[k] as int)
        } else {
            ref_first_c(slots, groups, k + 1)
        }
    } else if groups.len() > 0 {
        Some(groups.last() as int)
    } else {
        None
    }
}

/// Where a case-sensitive backreference to group `g`, which has slots,
/// moves the position from `c` (VS-ref): `None` when it fails.
/// - An unset group matches the empty string under
///   `PCRE2_MATCH_UNSET_BACKREF`, and fails otherwise.
/// - A set group's span `[b, e)` must lie in the whole subject; its text is
///   then compared with the window at the position, which must hold all of
///   it ([`literal_spec`]). A match moves past it, `e - b` units.
pub(crate) open spec fn ref_end_c<U>(prog: Program<U>, v: AttemptView<U>, c: Config, g: int) -> Option<int> {
    match ref_span_c(c.slots, g) {
        None => if prog.compile_options & crate::options::MATCH_UNSET_BACKREF != 0 {
            Some(c.pos)
        } else {
            None
        },
        Some((b, e)) => if 0 <= b <= e <= v.whole.len() && literal_spec(v.s, c.pos, v.whole.subrange(b, e)) {
            Some(c.pos + (e - b))
        } else {
            None
        },
    }
}

/// Where a caseless backreference to group `g`, which has slots, moves
/// the position from `c` outside UTF and UCP mode (VS-ref-i): as
/// [`ref_end_c`] does, but the group's text and the window's units are
/// compared up to the program's tables' lower-case map
/// ([`literal_i_spec`]), unit by unit, as `unicode::caseless_backref`
/// does.
pub(crate) open spec fn refi_end_c<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, g: int) -> Option<int> {
    match ref_span_c(c.slots, g) {
        None => if prog.compile_options & crate::options::MATCH_UNSET_BACKREF != 0 {
            Some(c.pos)
        } else {
            None
        },
        Some((b, e)) => if 0 <= b <= e <= v.whole.len() && literal_i_spec(prog.tables@, v.s, c.pos, v.whole.subrange(b, e)) {
            Some(c.pos + (e - b))
        } else {
            None
        },
    }
}

/// [`ref_end_c`], or for a caseless reference [`refi_end_c`] outside UTF
/// and UCP mode and [`refu_end_c`] in them.
pub(crate) open spec fn ref_end_k<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, g: int, caseless: bool) -> Option<int> {
    if caseless {
        if ref_fold_ok(prog) {
            refi_end_c(prog, v, c, g)
        } else {
            refu_end_c(prog, v, c, g)
        }
    } else {
        ref_end_c(prog, v, c, g)
    }
}

/// A backreference's step from `c` (VS-ref, VS-ref-i, VS-ref-iU), `inst`
/// at `c.pc`: `Some(Some(e))` goes on after it at `e`, `Some(None)`
/// backtracks, and `None` is a step the VM refuses (a group without
/// slots, a list that is not there or is empty) or one the state model
/// does not specify (any other instruction). A caseless reference compares
/// as [`refi_end_c`] says outside UTF and UCP mode, and as [`refu_end_c`]
/// says in them.
pub(crate) open spec fn ref_next_c<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, inst: Inst) -> Option<Option<int>> {
    match inst {
        Inst::Backref { group, caseless } => if (!caseless || ref_case_ok(prog)) && ref_in(c.slots, group as int) {
            Some(ref_end_k(prog, v, c, group as int, caseless))
        } else {
            None
        },
        Inst::BackrefList { list, caseless } => if (!caseless || ref_case_ok(prog)) && list < prog.lists@.len() {
            match ref_first_c(c.slots, prog.lists@[list as int]@, 0) {
                Some(g) => if ref_in(c.slots, g) {
                    Some(ref_end_k(prog, v, c, g, caseless))
                } else {
                    None
                },
                None => None,
            }
        } else {
            None
        },
        // The native view's wide caseless backreference (BT-refu-wide).
        Inst::BackrefWide { group, extra, .. } => if ref_in(c.slots, group as int) { Some(super::spec_wview::refw_end_c(prog, v, c, group as int, extra)) } else { None },
        // VS-refc: with its own case options.
        Inst::BackrefCaseless { group, extra } => if ref_in(c.slots, group as int) { Some(super::spec_refc::refc_end_c(prog, v, c, group as int, extra)) } else { None },
        _ => None,
    }
}

/// A backreference that goes on moves forward, inside the window.
pub(crate) proof fn lemma_ref_next_c<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, inst: Inst)
    requires
        0 <= c.pos <= v.s.len(),
    ensures
        ref_next_c(prog, v, c, inst) is Some ==> ref_any(prog, inst) || inst is BackrefWide,
        ref_next_c(prog, v, c, inst) matches Some(Some(e)) ==> c.pos <= e <= v.s.len(),
{
    lemma_ref_next_ge(prog, v, c, inst);
}

/// A backreference that goes on does not move back, and stays in the
/// window when it starts there; a caseless one in UTF or UCP mode
/// (VS-ref-iU) by [`lemma_refu_walk`].
pub(crate) proof fn lemma_ref_next_ge<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, inst: Inst)
    ensures
        ref_next_c(prog, v, c, inst) matches Some(Some(e)) ==> c.pos <= e && (0 <= c.pos <= v.s.len() ==> e <= v.s.len()),
{
    reveal(literal_spec);
    reveal(literal_i_spec);
    let opts = super::unicode::CaseOpts::spec_from_extra(prog.extra_options);
    let g = match inst {
        Inst::Backref { group, .. } => Some(group as int),
        Inst::BackrefList { list, .. } => if list < prog.lists@.len() {
            ref_first_c(c.slots, prog.lists@[list as int]@, 0)
        } else {
            None
        },
        Inst::BackrefWide { group, extra, .. } => {
            super::spec_wview::lemma_refw_ge(prog, v, c, group as int, extra);
            None
        },
        Inst::BackrefCaseless { group, extra } => {
            super::spec_refc::lemma_refc_ge(prog, v, c, group as int, extra);
            None
        },
        _ => None,
    };
    if let Some(g) = g {
        if let Some((b, e)) = ref_span_c(c.slots, g) {
            lemma_refu_walk(prog.utf, v.whole, v.s, b, e, c.pos, opts);
            lemma_refu_walk(true, v.whole, v.s, b, e, c.pos, opts);
        }
    }
}

/// A backreference's step in the state model: on after it where
/// [`ref_next_c`] goes on, backtracking where it fails.
pub(crate) proof fn lemma_run_c_ref<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, k: nat)
    requires
        0 <= c.pc < prog.insts@.len(),
        ref_next_c(prog, v, c, prog.insts@[c.pc]) is Some,
    ensures
        vm_run_c(prog, v, c, stack, 0) is None,
        vm_run_c(prog, v, c, stack, k + 1) == match ref_next_c(prog, v, c, prog.insts@[c.pc]) {
            Some(Some(e)) => vm_run_c(prog, v, moved(c, c.pc + 1, e), stack, k),
            _ => vm_back_c(prog, v, stack, k),
        },
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
}

// ---- The unnamed backtracking verbs (VS-verbs, #1395) ----

/// An unnamed backtracking verb, or one of the compiler's `(*THEN)`
/// markers (VS-verbs): what a verb's choice point ([`ChoiceC::Verb`])
/// does when backtracking reaches it, as `verbs::role` names it, or
/// (VS-mark-b) a `(*MARK:NAME)`.
#[allow(dead_code)]
pub(crate) ghost enum VerbKind {
    Commit,
    Prune,
    Skip,
    Then,
    Branch,
    GroupEnd,
    /// `(*MARK:NAME)` (VS-mark-b): backtracking onto it goes on below it.
    /// [`verb_kind`] never gives it; [`verb_kind_m`] does.
    Mark,
}

/// The unnamed verb at `pc` (VS-verbs): `(*COMMIT)`, `(*PRUNE)`,
/// `(*SKIP)`, `(*THEN)`, or a `ThenBranch` or `ThenGroupEnd` marker, with
/// no name. `None` for anything else: a named verb sets a mark, which the
/// state model has none of, and `(*ACCEPT)` and `(*MARK)` are not here.
pub(crate) open spec fn verb_kind<U>(prog: Program<U>, pc: int) -> Option<VerbKind> {
    if 0 <= pc < prog.insts@.len() {
        match prog.insts@[pc] {
            Inst::Verb { verb, name } => if name is Some {
                None
            } else {
                match verb {
                    Verb::Commit => Some(VerbKind::Commit),
                    Verb::Prune => Some(VerbKind::Prune),
                    Verb::Skip => Some(VerbKind::Skip),
                    Verb::Then => Some(VerbKind::Then),
                    Verb::ThenBranch => Some(VerbKind::Branch),
                    Verb::ThenGroupEnd => Some(VerbKind::GroupEnd),
                    _ => None,
                }
            },
            _ => None,
        }
    } else {
        None
    }
}

/// `prog` has no verb the state model runs (VS-verbs).
pub(crate) open spec fn no_verb<U>(prog: Program<U>) -> bool {
    forall|k: int| 0 <= k < prog.insts@.len() ==> #[trigger] verb_kind(prog, k) is None
}

/// `stack` holds no verb's choice point (VS-verbs) and no recursion's
/// mark (VS-recurse) and (VS-napl) no closed marker
/// (`spec_napl::is_closed`) and (VS-scs) no restore marker
/// (`spec_scs::is_restore`): the stacks [`vm_run_c`] runs over.
pub(crate) open spec fn no_verb_stack(stack: Seq<ChoiceC>) -> bool {
    forall|i: int|
        0 <= i < stack.len() ==> !(#[trigger] stack[i] is Verb) && !(stack[i] is Rec) && !super::spec_napl::is_closed(
            stack[i],
        ) && !super::spec_scs::is_restore(stack[i])
}

/// How an attempt of the state model with verbs ends (VS-verbs): a match
/// (its start, its end and the slots), no match, or the outcome of a verb
/// backtracked onto with no boundary below it: `(*COMMIT)`, `(*PRUNE)`
/// (also `(*THEN)`) or `(*SKIP)` with the position the next attempt
/// starts at.
#[allow(dead_code)]
pub(crate) ghost enum Ended {
    Match(Found),
    NoMatch,
    Commit,
    Prune,
    Skip(int),
}

/// [`vm_run_c`]'s answer as an [`Ended`] one: the image [`vm_run_cv`]
/// has on a program with no verb, no conditional group ([`no_cond`]) and
/// no counted group's test or empty-iteration check ([`no_count`])
/// ([`lemma_run_cv_c`]).
pub(crate) open spec fn ended(x: Option<Option<Found>>) -> Option<Ended> {
    match x {
        Some(Some(f)) => Some(Ended::Match(f)),
        Some(None) => Some(Ended::NoMatch),
        None => None,
    }
}

/// The outcome of the verb `k` whose choice point snapshotted `x`, when it
/// has no boundary: `(*COMMIT)` commits, `(*SKIP)` skips to where it ran,
/// and `(*PRUNE)` and `(*THEN)` prune.
pub(crate) open spec fn verb_end(k: VerbKind, x: Config) -> Ended {
    match k {
        VerbKind::Commit => Ended::Commit,
        VerbKind::Skip => Ended::Skip(x.pos),
        _ => Ended::Prune,
    }
}

/// The `LookStart` at `s` encloses instruction `pc`, its `LookEnd` left
/// out, as `verbs::encloses` tests.
pub(crate) open spec fn look_encl<U>(prog: Program<U>, s: int, pc: int) -> bool {
    &&& 0 <= s < prog.insts@.len()
    &&& prog.insts@[s] matches Inst::LookStart { end, .. }
    &&& s < pc < end as int
}

/// The boundary of the verb at `pc` (VS-verbs), as `verbs::boundary`
/// scans for it from the top of `stack` down: the topmost lookaround's
/// mark that encloses `pc` ([`look_encl`]) and is negative or (VS-look-cond)
/// an assertion condition's ([`mark_cond`]; `verbs::look_stops` stops at a
/// condition's frame of either sign), or of either sign for `(*THEN)`
/// (`then`); and for `(*THEN)` also the topmost
/// `ThenBranch` choice point that no `ThenGroupEnd` above it closes,
/// `ends` counting the group ends not yet paired. An atomic group's mark
/// is never one. An open recursion is one for every verb (VS-recurse-b):
/// a call's mark ([`calls_c`]) that no return's mark above it pairs with,
/// so the subroutine call fails; below a return's mark the scan goes on
/// inside the recursion it closed ([`verb_boundary_in`]). -1 when there
/// is none.
pub(crate) open spec fn verb_boundary<U>(prog: Program<U>, stack: Seq<ChoiceC>, then: bool, pc: int, ends: nat) -> int
    decreases stack.len(), 1nat,
{
    if stack.len() == 0 {
        -1
    } else {
        let d = stack.drop_last();
        match stack.last() {
            ChoiceC::Mark(y, k) => if k is Look && (then || mark_neg(prog, y, k) || mark_cond(prog, y, k)) && look_encl(prog, y.pc, pc) {
                stack.len() - 1
            } else {
                verb_boundary(prog, d, then, pc, ends)
            },
            ChoiceC::Verb(y) => if then {
                match verb_kind(prog, y.pc) {
                    Some(VerbKind::GroupEnd) => verb_boundary(prog, d, then, pc, ends + 1),
                    Some(VerbKind::Branch) => if ends > 0 {
                        verb_boundary(prog, d, then, pc, (ends - 1) as nat)
                    } else {
                        stack.len() - 1
                    },
                    _ => verb_boundary(prog, d, then, pc, ends),
                }
            } else {
                verb_boundary(prog, d, then, pc, ends)
            },
            ChoiceC::Rec(y) => if calls_c(prog, y) {
                stack.len() - 1
            } else {
                verb_boundary_in(prog, d, then, pc, ends, 1)
            },
            _ => verb_boundary(prog, d, then, pc, ends),
        }
    }
}

/// [`verb_boundary`]'s scan inside `rets` recursions that have returned
/// (VS-recurse-b), as `verbs::boundary` counts its `returns`: a
/// lookaround's mark is passed over, a return's mark opens one more, and
/// the call's mark that pairs with the outermost one ends them, the scan
/// going on below it as [`verb_boundary`]. For `(*THEN)` the
/// `ThenBranch` and `ThenGroupEnd` choice points count as they do
/// outside, as `verbs::boundary` counts them.
pub(crate) open spec fn verb_boundary_in<U>(
    prog: Program<U>,
    stack: Seq<ChoiceC>,
    then: bool,
    pc: int,
    ends: nat,
    rets: nat,
) -> int
    decreases stack.len(), 0nat,
{
    if stack.len() == 0 {
        -1
    } else {
        let d = stack.drop_last();
        match stack.last() {
            ChoiceC::Verb(y) => if then {
                match verb_kind(prog, y.pc) {
                    Some(VerbKind::GroupEnd) => verb_boundary_in(prog, d, then, pc, ends + 1, rets),
                    Some(VerbKind::Branch) => if ends > 0 {
                        verb_boundary_in(prog, d, then, pc, (ends - 1) as nat, rets)
                    } else {
                        stack.len() - 1
                    },
                    _ => verb_boundary_in(prog, d, then, pc, ends, rets),
                }
            } else {
                verb_boundary_in(prog, d, then, pc, ends, rets)
            },
            ChoiceC::Rec(y) => if !calls_c(prog, y) {
                verb_boundary_in(prog, d, then, pc, ends, rets + 1)
            } else if rets <= 1 {
                verb_boundary(prog, d, then, pc, ends)
            } else {
                verb_boundary_in(prog, d, then, pc, ends, (rets - 1) as nat)
            },
            _ => verb_boundary_in(prog, d, then, pc, ends, rets),
        }
    }
}

/// What [`verb_boundary`] finds: -1, or the index of a lookaround's mark
/// enclosing `pc`, negative unless `then`, or with `then` a `ThenBranch`
/// choice point, or a call's mark (VS-recurse-b).
pub(crate) proof fn lemma_verb_boundary<U>(prog: Program<U>, stack: Seq<ChoiceC>, then: bool, pc: int, ends: nat)
    ensures
        -1 <= verb_boundary(prog, stack, then, pc, ends) < stack.len(),
        ({
            let b = verb_boundary(prog, stack, then, pc, ends);
            b >= 0 ==> match stack[b] {
                ChoiceC::Mark(y, k) => k is Look && (then || mark_neg(prog, y, k) || mark_cond(prog, y, k)) && look_encl(
                    prog,
                    y.pc,
                    pc,
                ),
                ChoiceC::Verb(y) => then && verb_kind(prog, y.pc) == Some(VerbKind::Branch),
                ChoiceC::Rec(y) => calls_c(prog, y),
                _ => false,
            }
        }),
    decreases stack.len(), 1nat,
{
    if stack.len() > 0 {
        let d = stack.drop_last();
        assert(stack.last() == stack[stack.len() - 1]);
        lemma_verb_boundary(prog, d, then, pc, ends);
        lemma_verb_boundary(prog, d, then, pc, ends + 1);
        if ends > 0 {
            lemma_verb_boundary(prog, d, then, pc, (ends - 1) as nat);
        }
        lemma_verb_boundary_in(prog, d, then, pc, ends, 1);
        let b = verb_boundary(prog, stack, then, pc, ends);
        if b >= 0 && b < stack.len() - 1 {
            assert(d[b] == stack[b]);
        }
    }
}

/// What [`verb_boundary_in`] finds, as [`lemma_verb_boundary`] says.
pub(crate) proof fn lemma_verb_boundary_in<U>(prog: Program<U>, stack: Seq<ChoiceC>, then: bool, pc: int, ends: nat, rets: nat)
    ensures
        -1 <= verb_boundary_in(prog, stack, then, pc, ends, rets) < stack.len(),
        ({
            let b = verb_boundary_in(prog, stack, then, pc, ends, rets);
            b >= 0 ==> match stack[b] {
                ChoiceC::Mark(y, k) => k is Look && (then || mark_neg(prog, y, k) || mark_cond(prog, y, k)) && look_encl(
                    prog,
                    y.pc,
                    pc,
                ),
                ChoiceC::Verb(y) => then && verb_kind(prog, y.pc) == Some(VerbKind::Branch),
                ChoiceC::Rec(y) => calls_c(prog, y),
                _ => false,
            }
        }),
    decreases stack.len(), 0nat,
{
    if stack.len() > 0 {
        let d = stack.drop_last();
        assert(stack.last() == stack[stack.len() - 1]);
        lemma_verb_boundary_in(prog, d, then, pc, ends, rets);
        lemma_verb_boundary_in(prog, d, then, pc, ends + 1, rets);
        lemma_verb_boundary_in(prog, d, then, pc, ends, rets + 1);
        if ends > 0 {
            lemma_verb_boundary_in(prog, d, then, pc, (ends - 1) as nat, rets);
        }
        if rets > 1 {
            lemma_verb_boundary_in(prog, d, then, pc, ends, (rets - 1) as nat);
        }
        lemma_verb_boundary(prog, d, then, pc, ends);
        let b = verb_boundary_in(prog, stack, then, pc, ends, rets);
        if b >= 0 && b < stack.len() - 1 {
            assert(d[b] == stack[b]);
        }
    }
}

/// The lookaround at `s` stops a verb in the state model (VS-verbs): one
/// it runs as a group ([`look_g_at`]), negative unless `then`, or
/// (BT-look-cond-v, #1599) an assertion condition ([`look_c_at`]) of
/// either sign, as `verbs::look_stops` stops at a condition's frame.
/// Opaque, so that the templates' proofs, which unfold
/// `btscope::vscope`, do not carry the two kinds' tests.
#[verifier::opaque]
pub(crate) open spec fn look_stops_c<U>(prog: Program<U>, s: int, then: bool) -> bool {
    &&& look_gc_at(prog, s)
    &&& prog.insts@[s] matches Inst::LookStart { look, cond_no, .. }
    &&& (then || look.negated || cond_no is Some)
}

/// The innermost lookaround at or below `s` that encloses `pc` and stops
/// a verb there ([`look_stops_c`]): the one with the greatest start, as
/// well-nested bodies hold one another. -1 when there is none.
pub(crate) open spec fn scope_from<U>(prog: Program<U>, pc: int, then: bool, s: int) -> int
    decreases s + 1,
{
    if s < 0 {
        -1
    } else if look_stops_c(prog, s, then) && look_encl(prog, s, pc) {
        s
    } else {
        scope_from(prog, pc, then, s - 1)
    }
}

/// The static scope of the verb at `pc` (VS-verbs): the innermost
/// lookaround that encloses it and stops it, a fixed instruction for each
/// verb, or -1.
pub(crate) open spec fn verb_scope<U>(prog: Program<U>, pc: int, then: bool) -> int {
    scope_from(prog, pc, then, pc - 1)
}

/// What [`scope_from`] finds: -1 and no lookaround at or below `s` that
/// encloses `pc` and stops a verb, or such a lookaround, with none above
/// it up to `s`.
pub(crate) proof fn lemma_scope_from<U>(prog: Program<U>, pc: int, then: bool, s: int)
    ensures
        scope_from(prog, pc, then, s) == -1 || 0 <= scope_from(prog, pc, then, s) <= s,
        scope_from(prog, pc, then, s) >= 0 ==> look_stops_c(prog, scope_from(prog, pc, then, s), then) && look_encl(
            prog,
            scope_from(prog, pc, then, s),
            pc,
        ),
        forall|t: int|
            scope_from(prog, pc, then, s) < t <= s && 0 <= t ==> !(#[trigger] look_stops_c(prog, t, then) && look_encl(prog, t, pc)),
    decreases s + 1,
{
    if s >= 0 {
        lemma_scope_from(prog, pc, then, s - 1);
    }
}

/// The topmost lookaround's mark of `stack` at `s`, or -1.
pub(crate) open spec fn top_at(stack: Seq<ChoiceC>, s: int) -> int
    decreases stack.len(),
{
    if stack.len() == 0 {
        -1
    } else {
        match stack.last() {
            ChoiceC::Mark(y, k) => if k is Look && y.pc == s {
                stack.len() - 1
            } else {
                top_at(stack.drop_last(), s)
            },
            _ => top_at(stack.drop_last(), s),
        }
    }
}

/// The marks of `stack` that stop the verb at `pc` (VS-verbs) were pushed
/// outermost first: the run enters a lookaround's body only past its
/// `LookStart`, and a body holds the bodies inside it.
pub(crate) open spec fn scopes_nested<U>(prog: Program<U>, stack: Seq<ChoiceC>, pc: int, then: bool) -> bool {
    forall|i: int, j: int|
        0 <= i < j < stack.len() && stops_mark(prog, #[trigger] stack[i], pc, then) && stops_mark(prog, #[trigger] stack[j], pc, then)
            ==> snap(stack[i]).pc <= snap(stack[j]).pc
}

/// `ch` is a lookaround's mark whose lookaround encloses `pc` and stops a
/// verb there (VS-verbs).
pub(crate) open spec fn stops_mark<U>(prog: Program<U>, ch: ChoiceC, pc: int, then: bool) -> bool {
    match ch {
        ChoiceC::Mark(y, k) => k is Look && look_stops_c(prog, y.pc, then) && look_encl(prog, y.pc, pc),
        _ => false,
    }
}

/// `ch` is a lookaround's mark at `s`.
pub(crate) open spec fn mark_at(ch: ChoiceC, s: int) -> bool {
    match ch {
        ChoiceC::Mark(y, k) => k is Look && y.pc == s,
        _ => false,
    }
}

/// The boundary of a cutting verb is static (VS-verbs): in a stack whose
/// marks are the program's groups ([`marks_ok`]), the boundary of
/// `(*COMMIT)`, `(*PRUNE)` or `(*SKIP)` at `pc` is none when the verb is
/// inside no negative lookaround and no assertion condition's assertion
/// ([`verb_scope`] -1), and otherwise, with
/// the marks that stop it pushed outermost first and its scope's mark on
/// the stack, the topmost mark at its scope's `LookStart` ([`top_at`]):
/// the one site the native code's scan compares with.
pub(crate) proof fn lemma_static_boundary<U>(prog: Program<U>, stack: Seq<ChoiceC>, pc: int)
    requires
        marks_ok(prog, stack),
        // VS-vlb part 2: a program with a verb has no variable-length
        // lookbehind's mark.
        !super::spec_vlb::vlb_prog(prog),
        no_recurse(prog),
        verb_scope(prog, pc, false) >= 0 ==> scopes_nested(prog, stack, pc, false) && top_at(stack, verb_scope(prog, pc, false)) >= 0,
    ensures
        verb_scope(prog, pc, false) < 0 ==> verb_boundary(prog, stack, false, pc, 0) == -1,
        verb_scope(prog, pc, false) >= 0 ==> verb_boundary(prog, stack, false, pc, 0) == top_at(stack, verb_scope(prog, pc, false)),
    decreases stack.len(),
{
    reveal(look_stops_c);
    let s = verb_scope(prog, pc, false);
    lemma_scope_from(prog, pc, false, pc - 1);
    if stack.len() > 0 {
        let d = stack.drop_last();
        let n = stack.len() - 1;
        assert(stack.last() == stack[n]);
        lemma_marks_ok(prog, stack);
        if s >= 0 {
            assert forall|i: int, j: int|
                0 <= i < j < d.len() && stops_mark(prog, #[trigger] d[i], pc, false) && stops_mark(prog, #[trigger] d[j], pc, false)
                    implies snap(d[i]).pc <= snap(d[j]).pc by {
                assert(d[i] == stack[i] && d[j] == stack[j]);
            }
        }
        match stack.last() {
            ChoiceC::Mark(y, k) => {
                assert(mark_ok(prog, stack[n]));
                if k is Look {
                    // BT-look-cond-v: a condition's mark stops the verb it
                    // encloses, of either sign.
                    lemma_look_g_not_c(prog, y.pc);
                }
                if k is Look && (mark_neg(prog, y, k) || mark_cond(prog, y, k)) && look_encl(prog, y.pc, pc) {
                    // A mark that stops the verb: its scope's, the
                    // innermost.
                    assert(look_stops_c(prog, y.pc, false));
                    assert(stops_mark(prog, stack[n], pc, false));
                    assert(y.pc <= s);
                    if y.pc < s {
                        // Then the scope's mark is below it, against the
                        // order.
                        let t = top_at(stack, s);
                        lemma_top_at(stack, s);
                        assert(mark_at(stack[t], s));
                        assert(t < n);
                        assert(look_stops_c(prog, s, false) && look_encl(prog, s, pc));
                        assert(stops_mark(prog, stack[t], pc, false));
                        assert(snap(stack[t]).pc <= snap(stack[n]).pc);
                        assert(false);
                    }
                } else {
                    if s >= 0 && !(k is Look && y.pc == s) {
                        lemma_top_at(stack, s);
                    }
                    if k is Look && y.pc == s && s >= 0 {
                        assert(look_stops_c(prog, s, false));
                        assert(mark_neg(prog, y, k) || mark_cond(prog, y, k));
                    }
                    lemma_static_boundary(prog, d, pc);
                }
            },
            _ => {
                if let ChoiceC::Rec(x) = stack[n] {
                    // VS-recurse-b: no recursion's mark in a program with
                    // no recursion.
                    assert(mark_ok(prog, stack[n]));
                    assert(recurse_inst(prog.insts@[x.pc]));
                }
                if s >= 0 {
                    lemma_top_at(stack, s);
                }
                lemma_static_boundary(prog, d, pc);
            },
        }
    }
}

/// What [`top_at`] finds: -1, or a lookaround's mark at `s`, with none
/// above it.
pub(crate) proof fn lemma_top_at(stack: Seq<ChoiceC>, s: int)
    ensures
        -1 <= top_at(stack, s) < stack.len(),
        top_at(stack, s) >= 0 ==> mark_at(stack[top_at(stack, s)], s),
        top_at(stack, s) >= 0 && top_at(stack, s) < stack.len() - 1 ==> top_at(stack.drop_last(), s) == top_at(stack, s),
        stack.len() > 0 && top_at(stack, s) < stack.len() - 1 ==> top_at(stack.drop_last(), s) == top_at(stack, s),
    decreases stack.len(),
{
    if stack.len() > 0 {
        let d = stack.drop_last();
        lemma_top_at(d, s);
        let t = top_at(stack, s);
        if t >= 0 && t < stack.len() - 1 {
            assert(d[t] == stack[t]);
        }
    }
}

// ---- The verbs' contexts (VS-verbs-b, #1400) ----

/// A context's opener (VS-verbs-b): the `LookStart` of a [`look_g_at`]
/// lookaround or (BT-look-cond-v, #1599) of a [`look_c_at`] assertion
/// condition, an `AtomicStart` or a `ThenBranch` marker. Each pushes a
/// choice point that stands for its context while the context is open: a
/// lookaround's or an atomic group's mark, or the marker's choice point.
pub(crate) open spec fn ctx_opener<U>(prog: Program<U>, o: int) -> bool {
    ||| look_gc_at(prog, o)
    ||| 0 <= o < prog.insts@.len() && prog.insts@[o] is AtomicStart
    ||| verb_kind(prog, o) == Some(VerbKind::Branch)
}

/// Instruction `k` is in the body of the [`look_g_at`] lookaround or the
/// [`look_c_at`] condition's assertion at `s` ([`look_gc_at`],
/// BT-look-cond-v), its `LookEnd` included.
#[verifier::opaque]
pub(crate) open spec fn in_look_g<U>(prog: Program<U>, s: int, k: int) -> bool {
    &&& look_gc_at(prog, s)
    &&& s < k <= prog.insts@[s]->end as int
}

/// Control stands at `pc` with `o` the innermost open context
/// (VS-verbs-b): `o` is `ctx[pc]`, but at a `ThenGroupEnd`, where it is
/// the `ThenBranch` of the alternative that ran, which the group end
/// closes, the contexts outside it going on past the group end.
pub(crate) open spec fn at_ctx<U>(prog: Program<U>, ctx: Seq<int>, o: int, pc: int) -> bool
    decreases prog.insts@.len() - pc,
{
    if 0 <= pc < prog.insts@.len() && verb_kind(prog, pc) == Some(VerbKind::GroupEnd) {
        0 <= o < ctx.len() && verb_kind(prog, o) == Some(VerbKind::Branch) && at_ctx(prog, ctx, ctx[o], pc + 1)
    } else {
        0 <= pc < ctx.len() && o == ctx[pc]
    }
}

/// The context map `ctx` is right at instruction `k` (VS-verbs-b):
/// `ctx[k]`, the innermost context open at `k`, is an opener before it
/// or -1; the [`look_g_at`] lookarounds whose bodies hold `k` are that
/// context, if it is one, and those whose bodies hold its opener (so a
/// body is entered only through its `LookStart`, and left only through
/// its `LookEnd`); and each way the run goes on from `k` reaches an
/// instruction with the context it then has ([`at_ctx`]):
///
/// - an opener's body starts in its context, and a lookaround's
///   `LookEnd` is in it; past the lookaround, and past an atomic group's
///   `AtomicEnd`, which ends the context it is in, the contexts are the
///   opener's;
/// - every other move keeps the context.
pub(crate) open spec fn ctx_at<U>(prog: Program<U>, ctx: Seq<int>, k: int) -> bool {
    let o = ctx[k];
    &&& -1 <= o < k
    &&& o >= 0 ==> ctx_opener(prog, o)
    &&& ctx_bodies(prog, ctx, k)
    &&& ctx_moves(prog, ctx, k)
}

/// [`ctx_at`]'s bodies rule at `k`: the lookarounds whose bodies hold
/// `k` are its context, if that is one, and those holding its context.
#[verifier::opaque]
pub(crate) open spec fn ctx_bodies<U>(prog: Program<U>, ctx: Seq<int>, k: int) -> bool {
    let o = ctx[k];
    forall|s: int| #[trigger] in_look_g(prog, s, k) <==> (s == o && look_gc_at(prog, s) || o >= 0 && in_look_g(prog, s, o))
}

/// [`ctx_at`]'s rule for the moves from `k`.
#[verifier::opaque]
pub(crate) open spec fn ctx_moves<U>(prog: Program<U>, ctx: Seq<int>, k: int) -> bool {
    let o = ctx[k];
    match prog.insts@[k] {
        Inst::Jump(t) => at_ctx(prog, ctx, o, t as int),
        Inst::Split { first, second } => at_ctx(prog, ctx, o, first as int) && at_ctx(prog, ctx, o, second as int),
        // A condition (BT-cond): its "yes" and "no" branches.
        Inst::Cond { no, .. } => at_ctx(prog, ctx, o, k + 1) && at_ctx(prog, ctx, o, no as int),
        // A counted group's test or an empty-iteration check (BT-count):
        // the next instruction and its exit.
        Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => at_ctx(prog, ctx, o, k + 1) && at_ctx(
            prog,
            ctx,
            o,
            exit as int,
        ),
        Inst::Fail | Inst::Match | Inst::LookEnd => true,
        Inst::RepeatOne { .. } => at_ctx(prog, ctx, o, k + 2),
        Inst::AtomicStart => at_ctx(prog, ctx, k, k + 1),
        Inst::AtomicEnd => 0 <= o && prog.insts@[o] is AtomicStart && at_ctx(prog, ctx, ctx[o], k + 1),
        Inst::LookStart { end, cond_no, .. } => if look_g_at(prog, k) {
            at_ctx(prog, ctx, k, k + 1) && ctx[end as int] == k && at_ctx(prog, ctx, o, end + 1)
        } else if look1_at(prog, k) {
            at_ctx(prog, ctx, o, k + 3)
        } else if look_c_at(prog, k) {
            // An assertion condition (BT-look-cond-v): it opens a context
            // for its assertion, as a lookaround does, whose `LookEnd` is
            // in it; past the `LookEnd` and its "no" branch are in the
            // context outside it.
            at_ctx(prog, ctx, k, k + 1) && ctx[end as int] == k && at_ctx(prog, ctx, o, end + 1) && match cond_no {
                Some(t) => at_ctx(prog, ctx, o, t as int),
                None => true,
            }
        } else {
            true
        },
        Inst::Verb { .. } => match verb_kind(prog, k) {
            Some(VerbKind::Branch) => at_ctx(prog, ctx, k, k + 1),
            Some(VerbKind::GroupEnd) => true,
            Some(_) => at_ctx(prog, ctx, o, k + 1),
            None => true,
        },
        _ => at_ctx(prog, ctx, o, k + 1),
    }
}

/// `ctx` maps each instruction of `prog` to its innermost open context
/// ([`ctx_at`]), and the attempt starts at instruction 0 in none
/// (VS-verbs-b).
pub(crate) open spec fn ctx_ok<U>(prog: Program<U>, ctx: Seq<int>) -> bool {
    &&& ctx.len() == prog.insts@.len()
    &&& prog.insts@.len() > 0 ==> at_ctx(prog, ctx, -1, 0)
    &&& forall|k: int| 0 <= k < prog.insts@.len() ==> #[trigger] ctx_at(prog, ctx, k)
}

/// The attempt's run in the state model with the unnamed verbs (VS-verbs):
/// [`vm_run_c`], and a verb ([`verb_kind`]) pushes its choice point
/// ([`ChoiceC::Verb`]) and goes on, as `verbs::push` does. Its answer is
/// an [`Ended`] one, so that an attempt can also end with a verb's
/// outcome ([`vm_back_cv`]). On a program with no verb, no conditional
/// group ([`no_cond`]) and no counted group's test or empty-iteration
/// check ([`no_count`]) it is [`vm_run_c`]'s answer ([`lemma_run_cv_c`]),
/// so that the clauses over [`vm_run_c`] stand as they are; a `Cond`
/// (VS-cond), a `Repeat` or a `NullCheck` (VS-count) can go on in
/// [`vm_run_cv`] where [`vm_run_c`] refuses it. So can a call (`Recurse`)
/// and a called group's end (`GroupEnd`, VS-recurse), each for its cost
/// in fuel ([`call_cost`], [`ret_cost`]); [`no_recurse`] keeps them out
/// where [`vm_run_c`] is related to it. An unnamed verb inside an open
/// recursion stops at its call's [`ChoiceC::Rec`] mark ([`verb_boundary`],
/// VS-recurse-b), as `verbs::boundary` does: the subroutine call fails.
#[verifier::opaque]
pub(crate) open spec fn vm_run_cv<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    fuel: nat,
) -> Option<Ended>
    decreases fuel, 0nat,
{
    if fuel == 0 || !(0 <= c.pc < prog.insts@.len()) {
        None
    } else {
        let f = (fuel - 1) as nat;
        let inst = prog.insts@[c.pc];
        let pos = c.pos;
        match inst {
            Inst::Jump(t) => vm_run_cv(prog, v, moved(c, t as int, pos), stack, f),
            Inst::Split { first, second } => vm_run_cv(
                prog,
                v,
                moved(c, first as int, pos),
                stack.push(ChoiceC::At(moved(c, second as int, pos))),
                f,
            ),
            Inst::Fail => vm_back_cv(prog, v, stack, f),
            Inst::Match => if match_ok(state_view(v, c), pos) {
                Some(Ended::Match((c.start, pos, c.slots)))
            } else {
                vm_back_cv(prog, v, stack, f)
            },
            Inst::Assert(a) => if anchor_spec(
                a,
                v.s,
                v.whole,
                v.true_end,
                v.notbol,
                v.noteol,
                v.start_offset,
                prog.newline,
                prog.utf,
                pos,
            ) {
                vm_run_cv(prog, v, moved(c, c.pc + 1, pos), stack, f)
            } else {
                vm_back_cv(prog, v, stack, f)
            },
            Inst::WordBoundary { negated } => if boundary_spec(prog.tables, v.s, v.floor, prog.utf, pos, negated) {
                vm_run_cv(prog, v, moved(c, c.pc + 1, pos), stack, f)
            } else {
                vm_back_cv(prog, v, stack, f)
            },
            Inst::UcpWordBoundary { negated } => if ucp_boundary_spec(v.s, v.floor, prog.utf, pos, negated) {
                vm_run_cv(prog, v, moved(c, c.pc + 1, pos), stack, f)
            } else {
                vm_back_cv(prog, v, stack, f)
            },
            Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } | Inst::BackrefCaseless { .. } => match ref_next_c(prog, v, c, inst) {
                Some(Some(e)) => vm_run_cv(prog, v, moved(c, c.pc + 1, e), stack, f),
                Some(None) => vm_back_cv(prog, v, stack, f),
                None => None,
            },
            // A condition on the capture state (VS-cond) or a recursion
            // condition (VS-cond-R): into its "yes" or "no" branch, at the
            // same place.
            Inst::Cond { .. } => match cond_next_r(prog, c, stack, inst) {
                Some(t) => vm_run_cv(prog, v, moved(c, t, pos), stack, f),
                None => None,
            },
            // A counted group's test or an empty-iteration check
            // (VS-count): on at the target, its choice point pushed.
            Inst::Repeat { .. } | Inst::NullCheck { .. } => match count_next_c(c, inst) {
                Some((t, x)) => vm_run_cv(prog, v, moved(c, t, pos), count_stack(stack, x), f),
                None => None,
            },
            // A call (VS-recurse): its mark pushed, on into the group at
            // the same place with the same state, for its cost in fuel.
            Inst::Recurse { group, target, .. } => if fuel >= call_cost(c, group) {
                vm_run_cv(
                    prog,
                    v,
                    moved(c, target as int, pos),
                    stack.push(ChoiceC::Rec(c)),
                    (fuel - call_cost(c, group)) as nat,
                )
            } else {
                None
            },
            // A called group's end (VS-recurse): a return from the
            // innermost recursion if it is into the group, its mark
            // pushed, for its cost in fuel; otherwise on past it.
            Inst::GroupEnd { group } => match ret_step(prog, stack, group) {
                Some(Some((x, list))) => if fuel >= ret_cost(c, list) {
                    vm_run_cv(
                        prog,
                        v,
                        ret_config(x, c, list),
                        stack.push(ChoiceC::Rec(c)),
                        (fuel - ret_cost(c, list)) as nat,
                    )
                } else {
                    None
                },
                Some(None) => vm_run_cv(prog, v, moved(c, c.pc + 1, pos), stack, f),
                None => None,
            },
            // A script run's check (VS-sr): on past it where the run from
            // its register passes, backtracking into the body where not,
            // for its cost in fuel (VS-sr-b: a match call for each unit
            // the check may read).
            Inst::ScriptRun { reg } => if fuel >= sr_cost(c, reg) {
                match sr_next(prog, v, c, reg) {
                    Some(ok) => if ok {
                        vm_run_cv(prog, v, moved(c, c.pc + 1, pos), stack, (fuel - sr_cost(c, reg)) as nat)
                    } else {
                        vm_back_cv(prog, v, stack, (fuel - sr_cost(c, reg)) as nat)
                    },
                    None => None,
                }
            } else {
                None
            },
            // `\X` (VS-X): on past it at the end of the cluster that
            // starts at the position, backtracking where none does.
            Inst::ExtGrapheme => match xg_next(prog, v, pos) {
                Some(e) => vm_run_cv(prog, v, moved(c, c.pc + 1, e), stack, f),
                None => vm_back_cv(prog, v, stack, f),
            },
            // `\R` (VS-R): on past it where the newline that starts at
            // the position ends, backtracking where none does.
            Inst::AnyNewline => match nl_next(prog, v, pos) {
                Some(e) => vm_run_cv(prog, v, moved(c, c.pc + 1, e), stack, f),
                None => vm_back_cv(prog, v, stack, f),
            },
            // A callout point (VS-callout): with no callout function, on
            // at the same position with the state kept, for a step's fuel.
            Inst::Callout(_) => vm_run_cv(prog, v, moved(c, c.pc + 1, pos), stack, f),
            // The native view's `LiteralAlt` (BT-wide), as in [`vm_run_c`].
            Inst::LiteralAlt { first, count } => match super::spec_lalt::lalt_spec(prog.literals@, v.s, pos, first, count) {
                Some(e) => vm_run_cv(prog, v, moved(c, c.pc + 1, e), stack, f),
                None => vm_back_cv(prog, v, stack, f),
            },
            // The native view's mode-free `.` (VS-wany), as in [`vm_run_c`].
            Inst::AnyWide { nl } => match wany_spec(prog, v.s, pos, nl) {
                Some(e) => vm_run_cv(prog, v, moved(c, c.pc + 1, e), stack, f),
                None => vm_back_cv(prog, v, stack, f),
            },
            // The native view's mode-free `\R` (VS-nlw): as `\R` in UTF mode.
            Inst::NlWide => match nlw_next(prog, v, pos) {
                Some(e) => vm_run_cv(prog, v, moved(c, c.pc + 1, e), stack, f),
                None => vm_back_cv(prog, v, stack, f),
            },
            // A repeat (VS3), a repeated `\X` with the window's floor
            // (GB1 item 6, #1356), a repeated `\R` (JIT-NL1, #1783).
            Inst::RepeatOne { min, max, mode } => vm_rep_cv(
                prog,
                v,
                c,
                if super::xrep::xg_rep(prog, c.pc) {
                    super::xrep::xrep_start(prog, v.s, v.floor, c.pc, pos, min, max, mode)
                } else if super::nlrep::nl_rep(prog, c.pc) {
                    super::nlrep::nrep_start(prog, v.s, c.pc, pos, min, max, mode)
                } else {
                    rep_start(prog, v.s, c.pc, pos, min, max, mode)
                },
                stack,
                f,
            ),
            _ => if local_item(inst) {
                match local_item_spec(prog, v.s, pos, inst) {
                    Some(e) => vm_run_cv(prog, v, moved(c, c.pc + 1, e), stack, f),
                    None => vm_back_cv(prog, v, stack, f),
                }
            } else if state_inst(inst) {
                match state_step(inst, c) {
                    Some(n) => vm_run_cv(prog, v, n, stack, f),
                    None => None,
                }
            } else if look1_at(prog, c.pc) {
                if look1_holds(prog, v, c.pc, pos) {
                    vm_run_cv(prog, v, moved(c, c.pc + 3, pos), stack, f)
                } else {
                    vm_back_cv(prog, v, stack, f)
                }
            } else if verb_kind(prog, c.pc) is Some {
                // A verb (VS-verbs): its choice point pushed, on past it.
                vm_run_cv(prog, v, moved(c, c.pc + 1, pos), stack.push(ChoiceC::Verb(c)), f)
            } else if accept_at(prog, c.pc) {
                // `(*ACCEPT)` (VS-accept): the end of the attempt, or on
                // past the lookaround or recursion it ends.
                match accept_end(prog, v, c, stack) {
                    Some(e) => Some(e),
                    None => match accept_step(prog, v, c, stack) {
                        GroupNext::Go(n, st) => vm_run_cv(prog, v, n, st, f),
                        GroupNext::Back(st) => vm_back_cv(prog, v, st, f),
                        GroupNext::Stuck => None,
                    },
                }
            } else {
                match group_step(prog, v, c, stack) {
                    GroupNext::Go(n, st) => vm_run_cv(prog, v, n, st, f),
                    GroupNext::Back(st) => vm_back_cv(prog, v, st, f),
                    // An assertion condition (VS-look-cond).
                    GroupNext::Stuck => match cond_step(prog, v, c, stack) {
                        GroupNext::Go(n, st) => vm_run_cv(prog, v, n, st, f),
                        GroupNext::Back(st) => vm_back_cv(prog, v, st, f),
                        // A non-atomic lookaround (VS-napl), for its cost
                        // in fuel.
                        GroupNext::Stuck => if fuel >= super::spec_napl::napl_cost(prog, c) {
                            match super::spec_napl::napl_step(prog, v, c, stack) {
                                GroupNext::Go(n, st) => vm_run_cv(
                                    prog,
                                    v,
                                    n,
                                    st,
                                    (fuel - super::spec_napl::napl_cost(prog, c)) as nat,
                                ),
                                GroupNext::Back(st) => vm_back_cv(
                                    prog,
                                    v,
                                    st,
                                    (fuel - super::spec_napl::napl_cost(prog, c)) as nat,
                                ),
                                // A scan_substring (VS-scs), for its cost in
                                // fuel, over the view it leaves in force,
                                // where no variable-length lookbehind steps.
                                GroupNext::Stuck => if super::spec_vlb::vlb_step(prog, v, c, stack) is Stuck {
                                    if fuel >= super::spec_scs::scs_cost(prog, c) {
                                        match super::spec_scs::scs_step(prog, v, c, stack) {
                                            super::spec_scs::ScsNext::Go(w, n, st) => vm_run_cv(
                                                prog,
                                                w,
                                                n,
                                                st,
                                                (fuel - super::spec_scs::scs_cost(prog, c)) as nat,
                                            ),
                                            super::spec_scs::ScsNext::Back(st) => vm_back_cv(
                                                prog,
                                                v,
                                                st,
                                                (fuel - super::spec_scs::scs_cost(prog, c)) as nat,
                                            ),
                                            super::spec_scs::ScsNext::Stuck => None,
                                        }
                                    } else {
                                        None
                                    }
                                // A variable-length lookbehind (VS-vlb), for
                                // its cost in fuel.
                                } else if fuel >= super::spec_vlb::vlb_cost(prog, c, stack) {
                                    match super::spec_vlb::vlb_step(prog, v, c, stack) {
                                        GroupNext::Go(n, st) => vm_run_cv(prog, v, n, st, (fuel - super::spec_vlb::vlb_cost(prog, c, stack)) as nat),
                                        GroupNext::Back(st) => vm_back_cv(prog, v, st, (fuel - super::spec_vlb::vlb_cost(prog, c, stack)) as nat),
                                        GroupNext::Stuck => None,
                                    }
                                } else {
                                    None
                                },
                            }
                        } else {
                            None
                        },
                    },
                }
            },
        }
    }
}

/// Backtracking in [`vm_run_cv`]: [`vm_back_c`], and onto a verb's choice
/// point (VS-verbs), a step of its own, as `verbs::backtrack` does:
///
/// - a `ThenBranch` or `ThenGroupEnd` marker backtracks on below it;
/// - `(*COMMIT)`, `(*PRUNE)`, `(*SKIP)` and `(*THEN)` find their boundary
///   below it ([`verb_boundary`]). With one, the stack is cut to it, and
///   backtracking goes on onto it, so its owner decides what a failed
///   body means there; with none, the attempt ends with the verb's
///   outcome ([`verb_end`]).
#[verifier::opaque]
pub(crate) open spec fn vm_back_cv<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, stack: Seq<ChoiceC>, fuel: nat) -> Option<
    Ended,
>
    decreases fuel, 1nat,
{
    if stack.len() == 0 {
        Some(Ended::NoMatch)
    } else {
        match stack.last() {
            ChoiceC::At(x) => vm_run_cv(prog, v, x, stack.drop_last(), fuel),
            ChoiceC::Rep(x, aux) => if fuel == 0 {
                None
            } else if super::spec_vlb::retry_x(prog, x) {
                // A variable-length lookbehind's retry (VS-vlb).
                match super::spec_vlb::retry_step(prog, v, x, aux, stack.drop_last()) {
                    GroupNext::Go(n, st) => vm_run_cv(prog, v, n, st, (fuel - 1) as nat),
                    GroupNext::Back(st) => vm_back_cv(prog, v, st, (fuel - 1) as nat),
                    GroupNext::Stuck => None,
                }
            } else {
                vm_rep_cv(
                    prog,
                    v,
                    x,
                    if super::xrep::xg_rep(prog, x.pc) {
                        super::xrep::xrep_back(prog, v.s, v.floor, x.pc, x.pos, aux)
                    } else if super::nlrep::nl_rep(prog, x.pc) {
                        super::nlrep::nrep_back(prog, v.s, x.pc, x.pos, aux)
                    } else {
                        rep_back(prog, v.s, x.pc, x.pos, aux)
                    },
                    stack.drop_last(),
                    (fuel - 1) as nat,
                )
            },
            ChoiceC::Mark(x, k) => if mark_neg(prog, x, k) {
                vm_run_cv(prog, v, moved(x, prog.insts@[x.pc]->end as int + 1, x.pos), stack.drop_last(), fuel)
            } else if mark_cond(prog, x, k) {
                // A positive assertion condition's body failed
                // (VS-look-cond): on to its "no" branch from the mark.
                vm_run_cv(prog, v, moved(x, cond_target(prog, x.pc, false), x.pos), stack.drop_last(), fuel)
            } else if fuel == 0 {
                None
            } else {
                // VS-scs: a restore marker puts its view back.
                vm_back_cv(prog, super::spec_scs::back_view(v, stack.last()), stack.drop_last(), (fuel - 1) as nat)
            },
            ChoiceC::Verb(x) => if fuel == 0 {
                None
            } else {
                match verb_kind(prog, x.pc) {
                    Some(k) => if k is Branch || k is GroupEnd {
                        vm_back_cv(prog, v, stack.drop_last(), (fuel - 1) as nat)
                    } else {
                        let b = verb_boundary(prog, stack.drop_last(), k is Then, x.pc, 0);
                        if b < 0 {
                            Some(verb_end(k, x))
                        } else {
                            vm_back_cv(prog, v, stack.subrange(0, b + 1), (fuel - 1) as nat)
                        }
                    },
                    None => None,
                }
            },
            // A recursion's mark (VS-recurse): dropped, as `recurse::backtrack`
            // goes on past a recursion's frame.
            ChoiceC::Rec(_) => if fuel == 0 {
                None
            } else {
                vm_back_cv(prog, v, stack.drop_last(), (fuel - 1) as nat)
            },
        }
    }
}

/// [`vm_run_cv`] after the `RepeatOne` at `c.pc` answered `r`, as
/// [`vm_rep_c`].
#[verifier::opaque]
pub(crate) open spec fn vm_rep_cv<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    r: RepNext,
    stack: Seq<ChoiceC>,
    fuel: nat,
) -> Option<Ended>
    decreases fuel, 2nat,
{
    match r {
        RepNext::Go(e, ch) => vm_run_cv(prog, v, moved(c, c.pc + 2, e), push_lift(stack, ch, c), fuel),
        RepNext::Fail => vm_back_cv(prog, v, stack, fuel),
        RepNext::Stuck => None,
    }
}

/// [`vm_run_cv`] is monotone in its fuel, as [`vm_run_c`] is
/// ([`lemma_run_c_fuel`]): a run that ended within fuel `n` ends with the
/// same answer at any `m >= n`.
pub(crate) proof fn lemma_run_cv_fuel<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    n: nat,
    m: nat,
)
    requires
        n <= m,
        vm_run_cv(prog, v, c, stack, n) is Some,
    ensures
        vm_run_cv(prog, v, c, stack, m) == vm_run_cv(prog, v, c, stack, n),
    decreases n, 0nat,
{
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
    if n == 0 || !(0 <= c.pc < prog.insts@.len()) {
    } else {
        let f = (n - 1) as nat;
        let g = (m - 1) as nat;
        let inst = prog.insts@[c.pc];
        let pos = c.pos;
        match inst {
            Inst::Jump(t) => {
                lemma_run_cv_fuel(prog, v, moved(c, t as int, pos), stack, f, g);
            },
            Inst::Cond { .. } => {
                if let Some(t) = cond_next_r(prog, c, stack, inst) {
                    lemma_run_cv_fuel(prog, v, moved(c, t, pos), stack, f, g);
                }
            },
            Inst::Repeat { .. } | Inst::NullCheck { .. } => {
                if let Some((t, x)) = count_next_c(c, inst) {
                    lemma_run_cv_fuel(prog, v, moved(c, t, pos), count_stack(stack, x), f, g);
                }
            },
            Inst::Recurse { group, target, .. } => {
                let k = call_cost(c, group);
                if n >= k {
                    let st = stack.push(ChoiceC::Rec(c));
                    lemma_run_cv_fuel(prog, v, moved(c, target as int, pos), st, (n - k) as nat, (m - k) as nat);
                }
            },
            Inst::GroupEnd { group } => {
                match ret_step(prog, stack, group) {
                    Some(Some((x, list))) => {
                        let k = ret_cost(c, list);
                        if n >= k {
                            let st = stack.push(ChoiceC::Rec(c));
                            lemma_run_cv_fuel(prog, v, ret_config(x, c, list), st, (n - k) as nat, (m - k) as nat);
                        }
                    },
                    Some(None) => {
                        lemma_run_cv_fuel(prog, v, moved(c, c.pc + 1, pos), stack, f, g);
                    },
                    None => {},
                }
            },
            Inst::ScriptRun { reg } => {
                let k = sr_cost(c, reg);
                if n >= k {
                    if let Some(ok) = sr_next(prog, v, c, reg) {
                        if ok {
                            lemma_run_cv_fuel(prog, v, moved(c, c.pc + 1, pos), stack, (n - k) as nat, (m - k) as nat);
                        } else {
                            lemma_back_cv_fuel(prog, v, stack, (n - k) as nat, (m - k) as nat);
                        }
                    }
                }
            },
            Inst::ExtGrapheme => {
                match xg_next(prog, v, pos) {
                    Some(e) => {
                        lemma_run_cv_fuel(prog, v, moved(c, c.pc + 1, e), stack, f, g);
                    },
                    None => {
                        lemma_back_cv_fuel(prog, v, stack, f, g);
                    },
                }
            },
            // VS-callout: on at the same position.
            Inst::Callout(_) => {
                lemma_run_cv_fuel(prog, v, moved(c, c.pc + 1, pos), stack, f, g);
            },
            Inst::AnyNewline => {
                match nl_next(prog, v, pos) {
                    Some(e) => {
                        lemma_run_cv_fuel(prog, v, moved(c, c.pc + 1, e), stack, f, g);
                    },
                    None => {
                        lemma_back_cv_fuel(prog, v, stack, f, g);
                    },
                }
            },
            // BT-wide.
            Inst::LiteralAlt { first, count } => match super::spec_lalt::lalt_spec(prog.literals@, v.s, pos, first, count) {
                Some(e) => lemma_run_cv_fuel(prog, v, moved(c, c.pc + 1, e), stack, f, g),
                None => lemma_back_cv_fuel(prog, v, stack, f, g),
            },
            // VS-wany.
            Inst::AnyWide { nl } => match wany_spec(prog, v.s, pos, nl) {
                Some(e) => lemma_run_cv_fuel(prog, v, moved(c, c.pc + 1, e), stack, f, g),
                None => lemma_back_cv_fuel(prog, v, stack, f, g),
            },
            // VS-nlw.
            Inst::NlWide => match nlw_next(prog, v, pos) {
                Some(e) => lemma_run_cv_fuel(prog, v, moved(c, c.pc + 1, e), stack, f, g),
                None => lemma_back_cv_fuel(prog, v, stack, f, g),
            },
            Inst::Split { first, second } => {
                lemma_run_cv_fuel(prog, v, moved(c, first as int, pos), stack.push(ChoiceC::At(moved(c, second as int, pos))), f, g);
            },
            Inst::Fail => {
                lemma_back_cv_fuel(prog, v, stack, f, g);
            },
            Inst::Match => {
                if !match_ok(state_view(v, c), pos) {
                    lemma_back_cv_fuel(prog, v, stack, f, g);
                }
            },
            Inst::Assert(a) => {
                if anchor_spec(
                    a,
                    v.s,
                    v.whole,
                    v.true_end,
                    v.notbol,
                    v.noteol,
                    v.start_offset,
                    prog.newline,
                    prog.utf,
                    pos,
                ) {
                    lemma_run_cv_fuel(prog, v, moved(c, c.pc + 1, pos), stack, f, g);
                } else {
                    lemma_back_cv_fuel(prog, v, stack, f, g);
                }
            },
            Inst::WordBoundary { negated } => {
                if boundary_spec(prog.tables, v.s, v.floor, prog.utf, pos, negated) {
                    lemma_run_cv_fuel(prog, v, moved(c, c.pc + 1, pos), stack, f, g);
                } else {
                    lemma_back_cv_fuel(prog, v, stack, f, g);
                }
            },
            Inst::UcpWordBoundary { negated } => {
                if ucp_boundary_spec(v.s, v.floor, prog.utf, pos, negated) {
                    lemma_run_cv_fuel(prog, v, moved(c, c.pc + 1, pos), stack, f, g);
                } else {
                    lemma_back_cv_fuel(prog, v, stack, f, g);
                }
            },
            Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } | Inst::BackrefCaseless { .. } => {
                match ref_next_c(prog, v, c, inst) {
                    Some(Some(e)) => {
                        lemma_run_cv_fuel(prog, v, moved(c, c.pc + 1, e), stack, f, g);
                    },
                    Some(None) => {
                        lemma_back_cv_fuel(prog, v, stack, f, g);
                    },
                    None => {},
                }
            },
            Inst::RepeatOne { min, max, mode } => {
                if super::nlrep::nl_rep(prog, c.pc) {
                    lemma_rep_cv_fuel(prog, v, c, super::nlrep::nrep_start(prog, v.s, c.pc, pos, min, max, mode), stack, f, g);
                } else {
                    lemma_rep_cv_fuel(prog, v, c, super::xrep::xrep_start(prog, v.s, v.floor, c.pc, pos, min, max, mode), stack, f, g);
                }
            },
            _ => {
                if local_item(inst) {
                    match local_item_spec(prog, v.s, pos, inst) {
                        Some(e) => {
                            lemma_run_cv_fuel(prog, v, moved(c, c.pc + 1, e), stack, f, g);
                        },
                        None => {
                            lemma_back_cv_fuel(prog, v, stack, f, g);
                        },
                    }
                } else if state_inst(inst) {
                    if let Some(x) = state_step(inst, c) {
                        lemma_run_cv_fuel(prog, v, x, stack, f, g);
                    }
                } else if look1_at(prog, c.pc) {
                    if look1_holds(prog, v, c.pc, pos) {
                        lemma_run_cv_fuel(prog, v, moved(c, c.pc + 3, pos), stack, f, g);
                    } else {
                        lemma_back_cv_fuel(prog, v, stack, f, g);
                    }
                } else if verb_kind(prog, c.pc) is Some {
                    lemma_run_cv_fuel(prog, v, moved(c, c.pc + 1, pos), stack.push(ChoiceC::Verb(c)), f, g);
                } else if accept_at(prog, c.pc) {
                    if accept_end(prog, v, c, stack) is None {
                        match accept_step(prog, v, c, stack) {
                            GroupNext::Go(x, st) => {
                                lemma_run_cv_fuel(prog, v, x, st, f, g);
                            },
                            GroupNext::Back(st) => {
                                lemma_back_cv_fuel(prog, v, st, f, g);
                            },
                            GroupNext::Stuck => {},
                        }
                    }
                } else {
                    let gs = match group_step(prog, v, c, stack) {
                        GroupNext::Stuck => cond_step(prog, v, c, stack),
                        s => s,
                    };
                    match gs {
                        GroupNext::Go(x, st) => {
                            lemma_run_cv_fuel(prog, v, x, st, f, g);
                        },
                        GroupNext::Back(st) => {
                            lemma_back_cv_fuel(prog, v, st, f, g);
                        },
                        // VS-napl: a non-atomic lookaround's step, for its
                        // cost.
                        GroupNext::Stuck => {
                            let k = super::spec_napl::napl_cost(prog, c);
                            if n >= k {
                                match super::spec_napl::napl_step(prog, v, c, stack) {
                                    GroupNext::Go(x, st) => {
                                        lemma_run_cv_fuel(prog, v, x, st, (n - k) as nat, (m - k) as nat);
                                    },
                                    GroupNext::Back(st) => {
                                        lemma_back_cv_fuel(prog, v, st, (n - k) as nat, (m - k) as nat);
                                    },
                                    // VS-scs: a scan_substring's step, for its
                                    // cost, over the view it leaves; VS-vlb: a
                                    // variable-length lookbehind's.
                                    GroupNext::Stuck => {
                                        if super::spec_vlb::vlb_step(prog, v, c, stack) is Stuck {
                                            let q = super::spec_scs::scs_cost(prog, c);
                                            if n >= q {
                                                match super::spec_scs::scs_step(prog, v, c, stack) {
                                                    super::spec_scs::ScsNext::Go(w, x, st) => {
                                                        lemma_run_cv_fuel(prog, w, x, st, (n - q) as nat, (m - q) as nat);
                                                    },
                                                    super::spec_scs::ScsNext::Back(st) => {
                                                        lemma_back_cv_fuel(prog, v, st, (n - q) as nat, (m - q) as nat);
                                                    },
                                                    super::spec_scs::ScsNext::Stuck => {},
                                                }
                                            }
                                        } else {
                                            let k = super::spec_vlb::vlb_cost(prog, c, stack);
                                            if n >= k {
                                                match super::spec_vlb::vlb_step(prog, v, c, stack) {
                                                    GroupNext::Go(x, st) => {
                                                        lemma_run_cv_fuel(prog, v, x, st, (n - k) as nat, (m - k) as nat);
                                                    },
                                                    GroupNext::Back(st) => {
                                                        lemma_back_cv_fuel(prog, v, st, (n - k) as nat, (m - k) as nat);
                                                    },
                                                    GroupNext::Stuck => {},
                                                }
                                            }
                                        }
                                    },
                                }
                            }
                        },
                    }
                }
            },
        }
    }
}

/// [`lemma_run_cv_fuel`] for backtracking.
pub(crate) proof fn lemma_back_cv_fuel<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, stack: Seq<ChoiceC>, n: nat, m: nat)
    requires
        n <= m,
        vm_back_cv(prog, v, stack, n) is Some,
    ensures
        vm_back_cv(prog, v, stack, m) == vm_back_cv(prog, v, stack, n),
    decreases n, 1nat,
{
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
    if stack.len() > 0 {
        match stack.last() {
            ChoiceC::At(x) => {
                lemma_run_cv_fuel(prog, v, x, stack.drop_last(), n, m);
            },
            ChoiceC::Rep(x, aux) => {
                if n > 0 && super::spec_vlb::retry_x(prog, x) {
                    // VS-vlb: a retry.
                    match super::spec_vlb::retry_step(prog, v, x, aux, stack.drop_last()) {
                        GroupNext::Go(y, st) => {
                            lemma_run_cv_fuel(prog, v, y, st, (n - 1) as nat, (m - 1) as nat);
                        },
                        GroupNext::Back(st) => {
                            lemma_back_cv_fuel(prog, v, st, (n - 1) as nat, (m - 1) as nat);
                        },
                        GroupNext::Stuck => {},
                    }
                } else if n > 0 {
                    lemma_rep_cv_fuel(
                        prog,
                        v,
                        x,
                        if super::nlrep::nl_rep(prog, x.pc) {
                            super::nlrep::nrep_back(prog, v.s, x.pc, x.pos, aux)
                        } else {
                            super::xrep::xrep_back(prog, v.s, v.floor, x.pc, x.pos, aux)
                        },
                        stack.drop_last(),
                        (n - 1) as nat,
                        (m - 1) as nat,
                    );
                }
            },
            ChoiceC::Mark(x, k) => {
                if mark_neg(prog, x, k) {
                    lemma_run_cv_fuel(prog, v, moved(x, prog.insts@[x.pc]->end as int + 1, x.pos), stack.drop_last(), n, m);
                } else if mark_cond(prog, x, k) {
                    lemma_run_cv_fuel(prog, v, moved(x, cond_target(prog, x.pc, false), x.pos), stack.drop_last(), n, m);
                } else if n > 0 {
                    lemma_back_cv_fuel(prog, super::spec_scs::back_view(v, stack.last()), stack.drop_last(), (n - 1) as nat, (m - 1) as nat);
                }
            },
            ChoiceC::Verb(x) => {
                if n > 0 {
                    if let Some(k) = verb_kind(prog, x.pc) {
                        if k is Branch || k is GroupEnd {
                            lemma_back_cv_fuel(prog, v, stack.drop_last(), (n - 1) as nat, (m - 1) as nat);
                        } else {
                            let b = verb_boundary(prog, stack.drop_last(), k is Then, x.pc, 0);
                            if b >= 0 {
                                lemma_back_cv_fuel(prog, v, stack.subrange(0, b + 1), (n - 1) as nat, (m - 1) as nat);
                            }
                        }
                    }
                }
            },
            ChoiceC::Rec(_) => {
                if n > 0 {
                    lemma_back_cv_fuel(prog, v, stack.drop_last(), (n - 1) as nat, (m - 1) as nat);
                }
            },
        }
    }
}

/// [`lemma_run_cv_fuel`] for a `RepeatOne`'s answer.
pub(crate) proof fn lemma_rep_cv_fuel<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    rn: RepNext,
    stack: Seq<ChoiceC>,
    n: nat,
    m: nat,
)
    requires
        n <= m,
        vm_rep_cv(prog, v, c, rn, stack, n) is Some,
    ensures
        vm_rep_cv(prog, v, c, rn, stack, m) == vm_rep_cv(prog, v, c, rn, stack, n),
    decreases n, 2nat,
{
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
    match rn {
        RepNext::Go(e, ch) => {
            lemma_run_cv_fuel(prog, v, moved(c, c.pc + 2, e), push_lift(stack, ch, c), n, m);
        },
        RepNext::Fail => {
            lemma_back_cv_fuel(prog, v, stack, n, m);
        },
        RepNext::Stuck => {},
    }
}

// ---- Marks in the run (VS-mark-b, #1827) ----

/// The marks an answer of the run with marks carries (VS-mark-b): the
/// match's mark, the config's [`Config::mark`] where the answer is a match
/// (0 for any other answer), and the last mark any mark-setting verb set,
/// which backtracking never undoes (the VM's `MatchState::nomatch_mark`,
/// design-verbs 2.1), encoded as [`enc`] does.
#[allow(dead_code)]
pub(crate) ghost struct MarkPair {
    pub(crate) mark: int,
    pub(crate) last: int,
}

/// The name of the mark-setting verb at `pc` (VS-mark-b): `(*MARK:NAME)`
/// or a named `(*COMMIT)`, `(*PRUNE)` or `(*THEN)`, with its index into
/// the program's verb names. `None` for any other instruction, a named
/// `(*SKIP)` among them, which sets no mark (design-verbs 2.2) and whose
/// search is VS-skipname's.
pub(crate) open spec fn mark_name<U>(prog: Program<U>, pc: int) -> Option<u32> {
    if 0 <= pc < prog.insts@.len() {
        match prog.insts@[pc] {
            Inst::Verb { verb, name } => match name {
                Some(n) => match verb {
                    Verb::Mark | Verb::Commit | Verb::Prune | Verb::Then => Some(n),
                    _ => None,
                },
                None => None,
            },
            _ => None,
        }
    } else {
        None
    }
}

/// The instruction at `pc` writes the last mark (VS-mark-b, part 2c): a
/// named `(*MARK)`, `(*COMMIT)`, `(*PRUNE)`, `(*THEN)` or `(*ACCEPT)`, as
/// `verbs::step` calls `verbs::set_mark` for it: [`mark_name`]'s verbs and
/// a named `(*ACCEPT)`. Opaque, so that the machine's frame conditions
/// that carry it (`exec::Machine::kept_core`) do not unfold the program.
#[verifier::opaque]
pub(crate) open spec fn sets_mark<U>(prog: Program<U>, pc: int) -> bool {
    0 <= pc < prog.insts@.len() && match prog.insts@[pc] {
        Inst::Verb { verb, name } => name is Some && (verb == Verb::Mark || verb == Verb::Commit || verb == Verb::Prune
            || verb == Verb::Then || verb == Verb::Accept),
        _ => false,
    }
}

/// What [`sets_mark`] says (VS-mark-b, part 2c): a mark-setting verb
/// ([`mark_name`]) or a named `(*ACCEPT)`.
pub(crate) proof fn lemma_sets_mark<U>(prog: Program<U>, pc: int)
    ensures
        sets_mark(prog, pc) == (mark_name(prog, pc) is Some || (0 <= pc < prog.insts@.len()
            && prog.insts@[pc] matches Inst::Verb { verb: Verb::Accept, name: Some(_) })),
{
    reveal(sets_mark);
}

/// The verb kind the run with marks gives the verb at `pc` (VS-mark-b):
/// [`verb_kind`]'s for an unnamed verb, [`VerbKind::Mark`] for
/// `(*MARK:NAME)`, and the unnamed kind for a named `(*COMMIT)`,
/// `(*PRUNE)` or `(*THEN)`, which otherwise act as the unnamed ones
/// (design-verbs 2.2).
pub(crate) open spec fn verb_kind_m<U>(prog: Program<U>, pc: int) -> Option<VerbKind> {
    match mark_name(prog, pc) {
        Some(_) => match prog.insts@[pc] {
            Inst::Verb { verb, .. } => match verb {
                Verb::Mark => Some(VerbKind::Mark),
                Verb::Commit => Some(VerbKind::Commit),
                Verb::Prune => Some(VerbKind::Prune),
                _ => Some(VerbKind::Then),
            },
            _ => None,
        },
        None => verb_kind(prog, pc),
    }
}

/// `c` with the mark the verb at `c.pc` sets (VS-mark-b): its name's
/// index plus one, as `verbs::set_mark` writes `MatchState::mark`; `c`
/// for any other instruction.
pub(crate) open spec fn mark_set<U>(prog: Program<U>, c: Config) -> Config {
    match mark_name(prog, c.pc) {
        Some(n) => Config { mark: n as int + 1, ..c },
        None => c,
    }
}

/// The last mark once the instruction at `pc` has run (VS-mark-b): the
/// mark it sets, as `verbs::set_mark` writes `MatchState::nomatch_mark`,
/// or `last`.
pub(crate) open spec fn last_set<U>(prog: Program<U>, pc: int, last: int) -> int {
    match mark_name(prog, pc) {
        Some(n) => n as int + 1,
        None => last,
    }
}

/// The answer `e` with its marks (VS-mark-b): `c`'s mark for a match, and
/// the last mark.
pub(crate) open spec fn marked(e: Ended, c: Config, last: int) -> (Ended, MarkPair) {
    (e, MarkPair { mark: if e is Match { c.mark } else { 0 }, last })
}

/// The answer of the run with marks without its marks.
pub(crate) open spec fn ended_of(x: Option<(Ended, MarkPair)>) -> Option<Ended> {
    match x {
        Some((e, _)) => Some(e),
        None => None,
    }
}

/// `prog` has no mark-setting verb (VS-mark-b): the programs whose run
/// with marks is [`vm_run_cv`] ([`lemma_run_cm_cv`]), where (VS-skipname)
/// they have no `(*SKIP:NAME)` either ([`no_skip_name`]).
pub(crate) open spec fn no_mark<U>(prog: Program<U>) -> bool {
    forall|k: int| 0 <= k < prog.insts@.len() ==> #[trigger] mark_name(prog, k) is None
}

/// The programs the run with marks admits (VS-mark-b): [`specified_cv`]'s
/// instructions, and the mark-setting verbs ([`mark_name`]) of a program
/// with no recursion's instruction ([`no_recurse`]): a mark set inside a
/// called group stays after the call returns (design-verbs 2.6), which
/// is still to be shown of the recursion's return. A named `(*SKIP)`
/// stays out (VS-skipname), and so does a scan_substring (VS-scs) from a
/// program with a mark-setting verb: the run with marks' invariant
/// (`exec::run_inv_m`) keeps the start's view. Opaque, as
/// [`specified_cv`] is.
#[verifier::opaque]
pub(crate) open spec fn specified_cm<U>(prog: Program<U>) -> bool {
    &&& forall|i: int|
        0 <= i < prog.insts@.len() ==> (specified_inst(#[trigger] prog.insts@[i]) || state_inst(prog.insts@[i])
            || ref_any(prog, prog.insts@[i]) || look1_inst(prog, i) || group_inst(prog, i) || verb_kind(prog, i) is Some
            || cond_inst(prog.insts@[i]) || count_inst(prog.insts@[i]) || (recurse_inst(prog.insts@[i]) && rec_ready(prog))
            || look_c_inst(prog, i) || accept_inst(prog, i) || sr_inst(prog, i) || xg_inst(prog, i) || nl_inst(prog, i)
            || cond_r_ok(prog, i) || super::spec_napl::look_n_inst(prog, i) || co_inst(prog, i) || super::spec_scs::scs_inst(prog, i)
            || super::spec_vlb::look_v_inst(prog, i) || mark_name(prog, i) is Some) && (
        prog.insts@[i] is RepeatOne ==> rep_cv(prog, i))
    &&& !no_mark(prog) ==> no_recurse(prog) && super::spec_scs::no_scs(prog)
}

/// A program the run with marks admits with no mark-setting verb is one
/// [`specified_cv`] admits (VS-mark-b), and every `specified_cv` program
/// with none is one it admits.
pub(crate) proof fn lemma_specified_cm_cv<U>(prog: Program<U>)
    requires
        no_mark(prog),
    ensures
        specified_cm(prog) == specified_cv(prog),
{
    reveal(specified_cm);
    reveal(specified_cv);
}

/// A program [`specified_cv`] admits has no mark-setting verb (VS-mark-b,
/// part 2b), so its verbs' kinds in the run with marks are
/// [`verb_kind`]'s ([`lemma_no_mark_kind`]).
pub(crate) proof fn lemma_specified_cv_no_mark<U>(prog: Program<U>)
    requires
        specified_cv(prog),
    ensures
        no_mark(prog),
{
    assert forall|k: int| 0 <= k < prog.insts@.len() implies #[trigger] mark_name(prog, k) is None by {
        lemma_specified_cv_at(prog, k);
        lemma_verb_kind_m(prog, k);
    }
}

/// On a program with no mark-setting verb ([`no_mark`]) the run with
/// marks' verb kinds are [`verb_kind`]'s (VS-mark-b, part 2b).
pub(crate) proof fn lemma_no_mark_kind<U>(prog: Program<U>)
    requires
        no_mark(prog),
    ensures
        forall|pc: int| #[trigger] verb_kind_m(prog, pc) == verb_kind(prog, pc),
{
    assert forall|pc: int| #[trigger] verb_kind_m(prog, pc) == verb_kind(prog, pc) by {
        if 0 <= pc < prog.insts@.len() {
            assert(mark_name(prog, pc) is None);
        }
    }
}

/// A program [`specified_cv`] admits is one [`specified_cm`] admits, with
/// no mark-setting verb (VS-mark-b, part 2e): the bridge a caller that
/// holds `specified_cv` takes to a lemma stated over `specified_cm` and a
/// pc with no mark ([`lemma_specified_cm_at`]). It takes a `specified_cm`
/// program too (VS-mark-b, part 2g), so that a lemma over the state
/// model's invariants holds whichever of the two they name: then it is
/// `specified_cv`'s where it has no mark-setting verb, and has no
/// recursion where it has one.
pub(crate) proof fn lemma_specified_cv_cm<U>(prog: Program<U>)
    requires
        specified_cv(prog) || specified_cm(prog),
    ensures
        specified_cm(prog),
        specified_cv(prog) ==> no_mark(prog),
        no_mark(prog) ==> specified_cv(prog),
        !no_mark(prog) ==> no_recurse(prog),
        // VS-scs: and has no scan_substring where it has one.
        !no_mark(prog) ==> super::spec_scs::no_scs(prog) && !super::spec_scs::scs_prog(prog),
        !no_mark(prog) ==> forall|pc: int| !#[trigger] super::spec_scs::scs_hid(prog, pc),
{
    reveal(super::spec_scs::scs_hid);
    if specified_cv(prog) {
        lemma_specified_cv_no_mark(prog);
        lemma_specified_cm_cv(prog);
    } else {
        if no_mark(prog) {
            lemma_specified_cm_cv(prog);
        }
        reveal(specified_cm);
        if !no_mark(prog) {
            super::spec_scs::lemma_no_scs_prog(prog);
        }
    }
}

/// A [`specified_cm`] program with a scan_substring (VS-scs) has no
/// mark-setting verb, so it is one [`specified_cv`] admits (VS-mark-b,
/// part 2g).
pub(crate) proof fn lemma_specified_cm_scs<U>(prog: Program<U>)
    requires
        specified_cm(prog),
        !super::spec_scs::no_scs(prog),
    ensures
        no_mark(prog),
        specified_cv(prog),
{
    lemma_specified_cv_cm(prog);
}

/// A [`specified_cm`] program with a recursion's instruction has no
/// mark-setting verb, so it is one [`specified_cv`] admits (VS-mark-b,
/// part 2e): `specified_cm` keeps the marks out of programs with
/// recursion.
pub(crate) proof fn lemma_specified_cm_rec<U>(prog: Program<U>)
    requires
        specified_cm(prog),
        !no_recurse(prog),
    ensures
        no_mark(prog),
        specified_cv(prog),
{
    reveal(specified_cm);
    lemma_specified_cm_cv(prog);
}

/// What [`specified_cm`] says of an instruction that sets no mark
/// (VS-mark-b, part 2e): what [`lemma_specified_cv_at`] says, word for
/// word, since `specified_cm`'s clause at such an instruction is
/// `specified_cv`'s.
pub(crate) proof fn lemma_specified_cm_at<U>(prog: Program<U>, i: int)
    requires
        specified_cm(prog),
        0 <= i < prog.insts@.len(),
        mark_name(prog, i) is None,
    ensures
        specified_inst(prog.insts@[i]) || state_inst(prog.insts@[i]) || ref_any(prog, prog.insts@[i]) || look1_inst(prog, i)
            || group_inst(prog, i) || verb_kind(prog, i) is Some || cond_inst(prog.insts@[i]) || count_inst(prog.insts@[i])
            || recurse_inst(prog.insts@[i]) || look_c_at(prog, i) || accept_at(prog, i) || sr_at(prog, i) || xg_at(prog, i)
            || nl_at(prog, i) || cond_r_ok(prog, i) || super::spec_napl::look_n_at(prog, i) || co_at(prog, i) || super::spec_scs::scs_at(prog, i)
            || super::spec_vlb::look_v_at(prog, i),
        recurse_inst(prog.insts@[i]) ==> rec_ready(prog),
        co_at(prog, i) ==> co_inst(prog, i),
        cond_r_inst(prog.insts@[i]) ==> cond_r_ok(prog, i),
        xg_at(prog, i) ==> xg_inst(prog, i),
        nl_at(prog, i) ==> nl_inst(prog, i),
        sr_at(prog, i) ==> sr_inst(prog, i),
        accept_at(prog, i) ==> accept_inst(prog, i) && verb_kind(prog, i) is None && !(specified_inst(prog.insts@[i])
            || state_inst(prog.insts@[i]) || ref_any(prog, prog.insts@[i]) || look1_inst(prog, i) || group_inst(prog, i)),
        prog.insts@[i] is Cond ==> cond_inst(prog.insts@[i]) || cond_r_inst(prog.insts@[i]),
        verb_kind(prog, i) is Some ==> prog.insts@[i] is Verb,
        look1_inst(prog, i) || group_inst(prog, i) || look_c_at(prog, i) || super::spec_napl::look_n_at(prog, i) || super::spec_scs::scs_at(prog, i)
            || super::spec_vlb::look_v_at(prog, i) ==> !(specified_inst(prog.insts@[i]) || state_inst(
            prog.insts@[i],
        ) || ref_any(prog, prog.insts@[i])) && (prog.insts@[i] is LookStart || prog.insts@[i] is LookEnd
            || prog.insts@[i] is AtomicStart || prog.insts@[i] is AtomicEnd),
        prog.insts@[i] is LookStart && look1_inst(prog, i) ==> look1_at(prog, i),
        prog.insts@[i] is RepeatOne ==> rep_cv(prog, i),
        prog.insts@[i] is LookStart ==> look1_at(prog, i) || look_g_at(prog, i) || look_c_at(prog, i) || super::spec_napl::look_n_at(prog, i)
            || super::spec_scs::scs_at(prog, i) || super::spec_vlb::look_v_at(prog, i),
        super::spec_scs::scs_at(prog, i) ==> super::spec_scs::scs_inst(prog, i),
        // VS-vlb part 2: a variable-length lookbehind is admitted only in a
        // program `spec_vlb::vlb_prog` names.
        super::spec_vlb::look_v_at(prog, i) ==> super::spec_vlb::look_v_inst(prog, i),
        super::spec_napl::look_n_at(prog, i) ==> super::spec_napl::look_n_inst(prog, i),
        look_g_at(prog, i) ==> !look1_at(prog, i),
        look_c_at(prog, i) ==> look_c_inst(prog, i) && !look1_at(prog, i) && !look_g_at(prog, i),
{
    reveal(specified_cm);
    reveal(xg_inst);
    reveal(nl_inst);
    reveal(co_inst);
    if look_c_at(prog, i) {
        lemma_look_g_not_c(prog, i);
    }
    if super::spec_scs::scs_at(prog, i) {
        super::spec_scs::lemma_scs_apart(prog, i);
    }
    if super::spec_vlb::look_v_at(prog, i) {
        super::spec_vlb::lemma_look_v_apart(prog, i);
    }
    if super::spec_napl::look_n_at(prog, i) {
        super::spec_napl::lemma_look_n_apart(prog, i);
    }
    if prog.insts@[i] is LookStart {
        if !look1_at(prog, i) && !look_g_at(prog, i) && !look_c_at(prog, i) && !super::spec_napl::look_n_at(prog, i)
            && !super::spec_scs::scs_at(prog, i) && !super::spec_vlb::look_v_at(prog, i) {
            assert(!look1_inst(prog, i) || look1_at(prog, i));
        }
    }
    if prog.insts@[i] is LookEnd && i >= 2 {
        assert(look1_at(prog, i - 2) ==> prog.insts@[i - 2] is LookStart);
    }
}

/// [`lemma_specified_cv_at_nc`] over [`specified_cm`] at an instruction
/// that sets no mark (VS-mark-b, part 2e), from
/// [`lemma_specified_cm_at`].
pub(crate) proof fn lemma_specified_cm_at_nc<U>(prog: Program<U>, i: int)
    requires
        specified_cm(prog),
        0 <= i < prog.insts@.len(),
        mark_name(prog, i) is None,
        !cond_inst(prog.insts@[i]),
        !cond_r_inst(prog.insts@[i]),
        !count_inst(prog.insts@[i]),
        !recurse_inst(prog.insts@[i]),
        !look_c_at(prog, i),
        !accept_at(prog, i),
        !sr_at(prog, i),
        !xg_at(prog, i),
        !nl_at(prog, i),
        !super::spec_napl::look_n_hid(prog, i),
        !co_at(prog, i),
        // VS-scs: nor a scan_substring's start.
        !super::spec_scs::scs_hid(prog, i),
        // VS-vlb part 2: nor a variable-length lookbehind's start.
        !super::spec_vlb::vlb_hid(prog, i),
    ensures
        specified_inst(prog.insts@[i]) || state_inst(prog.insts@[i]) || ref_any(prog, prog.insts@[i]) || look1_inst(prog, i)
            || group_inst(prog, i) || verb_kind(prog, i) is Some,
        !(prog.insts@[i] is Cond),
        verb_kind(prog, i) is Some ==> prog.insts@[i] is Verb,
        look1_inst(prog, i) || group_inst(prog, i) ==> !(specified_inst(prog.insts@[i]) || state_inst(prog.insts@[i])
            || ref_any(prog, prog.insts@[i])) && (prog.insts@[i] is LookStart || prog.insts@[i] is LookEnd
            || prog.insts@[i] is AtomicStart || prog.insts@[i] is AtomicEnd),
        prog.insts@[i] is LookStart && look1_inst(prog, i) ==> look1_at(prog, i),
        prog.insts@[i] is RepeatOne ==> rep_cv(prog, i),
        prog.insts@[i] is LookStart ==> look1_at(prog, i) || look_g_at(prog, i),
        look_g_at(prog, i) ==> !look1_at(prog, i),
{
    reveal(super::spec_scs::scs_hid);
    reveal(super::spec_vlb::vlb_hid);
    reveal(super::spec_napl::look_n_hid);
    lemma_specified_cm_at(prog, i);
}

/// An instruction of a [`specified_cm`] program that writes the last mark
/// ([`sets_mark`]) is a mark-setting verb ([`mark_name`], VS-mark-b, part
/// 2f): `specified_cm` admits no named `(*ACCEPT)`.
pub(crate) proof fn lemma_specified_cm_sets_mark<U>(prog: Program<U>, i: int)
    requires
        specified_cm(prog),
        0 <= i < prog.insts@.len(),
        sets_mark(prog, i),
    ensures
        mark_name(prog, i) is Some,
{
    lemma_sets_mark(prog, i);
    if mark_name(prog, i) is None {
        lemma_specified_cm_at(prog, i);
        assert(prog.insts@[i] matches Inst::Verb { verb: Verb::Accept, name: Some(_) });
    }
}

/// The name of the `(*SKIP:NAME)` at `pc` (VS-skipname), its index into
/// the program's verb names; `None` for any other instruction. It sets
/// no mark ([`mark_name`] is `None` there, design-verbs 2.2): it pushes a
/// verb's choice point, and backtracking onto that searches the stack
/// for the mark ([`skip_search`]).
pub(crate) open spec fn skip_named<U>(prog: Program<U>, pc: int) -> Option<u32> {
    if 0 <= pc < prog.insts@.len() {
        match prog.insts@[pc] {
            Inst::Verb { verb, name } => match name {
                Some(n) => if verb == Verb::Skip {
                    Some(n)
                } else {
                    None
                },
                None => None,
            },
            _ => None,
        }
    } else {
        None
    }
}

/// The name of the `(*MARK:NAME)` at `pc` (VS-skipname): the marks a
/// `(*SKIP:NAME)` searches for. A named `(*COMMIT)`, `(*PRUNE)` or
/// `(*THEN)` sets a mark ([`mark_name`]) that the search does not see, as
/// `verbs::role` gives their frames no `Role::Mark` (design-verbs 2.4).
pub(crate) open spec fn mark_only<U>(prog: Program<U>, pc: int) -> Option<u32> {
    if 0 <= pc < prog.insts@.len() {
        match prog.insts@[pc] {
            Inst::Verb { verb, name } => match name {
                Some(n) => if verb == Verb::Mark {
                    Some(n)
                } else {
                    None
                },
                None => None,
            },
            _ => None,
        }
    } else {
        None
    }
}

/// The length of the verb name `s` up to its first zero code unit
/// (VS-skipname), as `verbs::c_name` cuts it: upstream compares the names
/// of a `(*SKIP:NAME)` and a `(*MARK:NAME)` with `PRIV(strcmp)` (#315).
pub(crate) open spec fn c_len<U: CodeUnit>(s: Seq<U>) -> nat
    decreases s.len(),
{
    if s.len() == 0 || s[0].spec_value() == 0 {
        0
    } else {
        1 + c_len(s.subrange(1, s.len() as int))
    }
}

/// [`c_len`] is the first zero's index, or the length if there is none:
/// the length `verbs::c_name` ensures of its answer.
pub(crate) proof fn lemma_c_len<U: CodeUnit>(s: Seq<U>, k: int)
    requires
        0 <= k <= s.len(),
        forall|i: int| 0 <= i < k ==> (#[trigger] s[i]).spec_value() != 0,
        k < s.len() ==> s[k].spec_value() == 0,
    ensures
        c_len(s) == k,
    decreases s.len(),
{
    if s.len() > 0 && s[0].spec_value() != 0 {
        let t = s.subrange(1, s.len() as int);
        assert forall|i: int| 0 <= i < k - 1 implies (#[trigger] t[i]).spec_value() != 0 by {
            assert(t[i] == s[i + 1]);
        }
        if k - 1 < t.len() {
            assert(t[k - 1] == s[k]);
        }
        lemma_c_len(t, k - 1);
    }
}

/// The verb names `a` and `b` agree up to their first zero code unit
/// (VS-skipname), as `verbs::skip_to` compares them.
pub(crate) open spec fn names_match<U: CodeUnit>(prog: Program<U>, a: u32, b: u32) -> bool {
    &&& (a as int) < prog.verb_names@.len()
    &&& (b as int) < prog.verb_names@.len()
    &&& prog.verb_names@[a as int]@.subrange(0, c_len(prog.verb_names@[a as int]@) as int) == prog.verb_names@[b
        as int]@.subrange(0, c_len(prog.verb_names@[b as int]@) as int)
}

/// What a `(*SKIP:NAME)`'s search finds (VS-skipname): the index of the
/// choice point of the most recent `(*MARK)` with the name, an open
/// recursion first, or neither.
#[allow(dead_code)]
pub(crate) ghost enum SkipFound {
    Mark(int),
    Call,
    NotFound,
}

/// The search of a `(*SKIP:NAME)` named `name` backtracked onto
/// (VS-skipname, design-verbs 2.4), down `stack` from its top, as
/// `verbs::skip_to` scans the frames: the topmost `(*MARK)`'s choice point
/// ([`mark_only`]) whose name matches ([`names_match`]); a named
/// `(*PRUNE)`, `(*THEN)` or `(*COMMIT)` is passed, and so is a mark
/// inside a finished atomic group or lookaround, whose choice points
/// went with the group. A recursion's mark stops it ([`SkipFound::Call`]):
/// the state model says nothing past one (the VM goes on inside a
/// returned recursion and fails the call at an open one).
pub(crate) open spec fn skip_search<U: CodeUnit>(prog: Program<U>, stack: Seq<ChoiceC>, name: u32) -> SkipFound
    decreases stack.len(),
{
    if stack.len() == 0 {
        SkipFound::NotFound
    } else {
        match stack.last() {
            ChoiceC::Verb(y) => match mark_only(prog, y.pc) {
                Some(n) => if names_match(prog, n, name) {
                    SkipFound::Mark(stack.len() - 1)
                } else {
                    skip_search(prog, stack.drop_last(), name)
                },
                None => skip_search(prog, stack.drop_last(), name),
            },
            ChoiceC::Rec(_) => SkipFound::Call,
            _ => skip_search(prog, stack.drop_last(), name),
        }
    }
}

/// What [`skip_search`] finds is a `(*MARK)`'s choice point with the
/// name, below which no recursion's mark lies above it.
pub(crate) proof fn lemma_skip_search<U: CodeUnit>(prog: Program<U>, stack: Seq<ChoiceC>, name: u32)
    ensures
        skip_search(prog, stack, name) matches SkipFound::Mark(at) ==> 0 <= at < stack.len() && stack[at] is Verb
            && mark_only(prog, snap(stack[at]).pc) is Some && names_match(prog, mark_only(prog, snap(stack[at]).pc)->0, name),
    decreases stack.len(),
{
    if stack.len() > 0 {
        lemma_skip_search(prog, stack.drop_last(), name);
    }
}

/// Backtracking onto the choice point `x` of a `(*SKIP:NAME)` named
/// `name` (VS-skipname), the rest of the stack `stack`: what
/// [`vm_back_cm`] does. Found, the mark's choice point at `at` acts as a
/// `(*SKIP)` at the mark's position, its boundary ([`verb_boundary`],
/// for the mark's instruction) scanned from below it, as `verbs::skip_name`
/// calls `verbs::boundary` from the mark's frame: with none the attempt
/// ends skipping to the mark's position, else the stack is cut to the
/// boundary and backtracking goes on onto it. Not found, the verb is
/// ignored and backtracking goes on below it, every `(*SKIP:NAME)`'s
/// choice point there made inert ([`inert_c`], part 2), as libpcre2 10.49
/// re-runs the attempt ignoring it and every earlier one (design-verbs
/// 2.5) in a [`specified_sk`] program ([`one_skip_name`] says why; not in
/// every program, [`no_look`]) and `verbs::skip_name` makes their frames
/// inert. An open recursion first is a state the model does not say
/// ([`SkipFound::Call`]).
pub(crate) open spec fn skip_next<U: CodeUnit>(prog: Program<U>, stack: Seq<ChoiceC>, name: u32) -> SkipNext {
    match skip_search(prog, stack, name) {
        SkipFound::Mark(at) => {
            let y = snap(stack[at]);
            let b = verb_boundary(prog, stack.subrange(0, at), false, y.pc, 0);
            if b < 0 {
                SkipNext::End(y.pos)
            } else {
                SkipNext::Back(stack.subrange(0, b + 1))
            }
        },
        SkipFound::NotFound => SkipNext::Back(inert_c(prog, stack)),
        SkipFound::Call => SkipNext::Stuck,
    }
}

/// The instruction an inert `(*SKIP:NAME)`'s choice point carries
/// (VS-skipname, part 2): `-3 - pc` for the verb at `pc`, below the
/// closed marker's -1 and apart from any instruction, so that the
/// snapshot of an inert frame says that it is one.
pub(crate) open spec fn inert_pc(pc: int) -> int {
    -3 - pc
}

/// `pc` is an inert `(*SKIP:NAME)`'s ([`inert_pc`] of one's instruction):
/// backtracking onto its choice point goes on below it, as
/// `verbs::backtrack` goes on past an inert frame.
pub(crate) open spec fn inert_at<U>(prog: Program<U>, pc: int) -> bool {
    pc < 0 && skip_named(prog, inert_pc(pc)) is Some
}

/// The choice point `ch` made inert (VS-skipname, part 2): a
/// `(*SKIP:NAME)`'s at [`inert_pc`] of its instruction, any other as it
/// is, as `verbs::inert_of` leaves its frame.
pub(crate) open spec fn inert_ch<U>(prog: Program<U>, ch: ChoiceC) -> ChoiceC {
    match ch {
        ChoiceC::Verb(x) => if skip_named(prog, x.pc) is Some {
            ChoiceC::Verb(Config { pc: inert_pc(x.pc), ..x })
        } else {
            ch
        },
        _ => ch,
    }
}

/// Every `(*SKIP:NAME)`'s choice point of `stack` made inert
/// ([`inert_ch`]), as `verbs::make_inert` makes their frames inert.
pub(crate) open spec fn inert_c<U>(prog: Program<U>, stack: Seq<ChoiceC>) -> Seq<ChoiceC> {
    stack.map_values(|ch: ChoiceC| inert_ch(prog, ch))
}

/// [`skip_next`]'s answer (VS-skipname): the attempt ends skipping to a
/// position, backtracking goes on over a stack, or a state the model
/// does not say.
#[allow(dead_code)]
pub(crate) ghost enum SkipNext {
    End(int),
    Back(Seq<ChoiceC>),
    Stuck,
}

/// The programs the run with marks admits with `(*SKIP:NAME)`
/// (VS-skipname): [`specified_cm`]'s, and a `(*SKIP:NAME)` ([`skip_named`])
/// in a program with no recursion's instruction and no lookaround
/// ([`no_look`], so no scan_substring and no assertion condition either;
/// [`lemma_specified_sk_rec`]), all its `(*SKIP:NAME)`s naming the same
/// mark ([`one_skip_name`]). Then a search that finds its mark meets no
/// boundary (one is a negative lookaround's, an assertion condition's or
/// an open recursion's mark, [`verb_boundary`]), so it ends the attempt,
/// and [`skip_next`]'s not-found arm is libpcre2 10.49's re-run
/// ([`one_skip_name`] says why). Additive: every `specified_cm` program is
/// one ([`lemma_specified_sk_cm`]), and one with no `(*SKIP:NAME)` is a
/// `specified_cm` program. Opaque, as `specified_cm` is. The machine's run
/// is still to be shown to answer as the run with marks on the programs
/// it adds (verus/theorems/VS4r3.md).
#[verifier::opaque]
pub(crate) open spec fn specified_sk<U: CodeUnit>(prog: Program<U>) -> bool {
    &&& forall|i: int|
        0 <= i < prog.insts@.len() ==> (specified_inst(#[trigger] prog.insts@[i]) || state_inst(prog.insts@[i])
            || ref_any(prog, prog.insts@[i]) || look1_inst(prog, i) || group_inst(prog, i) || verb_kind(prog, i) is Some
            || cond_inst(prog.insts@[i]) || count_inst(prog.insts@[i]) || (recurse_inst(prog.insts@[i]) && rec_ready(prog))
            || look_c_inst(prog, i) || accept_inst(prog, i) || sr_inst(prog, i) || xg_inst(prog, i) || nl_inst(prog, i)
            || cond_r_ok(prog, i) || super::spec_napl::look_n_inst(prog, i) || co_inst(prog, i) || super::spec_scs::scs_inst(prog, i)
            || super::spec_vlb::look_v_inst(prog, i) || mark_name(prog, i) is Some || skip_named(prog, i) is Some) && (
        prog.insts@[i] is RepeatOne ==> rep_cv(prog, i))
    &&& !no_mark(prog) ==> no_recurse(prog) && super::spec_scs::no_scs(prog)
    &&& !no_skip_name(prog) ==> no_recurse(prog) && no_look(prog)
    &&& one_skip_name(prog)
}

/// `prog` has no lookaround (VS-skipname): no `LookStart`, so no
/// assertion of either sign or direction, no assertion condition and no
/// scan_substring. [`specified_sk`] asks it of a program with a
/// `(*SKIP:NAME)`: a negative lookaround or an assertion condition
/// confines a skip whose mark it holds, and libpcre2 10.49's re-run then
/// ignores that `(*SKIP:NAME)` by count although it is no longer on the
/// stack. `(?!(*:A)a(*SKIP:A)b|ac)a(?:c(*SKIP:A)z|c)` over `ac` is no
/// match in libpcre2 (the re-run ignores both `(*SKIP:A)`s, so the
/// lookahead's `ac` holds and fails it), while going on below the second
/// `(*SKIP:A)` matches `(0, 2)`.
pub(crate) open spec fn no_look<U>(prog: Program<U>) -> bool {
    forall|k: int| 0 <= k < prog.insts@.len() ==> !(#[trigger] prog.insts@[k] is LookStart)
}

/// Every `(*SKIP:NAME)` of `prog` names the same mark (VS-skipname): their
/// names match ([`names_match`]). libpcre2 10.49 counts each
/// `(*SKIP:NAME)` it runs (`skip_arg_count`), and one whose search finds
/// nothing re-runs the attempt ignoring the first that many. In a
/// [`specified_sk`] program (no lookaround, no recursion, so a search
/// that finds its mark ends the attempt), the first search that finds
/// nothing is the first `(*SKIP:NAME)` backtracked onto at all: every
/// earlier one ran was cut from the stack by an atomic group's end or a
/// `(*THEN)` without being backtracked onto, or is still on the stack
/// below. So the re-run takes the same paths up to the verb, and goes on
/// below it as [`skip_next`]'s not-found arm does. A `(*SKIP:NAME)`
/// still below, which the re-run ignores, keeps its choice point here,
/// but its search finds nothing either: the stack below it is unchanged
/// while it is on the stack, is part of what the failing search scanned,
/// and with one name holds no mark it could find. Each later not-found
/// search repeats the argument. That is also what `verbs::skip_name`
/// does when it makes every `(*SKIP:NAME)` frame inert (design-verbs
/// 2.5). With two names a lower `(*SKIP:B)` could find its mark where
/// upstream ignores it; with a lookaround a skip confined by a negative
/// one is ignored by count in the re-run ([`no_look`]).
pub(crate) open spec fn one_skip_name<U: CodeUnit>(prog: Program<U>) -> bool {
    forall|i: int, j: int|
        #[trigger] skip_named(prog, i) is Some && #[trigger] skip_named(prog, j) is Some ==> names_match(
            prog,
            skip_named(prog, i)->0,
            skip_named(prog, j)->0,
        )
}

/// `prog` has no `(*SKIP:NAME)` (VS-skipname).
pub(crate) open spec fn no_skip_name<U>(prog: Program<U>) -> bool {
    forall|k: int| 0 <= k < prog.insts@.len() ==> #[trigger] skip_named(prog, k) is None
}

/// [`specified_sk`] is additive (VS-skipname): every [`specified_cm`]
/// program is one, and one with no `(*SKIP:NAME)` is a `specified_cm`
/// program.
pub(crate) proof fn lemma_specified_sk_cm<U: CodeUnit>(prog: Program<U>)
    ensures
        specified_cm(prog) ==> specified_sk(prog),
        specified_sk(prog) && no_skip_name(prog) ==> specified_cm(prog),
{
    if specified_cm(prog) {
        lemma_specified_cm_no_skip(prog);
    }
    reveal(specified_cm);
    reveal(specified_sk);
    if specified_sk(prog) && no_skip_name(prog) {
        assert forall|i: int| 0 <= i < prog.insts@.len() implies (specified_inst(#[trigger] prog.insts@[i]) || state_inst(
            prog.insts@[i],
        ) || ref_any(prog, prog.insts@[i]) || look1_inst(prog, i) || group_inst(prog, i) || verb_kind(prog, i) is Some
            || cond_inst(prog.insts@[i]) || count_inst(prog.insts@[i]) || (recurse_inst(prog.insts@[i]) && rec_ready(prog))
            || look_c_inst(prog, i) || accept_inst(prog, i) || sr_inst(prog, i) || xg_inst(prog, i) || nl_inst(prog, i)
            || cond_r_ok(prog, i) || super::spec_napl::look_n_inst(prog, i) || co_inst(prog, i) || super::spec_scs::scs_inst(
            prog,
            i,
        ) || super::spec_vlb::look_v_inst(prog, i) || mark_name(prog, i) is Some) && (prog.insts@[i] is RepeatOne
            ==> rep_cv(prog, i)) by {
            assert(skip_named(prog, i) is None);
        }
    }
}

/// A [`specified_cm`] program has no `(*SKIP:NAME)` (VS-skipname).
pub(crate) proof fn lemma_specified_cm_no_skip<U>(prog: Program<U>)
    requires
        specified_cm(prog),
    ensures
        no_skip_name(prog),
{
    assert forall|k: int| 0 <= k < prog.insts@.len() implies #[trigger] skip_named(prog, k) is None by {
        if skip_named(prog, k) is Some {
            assert(mark_name(prog, k) is None);
            lemma_specified_cm_at(prog, k);
            lemma_verb_kind_m(prog, k);
        }
    }
}

/// A [`specified_sk`] program with a `(*SKIP:NAME)` has no recursion's
/// instruction, no lookaround ([`no_look`]) and so no scan_substring
/// (VS-skipname): the search stops at no recursion's mark, and one that
/// finds its mark meets no boundary.
pub(crate) proof fn lemma_specified_sk_rec<U: CodeUnit>(prog: Program<U>, pc: int)
    requires
        specified_sk(prog),
        skip_named(prog, pc) is Some,
    ensures
        no_recurse(prog),
        no_look(prog),
        super::spec_scs::no_scs(prog),
{
    reveal(specified_sk);
    assert(!no_skip_name(prog));
    assert forall|k: int| 0 <= k < prog.insts@.len() implies !#[trigger] super::spec_scs::scs_at(prog, k) by {
        assert(!(prog.insts@[k] is LookStart));
    }
}

/// Two names that match search alike (VS-skipname, part 2): a mark's name
/// matches one exactly when it matches the other ([`names_match`] is an
/// equality of the names up to NUL).
pub(crate) proof fn lemma_skip_search_name<U: CodeUnit>(prog: Program<U>, stack: Seq<ChoiceC>, a: u32, b: u32)
    requires
        names_match(prog, a, b),
    ensures
        skip_search(prog, stack, a) == skip_search(prog, stack, b),
    decreases stack.len(),
{
    if stack.len() > 0 {
        lemma_skip_search_name(prog, stack.drop_last(), a, b);
        if let ChoiceC::Verb(y) = stack.last() {
            if let Some(n) = mark_only(prog, y.pc) {
                assert(names_match(prog, n, a) == names_match(prog, n, b));
            }
        }
    }
}

/// A search that finds nothing over `stack` finds nothing over the stack
/// below any of its choice points either (VS-skipname, part 2): it passed
/// them all, and no recursion's mark.
pub(crate) proof fn lemma_skip_search_sub<U: CodeUnit>(prog: Program<U>, stack: Seq<ChoiceC>, name: u32, i: int)
    requires
        skip_search(prog, stack, name) is NotFound,
        0 <= i <= stack.len(),
    ensures
        skip_search(prog, stack.subrange(0, i), name) is NotFound,
    decreases stack.len() - i,
{
    if i < stack.len() {
        assert(skip_search(prog, stack.drop_last(), name) is NotFound);
        assert(stack.drop_last().subrange(0, i) =~= stack.subrange(0, i));
        lemma_skip_search_sub(prog, stack.drop_last(), name, i);
    } else {
        assert(stack.subrange(0, i) =~= stack);
    }
}

/// One step of statement 6's argument in verus/theorems/VS4r3.md (statement
/// 12; VS-skipname, part 2; the end-to-end claim is
/// [`lemma_skip_inert_eq`]'s, #1955): in a
/// program whose `(*SKIP:NAME)`s all name one mark ([`one_skip_name`]),
/// once the search of the one at `pc` finds nothing over `stack`, the
/// search of any `(*SKIP:NAME)` (at `at`) over the stack below any of its
/// choice points finds nothing again, and [`skip_next`] goes on below
/// it. So a `(*SKIP:NAME)`'s choice point left on that stack, which
/// `verbs::skip_name` makes inert, stands for one the state model pops
/// when backtracking reaches it, as the VM pops the inert frame.
pub(crate) proof fn lemma_skip_inert<U: CodeUnit>(prog: Program<U>, stack: Seq<ChoiceC>, pc: int, at: int, i: int)
    requires
        one_skip_name(prog),
        skip_named(prog, pc) is Some,
        skip_named(prog, at) is Some,
        skip_search(prog, stack, skip_named(prog, pc)->0) is NotFound,
        0 <= i <= stack.len(),
    ensures
        skip_search(prog, stack.subrange(0, i), skip_named(prog, at)->0) is NotFound,
        skip_next(prog, stack.subrange(0, i), skip_named(prog, at)->0) == SkipNext::Back(
            inert_c(prog, stack.subrange(0, i)),
        ),
{
    let a = skip_named(prog, pc)->0;
    let b = skip_named(prog, at)->0;
    assert(names_match(prog, a, b));
    lemma_skip_search_sub(prog, stack, a, i);
    lemma_skip_search_name(prog, stack.subrange(0, i), a, b);
}

/// The run with marks (VS-mark-b): [`vm_run_cv`], with the mark-setting
/// verbs ([`verb_kind_m`]) and the answer's marks ([`MarkPair`]). A
/// mark-setting verb sets the config's mark and the last mark
/// ([`mark_set`], [`last_set`]) and pushes its choice point with the mark
/// set, as `verbs::step` runs `set_mark` before `push`; backtracking onto
/// a `(*MARK)`'s goes on below it, and onto a named cutting verb's as onto
/// the unnamed one's. The config's mark is the trail's: a choice point
/// snapshots it and backtracking puts it back, while `last` is carried
/// through backtracking untouched. On a program with no mark-setting verb
/// ([`no_mark`]) and no `(*SKIP:NAME)` ([`no_skip_name`], VS-skipname)
/// its answer without the marks is [`vm_run_cv`]'s ([`lemma_run_cm_cv`]),
/// so every clause over `vm_run_cv` stands. A
/// sibling rather than a wider [`Ended`] (design-verbs 3.1, option (b)),
/// so that no `Ended::Match(..)` pattern changes.
#[verifier::opaque]
pub(crate) open spec fn vm_run_cm<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    stack: Seq<ChoiceC>,
    fuel: nat,
) -> Option<(Ended, MarkPair)>
    decreases fuel, 0nat,
{
    if fuel == 0 || !(0 <= c.pc < prog.insts@.len()) {
        None
    } else {
        let f = (fuel - 1) as nat;
        let inst = prog.insts@[c.pc];
        let pos = c.pos;
        match inst {
            Inst::Jump(t) => vm_run_cm(prog, v, last, moved(c, t as int, pos), stack, f),
            Inst::Split { first, second } => vm_run_cm(
                prog,
                v,
                last,
                moved(c, first as int, pos),
                stack.push(ChoiceC::At(moved(c, second as int, pos))),
                f,
            ),
            Inst::Fail => vm_back_cm(prog, v, last, stack, f),
            Inst::Match => if match_ok(state_view(v, c), pos) {
                Some(marked(Ended::Match((c.start, pos, c.slots)), c, last))
            } else {
                vm_back_cm(prog, v, last, stack, f)
            },
            Inst::Assert(a) => if anchor_spec(
                a,
                v.s,
                v.whole,
                v.true_end,
                v.notbol,
                v.noteol,
                v.start_offset,
                prog.newline,
                prog.utf,
                pos,
            ) {
                vm_run_cm(prog, v, last, moved(c, c.pc + 1, pos), stack, f)
            } else {
                vm_back_cm(prog, v, last, stack, f)
            },
            Inst::WordBoundary { negated } => if boundary_spec(prog.tables, v.s, v.floor, prog.utf, pos, negated) {
                vm_run_cm(prog, v, last, moved(c, c.pc + 1, pos), stack, f)
            } else {
                vm_back_cm(prog, v, last, stack, f)
            },
            Inst::UcpWordBoundary { negated } => if ucp_boundary_spec(v.s, v.floor, prog.utf, pos, negated) {
                vm_run_cm(prog, v, last, moved(c, c.pc + 1, pos), stack, f)
            } else {
                vm_back_cm(prog, v, last, stack, f)
            },
            Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } | Inst::BackrefCaseless { .. } => match ref_next_c(prog, v, c, inst) {
                Some(Some(e)) => vm_run_cm(prog, v, last, moved(c, c.pc + 1, e), stack, f),
                Some(None) => vm_back_cm(prog, v, last, stack, f),
                None => None,
            },
            // A condition on the capture state (VS-cond) or a recursion
            // condition (VS-cond-R): into its "yes" or "no" branch, at the
            // same place.
            Inst::Cond { .. } => match cond_next_r(prog, c, stack, inst) {
                Some(t) => vm_run_cm(prog, v, last, moved(c, t, pos), stack, f),
                None => None,
            },
            // A counted group's test or an empty-iteration check
            // (VS-count): on at the target, its choice point pushed.
            Inst::Repeat { .. } | Inst::NullCheck { .. } => match count_next_c(c, inst) {
                Some((t, x)) => vm_run_cm(prog, v, last, moved(c, t, pos), count_stack(stack, x), f),
                None => None,
            },
            // A call (VS-recurse): its mark pushed, on into the group at
            // the same place with the same state, for its cost in fuel.
            Inst::Recurse { group, target, .. } => if fuel >= call_cost(c, group) {
                vm_run_cm(
                    prog,
                    v,
                    last,
                    moved(c, target as int, pos),
                    stack.push(ChoiceC::Rec(c)),
                    (fuel - call_cost(c, group)) as nat,
                )
            } else {
                None
            },
            // A called group's end (VS-recurse): a return from the
            // innermost recursion if it is into the group, its mark
            // pushed, for its cost in fuel; otherwise on past it.
            Inst::GroupEnd { group } => match ret_step(prog, stack, group) {
                Some(Some((x, list))) => if fuel >= ret_cost(c, list) {
                    vm_run_cm(
                        prog,
                        v,
                        last,
                        ret_config(x, c, list),
                        stack.push(ChoiceC::Rec(c)),
                        (fuel - ret_cost(c, list)) as nat,
                    )
                } else {
                    None
                },
                Some(None) => vm_run_cm(prog, v, last, moved(c, c.pc + 1, pos), stack, f),
                None => None,
            },
            // A script run's check (VS-sr): on past it where the run from
            // its register passes, backtracking into the body where not,
            // for its cost in fuel (VS-sr-b: a match call for each unit
            // the check may read).
            Inst::ScriptRun { reg } => if fuel >= sr_cost(c, reg) {
                match sr_next(prog, v, c, reg) {
                    Some(ok) => if ok {
                        vm_run_cm(prog, v, last, moved(c, c.pc + 1, pos), stack, (fuel - sr_cost(c, reg)) as nat)
                    } else {
                        vm_back_cm(prog, v, last, stack, (fuel - sr_cost(c, reg)) as nat)
                    },
                    None => None,
                }
            } else {
                None
            },
            // `\X` (VS-X): on past it at the end of the cluster that
            // starts at the position, backtracking where none does.
            Inst::ExtGrapheme => match xg_next(prog, v, pos) {
                Some(e) => vm_run_cm(prog, v, last, moved(c, c.pc + 1, e), stack, f),
                None => vm_back_cm(prog, v, last, stack, f),
            },
            // `\R` (VS-R): on past it where the newline that starts at
            // the position ends, backtracking where none does.
            Inst::AnyNewline => match nl_next(prog, v, pos) {
                Some(e) => vm_run_cm(prog, v, last, moved(c, c.pc + 1, e), stack, f),
                None => vm_back_cm(prog, v, last, stack, f),
            },
            // A callout point (VS-callout), as `vm_run_cv` steps it.
            Inst::Callout(_) => vm_run_cm(prog, v, last, moved(c, c.pc + 1, pos), stack, f),
            // The native view's `LiteralAlt` (BT-wide), as in [`vm_run_cv`].
            Inst::LiteralAlt { first, count } => match super::spec_lalt::lalt_spec(prog.literals@, v.s, pos, first, count) {
                Some(e) => vm_run_cm(prog, v, last, moved(c, c.pc + 1, e), stack, f),
                None => vm_back_cm(prog, v, last, stack, f),
            },
            // The native view's mode-free `.` (VS-wany), as in [`vm_run_cv`].
            Inst::AnyWide { nl } => match wany_spec(prog, v.s, pos, nl) {
                Some(e) => vm_run_cm(prog, v, last, moved(c, c.pc + 1, e), stack, f),
                None => vm_back_cm(prog, v, last, stack, f),
            },
            // The native view's mode-free `\R` (VS-nlw), as in [`vm_run_cv`].
            Inst::NlWide => match nlw_next(prog, v, pos) {
                Some(e) => vm_run_cm(prog, v, last, moved(c, c.pc + 1, e), stack, f),
                None => vm_back_cm(prog, v, last, stack, f),
            },
            Inst::RepeatOne { min, max, mode } => vm_rep_cm(
                prog,
                v,
                last,
                c,
                if super::xrep::xg_rep(prog, c.pc) {
                    super::xrep::xrep_start(prog, v.s, v.floor, c.pc, pos, min, max, mode)
                } else if super::nlrep::nl_rep(prog, c.pc) {
                    super::nlrep::nrep_start(prog, v.s, c.pc, pos, min, max, mode)
                } else {
                    rep_start(prog, v.s, c.pc, pos, min, max, mode)
                },
                stack,
                f,
            ),
            _ => if local_item(inst) {
                match local_item_spec(prog, v.s, pos, inst) {
                    Some(e) => vm_run_cm(prog, v, last, moved(c, c.pc + 1, e), stack, f),
                    None => vm_back_cm(prog, v, last, stack, f),
                }
            } else if state_inst(inst) {
                match state_step(inst, c) {
                    Some(n) => vm_run_cm(prog, v, last, n, stack, f),
                    None => None,
                }
            } else if look1_at(prog, c.pc) {
                if look1_holds(prog, v, c.pc, pos) {
                    vm_run_cm(prog, v, last, moved(c, c.pc + 3, pos), stack, f)
                } else {
                    vm_back_cm(prog, v, last, stack, f)
                }
            } else if verb_kind_m(prog, c.pc) is Some || skip_named(prog, c.pc) is Some {
                // A verb (VS-verbs), or one that sets a mark (VS-mark-b): the
                // mark set, its choice point pushed with it, on past it; or
                // (VS-skipname) a `(*SKIP:NAME)`, which sets none.
                vm_run_cm(
                    prog,
                    v,
                    last_set(prog, c.pc, last),
                    moved(mark_set(prog, c), c.pc + 1, pos),
                    stack.push(ChoiceC::Verb(mark_set(prog, c))),
                    f,
                )
            } else if accept_at(prog, c.pc) {
                // `(*ACCEPT)` (VS-accept): the end of the attempt, or on
                // past the lookaround or recursion it ends.
                match accept_end(prog, v, c, stack) {
                    Some(e) => Some(marked(e, c, last)),
                    None => match accept_step(prog, v, c, stack) {
                        GroupNext::Go(n, st) => vm_run_cm(prog, v, last, n, st, f),
                        GroupNext::Back(st) => vm_back_cm(prog, v, last, st, f),
                        GroupNext::Stuck => None,
                    },
                }
            } else {
                match group_step(prog, v, c, stack) {
                    GroupNext::Go(n, st) => vm_run_cm(prog, v, last, n, st, f),
                    GroupNext::Back(st) => vm_back_cm(prog, v, last, st, f),
                    // An assertion condition (VS-look-cond).
                    GroupNext::Stuck => match cond_step(prog, v, c, stack) {
                        GroupNext::Go(n, st) => vm_run_cm(prog, v, last, n, st, f),
                        GroupNext::Back(st) => vm_back_cm(prog, v, last, st, f),
                        // A non-atomic lookaround (VS-napl), for its cost
                        // in fuel.
                        GroupNext::Stuck => if fuel >= super::spec_napl::napl_cost(prog, c) {
                            match super::spec_napl::napl_step(prog, v, c, stack) {
                                GroupNext::Go(n, st) => vm_run_cm(
                                    prog,
                                    v,
                                    last,
                                    n,
                                    st,
                                    (fuel - super::spec_napl::napl_cost(prog, c)) as nat,
                                ),
                                GroupNext::Back(st) => vm_back_cm(
                                    prog,
                                    v,
                                    last,
                                    st,
                                    (fuel - super::spec_napl::napl_cost(prog, c)) as nat,
                                ),
                                // A scan_substring (VS-scs), as in
                                // `vm_run_cv`.
                                GroupNext::Stuck => if fuel >= super::spec_scs::scs_cost(prog, c) {
                                    match super::spec_scs::scs_step(prog, v, c, stack) {
                                        super::spec_scs::ScsNext::Go(w, n, st) => vm_run_cm(
                                            prog,
                                            w,
                                            last,
                                            n,
                                            st,
                                            (fuel - super::spec_scs::scs_cost(prog, c)) as nat,
                                        ),
                                        super::spec_scs::ScsNext::Back(st) => vm_back_cm(
                                            prog,
                                            v,
                                            last,
                                            st,
                                            (fuel - super::spec_scs::scs_cost(prog, c)) as nat,
                                        ),
                                        super::spec_scs::ScsNext::Stuck => None,
                                    }
                                } else {
                                    None
                                },
                            }
                        } else {
                            None
                        },
                    },
                }
            },
        }
    }
}

/// Backtracking in [`vm_run_cm`] (VS-mark-b): [`vm_back_cv`]'s, with the
/// last mark carried, and onto a `(*MARK)`'s choice point on below it, as
/// `verbs::backtrack` goes on past a mark's frame; onto a
/// `(*SKIP:NAME)`'s (VS-skipname), its search's step ([`skip_next`]).
#[verifier::opaque]
pub(crate) open spec fn vm_back_cm<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    last: int,
    stack: Seq<ChoiceC>,
    fuel: nat,
) -> Option<(Ended, MarkPair)>
    decreases fuel, 1nat,
{
    if stack.len() == 0 {
        Some((Ended::NoMatch, MarkPair { mark: 0, last }))
    } else {
        match stack.last() {
            ChoiceC::At(x) => vm_run_cm(prog, v, last, x, stack.drop_last(), fuel),
            ChoiceC::Rep(x, aux) => if fuel == 0 {
                None
            } else {
                vm_rep_cm(
                    prog,
                    v,
                    last,
                    x,
                    if super::xrep::xg_rep(prog, x.pc) {
                        super::xrep::xrep_back(prog, v.s, v.floor, x.pc, x.pos, aux)
                    } else if super::nlrep::nl_rep(prog, x.pc) {
                        super::nlrep::nrep_back(prog, v.s, x.pc, x.pos, aux)
                    } else {
                        rep_back(prog, v.s, x.pc, x.pos, aux)
                    },
                    stack.drop_last(),
                    (fuel - 1) as nat,
                )
            },
            ChoiceC::Mark(x, k) => if mark_neg(prog, x, k) {
                vm_run_cm(prog, v, last, moved(x, prog.insts@[x.pc]->end as int + 1, x.pos), stack.drop_last(), fuel)
            } else if mark_cond(prog, x, k) {
                // A positive assertion condition's body failed
                // (VS-look-cond): on to its "no" branch from the mark.
                vm_run_cm(prog, v, last, moved(x, cond_target(prog, x.pc, false), x.pos), stack.drop_last(), fuel)
            } else if fuel == 0 {
                None
            } else {
                // VS-scs: a restore marker puts its view back.
                vm_back_cm(prog, super::spec_scs::back_view(v, stack.last()), last, stack.drop_last(), (fuel - 1) as nat)
            },
            ChoiceC::Verb(x) => if fuel == 0 {
                None
            } else {
                match verb_kind_m(prog, x.pc) {
                    Some(k) => if k is Branch || k is GroupEnd || k is Mark {
                        vm_back_cm(prog, v, last, stack.drop_last(), (fuel - 1) as nat)
                    } else {
                        let b = verb_boundary(prog, stack.drop_last(), k is Then, x.pc, 0);
                        if b < 0 {
                            Some(marked(verb_end(k, x), x, last))
                        } else {
                            vm_back_cm(prog, v, last, stack.subrange(0, b + 1), (fuel - 1) as nat)
                        }
                    },
                    // A `(*SKIP:NAME)` (VS-skipname): its search.
                    None => match skip_named(prog, x.pc) {
                        Some(n) => match skip_next(prog, stack.drop_last(), n) {
                            SkipNext::End(p) => Some(marked(Ended::Skip(p), x, last)),
                            SkipNext::Back(st) => vm_back_cm(prog, v, last, st, (fuel - 1) as nat),
                            SkipNext::Stuck => None,
                        },
                        // An inert one's (part 2): on below it.
                        None => if inert_at(prog, x.pc) {
                            vm_back_cm(prog, v, last, stack.drop_last(), (fuel - 1) as nat)
                        } else {
                            None
                        },
                    },
                }
            },
            // A recursion's mark (VS-recurse): dropped, as `recurse::backtrack`
            // goes on past a recursion's frame.
            ChoiceC::Rec(_) => if fuel == 0 {
                None
            } else {
                vm_back_cm(prog, v, last, stack.drop_last(), (fuel - 1) as nat)
            },
        }
    }
}

/// [`vm_run_cm`] after the `RepeatOne` at `c.pc` answered `r`, as
/// [`vm_rep_cv`].
#[verifier::opaque]
pub(crate) open spec fn vm_rep_cm<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    r: RepNext,
    stack: Seq<ChoiceC>,
    fuel: nat,
) -> Option<(Ended, MarkPair)>
    decreases fuel, 2nat,
{
    match r {
        RepNext::Go(e, ch) => vm_run_cm(prog, v, last, moved(c, c.pc + 2, e), push_lift(stack, ch, c), fuel),
        RepNext::Fail => vm_back_cm(prog, v, last, stack, fuel),
        RepNext::Stuck => None,
    }
}

/// [`vm_run_cm`] is [`vm_run_cv`] with marks (VS-mark-b): on a program with no
/// mark-setting verb ([`no_mark`]) and no `(*SKIP:NAME)` ([`no_skip_name`],
/// VS-skipname: `vm_run_cm` steps at one, `vm_run_cv` does not) its answer
/// without the marks is `vm_run_cv`'s, and the last mark is the one it
/// started with.
pub(crate) proof fn lemma_run_cm_cv<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    stack: Seq<ChoiceC>,
    n: nat,
)
    requires
        no_mark(prog),
        // VS-skipname: nor a `(*SKIP:NAME)`, which `vm_run_cv` does not run.
        no_skip_name(prog),
        // VS-vlb: `vm_run_cm` has no variable-length lookbehind's step.
        super::spec_vlb::no_vlb(prog),
    ensures
        ended_of(vm_run_cm(prog, v, last, c, stack, n)) == vm_run_cv(prog, v, c, stack, n),
        vm_run_cm(prog, v, last, c, stack, n) matches Some((_, p)) ==> p.last == last,
    decreases n, 0nat,
{
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
    super::spec_vlb::lemma_no_vlb_any(prog, v, c, stack);
    if n == 0 || !(0 <= c.pc < prog.insts@.len()) {
    } else {
        let f = (n - 1) as nat;
        let inst = prog.insts@[c.pc];
        let pos = c.pos;
        match inst {
            Inst::Jump(t) => {
                lemma_run_cm_cv(prog, v, last, moved(c, t as int, pos), stack, f);
            },
            Inst::Cond { .. } => {
                if let Some(t) = cond_next_r(prog, c, stack, inst) {
                    lemma_run_cm_cv(prog, v, last, moved(c, t, pos), stack, f);
                }
            },
            Inst::Repeat { .. } | Inst::NullCheck { .. } => {
                if let Some((t, x)) = count_next_c(c, inst) {
                    lemma_run_cm_cv(prog, v, last, moved(c, t, pos), count_stack(stack, x), f);
                }
            },
            Inst::Recurse { group, target, .. } => {
                let k = call_cost(c, group);
                if n >= k {
                    let st = stack.push(ChoiceC::Rec(c));
                    lemma_run_cm_cv(prog, v, last, moved(c, target as int, pos), st, (n - k) as nat);
                }
            },
            Inst::GroupEnd { group } => {
                match ret_step(prog, stack, group) {
                    Some(Some((x, list))) => {
                        let k = ret_cost(c, list);
                        if n >= k {
                            let st = stack.push(ChoiceC::Rec(c));
                            lemma_run_cm_cv(prog, v, last, ret_config(x, c, list), st, (n - k) as nat);
                        }
                    },
                    Some(None) => {
                        lemma_run_cm_cv(prog, v, last, moved(c, c.pc + 1, pos), stack, f);
                    },
                    None => {},
                }
            },
            Inst::ScriptRun { reg } => {
                let k = sr_cost(c, reg);
                if n >= k {
                    if let Some(ok) = sr_next(prog, v, c, reg) {
                        if ok {
                            lemma_run_cm_cv(prog, v, last, moved(c, c.pc + 1, pos), stack, (n - k) as nat);
                        } else {
                            lemma_back_cm_cv(prog, v, last, stack, (n - k) as nat);
                        }
                    }
                }
            },
            Inst::ExtGrapheme => {
                match xg_next(prog, v, pos) {
                    Some(e) => {
                        lemma_run_cm_cv(prog, v, last, moved(c, c.pc + 1, e), stack, f);
                    },
                    None => {
                        lemma_back_cm_cv(prog, v, last, stack, f);
                    },
                }
            },
            Inst::AnyNewline => {
                match nl_next(prog, v, pos) {
                    Some(e) => {
                        lemma_run_cm_cv(prog, v, last, moved(c, c.pc + 1, e), stack, f);
                    },
                    None => {
                        lemma_back_cm_cv(prog, v, last, stack, f);
                    },
                }
            },
            Inst::Callout(_) => {
                lemma_run_cm_cv(prog, v, last, moved(c, c.pc + 1, pos), stack, f);
            },
            Inst::LiteralAlt { first, count } => {
                match super::spec_lalt::lalt_spec(prog.literals@, v.s, pos, first, count) {
                    Some(e) => {
                        lemma_run_cm_cv(prog, v, last, moved(c, c.pc + 1, e), stack, f);
                    },
                    None => {
                        lemma_back_cm_cv(prog, v, last, stack, f);
                    },
                }
            },
            // VS-wany.
            Inst::AnyWide { nl } => {
                match wany_spec(prog, v.s, pos, nl) {
                    Some(e) => {
                        lemma_run_cm_cv(prog, v, last, moved(c, c.pc + 1, e), stack, f);
                    },
                    None => {
                        lemma_back_cm_cv(prog, v, last, stack, f);
                    },
                }
            },
            // VS-nlw.
            Inst::NlWide => {
                match nlw_next(prog, v, pos) {
                    Some(e) => {
                        lemma_run_cm_cv(prog, v, last, moved(c, c.pc + 1, e), stack, f);
                    },
                    None => {
                        lemma_back_cm_cv(prog, v, last, stack, f);
                    },
                }
            },
            Inst::Split { first, second } => {
                lemma_run_cm_cv(prog, v, last, moved(c, first as int, pos), stack.push(ChoiceC::At(moved(c, second as int, pos))), f);
            },
            Inst::Fail => {
                lemma_back_cm_cv(prog, v, last, stack, f);
            },
            Inst::Match => {
                if !match_ok(state_view(v, c), pos) {
                    lemma_back_cm_cv(prog, v, last, stack, f);
                }
            },
            Inst::Assert(a) => {
                if anchor_spec(
                    a,
                    v.s,
                    v.whole,
                    v.true_end,
                    v.notbol,
                    v.noteol,
                    v.start_offset,
                    prog.newline,
                    prog.utf,
                    pos,
                ) {
                    lemma_run_cm_cv(prog, v, last, moved(c, c.pc + 1, pos), stack, f);
                } else {
                    lemma_back_cm_cv(prog, v, last, stack, f);
                }
            },
            Inst::WordBoundary { negated } => {
                if boundary_spec(prog.tables, v.s, v.floor, prog.utf, pos, negated) {
                    lemma_run_cm_cv(prog, v, last, moved(c, c.pc + 1, pos), stack, f);
                } else {
                    lemma_back_cm_cv(prog, v, last, stack, f);
                }
            },
            Inst::UcpWordBoundary { negated } => {
                if ucp_boundary_spec(v.s, v.floor, prog.utf, pos, negated) {
                    lemma_run_cm_cv(prog, v, last, moved(c, c.pc + 1, pos), stack, f);
                } else {
                    lemma_back_cm_cv(prog, v, last, stack, f);
                }
            },
            Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } | Inst::BackrefCaseless { .. } => {
                match ref_next_c(prog, v, c, inst) {
                    Some(Some(e)) => {
                        lemma_run_cm_cv(prog, v, last, moved(c, c.pc + 1, e), stack, f);
                    },
                    Some(None) => {
                        lemma_back_cm_cv(prog, v, last, stack, f);
                    },
                    None => {},
                }
            },
            Inst::RepeatOne { min, max, mode } => {
                lemma_rep_cm_cv(
                    prog,
                    v,
                    last,
                    c,
                    if super::xrep::xg_rep(prog, c.pc) {
                        super::xrep::xrep_start(prog, v.s, v.floor, c.pc, pos, min, max, mode)
                    } else if super::nlrep::nl_rep(prog, c.pc) {
                        super::nlrep::nrep_start(prog, v.s, c.pc, pos, min, max, mode)
                    } else {
                        rep_start(prog, v.s, c.pc, pos, min, max, mode)
                    },
                    stack,
                    f,
                );
            },
            _ => {
                assert(mark_name(prog, c.pc) is None);
                if local_item(inst) {
                    match local_item_spec(prog, v.s, pos, inst) {
                        Some(e) => {
                            lemma_run_cm_cv(prog, v, last, moved(c, c.pc + 1, e), stack, f);
                        },
                        None => {
                            lemma_back_cm_cv(prog, v, last, stack, f);
                        },
                    }
                } else if state_inst(inst) {
                    if let Some(x) = state_step(inst, c) {
                        lemma_run_cm_cv(prog, v, last, x, stack, f);
                    }
                } else if look1_at(prog, c.pc) {
                    if look1_holds(prog, v, c.pc, pos) {
                        lemma_run_cm_cv(prog, v, last, moved(c, c.pc + 3, pos), stack, f);
                    } else {
                        lemma_back_cm_cv(prog, v, last, stack, f);
                    }
                } else if verb_kind(prog, c.pc) is Some {
                    lemma_run_cm_cv(prog, v, last, moved(c, c.pc + 1, pos), stack.push(ChoiceC::Verb(c)), f);
                } else if accept_at(prog, c.pc) {
                    if accept_end(prog, v, c, stack) is None {
                        match accept_step(prog, v, c, stack) {
                            GroupNext::Go(x, st) => {
                                lemma_run_cm_cv(prog, v, last, x, st, f);
                            },
                            GroupNext::Back(st) => {
                                lemma_back_cm_cv(prog, v, last, st, f);
                            },
                            GroupNext::Stuck => {},
                        }
                    }
                } else {
                    let gs = match group_step(prog, v, c, stack) {
                        GroupNext::Stuck => cond_step(prog, v, c, stack),
                        s => s,
                    };
                    match gs {
                        GroupNext::Go(x, st) => {
                            lemma_run_cm_cv(prog, v, last, x, st, f);
                        },
                        GroupNext::Back(st) => {
                            lemma_back_cm_cv(prog, v, last, st, f);
                        },
                        // VS-napl: a non-atomic lookaround's step, for its
                        // cost.
                        GroupNext::Stuck => {
                            let k = super::spec_napl::napl_cost(prog, c);
                            if n >= k {
                                match super::spec_napl::napl_step(prog, v, c, stack) {
                                    GroupNext::Go(x, st) => {
                                        lemma_run_cm_cv(prog, v, last, x, st, (n - k) as nat);
                                    },
                                    GroupNext::Back(st) => {
                                        lemma_back_cm_cv(prog, v, last, st, (n - k) as nat);
                                    },
                                    // VS-scs: a scan_substring's step, as in
                                    // both runs.
                                    GroupNext::Stuck => {
                                        let q = super::spec_scs::scs_cost(prog, c);
                                        if n >= q {
                                            match super::spec_scs::scs_step(prog, v, c, stack) {
                                                super::spec_scs::ScsNext::Go(w, x, st) => {
                                                    lemma_run_cm_cv(prog, w, last, x, st, (n - q) as nat);
                                                },
                                                super::spec_scs::ScsNext::Back(st) => {
                                                    lemma_back_cm_cv(prog, v, last, st, (n - q) as nat);
                                                },
                                                super::spec_scs::ScsNext::Stuck => {},
                                            }
                                        }
                                    },
                                }
                            }
                        },
                    }
                }
            },
        }
    }
}

/// [`lemma_run_cm_cv`] for backtracking.
pub(crate) proof fn lemma_back_cm_cv<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, last: int, stack: Seq<ChoiceC>, n: nat)
    requires
        no_mark(prog),
        // VS-skipname: nor a `(*SKIP:NAME)`, which `vm_run_cv` does not run.
        no_skip_name(prog),
        // VS-vlb: `vm_run_cm` has no variable-length lookbehind's step.
        super::spec_vlb::no_vlb(prog),
    ensures
        ended_of(vm_back_cm(prog, v, last, stack, n)) == vm_back_cv(prog, v, stack, n),
        vm_back_cm(prog, v, last, stack, n) matches Some((_, p)) ==> p.last == last,
    decreases n, 1nat,
{
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
    if stack.len() > 0 {
        match stack.last() {
            ChoiceC::At(x) => {
                lemma_run_cm_cv(prog, v, last, x, stack.drop_last(), n);
            },
            ChoiceC::Rep(x, aux) => {
                if n > 0 {
                    lemma_rep_cm_cv(
                        prog,
                        v,
                        last,
                        x,
                        if super::xrep::xg_rep(prog, x.pc) {
                            super::xrep::xrep_back(prog, v.s, v.floor, x.pc, x.pos, aux)
                        } else if super::nlrep::nl_rep(prog, x.pc) {
                            super::nlrep::nrep_back(prog, v.s, x.pc, x.pos, aux)
                        } else {
                            rep_back(prog, v.s, x.pc, x.pos, aux)
                        },
                        stack.drop_last(),
                        (n - 1) as nat,
                    );
                }
            },
            ChoiceC::Mark(x, k) => {
                if mark_neg(prog, x, k) {
                    lemma_run_cm_cv(prog, v, last, moved(x, prog.insts@[x.pc]->end as int + 1, x.pos), stack.drop_last(), n);
                } else if mark_cond(prog, x, k) {
                    lemma_run_cm_cv(prog, v, last, moved(x, cond_target(prog, x.pc, false), x.pos), stack.drop_last(), n);
                } else if n > 0 {
                    lemma_back_cm_cv(prog, super::spec_scs::back_view(v, stack.last()), last, stack.drop_last(), (n - 1) as nat);
                }
            },
            ChoiceC::Verb(x) => {
                assert(mark_name(prog, x.pc) is None);
                if n > 0 {
                    if let Some(k) = verb_kind(prog, x.pc) {
                        if k is Branch || k is GroupEnd {
                            lemma_back_cm_cv(prog, v, last, stack.drop_last(), (n - 1) as nat);
                        } else {
                            let b = verb_boundary(prog, stack.drop_last(), k is Then, x.pc, 0);
                            if b >= 0 {
                                lemma_back_cm_cv(prog, v, last, stack.subrange(0, b + 1), (n - 1) as nat);
                            }
                        }
                    }
                }
            },
            ChoiceC::Rec(_) => {
                if n > 0 {
                    lemma_back_cm_cv(prog, v, last, stack.drop_last(), (n - 1) as nat);
                }
            },
        }
    }
}

/// [`lemma_run_cm_cv`] for a `RepeatOne`'s answer.
pub(crate) proof fn lemma_rep_cm_cv<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    rn: RepNext,
    stack: Seq<ChoiceC>,
    n: nat,
)
    requires
        no_mark(prog),
        // VS-skipname: nor a `(*SKIP:NAME)`, which `vm_run_cv` does not run.
        no_skip_name(prog),
        // VS-vlb: `vm_run_cm` has no variable-length lookbehind's step.
        super::spec_vlb::no_vlb(prog),
    ensures
        ended_of(vm_rep_cm(prog, v, last, c, rn, stack, n)) == vm_rep_cv(prog, v, c, rn, stack, n),
        vm_rep_cm(prog, v, last, c, rn, stack, n) matches Some((_, p)) ==> p.last == last,
    decreases n, 2nat,
{
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
    match rn {
        RepNext::Go(e, ch) => {
            lemma_run_cm_cv(prog, v, last, moved(c, c.pc + 2, e), push_lift(stack, ch, c), n);
        },
        RepNext::Fail => {
            lemma_back_cm_cv(prog, v, last, stack, n);
        },
        RepNext::Stuck => {},
    }
}

/// [`verb_kind_m`] is [`verb_kind`] wherever `verb_kind` names a kind
/// (VS-mark-b, part 2): an unnamed verb sets no mark. And a mark-setting
/// verb ([`mark_name`]) has a kind of the run with marks, [`VerbKind::Mark`]
/// exactly for `(*MARK:NAME)`.
pub(crate) proof fn lemma_verb_kind_m<U>(prog: Program<U>, pc: int)
    ensures
        verb_kind(prog, pc) is Some ==> mark_name(prog, pc) is None && verb_kind_m(prog, pc) == verb_kind(prog, pc),
        mark_name(prog, pc) is Some ==> verb_kind(prog, pc) is None && verb_kind_m(prog, pc) is Some && (verb_kind_m(
            prog,
            pc,
        ) == Some(VerbKind::Mark) <==> prog.insts@[pc] matches Inst::Verb { verb: Verb::Mark, .. }),
        verb_kind_m(prog, pc) is Some ==> 0 <= pc < prog.insts@.len() && prog.insts@[pc] is Verb,
        verb_kind_m(prog, pc) == Some(VerbKind::Mark) ==> mark_name(prog, pc) is Some,
{
}

/// A mark-setting verb at `c`'s place in the run with marks (VS-mark-b,
/// part 2): one step sets the config's mark and the last mark and pushes
/// its choice point with the mark set, on past it at the same place, as
/// `verbs::step` runs `set_mark` then `push`.
pub(crate) proof fn lemma_run_cm_mark<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    stack: Seq<ChoiceC>,
    k: nat,
)
    requires
        mark_name(prog, c.pc) is Some,
    ensures
        vm_run_cm(prog, v, last, c, stack, 0) is None,
        vm_run_cm(prog, v, last, c, stack, k + 1) == vm_run_cm(
            prog,
            v,
            last_set(prog, c.pc, last),
            moved(mark_set(prog, c), c.pc + 1, c.pos),
            stack.push(ChoiceC::Verb(mark_set(prog, c))),
            k,
        ),
{
    reveal_with_fuel(vm_run_cm, 1);
    lemma_verb_kind_m(prog, c.pc);
    assert(prog.insts@[c.pc] is Verb);
    assert(!look1_at(prog, c.pc));
}

/// Backtracking in the run with marks onto a `(*MARK)`'s choice point
/// (VS-mark-b, part 2) goes on below it, a step on, the last mark kept,
/// as `verbs::backtrack` goes on past a mark's frame.
pub(crate) proof fn lemma_back_cm_mark<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, last: int, stack: Seq<ChoiceC>, k: nat)
    requires
        stack.len() > 0,
        stack.last() matches ChoiceC::Verb(x) && verb_kind_m(prog, x.pc) == Some(VerbKind::Mark),
    ensures
        vm_back_cm(prog, v, last, stack, 0) is None,
        vm_back_cm(prog, v, last, stack, k + 1) == vm_back_cm(prog, v, last, stack.drop_last(), k),
{
    reveal_with_fuel(vm_back_cm, 1);
}

/// Backtracking in the run with marks onto a verb's choice point whose
/// kind is the unnamed one (VS-mark-b, part 2): a named `(*COMMIT)`,
/// `(*PRUNE)` or `(*THEN)` acts as the unnamed one, with the last mark
/// carried. With no boundary the attempt ends with the verb's outcome and
/// its marks; with one, backtracking goes on onto it, a step on.
pub(crate) proof fn lemma_back_cm_cut<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, last: int, stack: Seq<ChoiceC>, k: nat)
    requires
        stack.len() > 0,
        stack.last() matches ChoiceC::Verb(x) && verb_kind_m(prog, x.pc) matches Some(kd) && !(kd is Branch || kd is GroupEnd
            || kd is Mark),
    ensures
        ({
            let x = stack.last()->Verb_0;
            let kd = verb_kind_m(prog, x.pc)->0;
            let b = verb_boundary(prog, stack.drop_last(), kd is Then, x.pc, 0);
            &&& b < 0 ==> vm_back_cm(prog, v, last, stack, k + 1) == Some(marked(verb_end(kd, x), x, last))
            &&& b >= 0 ==> vm_back_cm(prog, v, last, stack, k + 1) == vm_back_cm(
                prog,
                v,
                last,
                stack.subrange(0, b + 1),
                k,
            )
        }),
{
    reveal_with_fuel(vm_back_cm, 1);
}

/// [`lemma_back_cv_at`] in the run with marks (VS-mark-b, part 2f):
/// backtracking onto a choice point runs from its snapshot, the last mark
/// carried.
pub(crate) proof fn lemma_back_cm_at<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, last: int, stack: Seq<ChoiceC>, k: nat)
    requires
        stack.len() > 0,
        stack.last() is At,
    ensures
        vm_back_cm(prog, v, last, stack, k) == vm_run_cm(prog, v, last, snap(stack.last()), stack.drop_last(), k),
{
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
}

/// [`lemma_back_cv_mark`] in the run with marks (VS-mark-b, part 2f): a
/// group's mark on top, the last mark carried.
pub(crate) proof fn lemma_back_cm_gmark<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, last: int, stack: Seq<ChoiceC>, k: nat)
    requires
        stack.len() > 0,
        stack.last() is Mark,
        // VS-scs: no restore marker, whose pop puts a view back.
        !super::spec_scs::is_restore(stack.last()),
    ensures
        stack.last() matches ChoiceC::Mark(x, kd) ==> (mark_neg(prog, x, kd) ==> vm_back_cm(prog, v, last, stack, k) == vm_run_cm(
            prog,
            v,
            last,
            moved(x, prog.insts@[x.pc]->end as int + 1, x.pos),
            stack.drop_last(),
            k,
        )),
        stack.last() matches ChoiceC::Mark(x, kd) ==> (!mark_neg(prog, x, kd) && !mark_cond(prog, x, kd) ==> vm_back_cm(
            prog,
            v,
            last,
            stack,
            k + 1,
        ) == vm_back_cm(prog, v, last, stack.drop_last(), k)),
        stack.last() matches ChoiceC::Mark(x, kd) ==> (!mark_neg(prog, x, kd) && !mark_cond(prog, x, kd) ==> vm_back_cm(
            prog,
            v,
            last,
            stack,
            0,
        ) is None),
        stack.last() matches ChoiceC::Mark(x, kd) ==> (mark_cond(prog, x, kd) ==> vm_back_cm(prog, v, last, stack, k) == vm_run_cm(
            prog,
            v,
            last,
            moved(x, cond_target(prog, x.pc, false), x.pos),
            stack.drop_last(),
            k,
        )),
{
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
    super::spec_scs::lemma_back_view(v, stack.last());
}

/// [`lemma_back_cv_rep`] in the run with marks (VS-mark-b, part 2f): a
/// repeat's frame on top, the last mark carried.
pub(crate) proof fn lemma_back_cm_rep<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, last: int, stack: Seq<ChoiceC>, k: nat)
    requires
        stack.len() > 0,
        stack.last() matches ChoiceC::Rep(_, _),
    ensures
        vm_back_cm(prog, v, last, stack, 0) is None,
        match stack.last() {
            ChoiceC::Rep(x, aux) => vm_back_cm(prog, v, last, stack, k + 1) == vm_rep_cm(
                prog,
                v,
                last,
                x,
                if super::nlrep::nl_rep(prog, x.pc) {
                    super::nlrep::nrep_back(prog, v.s, x.pc, x.pos, aux)
                } else {
                    super::xrep::xrep_back(prog, v.s, v.floor, x.pc, x.pos, aux)
                },
                stack.drop_last(),
                k,
            ),
            _ => true,
        },
        match stack.last() {
            ChoiceC::Rep(x, aux) => rep_local(prog, x.pc) ==> vm_back_cm(prog, v, last, stack, k + 1) == vm_rep_cm(
                prog,
                v,
                last,
                x,
                rep_back(prog, v.s, x.pc, x.pos, aux),
                stack.drop_last(),
                k,
            ),
            _ => true,
        },
{
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
    if let ChoiceC::Rep(x, _) = stack.last() {
        if super::xrep::xg_rep(prog, x.pc) {
            super::xrep::lemma_xg_rep_not_local(prog, x.pc);
        } else if super::nlrep::nl_rep(prog, x.pc) {
            super::nlrep::lemma_nl_rep_not_local(prog, x.pc);
        }
    }
}

/// [`lemma_back_cv_empty`] in the run with marks (VS-mark-b, part 2f):
/// with no choice point left, no match, its last mark the one carried.
pub(crate) proof fn lemma_back_cm_empty<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, last: int, stack: Seq<ChoiceC>, k: nat)
    requires
        stack.len() == 0,
    ensures
        vm_back_cm(prog, v, last, stack, k) == Some((Ended::NoMatch, MarkPair { mark: 0, last })),
{
    reveal_with_fuel(vm_back_cm, 1);
}

/// [`lemma_back_cv_rec`] in the run with marks (VS-mark-b, part 2f): a
/// recursion's mark on top backtracks on below it.
pub(crate) proof fn lemma_back_cm_rec<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, last: int, stack: Seq<ChoiceC>, k: nat)
    requires
        stack.len() > 0,
        stack.last() is Rec,
    ensures
        vm_back_cm(prog, v, last, stack, 0) is None,
        vm_back_cm(prog, v, last, stack, k + 1) == vm_back_cm(prog, v, last, stack.drop_last(), k),
{
    reveal_with_fuel(vm_back_cm, 1);
}

/// [`lemma_back_cv_verb`] in the run with marks (VS-mark-b, part 2f), for
/// a verb that sets no mark: its kind is [`verb_kind`]'s, and its step the
/// one `vm_back_cv` takes, the last mark carried, with no match's marks
/// where it ends.
pub(crate) proof fn lemma_back_cm_verb<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, last: int, stack: Seq<ChoiceC>, k: nat)
    requires
        stack.len() > 0,
        stack.last() is Verb,
        mark_name(prog, stack.last()->Verb_0.pc) is None,
    ensures
        vm_back_cm(prog, v, last, stack, 0) is None,
        ({
            let x = stack.last()->Verb_0;
            let d = stack.drop_last();
            match verb_kind(prog, x.pc) {
                Some(kd) => if kd is Branch || kd is GroupEnd {
                    vm_back_cm(prog, v, last, stack, k + 1) == vm_back_cm(prog, v, last, d, k)
                } else {
                    let b = verb_boundary(prog, d, kd is Then, x.pc, 0);
                    &&& b < 0 ==> vm_back_cm(prog, v, last, stack, k + 1) == Some(marked(verb_end(kd, x), x, last))
                    &&& b >= 0 ==> vm_back_cm(prog, v, last, stack, k + 1) == vm_back_cm(
                        prog,
                        v,
                        last,
                        stack.subrange(0, b + 1),
                        k,
                    )
                },
                // VS-skipname: a `(*SKIP:NAME)`'s is `lemma_back_cm_skip`'s.
                // Part 2: an inert one's is `lemma_back_cm_inert`'s.
                None => skip_named(prog, x.pc) is None && !inert_at(prog, x.pc) ==> vm_back_cm(prog, v, last, stack, k + 1)
                    is None,
            }
        }),
{
    reveal_with_fuel(vm_back_cm, 1);
    lemma_verb_kind_m(prog, stack.last()->Verb_0.pc);
}

/// Backtracking onto a `(*SKIP:NAME)`'s choice point in the run with marks
/// (VS-skipname): its search's step ([`skip_next`]), the last mark
/// carried, with no match's marks where the attempt ends.
pub(crate) proof fn lemma_back_cm_skip<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, last: int, stack: Seq<ChoiceC>, k: nat)
    requires
        stack.len() > 0,
        stack.last() is Verb,
        skip_named(prog, stack.last()->Verb_0.pc) is Some,
    ensures
        vm_back_cm(prog, v, last, stack, 0) is None,
        ({
            let x = stack.last()->Verb_0;
            match skip_next(prog, stack.drop_last(), skip_named(prog, x.pc)->0) {
                SkipNext::End(p) => vm_back_cm(prog, v, last, stack, k + 1) == Some(
                    (Ended::Skip(p), MarkPair { mark: 0, last }),
                ),
                SkipNext::Back(st) => vm_back_cm(prog, v, last, stack, k + 1) == vm_back_cm(prog, v, last, st, k),
                SkipNext::Stuck => vm_back_cm(prog, v, last, stack, k + 1) is None,
            }
        }),
{
    reveal_with_fuel(vm_back_cm, 1);
    assert(verb_kind_m(prog, stack.last()->Verb_0.pc) is None);
}

/// Backtracking onto an inert `(*SKIP:NAME)`'s choice point in the run
/// with marks (VS-skipname, part 2): on below it, the last mark carried,
/// as `verbs::backtrack` goes on past an inert frame.
pub(crate) proof fn lemma_back_cm_inert<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, last: int, stack: Seq<ChoiceC>, k: nat)
    requires
        stack.len() > 0,
        stack.last() is Verb,
        inert_at(prog, stack.last()->Verb_0.pc),
    ensures
        vm_back_cm(prog, v, last, stack, 0) is None,
        vm_back_cm(prog, v, last, stack, k + 1) == vm_back_cm(prog, v, last, stack.drop_last(), k),
{
    reveal_with_fuel(vm_back_cm, 1);
    assert(verb_kind_m(prog, stack.last()->Verb_0.pc) is None);
    assert(skip_named(prog, stack.last()->Verb_0.pc) is None);
}

// ---- Inert and active `(*SKIP:NAME)` choice points answer alike (VS-skipname, #1955) ----

/// The stacks `a` and `b` are the same but that a `(*SKIP:NAME)`'s choice
/// point of one may be inert in the other (#1955): pointwise equal once
/// both are made inert ([`inert_ch`]).
pub(crate) open spec fn inert_eq<U>(prog: Program<U>, a: Seq<ChoiceC>, b: Seq<ChoiceC>) -> bool {
    &&& a.len() == b.len()
    &&& forall|i: int| 0 <= i < a.len() ==> inert_ch(prog, #[trigger] a[i]) == inert_ch(prog, b[i])
}

/// The relation [`lemma_back_cm_sk`] keeps between a stack made inert
/// and one left active (#1955): [`inert_eq`], and wherever the two
/// differ, the search for the mark named `n` over the stack below finds
/// nothing, so that the active one's search finds nothing when
/// backtracking reaches it, and it goes on below, as past the inert one.
/// Opaque, so that the run's lemma does not unfold it.
#[verifier::opaque]
pub(crate) open spec fn sk_rel<U: CodeUnit>(prog: Program<U>, n: u32, a: Seq<ChoiceC>, b: Seq<ChoiceC>) -> bool {
    &&& inert_eq(prog, a, b)
    &&& forall|i: int| 0 <= i < a.len() && #[trigger] a[i] != b[i] ==> skip_search(prog, a.subrange(0, i), n) is NotFound
}

/// Two choice points equal once made inert (#1955): of one kind, equal
/// unless both are a verb's, and then the one a `(*SKIP:NAME)`'s and the
/// other its inert one, neither of them a verb [`verb_kind_m`] or
/// [`verb_kind`] names nor a `(*MARK)`'s. And [`inert_ch`] makes an inert
/// one no more inert.
pub(crate) proof fn lemma_inert_eq_ch<U>(prog: Program<U>, x: ChoiceC, y: ChoiceC)
    requires
        inert_ch(prog, x) == inert_ch(prog, y),
    ensures
        (x is Verb) == (y is Verb),
        !(x is Verb) ==> x == y,
        inert_ch(prog, inert_ch(prog, x)) == inert_ch(prog, x),
        x != y ==> x is Verb && ({
            let p = x->Verb_0.pc;
            let q = y->Verb_0.pc;
            &&& verb_kind_m(prog, p) is None && verb_kind_m(prog, q) is None
            &&& verb_kind(prog, p) is None && verb_kind(prog, q) is None
            &&& mark_only(prog, p) is None && mark_only(prog, q) is None
            &&& (skip_named(prog, p) is Some && skip_named(prog, q) is None && inert_at(prog, q)) || (skip_named(prog, q) is Some
                && skip_named(prog, p) is None && inert_at(prog, p))
        }),
{
    if let ChoiceC::Verb(c) = x {
        if skip_named(prog, c.pc) is Some {
            assert(skip_named(prog, inert_pc(c.pc)) is None);
        }
    }
    if let ChoiceC::Verb(c) = y {
        if skip_named(prog, c.pc) is Some {
            assert(skip_named(prog, inert_pc(c.pc)) is None);
        }
    }
}

/// [`inert_eq`] holds below any height (#1955).
pub(crate) proof fn lemma_ie_sub<U>(prog: Program<U>, a: Seq<ChoiceC>, b: Seq<ChoiceC>, i: int)
    requires
        inert_eq(prog, a, b),
        0 <= i <= a.len(),
    ensures
        inert_eq(prog, a.subrange(0, i), b.subrange(0, i)),
{
    assert forall|j: int| 0 <= j < i implies inert_ch(prog, #[trigger] a.subrange(0, i)[j]) == inert_ch(
        prog,
        b.subrange(0, i)[j],
    ) by {
        assert(a.subrange(0, i)[j] == a[j]);
        assert(b.subrange(0, i)[j] == b[j]);
    }
}

/// [`inert_eq`] stacks' tops are equal once made inert, and the stacks
/// below them are [`inert_eq`] (#1955).
proof fn lemma_ie_top<U>(prog: Program<U>, a: Seq<ChoiceC>, b: Seq<ChoiceC>)
    requires
        inert_eq(prog, a, b),
        a.len() > 0,
    ensures
        inert_ch(prog, a.last()) == inert_ch(prog, b.last()),
        inert_eq(prog, a.drop_last(), b.drop_last()),
{
    assert(a.last() == a[a.len() - 1]);
    assert(b.last() == b[b.len() - 1]);
    lemma_ie_sub(prog, a, b, a.len() - 1);
}

/// [`top_mark`] does not tell [`inert_eq`] stacks apart (#1955): it
/// passes over every verb's choice point.
pub(crate) proof fn lemma_ie_top_mark<U>(prog: Program<U>, a: Seq<ChoiceC>, b: Seq<ChoiceC>, look: bool)
    requires
        inert_eq(prog, a, b),
    ensures
        top_mark(a, look) == top_mark(b, look),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_ie_top(prog, a, b);
        lemma_inert_eq_ch(prog, a.last(), b.last());
        lemma_ie_top_mark(prog, a.drop_last(), b.drop_last(), look);
    }
}

/// [`super::spec_napl::top_open`] does not tell [`inert_eq`] stacks apart
/// (#1955): it passes over every verb's choice point.
pub(crate) proof fn lemma_ie_top_open<U>(prog: Program<U>, a: Seq<ChoiceC>, b: Seq<ChoiceC>, look: bool)
    requires
        inert_eq(prog, a, b),
    ensures
        super::spec_napl::top_open(a, look) == super::spec_napl::top_open(b, look),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_ie_top(prog, a, b);
        lemma_inert_eq_ch(prog, a.last(), b.last());
        if super::spec_napl::closes_c(a) {
            let q = snap(a.last()).pos;
            lemma_ie_sub(prog, a, b, q);
            lemma_ie_top_open(prog, a.subrange(0, q), b.subrange(0, q), look);
        } else {
            lemma_ie_top_open(prog, a.drop_last(), b.drop_last(), look);
        }
    }
}

/// [`accept_to`] does not tell [`inert_eq`] stacks apart (#1955).
pub(crate) proof fn lemma_ie_accept_to<U>(prog: Program<U>, a: Seq<ChoiceC>, b: Seq<ChoiceC>, pc: int, rets: nat)
    requires
        inert_eq(prog, a, b),
    ensures
        accept_to(prog, a, pc, rets) == accept_to(prog, b, pc, rets),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_ie_top(prog, a, b);
        lemma_inert_eq_ch(prog, a.last(), b.last());
        lemma_ie_accept_to(prog, a.drop_last(), b.drop_last(), pc, rets);
        lemma_ie_accept_to(prog, a.drop_last(), b.drop_last(), pc, rets + 1);
        if rets > 0 {
            lemma_ie_accept_to(prog, a.drop_last(), b.drop_last(), pc, (rets - 1) as nat);
        }
    }
}

/// [`skip_search`] does not tell [`inert_eq`] stacks apart (#1955): a
/// `(*SKIP:NAME)`'s choice point, active or inert, is no `(*MARK)`'s.
pub(crate) proof fn lemma_ie_skip_search<U: CodeUnit>(prog: Program<U>, a: Seq<ChoiceC>, b: Seq<ChoiceC>, name: u32)
    requires
        inert_eq(prog, a, b),
    ensures
        skip_search(prog, a, name) == skip_search(prog, b, name),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_ie_top(prog, a, b);
        lemma_inert_eq_ch(prog, a.last(), b.last());
        lemma_ie_skip_search(prog, a.drop_last(), b.drop_last(), name);
    }
}

/// [`rec_open`] does not tell [`inert_eq`] stacks apart: a recursion's
/// mark is no verb's choice point, so the two stacks hold the same ones
/// at the same places. The mark it finds is then the same on both:
/// [`inert_ch`] leaves a recursion's mark as it is.
pub(crate) proof fn lemma_ie_rec_open<U>(prog: Program<U>, a: Seq<ChoiceC>, b: Seq<ChoiceC>, d: nat)
    requires
        inert_eq(prog, a, b),
    ensures
        rec_open(prog, a, d) == rec_open(prog, b, d),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_ie_top(prog, a, b);
        lemma_inert_eq_ch(prog, a.last(), b.last());
        let a1 = a.drop_last();
        let b1 = b.drop_last();
        lemma_ie_rec_open(prog, a1, b1, d + 1);
        lemma_ie_rec_open(prog, a1, b1, d);
        if d > 0 {
            lemma_ie_rec_open(prog, a1, b1, (d - 1) as nat);
        }
    }
}

/// [`ret_step`] and [`cond_next_r`] do not tell [`inert_eq`] stacks
/// apart ([`lemma_ie_rec_open`]): what a `GroupEnd` and a recursion
/// condition read is the innermost recursion's mark, the same on both.
pub(crate) proof fn lemma_ie_rec_reads<U>(prog: Program<U>, a: Seq<ChoiceC>, b: Seq<ChoiceC>, c: Config, inst: Inst, group: u32)
    requires
        inert_eq(prog, a, b),
    ensures
        ret_step(prog, a, group) == ret_step(prog, b, group),
        cond_next_r(prog, c, a, inst) == cond_next_r(prog, c, b, inst),
{
    lemma_ie_rec_open(prog, a, b, 0);
}

/// [`verb_boundary`] does not tell [`inert_eq`] stacks apart (#1955): a
/// `(*SKIP:NAME)`'s choice point, active or inert, has no [`verb_kind`].
pub(crate) proof fn lemma_ie_boundary<U>(prog: Program<U>, a: Seq<ChoiceC>, b: Seq<ChoiceC>, then: bool, pc: int, ends: nat)
    requires
        inert_eq(prog, a, b),
    ensures
        verb_boundary(prog, a, then, pc, ends) == verb_boundary(prog, b, then, pc, ends),
    decreases a.len(), 1nat,
{
    if a.len() > 0 {
        lemma_ie_top(prog, a, b);
        lemma_inert_eq_ch(prog, a.last(), b.last());
        let (a1, b1) = (a.drop_last(), b.drop_last());
        lemma_ie_boundary(prog, a1, b1, then, pc, ends);
        lemma_ie_boundary(prog, a1, b1, then, pc, ends + 1);
        if ends > 0 {
            lemma_ie_boundary(prog, a1, b1, then, pc, (ends - 1) as nat);
        }
        lemma_ie_boundary_in(prog, a1, b1, then, pc, ends, 1);
    }
}

/// [`lemma_ie_boundary`] inside returned recursions.
pub(crate) proof fn lemma_ie_boundary_in<U>(
    prog: Program<U>,
    a: Seq<ChoiceC>,
    b: Seq<ChoiceC>,
    then: bool,
    pc: int,
    ends: nat,
    rets: nat,
)
    requires
        inert_eq(prog, a, b),
    ensures
        verb_boundary_in(prog, a, then, pc, ends, rets) == verb_boundary_in(prog, b, then, pc, ends, rets),
    decreases a.len(), 0nat,
{
    if a.len() > 0 {
        lemma_ie_top(prog, a, b);
        lemma_inert_eq_ch(prog, a.last(), b.last());
        let (a1, b1) = (a.drop_last(), b.drop_last());
        lemma_ie_boundary_in(prog, a1, b1, then, pc, ends, rets);
        lemma_ie_boundary_in(prog, a1, b1, then, pc, ends + 1, rets);
        lemma_ie_boundary_in(prog, a1, b1, then, pc, ends, rets + 1);
        if ends > 0 {
            lemma_ie_boundary_in(prog, a1, b1, then, pc, (ends - 1) as nat, rets);
        }
        if rets > 0 {
            lemma_ie_boundary_in(prog, a1, b1, then, pc, ends, (rets - 1) as nat);
        }
        lemma_ie_boundary(prog, a1, b1, then, pc, ends);
    }
}

/// [`sk_rel`] gives [`inert_eq`], and is kept below any height and by
/// pushing one choice point on both stacks (#1955).
pub(crate) proof fn lemma_sk_rel<U: CodeUnit>(prog: Program<U>, n: u32, a: Seq<ChoiceC>, b: Seq<ChoiceC>)
    requires
        sk_rel(prog, n, a, b),
    ensures
        inert_eq(prog, a, b),
        forall|i: int| 0 <= i <= a.len() ==> #[trigger] sk_rel(prog, n, a.subrange(0, i), b.subrange(0, i)),
        forall|x: ChoiceC| #[trigger] sk_rel(prog, n, a.push(x), b.push(x)),
        a.len() > 0 ==> sk_rel(prog, n, a.drop_last(), b.drop_last()),
{
    reveal(sk_rel);
    assert forall|i: int| 0 <= i <= a.len() implies #[trigger] sk_rel(prog, n, a.subrange(0, i), b.subrange(0, i)) by {
        lemma_ie_sub(prog, a, b, i);
        let (s, t) = (a.subrange(0, i), b.subrange(0, i));
        assert forall|j: int| 0 <= j < s.len() && #[trigger] s[j] != t[j] implies skip_search(prog, s.subrange(0, j), n) is NotFound by {
            assert(s[j] == a[j] && t[j] == b[j]);
            assert(s.subrange(0, j) =~= a.subrange(0, j));
        }
    }
    assert forall|x: ChoiceC| #[trigger] sk_rel(prog, n, a.push(x), b.push(x)) by {
        let (s, t) = (a.push(x), b.push(x));
        assert forall|j: int| 0 <= j < s.len() implies inert_ch(prog, #[trigger] s[j]) == inert_ch(prog, t[j]) by {
            if j < a.len() {
                assert(s[j] == a[j] && t[j] == b[j]);
            }
        }
        assert forall|j: int| 0 <= j < s.len() && #[trigger] s[j] != t[j] implies skip_search(prog, s.subrange(0, j), n) is NotFound by {
            assert(j < a.len());
            assert(s[j] == a[j] && t[j] == b[j]);
            assert(s.subrange(0, j) =~= a.subrange(0, j));
        }
    }
    if a.len() > 0 {
        assert(sk_rel(prog, n, a.subrange(0, a.len() - 1), b.subrange(0, a.len() - 1)));
    }
}

/// A stack is [`sk_rel`] to itself (#1955).
pub(crate) proof fn lemma_sk_refl<U: CodeUnit>(prog: Program<U>, n: u32, a: Seq<ChoiceC>)
    ensures
        sk_rel(prog, n, a, a),
{
    reveal(sk_rel);
}

/// [`sk_rel`] is symmetric (#1955): where the stacks differ, the search
/// below finds nothing over either, as [`skip_search`] does not tell
/// them apart.
pub(crate) proof fn lemma_sk_sym<U: CodeUnit>(prog: Program<U>, n: u32, a: Seq<ChoiceC>, b: Seq<ChoiceC>)
    requires
        sk_rel(prog, n, a, b),
    ensures
        sk_rel(prog, n, b, a),
{
    reveal(sk_rel);
    assert forall|i: int| 0 <= i < b.len() && #[trigger] b[i] != a[i] implies skip_search(prog, b.subrange(0, i), n) is NotFound by {
        assert(a[i] != b[i]);
        lemma_ie_sub(prog, a, b, i);
        lemma_ie_skip_search(prog, a.subrange(0, i), b.subrange(0, i), n);
    }
}

/// [`sk_rel`] stacks whose tops differ (#1955): the search below finds
/// nothing.
pub(crate) proof fn lemma_sk_top<U: CodeUnit>(prog: Program<U>, n: u32, a: Seq<ChoiceC>, b: Seq<ChoiceC>)
    requires
        sk_rel(prog, n, a, b),
        a.len() > 0,
        a.last() != b.last(),
    ensures
        skip_search(prog, a.drop_last(), n) is NotFound,
        skip_search(prog, b.drop_last(), n) is NotFound,
{
    reveal(sk_rel);
    let k = a.len() - 1;
    assert(a.last() == a[k] && b.last() == b[k]);
    assert(a[k] != b[k]);
    lemma_ie_top(prog, a, b);
    lemma_ie_skip_search(prog, a.drop_last(), b.drop_last(), n);
}

/// A not-found search over `b`, for a name that matches `n`, keeps
/// [`sk_rel`] with `b` made inert (#1955): the stacks are still equal
/// once made inert, and the search below any of `b`'s choice points
/// finds nothing ([`lemma_skip_search_sub`]), so neither does it below
/// `a`'s.
pub(crate) proof fn lemma_sk_unfound<U: CodeUnit>(prog: Program<U>, n: u32, a: Seq<ChoiceC>, b: Seq<ChoiceC>, m: u32)
    requires
        sk_rel(prog, n, a, b),
        skip_search(prog, b, m) is NotFound,
        names_match(prog, m, n),
    ensures
        sk_rel(prog, n, a, inert_c(prog, b)),
{
    reveal(sk_rel);
    let e = inert_c(prog, b);
    assert forall|i: int| 0 <= i < a.len() implies inert_ch(prog, #[trigger] a[i]) == inert_ch(prog, e[i]) by {
        lemma_inert_eq_ch(prog, a[i], b[i]);
        lemma_inert_eq_ch(prog, b[i], a[i]);
    }
    assert forall|i: int| 0 <= i < a.len() && #[trigger] a[i] != e[i] implies skip_search(prog, a.subrange(0, i), n) is NotFound by {
        lemma_skip_search_sub(prog, b, m, i);
        lemma_skip_search_name(prog, b.subrange(0, i), m, n);
        lemma_ie_sub(prog, a, b, i);
        lemma_ie_skip_search(prog, a.subrange(0, i), b.subrange(0, i), n);
    }
}

/// [`inert_eq`] stacks made inert are equal (#1955).
pub(crate) proof fn lemma_ie_inert<U>(prog: Program<U>, a: Seq<ChoiceC>, b: Seq<ChoiceC>)
    requires
        inert_eq(prog, a, b),
    ensures
        inert_c(prog, a) == inert_c(prog, b),
{
    assert(inert_c(prog, a) =~= inert_c(prog, b));
}

/// Two steps' answers over [`sk_rel`] stacks (#1955): the same answer,
/// the same config, and [`sk_rel`] stacks.
pub(crate) open spec fn sk_next<U: CodeUnit>(prog: Program<U>, n: u32, x: GroupNext, y: GroupNext) -> bool {
    match x {
        GroupNext::Go(c, s) => y matches GroupNext::Go(d, t) && c == d && sk_rel(prog, n, s, t),
        GroupNext::Back(s) => y matches GroupNext::Back(t) && sk_rel(prog, n, s, t),
        GroupNext::Stuck => y is Stuck,
    }
}

/// A choice point at `i` of [`inert_eq`] stacks that is no verb's is the
/// same in both (#1955).
proof fn lemma_ie_mark<U>(prog: Program<U>, a: Seq<ChoiceC>, b: Seq<ChoiceC>, i: int)
    requires
        inert_eq(prog, a, b),
        0 <= i < a.len(),
        !(a[i] is Verb),
    ensures
        a[i] == b[i],
{
    lemma_inert_eq_ch(prog, a[i], b[i]);
}

/// The group steps over [`sk_rel`] stacks (#1955): [`group_step`],
/// [`cond_step`], [`accept_step`] and [`accept_end`] answer alike, away
/// from a `LookStart` (a [`no_look`] program has none).
pub(crate) proof fn lemma_sk_group<U: CodeUnit>(
    prog: Program<U>,
    n: u32,
    v: AttemptView<U>,
    c: Config,
    a: Seq<ChoiceC>,
    b: Seq<ChoiceC>,
)
    requires
        sk_rel(prog, n, a, b),
        0 <= c.pc < prog.insts@.len(),
        !(prog.insts@[c.pc] is LookStart),
    ensures
        sk_next(prog, n, group_step(prog, v, c, a), group_step(prog, v, c, b)),
        sk_next(prog, n, cond_step(prog, v, c, a), cond_step(prog, v, c, b)),
        sk_next(prog, n, accept_step(prog, v, c, a), accept_step(prog, v, c, b)),
        accept_end(prog, v, c, a) == accept_end(prog, v, c, b),
{
    lemma_sk_rel(prog, n, a, b);
    lemma_ie_top_mark(prog, a, b, false);
    lemma_ie_top_mark(prog, a, b, true);
    lemma_top_mark(a, false);
    lemma_top_mark(a, true);
    lemma_ie_accept_to(prog, a, b, c.pc, 0);
    lemma_accept_to(prog, a, c.pc, 0);
    let i = top_mark(a, false);
    if 0 <= i {
        lemma_ie_mark(prog, a, b, i);
        assert(sk_rel(prog, n, a.subrange(0, i), b.subrange(0, i)));
    }
    let t = top_mark(a, true);
    if 0 <= t {
        lemma_ie_mark(prog, a, b, t);
        assert(sk_rel(prog, n, a.subrange(0, t), b.subrange(0, t)));
    }
    let j = accept_to(prog, a, c.pc, 0);
    if 0 <= j {
        lemma_ie_mark(prog, a, b, j);
        assert(sk_rel(prog, n, a.subrange(0, j + 1), b.subrange(0, j + 1)));
    }
    assert(sk_rel(prog, n, a.push(ChoiceC::Mark(c, MarkKind::Atomic)), b.push(ChoiceC::Mark(c, MarkKind::Atomic))));
}

/// [`super::spec_napl::napl_step`] and [`super::spec_scs::scs_step`] over
/// [`sk_rel`] stacks (#1955): they answer alike, away from a `LookStart`.
pub(crate) proof fn lemma_sk_napl<U: CodeUnit>(
    prog: Program<U>,
    n: u32,
    v: AttemptView<U>,
    c: Config,
    a: Seq<ChoiceC>,
    b: Seq<ChoiceC>,
)
    requires
        sk_rel(prog, n, a, b),
        0 <= c.pc < prog.insts@.len(),
        !(prog.insts@[c.pc] is LookStart),
    ensures
        sk_next(prog, n, super::spec_napl::napl_step(prog, v, c, a), super::spec_napl::napl_step(prog, v, c, b)),
        match super::spec_scs::scs_step(prog, v, c, a) {
            super::spec_scs::ScsNext::Go(w, x, s) => super::spec_scs::scs_step(prog, v, c, b) matches super::spec_scs::ScsNext::Go(
                w2,
                x2,
                t,
            ) && w == w2 && x == x2 && sk_rel(prog, n, s, t),
            super::spec_scs::ScsNext::Back(s) => super::spec_scs::scs_step(prog, v, c, b) matches super::spec_scs::ScsNext::Back(t)
                && sk_rel(prog, n, s, t),
            super::spec_scs::ScsNext::Stuck => super::spec_scs::scs_step(prog, v, c, b) is Stuck,
        },
{
    reveal(super::spec_napl::napl_step);
    reveal(super::spec_scs::scs_step);
    lemma_sk_rel(prog, n, a, b);
    lemma_ie_top_open(prog, a, b, false);
    lemma_ie_top_open(prog, a, b, true);
    super::spec_napl::lemma_top_open(a, false);
    super::spec_napl::lemma_top_open(a, true);
    let i = super::spec_napl::top_open(a, false);
    if 0 <= i {
        lemma_ie_mark(prog, a, b, i);
        assert(sk_rel(prog, n, a.subrange(0, i), b.subrange(0, i)));
    }
    let t = super::spec_napl::top_open(a, true);
    if 0 <= t {
        lemma_ie_mark(prog, a, b, t);
        assert(sk_rel(prog, n, a.subrange(0, t), b.subrange(0, t)));
        assert(sk_rel(prog, n, a.push(super::spec_napl::closed_mark(c, t)), b.push(super::spec_napl::closed_mark(c, t))));
        if t + 1 < a.len() {
            lemma_inert_eq_ch(prog, a[t + 1], b[t + 1]);
            let r = super::spec_scs::restore_mark(c, v.s.len() as int, false, true);
            let s1 = a.push(r);
            let t1 = b.push(r);
            lemma_sk_rel(prog, n, s1, t1);
            assert(sk_rel(prog, n, s1.push(super::spec_napl::closed_mark(c, t)), t1.push(super::spec_napl::closed_mark(c, t))));
        }
    }
}

/// [`vm_run_cm`] over [`sk_rel`] stacks answers alike (#1955), both
/// marks included: in a program whose `(*SKIP:NAME)`s all name one mark
/// (`n` is one's name), with no lookaround, as [`specified_sk`] has
/// where there is a `(*SKIP:NAME)`. A recursion's marks are the same on
/// both stacks, so calls and returns step alike ([`lemma_ie_rec_reads`]).
pub(crate) proof fn lemma_run_cm_sk<U: CodeUnit>(
    prog: Program<U>,
    n: u32,
    p0: int,
    v: AttemptView<U>,
    last: int,
    c: Config,
    a: Seq<ChoiceC>,
    b: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        one_skip_name(prog),
        no_look(prog),
        skip_named(prog, p0) == Some(n),
        sk_rel(prog, n, a, b),
    ensures
        vm_run_cm(prog, v, last, c, a, fuel) == vm_run_cm(prog, v, last, c, b, fuel),
    decreases fuel, 1nat, 0nat,
{
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
    if fuel == 0 || !(0 <= c.pc < prog.insts@.len()) {
    } else {
        let f = (fuel - 1) as nat;
        let inst = prog.insts@[c.pc];
        let pos = c.pos;
        assert(!(inst is LookStart));
        lemma_sk_rel(prog, n, a, b);
        match inst {
            Inst::Jump(t) => {
                lemma_run_cm_sk(prog, n, p0, v, last, moved(c, t as int, pos), a, b, f);
            },
            // A call (#2329's follow-up): its mark goes on both stacks.
            Inst::Recurse { group, target, .. } => {
                if fuel >= call_cost(c, group) {
                    let x = ChoiceC::Rec(c);
                    lemma_run_cm_sk(prog, n, p0, v, last, moved(c, target as int, pos), a.push(x), b.push(x), (fuel - call_cost(c, group)) as nat);
                }
            },
            // A group's end: the innermost recursion is the same on both
            // stacks ([`lemma_ie_rec_reads`]), so both return alike.
            Inst::GroupEnd { group } => {
                lemma_ie_rec_reads(prog, a, b, c, inst, group);
                match ret_step(prog, a, group) {
                    Some(Some((x, list))) => {
                        if fuel >= ret_cost(c, list) {
                            let y = ChoiceC::Rec(c);
                            lemma_run_cm_sk(prog, n, p0, v, last, ret_config(x, c, list), a.push(y), b.push(y), (fuel - ret_cost(c, list)) as nat);
                        }
                    },
                    Some(None) => {
                        lemma_run_cm_sk(prog, n, p0, v, last, moved(c, c.pc + 1, pos), a, b, f);
                    },
                    None => {},
                }
            },
            Inst::Split { first, second } => {
                let x = ChoiceC::At(moved(c, second as int, pos));
                lemma_run_cm_sk(prog, n, p0, v, last, moved(c, first as int, pos), a.push(x), b.push(x), f);
            },
            Inst::Cond { .. } => {
                lemma_ie_rec_reads(prog, a, b, c, inst, 0);
                if let Some(t) = cond_next_r(prog, c, a, inst) {
                    lemma_run_cm_sk(prog, n, p0, v, last, moved(c, t, pos), a, b, f);
                }
            },
            Inst::Repeat { .. } | Inst::NullCheck { .. } => {
                if let Some((t, x)) = count_next_c(c, inst) {
                    if let Some(ch) = x {
                        assert(sk_rel(prog, n, a.push(ChoiceC::At(ch)), b.push(ChoiceC::At(ch))));
                    }
                    lemma_run_cm_sk(prog, n, p0, v, last, moved(c, t, pos), count_stack(a, x), count_stack(b, x), f);
                }
            },
            Inst::ScriptRun { reg } => {
                let k = sr_cost(c, reg);
                if fuel >= k {
                    if let Some(ok) = sr_next(prog, v, c, reg) {
                        if ok {
                            lemma_run_cm_sk(prog, n, p0, v, last, moved(c, c.pc + 1, pos), a, b, (fuel - k) as nat);
                        } else {
                            lemma_back_cm_sk(prog, n, p0, v, last, a, b, (fuel - k) as nat);
                        }
                    }
                }
            },
            Inst::RepeatOne { min, max, mode } => {
                lemma_rep_cm_sk(
                    prog,
                    n,
                    p0,
                    v,
                    last,
                    c,
                    if super::xrep::xg_rep(prog, c.pc) {
                        super::xrep::xrep_start(prog, v.s, v.floor, c.pc, pos, min, max, mode)
                    } else if super::nlrep::nl_rep(prog, c.pc) {
                        super::nlrep::nrep_start(prog, v.s, c.pc, pos, min, max, mode)
                    } else {
                        rep_start(prog, v.s, c.pc, pos, min, max, mode)
                    },
                    a,
                    b,
                    f,
                );
            },
            Inst::Fail | Inst::Match | Inst::Assert(_) | Inst::WordBoundary { .. } | Inst::UcpWordBoundary { .. }
            | Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } | Inst::BackrefCaseless { .. } | Inst::ExtGrapheme
            | Inst::AnyNewline | Inst::Callout(_) | Inst::LiteralAlt { .. } | Inst::AnyWide { .. } => {
                lemma_run_cm_sk_item(prog, n, p0, v, last, c, a, b, fuel);
            },
            // VS-nlw.
            Inst::NlWide => {
                lemma_run_cm_sk_item(prog, n, p0, v, last, c, a, b, fuel);
            },
            _ => {
                lemma_run_cm_sk_rest(prog, n, p0, v, last, c, a, b, fuel);
            },
        }
    }
}

/// The instructions [`vm_run_cm`] steps in an arm of their own that goes
/// on or backtracks with the stack as it is (#1955).
pub(crate) open spec fn sk_item(inst: Inst) -> bool {
    match inst {
        Inst::Fail | Inst::Match | Inst::Assert(_) | Inst::WordBoundary { .. } | Inst::UcpWordBoundary { .. }
        | Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } | Inst::BackrefCaseless { .. } | Inst::ExtGrapheme
        | Inst::AnyNewline | Inst::Callout(_) | Inst::LiteralAlt { .. } | Inst::AnyWide { .. } => true,
        // VS-nlw.
        Inst::NlWide => true,
        _ => false,
    }
}

/// The other instructions [`vm_run_cm`] steps in an arm of their own
/// (#1955).
pub(crate) open spec fn sk_flow(inst: Inst) -> bool {
    match inst {
        Inst::Jump(_) | Inst::Split { .. } | Inst::Cond { .. } | Inst::Repeat { .. } | Inst::NullCheck { .. }
        | Inst::ScriptRun { .. } | Inst::RepeatOne { .. } | Inst::Recurse { .. } | Inst::GroupEnd { .. } => true,
        _ => false,
    }
}

/// [`lemma_run_cm_sk`] at an item that goes on or backtracks with the
/// stack as it is.
proof fn lemma_run_cm_sk_item<U: CodeUnit>(
    prog: Program<U>,
    n: u32,
    p0: int,
    v: AttemptView<U>,
    last: int,
    c: Config,
    a: Seq<ChoiceC>,
    b: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        one_skip_name(prog),
        no_look(prog),
        skip_named(prog, p0) == Some(n),
        sk_rel(prog, n, a, b),
        fuel > 0,
        0 <= c.pc < prog.insts@.len(),
        sk_item(prog.insts@[c.pc]),
    ensures
        vm_run_cm(prog, v, last, c, a, fuel) == vm_run_cm(prog, v, last, c, b, fuel),
    decreases fuel, 0nat, 0nat,
{
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
    let f = (fuel - 1) as nat;
    let pos = c.pos;
    let inst = prog.insts@[c.pc];
    lemma_back_cm_sk(prog, n, p0, v, last, a, b, f);
    match inst {
        Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } | Inst::BackrefCaseless { .. } => {
            if let Some(Some(e)) = ref_next_c(prog, v, c, inst) {
                lemma_run_cm_sk(prog, n, p0, v, last, moved(c, c.pc + 1, e), a, b, f);
            }
        },
        Inst::ExtGrapheme => {
            if let Some(e) = xg_next(prog, v, pos) {
                lemma_run_cm_sk(prog, n, p0, v, last, moved(c, c.pc + 1, e), a, b, f);
            }
        },
        Inst::AnyNewline => {
            if let Some(e) = nl_next(prog, v, pos) {
                lemma_run_cm_sk(prog, n, p0, v, last, moved(c, c.pc + 1, e), a, b, f);
            }
        },
        Inst::LiteralAlt { first, count } => {
            if let Some(e) = super::spec_lalt::lalt_spec(prog.literals@, v.s, pos, first, count) {
                lemma_run_cm_sk(prog, n, p0, v, last, moved(c, c.pc + 1, e), a, b, f);
            }
        },
        Inst::AnyWide { nl } => {
            if let Some(e) = wany_spec(prog, v.s, pos, nl) {
                lemma_run_cm_sk(prog, n, p0, v, last, moved(c, c.pc + 1, e), a, b, f);
            }
        },
        // VS-nlw.
        Inst::NlWide => {
            if let Some(e) = nlw_next(prog, v, pos) {
                lemma_run_cm_sk(prog, n, p0, v, last, moved(c, c.pc + 1, e), a, b, f);
            }
        },
        _ => {
            lemma_run_cm_sk(prog, n, p0, v, last, moved(c, c.pc + 1, pos), a, b, f);
        },
    }
}

/// [`lemma_run_cm_sk`] at the instructions of [`vm_run_cm`]'s last arm:
/// a local item, a state item, a one-step lookaround, a verb,
/// `(*ACCEPT)` and the group steps.
proof fn lemma_run_cm_sk_rest<U: CodeUnit>(
    prog: Program<U>,
    n: u32,
    p0: int,
    v: AttemptView<U>,
    last: int,
    c: Config,
    a: Seq<ChoiceC>,
    b: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        one_skip_name(prog),
        no_look(prog),
        skip_named(prog, p0) == Some(n),
        sk_rel(prog, n, a, b),
        fuel > 0,
        0 <= c.pc < prog.insts@.len(),
        !sk_item(prog.insts@[c.pc]),
        !sk_flow(prog.insts@[c.pc]),
        !(prog.insts@[c.pc] is LookStart),
    ensures
        vm_run_cm(prog, v, last, c, a, fuel) == vm_run_cm(prog, v, last, c, b, fuel),
    decreases fuel, 0nat, 0nat,
{
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
    let f = (fuel - 1) as nat;
    let pos = c.pos;
    let inst = prog.insts@[c.pc];
    lemma_sk_rel(prog, n, a, b);
    if local_item(inst) {
        lemma_back_cm_sk(prog, n, p0, v, last, a, b, f);
        if let Some(e) = local_item_spec(prog, v.s, pos, inst) {
            lemma_run_cm_sk(prog, n, p0, v, last, moved(c, c.pc + 1, e), a, b, f);
        }
    } else if state_inst(inst) {
        if let Some(x) = state_step(inst, c) {
            lemma_run_cm_sk(prog, n, p0, v, last, x, a, b, f);
        }
    } else if look1_at(prog, c.pc) {
        lemma_back_cm_sk(prog, n, p0, v, last, a, b, f);
        lemma_run_cm_sk(prog, n, p0, v, last, moved(c, c.pc + 3, pos), a, b, f);
    } else if verb_kind_m(prog, c.pc) is Some || skip_named(prog, c.pc) is Some {
        let x = ChoiceC::Verb(mark_set(prog, c));
        lemma_run_cm_sk(
            prog,
            n,
            p0,
            v,
            last_set(prog, c.pc, last),
            moved(mark_set(prog, c), c.pc + 1, pos),
            a.push(x),
            b.push(x),
            f,
        );
    } else {
        lemma_sk_group(prog, n, v, c, a, b);
        if accept_at(prog, c.pc) {
            if accept_end(prog, v, c, a) is None {
                lemma_sk_go(prog, n, p0, v, last, accept_step(prog, v, c, a), accept_step(prog, v, c, b), f);
            }
        } else {
            lemma_sk_go(prog, n, p0, v, last, group_step(prog, v, c, a), group_step(prog, v, c, b), f);
            if group_step(prog, v, c, a) is Stuck {
                lemma_sk_go(prog, n, p0, v, last, cond_step(prog, v, c, a), cond_step(prog, v, c, b), f);
                if cond_step(prog, v, c, a) is Stuck {
                    let k = super::spec_napl::napl_cost(prog, c);
                    if fuel >= k {
                        lemma_sk_napl(prog, n, v, c, a, b);
                        let g = (fuel - k) as nat;
                        lemma_sk_go(
                            prog,
                            n,
                            p0,
                            v,
                            last,
                            super::spec_napl::napl_step(prog, v, c, a),
                            super::spec_napl::napl_step(prog, v, c, b),
                            g,
                        );
                        if super::spec_napl::napl_step(prog, v, c, a) is Stuck {
                            let q = super::spec_scs::scs_cost(prog, c);
                            if fuel >= q {
                                let h = (fuel - q) as nat;
                                match super::spec_scs::scs_step(prog, v, c, a) {
                                    super::spec_scs::ScsNext::Go(w, x, s) => {
                                        let t = super::spec_scs::scs_step(prog, v, c, b)->Go_2;
                                        lemma_run_cm_sk(prog, n, p0, w, last, x, s, t, h);
                                    },
                                    super::spec_scs::ScsNext::Back(s) => {
                                        let t = super::spec_scs::scs_step(prog, v, c, b)->Back_0;
                                        lemma_back_cm_sk(prog, n, p0, v, last, s, t, h);
                                    },
                                    super::spec_scs::ScsNext::Stuck => {},
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

/// A group step's answers over [`sk_rel`] stacks ([`sk_next`]) go on
/// alike (#1955): both runs, or both backtrackings, answer alike.
proof fn lemma_sk_go<U: CodeUnit>(
    prog: Program<U>,
    n: u32,
    p0: int,
    v: AttemptView<U>,
    last: int,
    x: GroupNext,
    y: GroupNext,
    fuel: nat,
)
    requires
        one_skip_name(prog),
        no_look(prog),
        skip_named(prog, p0) == Some(n),
        sk_next(prog, n, x, y),
    ensures
        x matches GroupNext::Go(c, s) ==> vm_run_cm(prog, v, last, c, s, fuel) == vm_run_cm(
            prog,
            v,
            last,
            y->Go_0,
            y->Go_1,
            fuel,
        ),
        x matches GroupNext::Back(s) ==> vm_back_cm(prog, v, last, s, fuel) == vm_back_cm(prog, v, last, y->Back_0, fuel),
    decreases fuel, 2nat, 0nat,
{
    match x {
        GroupNext::Go(c, s) => {
            lemma_run_cm_sk(prog, n, p0, v, last, c, s, y->Go_1, fuel);
        },
        GroupNext::Back(s) => {
            lemma_back_cm_sk(prog, n, p0, v, last, s, y->Back_0, fuel);
        },
        GroupNext::Stuck => {},
    }
}

/// [`lemma_run_cm_sk`] for backtracking: onto a choice point both stacks
/// share, as [`vm_back_cm`] steps; onto one that is inert on one and
/// active on the other, the active one's search finds nothing
/// ([`sk_rel`]), and both go on below it, the active side's stack made
/// inert ([`lemma_sk_unfound`]).
pub(crate) proof fn lemma_back_cm_sk<U: CodeUnit>(
    prog: Program<U>,
    n: u32,
    p0: int,
    v: AttemptView<U>,
    last: int,
    a: Seq<ChoiceC>,
    b: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        one_skip_name(prog),
        no_look(prog),
        skip_named(prog, p0) == Some(n),
        sk_rel(prog, n, a, b),
    ensures
        vm_back_cm(prog, v, last, a, fuel) == vm_back_cm(prog, v, last, b, fuel),
    decreases fuel, 1nat, 1nat,
{
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
    lemma_sk_rel(prog, n, a, b);
    if a.len() > 0 {
        lemma_ie_top(prog, a, b);
        let x = a.last();
        let y = b.last();
        lemma_inert_eq_ch(prog, x, y);
        let a1 = a.drop_last();
        let b1 = b.drop_last();
        if x == y {
            match x {
                ChoiceC::At(z) => {
                    lemma_run_cm_sk(prog, n, p0, v, last, z, a1, b1, fuel);
                },
                ChoiceC::Rep(z, aux) => {
                    if fuel > 0 {
                        lemma_rep_cm_sk(
                            prog,
                            n,
                            p0,
                            v,
                            last,
                            z,
                            if super::xrep::xg_rep(prog, z.pc) {
                                super::xrep::xrep_back(prog, v.s, v.floor, z.pc, z.pos, aux)
                            } else if super::nlrep::nl_rep(prog, z.pc) {
                                super::nlrep::nrep_back(prog, v.s, z.pc, z.pos, aux)
                            } else {
                                rep_back(prog, v.s, z.pc, z.pos, aux)
                            },
                            a1,
                            b1,
                            (fuel - 1) as nat,
                        );
                    }
                },
                ChoiceC::Mark(z, k) => {
                    if mark_neg(prog, z, k) {
                        lemma_run_cm_sk(prog, n, p0, v, last, moved(z, prog.insts@[z.pc]->end as int + 1, z.pos), a1, b1, fuel);
                    } else if mark_cond(prog, z, k) {
                        lemma_run_cm_sk(prog, n, p0, v, last, moved(z, cond_target(prog, z.pc, false), z.pos), a1, b1, fuel);
                    } else if fuel > 0 {
                        lemma_back_cm_sk(prog, n, p0, super::spec_scs::back_view(v, x), last, a1, b1, (fuel - 1) as nat);
                    }
                },
                ChoiceC::Verb(_) => {
                    if fuel > 0 {
                        lemma_back_cm_sk_verb(prog, n, p0, v, last, a, b, fuel);
                    }
                },
                ChoiceC::Rec(_) => {
                    if fuel > 0 {
                        lemma_back_cm_sk(prog, n, p0, v, last, a1, b1, (fuel - 1) as nat);
                    }
                },
            }
        } else if fuel > 0 {
            let f = (fuel - 1) as nat;
            lemma_sk_top(prog, n, a, b);
            if skip_named(prog, y->Verb_0.pc) is Some {
                // `a`'s top is inert, `b`'s active: its search finds
                // nothing, and `b` goes on below it made inert.
                let m = skip_named(prog, y->Verb_0.pc)->0;
                assert(names_match(prog, n, m));
                assert(names_match(prog, m, n));
                lemma_skip_search_name(prog, b1, n, m);
                lemma_sk_unfound(prog, n, a1, b1, m);
                lemma_back_cm_sk(prog, n, p0, v, last, a1, inert_c(prog, b1), f);
            } else {
                // `a`'s top is active, `b`'s inert.
                let m = skip_named(prog, x->Verb_0.pc)->0;
                assert(names_match(prog, n, m));
                assert(names_match(prog, m, n));
                lemma_skip_search_name(prog, a1, n, m);
                lemma_sk_sym(prog, n, a1, b1);
                lemma_sk_unfound(prog, n, b1, a1, m);
                lemma_sk_sym(prog, n, b1, inert_c(prog, a1));
                lemma_back_cm_sk(prog, n, p0, v, last, inert_c(prog, a1), b1, f);
            }
        }
    } else {
        assert(b.len() == 0);
    }
}

/// [`lemma_back_cm_sk`] onto the same verb's choice point on both stacks.
proof fn lemma_back_cm_sk_verb<U: CodeUnit>(
    prog: Program<U>,
    n: u32,
    p0: int,
    v: AttemptView<U>,
    last: int,
    a: Seq<ChoiceC>,
    b: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        one_skip_name(prog),
        no_look(prog),
        skip_named(prog, p0) == Some(n),
        sk_rel(prog, n, a, b),
        fuel > 0,
        a.len() > 0,
        a.last() is Verb,
        a.last() == b.last(),
    ensures
        vm_back_cm(prog, v, last, a, fuel) == vm_back_cm(prog, v, last, b, fuel),
    decreases fuel, 0nat, 1nat,
{
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
    lemma_sk_rel(prog, n, a, b);
    let x = a.last()->Verb_0;
    let f = (fuel - 1) as nat;
    let a1 = a.drop_last();
    let b1 = b.drop_last();
    lemma_ie_top(prog, a, b);
    match verb_kind_m(prog, x.pc) {
        Some(k) => {
            if k is Branch || k is GroupEnd || k is Mark {
                lemma_back_cm_sk(prog, n, p0, v, last, a1, b1, f);
            } else {
                lemma_ie_boundary(prog, a1, b1, k is Then, x.pc, 0);
                let bd = verb_boundary(prog, a1, k is Then, x.pc, 0);
                lemma_verb_boundary(prog, a1, k is Then, x.pc, 0);
                if bd >= 0 {
                    assert(a.subrange(0, bd + 1) =~= a1.subrange(0, bd + 1));
                    assert(b.subrange(0, bd + 1) =~= b1.subrange(0, bd + 1));
                    lemma_back_cm_sk(prog, n, p0, v, last, a.subrange(0, bd + 1), b.subrange(0, bd + 1), f);
                }
            }
        },
        None => match skip_named(prog, x.pc) {
            Some(m) => {
                lemma_ie_skip_search(prog, a1, b1, m);
                lemma_skip_search(prog, a1, m);
                match skip_search(prog, a1, m) {
                    SkipFound::Mark(at) => {
                        lemma_inert_eq_ch(prog, a1[at], b1[at]);
                        lemma_ie_sub(prog, a1, b1, at);
                        let y = snap(a1[at]);
                        lemma_ie_boundary(prog, a1.subrange(0, at), b1.subrange(0, at), false, y.pc, 0);
                        let bd = verb_boundary(prog, a1.subrange(0, at), false, y.pc, 0);
                        lemma_verb_boundary(prog, a1.subrange(0, at), false, y.pc, 0);
                        if bd >= 0 {
                            lemma_sk_rel(prog, n, a1, b1);
                            assert(sk_rel(prog, n, a1.subrange(0, bd + 1), b1.subrange(0, bd + 1)));
                            lemma_back_cm_sk(prog, n, p0, v, last, a1.subrange(0, bd + 1), b1.subrange(0, bd + 1), f);
                        }
                    },
                    SkipFound::NotFound => {
                        lemma_ie_inert(prog, a1, b1);
                    },
                    SkipFound::Call => {},
                }
            },
            None => {
                if inert_at(prog, x.pc) {
                    lemma_back_cm_sk(prog, n, p0, v, last, a1, b1, f);
                }
            },
        },
    }
}

/// [`lemma_run_cm_sk`] for a `RepeatOne`'s answer.
pub(crate) proof fn lemma_rep_cm_sk<U: CodeUnit>(
    prog: Program<U>,
    n: u32,
    p0: int,
    v: AttemptView<U>,
    last: int,
    c: Config,
    rn: RepNext,
    a: Seq<ChoiceC>,
    b: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        one_skip_name(prog),
        no_look(prog),
        skip_named(prog, p0) == Some(n),
        sk_rel(prog, n, a, b),
    ensures
        vm_rep_cm(prog, v, last, c, rn, a, fuel) == vm_rep_cm(prog, v, last, c, rn, b, fuel),
    decreases fuel, 3nat, 0nat,
{
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
    lemma_sk_rel(prog, n, a, b);
    match rn {
        RepNext::Go(e, ch) => {
            if let Some(h) = ch {
                assert(sk_rel(prog, n, a.push(lift(h, c)), b.push(lift(h, c))));
            }
            lemma_run_cm_sk(prog, n, p0, v, last, moved(c, c.pc + 2, e), push_lift(a, ch, c), push_lift(b, ch, c), fuel);
        },
        RepNext::Fail => {
            lemma_back_cm_sk(prog, n, p0, v, last, a, b, fuel);
        },
        RepNext::Stuck => {},
    }
}

/// Statement 13's equivalence (VS-skipname, #1955): in a [`specified_sk`]
/// program, once the search of the `(*SKIP:NAME)` at `pc` finds nothing
/// over `stack`, backtracking and running over `inert_c(prog, stack)`
/// (every `(*SKIP:NAME)`'s choice point there made inert, as
/// [`skip_next`]'s not-found arm leaves it and `verbs::make_inert` makes
/// the frames) answer as over `stack` itself, both marks included: as
/// leaving those choice points active would, which libpcre2 10.49's
/// re-run ignoring them gives.
pub(crate) proof fn lemma_skip_inert_eq<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    last: int,
    stack: Seq<ChoiceC>,
    pc: int,
    fuel: nat,
)
    requires
        specified_sk(prog),
        skip_named(prog, pc) is Some,
        skip_search(prog, stack, skip_named(prog, pc)->0) is NotFound,
    ensures
        vm_back_cm(prog, v, last, inert_c(prog, stack), fuel) == vm_back_cm(prog, v, last, stack, fuel),
        forall|c: Config|
            #[trigger] vm_run_cm(prog, v, last, c, inert_c(prog, stack), fuel) == vm_run_cm(prog, v, last, c, stack, fuel),
{
    reveal(specified_sk);
    let n = skip_named(prog, pc)->0;
    assert(!no_skip_name(prog)) by {
        assert(0 <= pc < prog.insts@.len());
    }
    let e = inert_c(prog, stack);
    assert(sk_rel(prog, n, stack, e)) by {
        reveal(sk_rel);
        assert forall|i: int| 0 <= i < stack.len() implies inert_ch(prog, #[trigger] stack[i]) == inert_ch(prog, e[i]) by {
            lemma_inert_eq_ch(prog, stack[i], stack[i]);
        }
        assert forall|i: int| 0 <= i < stack.len() && #[trigger] stack[i] != e[i] implies skip_search(
            prog,
            stack.subrange(0, i),
            n,
        ) is NotFound by {
            lemma_skip_search_sub(prog, stack, n, i);
        }
    }
    lemma_back_cm_sk(prog, n, pc, v, last, stack, e, fuel);
    assert forall|c: Config| #[trigger] vm_run_cm(prog, v, last, c, inert_c(prog, stack), fuel) == vm_run_cm(
        prog,
        v,
        last,
        c,
        stack,
        fuel,
    ) by {
        lemma_run_cm_sk(prog, n, pc, v, last, c, stack, e, fuel);
    }
}

/// A `(*SKIP:NAME)` at `c`'s place in the run with marks (VS-skipname):
/// one step pushes its choice point, the config and the last mark as they
/// are, on past it at the same place, as `verbs::step` pushes its frame.
pub(crate) proof fn lemma_run_cm_skip<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    stack: Seq<ChoiceC>,
    k: nat,
)
    requires
        skip_named(prog, c.pc) is Some,
    ensures
        vm_run_cm(prog, v, last, c, stack, 0) is None,
        vm_run_cm(prog, v, last, c, stack, k + 1) == vm_run_cm(
            prog,
            v,
            last,
            moved(c, c.pc + 1, c.pos),
            stack.push(ChoiceC::Verb(c)),
            k,
        ),
{
    reveal_with_fuel(vm_run_cm, 1);
    assert(mark_name(prog, c.pc) is None);
    assert(!local_item(prog.insts@[c.pc]));
    assert(!state_inst(prog.insts@[c.pc]));
    assert(!look1_at(prog, c.pc));
}

/// [`lemma_rep_cv_next`] in the run with marks (VS-mark-b, part 2f).
pub(crate) proof fn lemma_rep_cm_next<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    r: RepNext,
    stack: Seq<ChoiceC>,
    k: nat,
)
    ensures
        r matches RepNext::Go(e, ch) ==> vm_rep_cm(prog, v, last, c, r, stack, k) == vm_run_cm(
            prog,
            v,
            last,
            moved(c, c.pc + 2, e),
            push_lift(stack, ch, c),
            k,
        ),
        r is Fail ==> vm_rep_cm(prog, v, last, c, r, stack, k) == vm_back_cm(prog, v, last, stack, k),
{
    reveal_with_fuel(vm_rep_cm, 1);
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_back_cm, 1);
}

/// [`lemma_run_cv_sr`] in the run with marks (VS-mark-b, part 2d): a
/// script run's check sets no mark, so at every last mark it goes on past
/// the check or backtracks, each for the check's cost in fuel
/// ([`sr_cost`]), the last mark carried; with less fuel the run has not
/// ended.
pub(crate) proof fn lemma_run_cm_sr<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    stack: Seq<ChoiceC>,
    f: nat,
)
    requires
        sr_at(prog, c.pc),
    ensures
        sr_cost(c, prog.insts@[c.pc]->ScriptRun_reg) >= 1,
        vm_run_cm(prog, v, last, c, stack, f + sr_cost(c, prog.insts@[c.pc]->ScriptRun_reg)) == match sr_next(
            prog,
            v,
            c,
            prog.insts@[c.pc]->ScriptRun_reg,
        ) {
            Some(ok) => if ok {
                vm_run_cm(prog, v, last, moved(c, c.pc + 1, c.pos), stack, f)
            } else {
                vm_back_cm(prog, v, last, stack, f)
            },
            None => None,
        },
        vm_run_cm(prog, v, last, c, stack, (sr_cost(c, prog.insts@[c.pc]->ScriptRun_reg) - 1) as nat) is None,
{
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
    lemma_run_cv_sr(prog, v, c, stack, f);
}

/// `spec_napl::lemma_run_cv_napl` in the run with marks (VS-mark-b, part
/// 2d): at a group's start or end that neither [`group_step`] nor
/// [`cond_step`] takes, the run with marks at every last mark is
/// `spec_napl::napl_step`'s, for its cost in fuel
/// (`spec_napl::napl_cost`); the step sets no mark, so the last mark is
/// carried.
pub(crate) proof fn lemma_run_cm_napl<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    stack: Seq<ChoiceC>,
    k: nat,
)
    requires
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] is LookStart || prog.insts@[c.pc] is LookEnd || prog.insts@[c.pc] is AtomicEnd,
        !look1_at(prog, c.pc),
        group_step(prog, v, c, stack) is Stuck,
        cond_step(prog, v, c, stack) is Stuck,
    ensures
        vm_run_cm(prog, v, last, c, stack, k + super::spec_napl::napl_cost(prog, c)) == match super::spec_napl::napl_step(
            prog,
            v,
            c,
            stack,
        ) {
            GroupNext::Go(n, st) => vm_run_cm(prog, v, last, n, st, k),
            GroupNext::Back(st) => vm_back_cm(prog, v, last, st, k),
            // VS-scs: a scan_substring's step, for its cost.
            GroupNext::Stuck => if k + super::spec_napl::napl_cost(prog, c) >= super::spec_scs::scs_cost(prog, c) {
                match super::spec_scs::scs_step(prog, v, c, stack) {
                    super::spec_scs::ScsNext::Go(w, n, st) => vm_run_cm(
                        prog,
                        w,
                        last,
                        n,
                        st,
                        (k + super::spec_napl::napl_cost(prog, c) - super::spec_scs::scs_cost(prog, c)) as nat,
                    ),
                    super::spec_scs::ScsNext::Back(st) => vm_back_cm(
                        prog,
                        v,
                        last,
                        st,
                        (k + super::spec_napl::napl_cost(prog, c) - super::spec_scs::scs_cost(prog, c)) as nat,
                    ),
                    super::spec_scs::ScsNext::Stuck => None,
                }
            } else {
                None
            },
        },
{
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
    assert(mark_name(prog, c.pc) is None);
    assert(verb_kind(prog, c.pc) is None);
    assert(verb_kind_m(prog, c.pc) is None);
    assert(!accept_at(prog, c.pc));
    assert(!local_item(prog.insts@[c.pc]));
    assert(!state_inst(prog.insts@[c.pc]));
}

/// A mark the run backtracks past on an example (VS-mark-b), so that a
/// change to the marked arms of [`vm_run_cm`] is one Verus refuses:
/// `(*MARK:A)x|y`, as the compiler emits it, `Split 1, 4; Verb(MARK:0);
/// Char(x); Jump 5; Char(y); Match`, over `y`. The first branch sets the
/// mark and fails at `x`; backtracking passes the `(*MARK)`'s choice
/// point and resumes the second branch with the `Split`'s snapshot, whose
/// mark is none, and matches `(0, 1)`: the match's mark 0, the last mark
/// A's (index 0, so 1). A verb arm that did not set the last mark answers
/// last 0; a match that gave the last mark as its own answers mark 1.
pub(crate) proof fn lemma_mark_cm_back<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>)
    requires
        prog.insts@ == mark_example_insts(Verb::Mark),
        v.s.len() == 1,
        v.s[0].spec_value() == 0x79,
    ensures
        ({
            let n = None::<int>;
            let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
            vm_run_cm(prog, v, 0, c0, Seq::<ChoiceC>::empty(), 10) == Some(
                (Ended::Match((0, 1, seq![n, n])), MarkPair { mark: 0, last: 1 }),
            )
        }),
{
    let n = None::<int>;
    let e = Seq::<ChoiceC>::empty();
    let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
    let s = v.s;
    U::lemma_unit_ascii(s[0]);
    reveal(char_at_spec);
    let st1 = e.push(ChoiceC::At(moved(c0, 4, 0)));
    assert(vm_run_cm(prog, v, 0, c0, e, 10) == vm_run_cm(prog, v, 0, moved(c0, 1, 0), st1, 9)) by {
        reveal_with_fuel(vm_run_cm, 1);
    }
    // The `(*MARK:A)`: the mark and the last mark set, its choice point
    // pushed with the mark.
    let c1 = moved(c0, 1, 0);
    assert(verb_kind_m(prog, 1) == Some(VerbKind::Mark));
    assert(mark_set(prog, c1) == Config { mark: 1, ..c1 });
    let m1 = Config { mark: 1, ..c1 };
    let st2 = st1.push(ChoiceC::Verb(m1));
    assert(vm_run_cm(prog, v, 0, c1, st1, 9) == vm_run_cm(prog, v, 1, moved(m1, 2, 0), st2, 8)) by {
        reveal_with_fuel(vm_run_cm, 1);
        assert(!look1_at(prog, 1));
    }
    // `x` fails: back past the `(*MARK)`'s choice point to the `Split`'s.
    assert(vm_run_cm(prog, v, 1, moved(m1, 2, 0), st2, 8) == vm_back_cm(prog, v, 1, st2, 7)) by {
        reveal_with_fuel(vm_run_cm, 1);
        reveal_with_fuel(vm_back_cm, 1);
        reveal_with_fuel(vm_rep_cm, 1);
    }
    assert(st2.drop_last() =~= st1);
    assert(vm_back_cm(prog, v, 1, st2, 7) == vm_back_cm(prog, v, 1, st1, 6)) by {
        reveal_with_fuel(vm_back_cm, 1);
    }
    assert(st1.drop_last() =~= e);
    assert(st1.last() == ChoiceC::At(moved(c0, 4, 0)));
    assert(vm_back_cm(prog, v, 1, st1, 6) == vm_run_cm(prog, v, 1, moved(c0, 4, 0), e, 6)) by {
        reveal_with_fuel(vm_run_cm, 1);
        reveal_with_fuel(vm_back_cm, 1);
        reveal_with_fuel(vm_rep_cm, 1);
    }
    // `y`, and the match with the snapshot's mark.
    assert(vm_run_cm(prog, v, 1, moved(c0, 4, 0), e, 6) == vm_run_cm(prog, v, 1, moved(c0, 5, 1), e, 5)) by {
        reveal_with_fuel(vm_run_cm, 1);
    }
    assert(match_ok(state_view(v, moved(c0, 5, 1)), 1));
    assert(vm_run_cm(prog, v, 1, moved(c0, 5, 1), e, 5) == Some(
        (Ended::Match((0, 1, seq![n, n])), MarkPair { mark: 0, last: 1 }),
    )) by {
        reveal_with_fuel(vm_run_cm, 1);
    }
}

/// The program the compiler makes for `(*MARK:A)x|y` with `verb` the
/// `Mark` ([`lemma_mark_cm_back`]'s), and for `(*PRUNE:A)x|y` with
/// `verb` the `Prune` (`tests::the_compiler_s_mark_example_programs`):
/// `Split 1, 4; Verb(verb:0); Char(x); Jump 5; Char(y); Match`.
pub(crate) open spec fn mark_example_insts(verb: Verb) -> Seq<Inst> {
    seq![
        Inst::Split { first: 1, second: 4 },
        Inst::Verb { verb, name: Some(0) },
        Inst::Char(0x78),
        Inst::Jump(5),
        Inst::Char(0x79),
        Inst::Match,
    ]
}

/// The program the compiler makes for `(*THEN:A)x|y`
/// (`tests::the_compiler_s_mark_example_programs`): `Split 1, 5;
/// ThenBranch; Verb(THEN:0); Char(x); Jump 7; ThenBranch; Char(y);
/// ThenGroupEnd; Match`.
pub(crate) open spec fn then_example_insts() -> Seq<Inst> {
    seq![
        Inst::Split { first: 1, second: 5 },
        Inst::Verb { verb: Verb::ThenBranch, name: None },
        Inst::Verb { verb: Verb::Then, name: Some(0) },
        Inst::Char(0x78),
        Inst::Jump(7),
        Inst::Verb { verb: Verb::ThenBranch, name: None },
        Inst::Char(0x79),
        Inst::Verb { verb: Verb::ThenGroupEnd, name: None },
        Inst::Match,
    ]
}

/// The run with marks admits a compiler-made program with a
/// mark-setting verb (VS-mark-b, part 2g): `(*MARK:A)x|y`
/// ([`mark_example_insts`], [`lemma_mark_cm_back`]'s program) is
/// [`specified_cm`] and not [`no_mark`], so `exec::run_attempt`'s and
/// `Machine::run`'s clauses over [`vm_run_cm`] speak of it.
pub(crate) proof fn lemma_mark_example_cm<U>(prog: Program<U>)
    requires
        prog.insts@ == mark_example_insts(Verb::Mark),
    ensures
        specified_cm(prog),
        !no_mark(prog),
        mark_name(prog, 1) == Some(0u32),
{
    lemma_example_cm(prog, 1);
}

/// The same for the cutting verbs (VS-mark-b, part 2g): `(*PRUNE:A)x|y`
/// ([`mark_example_insts`] with the `Prune`) and, with `then`,
/// `(*THEN:A)x|y` ([`then_example_insts`], its `ThenBranch` and
/// `ThenGroupEnd` markers through [`verb_kind`]) are [`specified_cm`]
/// and not [`no_mark`].
pub(crate) proof fn lemma_cut_example_cm<U>(prog: Program<U>, then: bool)
    requires
        prog.insts@ == if then {
            then_example_insts()
        } else {
            mark_example_insts(Verb::Prune)
        },
    ensures
        specified_cm(prog),
        !no_mark(prog),
        mark_name(prog, if then { 2 } else { 1 }) == Some(0u32),
{
    lemma_example_cm(prog, if then { 2 } else { 1 });
}

/// A program of plain instructions ([`specified_inst`]), unnamed verbs
/// ([`verb_kind`]) and mark-setting verbs, one at `k`, with no
/// `RepeatOne` is [`specified_cm`] and not [`no_mark`]: none of those is
/// a recursion's instruction ([`no_recurse`]) or a lookaround
/// (`spec_scs::no_scs`), which `specified_cm` keeps out of a program
/// with a mark-setting verb.
proof fn lemma_example_cm<U>(prog: Program<U>, k: int)
    requires
        0 <= k < prog.insts@.len(),
        mark_name(prog, k) is Some,
        forall|i: int|
            0 <= i < prog.insts@.len() ==> !(#[trigger] prog.insts@[i] is RepeatOne) && (specified_inst(prog.insts@[i])
                || verb_kind(prog, i) is Some || mark_name(prog, i) is Some),
    ensures
        specified_cm(prog),
        !no_mark(prog),
{
    assert(!no_mark(prog));
    assert forall|j: int| 0 <= j < prog.insts@.len() implies !#[trigger] super::spec_scs::scs_at(prog, j) by {
        assert(!(prog.insts@[j] is LookStart));
    }
    assert(specified_cm(prog)) by {
        reveal(specified_cm);
    }
}

/// Marks across branches on an example (VS-mark-b):
/// `(*MARK:A)a(*MARK:B)b|(*MARK:C)ac`, as the compiler emits it,
/// `Split 1, 6; Verb(MARK:0); Char(a); Verb(MARK:1); Char(b); Jump 8;
/// Verb(MARK:2); Literal(0); Match` with `ac` the literal, over `ac`. The
/// first branch sets A and B and fails at `b`; backtracking passes both
/// `(*MARK)`s' choice points and resumes the second branch with the
/// `Split`'s snapshot, which sets C and matches `(0, 2)`: the match's
/// mark and the last mark are both C's (index 2, so 3). Backtracking
/// that did not put back the snapshot's mark, or that stopped at a
/// `(*MARK)`'s choice point as at a cutting verb's, answers otherwise.
pub(crate) proof fn lemma_mark_cm_branch<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>)
    requires
        prog.insts@ == seq![
            Inst::Split { first: 1, second: 6 },
            Inst::Verb { verb: Verb::Mark, name: Some(0) },
            Inst::Char(0x61),
            Inst::Verb { verb: Verb::Mark, name: Some(1) },
            Inst::Char(0x62),
            Inst::Jump(8),
            Inst::Verb { verb: Verb::Mark, name: Some(2) },
            Inst::Literal(0),
            Inst::Match,
        ],
        prog.literals@.len() == 1,
        prog.literals@[0]@ == v.s,
        v.s.len() == 2,
        v.s[0].spec_value() == 0x61,
        v.s[1].spec_value() == 0x63,
    ensures
        ({
            let n = None::<int>;
            let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
            vm_run_cm(prog, v, 0, c0, Seq::<ChoiceC>::empty(), 20) == Some(
                (Ended::Match((0, 2, seq![n, n])), MarkPair { mark: 3, last: 3 }),
            )
        }),
{
    let n = None::<int>;
    let e = Seq::<ChoiceC>::empty();
    let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
    let s = v.s;
    U::lemma_unit_ascii(s[0]);
    U::lemma_unit_ascii(s[1]);
    reveal(char_at_spec);
    let st1 = e.push(ChoiceC::At(moved(c0, 6, 0)));
    assert(vm_run_cm(prog, v, 0, c0, e, 20) == vm_run_cm(prog, v, 0, moved(c0, 1, 0), st1, 19)) by {
        reveal_with_fuel(vm_run_cm, 1);
    }
    // `(*MARK:A)a`.
    let c1 = moved(c0, 1, 0);
    assert(verb_kind_m(prog, 1) == Some(VerbKind::Mark));
    let m1 = Config { mark: 1, ..c1 };
    assert(mark_set(prog, c1) == m1);
    let st2 = st1.push(ChoiceC::Verb(m1));
    assert(vm_run_cm(prog, v, 0, c1, st1, 19) == vm_run_cm(prog, v, 1, moved(m1, 2, 0), st2, 18)) by {
        reveal_with_fuel(vm_run_cm, 1);
        assert(!look1_at(prog, 1));
    }
    assert(vm_run_cm(prog, v, 1, moved(m1, 2, 0), st2, 18) == vm_run_cm(prog, v, 1, moved(m1, 3, 1), st2, 17)) by {
        reveal_with_fuel(vm_run_cm, 1);
    }
    // `(*MARK:B)`, then `b` fails at `c`.
    let c3 = moved(m1, 3, 1);
    assert(verb_kind_m(prog, 3) == Some(VerbKind::Mark));
    let m3 = Config { mark: 2, ..c3 };
    assert(mark_set(prog, c3) == m3);
    let st3 = st2.push(ChoiceC::Verb(m3));
    assert(vm_run_cm(prog, v, 1, c3, st2, 17) == vm_run_cm(prog, v, 2, moved(m3, 4, 1), st3, 16)) by {
        reveal_with_fuel(vm_run_cm, 1);
        assert(!look1_at(prog, 3));
    }
    assert(vm_run_cm(prog, v, 2, moved(m3, 4, 1), st3, 16) == vm_back_cm(prog, v, 2, st3, 15)) by {
        reveal_with_fuel(vm_run_cm, 1);
        reveal_with_fuel(vm_back_cm, 1);
        reveal_with_fuel(vm_rep_cm, 1);
    }
    // Back past both `(*MARK)`s' choice points, to the `Split`'s, the
    // last mark kept.
    assert(st3.drop_last() =~= st2);
    assert(vm_back_cm(prog, v, 2, st3, 15) == vm_back_cm(prog, v, 2, st2, 14)) by {
        reveal_with_fuel(vm_back_cm, 1);
    }
    assert(st2.drop_last() =~= st1);
    assert(vm_back_cm(prog, v, 2, st2, 14) == vm_back_cm(prog, v, 2, st1, 13)) by {
        reveal_with_fuel(vm_back_cm, 1);
    }
    assert(st1.drop_last() =~= e);
    assert(st1.last() == ChoiceC::At(moved(c0, 6, 0)));
    assert(vm_back_cm(prog, v, 2, st1, 13) == vm_run_cm(prog, v, 2, moved(c0, 6, 0), e, 13)) by {
        reveal_with_fuel(vm_run_cm, 1);
        reveal_with_fuel(vm_back_cm, 1);
        reveal_with_fuel(vm_rep_cm, 1);
    }
    // `(*MARK:C)ac` from the snapshot, and the match.
    let c6 = moved(c0, 6, 0);
    assert(verb_kind_m(prog, 6) == Some(VerbKind::Mark));
    let m6 = Config { mark: 3, ..c6 };
    assert(mark_set(prog, c6) == m6);
    let st4 = e.push(ChoiceC::Verb(m6));
    assert(vm_run_cm(prog, v, 2, c6, e, 13) == vm_run_cm(prog, v, 3, moved(m6, 7, 0), st4, 12)) by {
        reveal_with_fuel(vm_run_cm, 1);
        assert(!look1_at(prog, 6));
    }
    assert(literal_spec(s, 0, prog.literals@[0]@)) by {
        reveal(literal_spec);
        let lit = prog.literals@[0]@;
        assert(lit.len() == 2);
        assert(s.subrange(0, 2) =~= lit);
    }
    assert(vm_run_cm(prog, v, 3, moved(m6, 7, 0), st4, 12) == vm_run_cm(prog, v, 3, moved(m6, 8, 2), st4, 11)) by {
        reveal_with_fuel(vm_run_cm, 1);
    }
    assert(match_ok(state_view(v, moved(m6, 8, 2)), 2));
    assert(vm_run_cm(prog, v, 3, moved(m6, 8, 2), st4, 11) == Some(
        (Ended::Match((0, 2, seq![n, n])), MarkPair { mark: 3, last: 3 }),
    )) by {
        reveal_with_fuel(vm_run_cm, 1);
    }
}

/// The last mark outlives backtracking on an example (VS-mark-b):
/// `(*MARK:A)a(*MARK:B)b`, as the compiler emits it, `Verb(MARK:0);
/// Char(a); Verb(MARK:1); Char(b); Match`, over `ac`. Both marks are
/// set, `b` fails at `c`, and backtracking passes both `(*MARK)`s'
/// choice points to the empty stack: no match, with no match's mark (0)
/// and the last mark B's (index 1, so 2), as `MatchState::nomatch_mark`
/// keeps it. A run that undid the last mark when it backtracked answers
/// last 0.
pub(crate) proof fn lemma_mark_cm_nomatch<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>)
    requires
        prog.insts@ == seq![
            Inst::Verb { verb: Verb::Mark, name: Some(0) },
            Inst::Char(0x61),
            Inst::Verb { verb: Verb::Mark, name: Some(1) },
            Inst::Char(0x62),
            Inst::Match,
        ],
        v.s.len() == 2,
        v.s[0].spec_value() == 0x61,
        v.s[1].spec_value() == 0x63,
    ensures
        ({
            let n = None::<int>;
            let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
            vm_run_cm(prog, v, 0, c0, Seq::<ChoiceC>::empty(), 10) == Some(
                (Ended::NoMatch, MarkPair { mark: 0, last: 2 }),
            )
        }),
{
    let n = None::<int>;
    let e = Seq::<ChoiceC>::empty();
    let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
    let s = v.s;
    U::lemma_unit_ascii(s[0]);
    U::lemma_unit_ascii(s[1]);
    reveal(char_at_spec);
    // `(*MARK:A)a`.
    assert(verb_kind_m(prog, 0) == Some(VerbKind::Mark));
    let m0 = Config { mark: 1, ..c0 };
    assert(mark_set(prog, c0) == m0);
    let st1 = e.push(ChoiceC::Verb(m0));
    assert(vm_run_cm(prog, v, 0, c0, e, 10) == vm_run_cm(prog, v, 1, moved(m0, 1, 0), st1, 9)) by {
        reveal_with_fuel(vm_run_cm, 1);
        assert(!look1_at(prog, 0));
    }
    assert(vm_run_cm(prog, v, 1, moved(m0, 1, 0), st1, 9) == vm_run_cm(prog, v, 1, moved(m0, 2, 1), st1, 8)) by {
        reveal_with_fuel(vm_run_cm, 1);
    }
    // `(*MARK:B)`, then `b` fails at `c`.
    let c2 = moved(m0, 2, 1);
    assert(verb_kind_m(prog, 2) == Some(VerbKind::Mark));
    let m2 = Config { mark: 2, ..c2 };
    assert(mark_set(prog, c2) == m2);
    let st2 = st1.push(ChoiceC::Verb(m2));
    assert(vm_run_cm(prog, v, 1, c2, st1, 8) == vm_run_cm(prog, v, 2, moved(m2, 3, 1), st2, 7)) by {
        reveal_with_fuel(vm_run_cm, 1);
        assert(!look1_at(prog, 2));
    }
    assert(vm_run_cm(prog, v, 2, moved(m2, 3, 1), st2, 7) == vm_back_cm(prog, v, 2, st2, 6)) by {
        reveal_with_fuel(vm_run_cm, 1);
        reveal_with_fuel(vm_back_cm, 1);
        reveal_with_fuel(vm_rep_cm, 1);
    }
    // Back past both choice points: no match, the last mark kept.
    assert(st2.drop_last() =~= st1);
    assert(vm_back_cm(prog, v, 2, st2, 6) == vm_back_cm(prog, v, 2, st1, 5)) by {
        reveal_with_fuel(vm_back_cm, 1);
    }
    assert(st1.drop_last() =~= e);
    assert(vm_back_cm(prog, v, 2, st1, 5) == vm_back_cm(prog, v, 2, e, 4)) by {
        reveal_with_fuel(vm_back_cm, 1);
    }
    assert(vm_back_cm(prog, v, 2, e, 4) == Some((Ended::NoMatch, MarkPair { mark: 0, last: 2 }))) by {
        reveal_with_fuel(vm_back_cm, 1);
    }
}

/// An assertion condition's mark on an example (VS-mark-b):
/// `a(?(?=(*:2)b(*ACCEPT)).)` (`acc` set) and `a(?(?=(*:2)b).)`, as the
/// compiler emits them: `Char(a); LookStart` (ahead, its `LookEnd` at 5,
/// "no" at 7)`; Verb(MARK:0); Char(b); Accept; LookEnd; AnyNotNewline;
/// Match`, and without the `Accept` (`LookEnd` at 4, "no" at 6), over
/// `ab`, under a newline convention other than ANY. The body sets the
/// mark and takes `b`, and the condition holds: on past its `LookEnd` at
/// 1, `.` takes `b`, and the attempt matches `(0, 2)`, the last mark the
/// name's (index 0, so 1) either way. Ended by `(*ACCEPT)`, the
/// condition puts back the mark its mark snapshotted ([`accept_look`]'s
/// `mark: m.mark`, `put_back(.., condition && accept)`), so the match's
/// mark is 0; ended by its `LookEnd`, it keeps the body's
/// ([`cond_step`]'s `..c`), so the match's mark is 1.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_mark_cm_cond_accept<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, acc: bool)
    requires
        prog.insts@ == if acc {
            seq![
                Inst::Char(0x61),
                Inst::LookStart {
                    look: super::prog::Look { kind: LookKind::Ahead, negated: false, atomic: true },
                    end: 5,
                    cond_no: Some(7),
                },
                Inst::Verb { verb: Verb::Mark, name: Some(0) },
                Inst::Char(0x62),
                Inst::Verb { verb: Verb::Accept, name: None },
                Inst::LookEnd,
                Inst::AnyNotNewline,
                Inst::Match,
            ]
        } else {
            seq![
                Inst::Char(0x61),
                Inst::LookStart {
                    look: super::prog::Look { kind: LookKind::Ahead, negated: false, atomic: true },
                    end: 4,
                    cond_no: Some(6),
                },
                Inst::Verb { verb: Verb::Mark, name: Some(0) },
                Inst::Char(0x62),
                Inst::LookEnd,
                Inst::AnyNotNewline,
                Inst::Match,
            ]
        },
        prog.newline != Newline::Any,
        v.s.len() == 2,
        v.s[0].spec_value() == 0x61,
        v.s[1].spec_value() == 0x62,
    ensures
        ({
            let n = None::<int>;
            let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
            vm_run_cm(prog, v, 0, c0, Seq::<ChoiceC>::empty(), 20) == Some(
                (
                    Ended::Match((0, 2, seq![n, n])),
                    MarkPair {
                        mark: if acc {
                            0
                        } else {
                            1
                        },
                        last: 1,
                    },
                ),
            )
        }),
{
    let n = None::<int>;
    let e = Seq::<ChoiceC>::empty();
    let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
    let s = v.s;
    U::lemma_unit_ascii(s[0]);
    U::lemma_unit_ascii(s[1]);
    reveal(char_at_spec);
    let le = if acc {
        5int
    } else {
        4int
    };
    // `a`.
    let c1 = moved(c0, 1, 1);
    assert(vm_run_cm(prog, v, 0, c0, e, 20) == vm_run_cm(prog, v, 0, c1, e, 19)) by {
        reveal_with_fuel(vm_run_cm, 1);
    }
    // Into the condition's body, its mark pushed with no mark.
    assert(look_c_at(prog, 1));
    assert(!look_g_at(prog, 1));
    assert(!look1_at(prog, 1));
    let st1 = e.push(ChoiceC::Mark(c1, MarkKind::Look));
    assert(group_step(prog, v, c1, e) is Stuck);
    assert(cond_step(prog, v, c1, e) == GroupNext::Go(moved(c1, 2, 1), st1));
    assert(vm_run_cm(prog, v, 0, c1, e, 19) == vm_run_cm(prog, v, 0, moved(c1, 2, 1), st1, 18)) by {
        reveal_with_fuel(vm_run_cm, 1);
        assert(verb_kind_m(prog, 1) is None);
        assert(!accept_at(prog, 1));
    }
    // `(*:2)`, then `b`.
    let c2 = moved(c1, 2, 1);
    assert(verb_kind_m(prog, 2) == Some(VerbKind::Mark));
    let m2 = Config { mark: 1, ..c2 };
    assert(mark_set(prog, c2) == m2);
    let st2 = st1.push(ChoiceC::Verb(m2));
    assert(vm_run_cm(prog, v, 0, c2, st1, 18) == vm_run_cm(prog, v, 1, moved(m2, 3, 1), st2, 17)) by {
        reveal_with_fuel(vm_run_cm, 1);
        assert(!look1_at(prog, 2));
    }
    let c4 = moved(m2, 4, 2);
    assert(vm_run_cm(prog, v, 1, moved(m2, 3, 1), st2, 17) == vm_run_cm(prog, v, 1, c4, st2, 16)) by {
        reveal_with_fuel(vm_run_cm, 1);
    }
    // The body ends, by `(*ACCEPT)` or by its `LookEnd`: back at 1, past
    // the `LookEnd`, with the mark's mark or the body's.
    assert(top_mark(st2, true) == 0) by {
        reveal_with_fuel(top_mark, 3);
    }
    assert(st2.subrange(0, 0) =~= e);
    let c5 = Config {
        pc: le + 1,
        pos: 1,
        start: 0,
        mark: if acc {
            0
        } else {
            1
        },
        ..c4
    };
    if acc {
        assert(accept_at(prog, 4));
        assert(look_encl(prog, 1, 4));
        assert(accept_to(prog, st2, 4, 0) == 0) by {
            reveal_with_fuel(accept_to, 2);
        }
        assert(accept_end(prog, v, c4, st2) is None);
        assert(accept_look(prog, c4, st2, 0) == GroupNext::Go(c5, e));
        assert(accept_step(prog, v, c4, st2) == GroupNext::Go(c5, e));
        assert(vm_run_cm(prog, v, 1, c4, st2, 16) == vm_run_cm(prog, v, 1, c5, e, 15)) by {
            reveal_with_fuel(vm_run_cm, 1);
            assert(verb_kind_m(prog, 4) is None);
            assert(!look1_at(prog, 4));
        }
    } else {
        assert(group_step(prog, v, c4, st2) is Stuck);
        assert(cond_step(prog, v, c4, st2) == GroupNext::Go(c5, e));
        assert(vm_run_cm(prog, v, 1, c4, st2, 16) == vm_run_cm(prog, v, 1, c5, e, 15)) by {
            reveal_with_fuel(vm_run_cm, 1);
            assert(verb_kind_m(prog, 4) is None);
            assert(!accept_at(prog, 4));
            assert(!look1_at(prog, 4));
        }
    }
    // `.` takes `b`, and the match.
    assert(newline_at_spec(s, prog.newline, prog.utf, 1) is None) by {
        reveal(newline_at_spec);
    }
    assert(vm_run_cm(prog, v, 1, c5, e, 15) == vm_run_cm(prog, v, 1, moved(c5, le + 2, 2), e, 14)) by {
        reveal_with_fuel(vm_run_cm, 1);
    }
    assert(match_ok(state_view(v, moved(c5, le + 2, 2)), 2));
    assert(vm_run_cm(prog, v, 1, moved(c5, le + 2, 2), e, 14) == Some(
        (Ended::Match((0, 2, seq![n, n])), MarkPair { mark: c5.mark, last: 1 }),
    )) by {
        reveal_with_fuel(vm_run_cm, 1);
    }
}

/// `(*SKIP:NAME)` skips to the most recent mark with its name, on an
/// example (VS-skipname), so that a change to its search or its step is
/// one Verus refuses: `a(*MARK:A)aa(*MARK:A)a(*SKIP:A)b|a+c` (testinput1),
/// as the compiler emits it, `Split 1, 9; Char(a); Verb(MARK:0);
/// Literal(0); Verb(MARK:1); Char(a); Verb(SKIP:2); Char(b); Jump 12;
/// RepeatOne 1.. possessive; Char(a); Char(c); Match` with `aa` the literal and the
/// three names `A`, over `aaaac`. The marks are set at 1 and 3, `b` fails
/// at `c`, and backtracking onto the `(*SKIP:A)` finds the mark at 3,
/// with no boundary below it: the attempt ends skipping to 3, with no
/// match's mark and the last mark the second `(*MARK)`'s (index 1, so
/// 2). A search that took the first mark skips to 1, and one that did
/// not find the mark goes on to `a+c`.
pub(crate) proof fn lemma_skip_cm_recent<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>)
    requires
        prog.insts@ == skip_recent_insts(),
        prog.verb_names@.len() == 3,
        prog.verb_names@[1]@ == prog.verb_names@[2]@,
        prog.verb_names@[1]@.len() == 1,
        prog.verb_names@[1]@[0].spec_value() == 0x41,
        v.s.len() == 5,
        v.s[0].spec_value() == 0x61,
        v.s[3].spec_value() == 0x61,
        v.s[4].spec_value() == 0x63,
        // The literal `aa`, which the subject holds at 1.
        prog.literals@.len() == 1,
        prog.literals@[0]@ == v.s.subrange(1, 3),
    ensures
        ({
            let n = None::<int>;
            let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
            vm_run_cm(prog, v, 0, c0, Seq::<ChoiceC>::empty(), 20) == Some(
                (Ended::Skip(3), MarkPair { mark: 0, last: 2 }),
            )
        }),
{
    let n = None::<int>;
    let e = Seq::<ChoiceC>::empty();
    let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
    let s = v.s;
    U::lemma_unit_ascii(s[0]);
    U::lemma_unit_ascii(s[3]);
    U::lemma_unit_ascii(s[4]);
    reveal(char_at_spec);
    let st1 = e.push(ChoiceC::At(moved(c0, 9, 0)));
    assert(vm_run_cm(prog, v, 0, c0, e, 20) == vm_run_cm(prog, v, 0, moved(c0, 1, 0), st1, 19)) by {
        reveal_with_fuel(vm_run_cm, 1);
    }
    assert(vm_run_cm(prog, v, 0, moved(c0, 1, 0), st1, 19) == vm_run_cm(prog, v, 0, moved(c0, 2, 1), st1, 18)) by {
        reveal_with_fuel(vm_run_cm, 1);
    }
    // The first `(*MARK:A)`, at 1.
    let c2 = moved(c0, 2, 1);
    assert(verb_kind_m(prog, 2) == Some(VerbKind::Mark));
    let m2 = Config { mark: 1, ..c2 };
    assert(mark_set(prog, c2) == m2);
    let st2 = st1.push(ChoiceC::Verb(m2));
    assert(vm_run_cm(prog, v, 0, c2, st1, 18) == vm_run_cm(prog, v, 1, moved(m2, 3, 1), st2, 17)) by {
        reveal_with_fuel(vm_run_cm, 1);
        assert(!look1_at(prog, 2));
    }
    // `aa`.
    assert(literal_spec(s, 1, prog.literals@[0]@)) by {
        reveal(literal_spec);
    }
    assert(vm_run_cm(prog, v, 1, moved(m2, 3, 1), st2, 17) == vm_run_cm(prog, v, 1, moved(m2, 4, 3), st2, 16)) by {
        reveal_with_fuel(vm_run_cm, 1);
    }
    // The second `(*MARK:A)`, at 3.
    let c4 = moved(m2, 4, 3);
    assert(verb_kind_m(prog, 4) == Some(VerbKind::Mark));
    let m4 = Config { mark: 2, ..c4 };
    assert(mark_set(prog, c4) == m4);
    let st3 = st2.push(ChoiceC::Verb(m4));
    assert(vm_run_cm(prog, v, 1, c4, st2, 16) == vm_run_cm(prog, v, 2, moved(m4, 5, 3), st3, 15)) by {
        reveal_with_fuel(vm_run_cm, 1);
        assert(!look1_at(prog, 4));
    }
    assert(vm_run_cm(prog, v, 2, moved(m4, 5, 3), st3, 15) == vm_run_cm(prog, v, 2, moved(m4, 6, 4), st3, 14)) by {
        reveal_with_fuel(vm_run_cm, 1);
    }
    // The `(*SKIP:A)`: its choice point pushed, no mark set.
    let c6 = moved(m4, 6, 4);
    let st4 = st3.push(ChoiceC::Verb(c6));
    assert(vm_run_cm(prog, v, 2, c6, st3, 14) == vm_run_cm(prog, v, 2, moved(c6, 7, 4), st4, 13)) by {
        lemma_run_cm_skip(prog, v, 2, c6, st3, 13);
    }
    // `b` fails at `c`.
    assert(vm_run_cm(prog, v, 2, moved(c6, 7, 4), st4, 13) == vm_back_cm(prog, v, 2, st4, 12)) by {
        reveal_with_fuel(vm_run_cm, 1);
        reveal_with_fuel(vm_back_cm, 1);
        reveal_with_fuel(vm_rep_cm, 1);
    }
    // The search: the topmost choice point is the second `(*MARK:A)`'s,
    // whose name matches up to its end.
    let w = prog.verb_names@[1]@;
    lemma_c_len(w, 1);
    assert(names_match(prog, 1, 2));
    assert(st4.drop_last() == st3);
    assert(st3.last() == ChoiceC::Verb(m4));
    assert(mark_only(prog, 4) == Some(1u32));
    assert(skip_search(prog, st3, 2) == SkipFound::Mark(2));
    // No boundary below it.
    assert(st3.subrange(0, 2) =~= st2);
    assert(st2.drop_last() =~= st1);
    assert(st1.drop_last() =~= e);
    assert(verb_boundary(prog, e, false, 4, 0) == -1);
    assert(verb_boundary(prog, st1, false, 4, 0) == -1);
    assert(verb_boundary(prog, st2, false, 4, 0) == -1);
    assert(st3[2] == ChoiceC::Verb(m4));
    assert(skip_next(prog, st3, 2) == SkipNext::End(3));
    lemma_back_cm_skip(prog, v, 2, st4, 11);
}

/// `(*SKIP:NAME)` with no mark of its name is ignored, on an example
/// (VS-skipname): `(*MARK:A)a(*SKIP:B)b|ac`, as the compiler emits it,
/// `Split 1, 6; Verb(MARK:0); Char(a); Verb(SKIP:1); Char(b); Jump 7;
/// Literal(0); Match` with `ac` the literal and the names `A` and `B`,
/// over `ac`. `b` fails at `c`; backtracking onto the `(*SKIP:B)` finds
/// no `(*MARK:B)` (the `(*MARK:A)`'s name does not match), so it goes on
/// below it, as libpcre2 10.49's re-run ignoring it does: past the
/// `(*MARK)`'s choice point to the `Split`'s, and `ac` matches `(0, 2)`
/// with the snapshot's mark (none) and the last mark A's (index 0, so 1).
/// A not-found step that ended the attempt, or skipped, answers
/// otherwise.
pub(crate) proof fn lemma_skip_cm_unfound<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>)
    requires
        prog.insts@ == skip_unfound_insts(),
        prog.verb_names@.len() == 2,
        prog.verb_names@[0]@.len() == 1,
        prog.verb_names@[0]@[0].spec_value() == 0x41,
        prog.verb_names@[1]@.len() == 1,
        prog.verb_names@[1]@[0].spec_value() == 0x42,
        prog.literals@.len() == 1,
        prog.literals@[0]@ == v.s,
        v.s.len() == 2,
        v.s[0].spec_value() == 0x61,
        v.s[1].spec_value() == 0x63,
    ensures
        ({
            let n = None::<int>;
            let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
            vm_run_cm(prog, v, 0, c0, Seq::<ChoiceC>::empty(), 20) == Some(
                (Ended::Match((0, 2, seq![n, n])), MarkPair { mark: 0, last: 1 }),
            )
        }),
{
    let n = None::<int>;
    let e = Seq::<ChoiceC>::empty();
    let c0 = Config { pc: 0, pos: 0, regs: Seq::<int>::empty(), slots: seq![n, n], start: 0, mark: 0 };
    let s = v.s;
    U::lemma_unit_ascii(s[0]);
    U::lemma_unit_ascii(s[1]);
    reveal(char_at_spec);
    let st1 = e.push(ChoiceC::At(moved(c0, 6, 0)));
    assert(vm_run_cm(prog, v, 0, c0, e, 20) == vm_run_cm(prog, v, 0, moved(c0, 1, 0), st1, 19)) by {
        reveal_with_fuel(vm_run_cm, 1);
    }
    // `(*MARK:A)a`.
    let c1 = moved(c0, 1, 0);
    assert(verb_kind_m(prog, 1) == Some(VerbKind::Mark));
    let m1 = Config { mark: 1, ..c1 };
    assert(mark_set(prog, c1) == m1);
    let st2 = st1.push(ChoiceC::Verb(m1));
    assert(vm_run_cm(prog, v, 0, c1, st1, 19) == vm_run_cm(prog, v, 1, moved(m1, 2, 0), st2, 18)) by {
        reveal_with_fuel(vm_run_cm, 1);
        assert(!look1_at(prog, 1));
    }
    assert(vm_run_cm(prog, v, 1, moved(m1, 2, 0), st2, 18) == vm_run_cm(prog, v, 1, moved(m1, 3, 1), st2, 17)) by {
        reveal_with_fuel(vm_run_cm, 1);
    }
    // The `(*SKIP:B)`, then `b` fails at `c`.
    let c3 = moved(m1, 3, 1);
    let st3 = st2.push(ChoiceC::Verb(c3));
    assert(vm_run_cm(prog, v, 1, c3, st2, 17) == vm_run_cm(prog, v, 1, moved(c3, 4, 1), st3, 16)) by {
        lemma_run_cm_skip(prog, v, 1, c3, st2, 16);
    }
    assert(vm_run_cm(prog, v, 1, moved(c3, 4, 1), st3, 16) == vm_back_cm(prog, v, 1, st3, 15)) by {
        reveal_with_fuel(vm_run_cm, 1);
        reveal_with_fuel(vm_back_cm, 1);
        reveal_with_fuel(vm_rep_cm, 1);
    }
    // The search finds no `(*MARK:B)`: `A` is not `B`.
    let wa = prog.verb_names@[0]@;
    let wb = prog.verb_names@[1]@;
    lemma_c_len(wa, 1);
    lemma_c_len(wb, 1);
    assert(!names_match(prog, 0, 1)) by {
        if names_match(prog, 0, 1) {
            assert(wa.subrange(0, 1)[0] == wb.subrange(0, 1)[0]);
        }
    }
    assert(st3.drop_last() == st2);
    assert(st2.drop_last() =~= st1);
    assert(st1.drop_last() =~= e);
    assert(mark_only(prog, 1) == Some(0u32));
    assert(skip_search(prog, e, 1) == SkipFound::NotFound);
    assert(skip_search(prog, st1, 1) == SkipFound::NotFound);
    assert(skip_search(prog, st2, 1) == SkipFound::NotFound);
    // No `(*SKIP:NAME)`'s choice point below to make inert (part 2).
    assert(inert_c(prog, st2) =~= st2) by {
        assert(skip_named(prog, 1) is None);
        assert(st2[0] == ChoiceC::At(moved(c0, 6, 0)) && st2[1] == ChoiceC::Verb(m1));
    }
    assert(skip_next(prog, st2, 1) == SkipNext::Back(st2));
    lemma_back_cm_skip(prog, v, 1, st3, 14);
    // On below it: past the `(*MARK)`'s choice point, to the `Split`'s.
    assert(vm_back_cm(prog, v, 1, st2, 14) == vm_back_cm(prog, v, 1, st1, 13)) by {
        reveal_with_fuel(vm_back_cm, 1);
    }
    assert(st1.last() == ChoiceC::At(moved(c0, 6, 0)));
    assert(vm_back_cm(prog, v, 1, st1, 13) == vm_run_cm(prog, v, 1, moved(c0, 6, 0), e, 13)) by {
        reveal_with_fuel(vm_run_cm, 1);
        reveal_with_fuel(vm_back_cm, 1);
        reveal_with_fuel(vm_rep_cm, 1);
    }
    // `ac`, and the match with the snapshot's mark.
    assert(literal_spec(s, 0, prog.literals@[0]@)) by {
        reveal(literal_spec);
        assert(s.subrange(0, 2) =~= s);
    }
    assert(vm_run_cm(prog, v, 1, moved(c0, 6, 0), e, 13) == vm_run_cm(prog, v, 1, moved(c0, 7, 2), e, 12)) by {
        reveal_with_fuel(vm_run_cm, 1);
    }
    assert(match_ok(state_view(v, moved(c0, 7, 2)), 2));
    assert(vm_run_cm(prog, v, 1, moved(c0, 7, 2), e, 12) == Some(
        (Ended::Match((0, 2, seq![n, n])), MarkPair { mark: 0, last: 1 }),
    )) by {
        reveal_with_fuel(vm_run_cm, 1);
    }
}

/// [`lemma_skip_cm_hidden`]'s run up to its `(*SKIP:X)` (VS-skipname): the
/// `Split`'s choice point pushed, `a`, the group's mark, the `(*MARK:X)`
/// with its choice point, and the `AtomicEnd`, which cuts the stack to
/// below the group's mark, the `(*MARK)`'s choice point with it; the
/// config's mark and the last mark are X's.
pub(crate) proof fn lemma_skip_cm_hidden_group<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>)
    requires
        prog.insts@ == skip_hidden_insts(),
        prog.verb_names@.len() == 2,
        prog.verb_names@[0]@ == prog.verb_names@[1]@,
        v.s.len() >= 1,
        v.s[0].spec_value() == 0x61,
    ensures
        ({
            let n = None::<int>;
            let c0 = Config { pc: 0, pos: 0, regs: seq![0int], slots: seq![n, n, n, n], start: 0, mark: 0 };
            let c5 = Config { pc: 5, pos: 1, regs: seq![0int], slots: seq![n, n, n, n], start: 0, mark: 1 };
            vm_run_cm(prog, v, 0, c0, Seq::<ChoiceC>::empty(), 20) == vm_run_cm(
                prog,
                v,
                1,
                c5,
                Seq::<ChoiceC>::empty().push(ChoiceC::At(moved(c0, 8, 0))),
                15,
            )
        }),
{
    let n = None::<int>;
    let e = Seq::<ChoiceC>::empty();
    let c0 = Config { pc: 0, pos: 0, regs: seq![0int], slots: seq![n, n, n, n], start: 0, mark: 0 };
    let s = v.s;
    U::lemma_unit_ascii(s[0]);
    reveal(char_at_spec);
    let st1 = e.push(ChoiceC::At(moved(c0, 8, 0)));
    assert(vm_run_cm(prog, v, 0, c0, e, 20) == vm_run_cm(prog, v, 0, moved(c0, 1, 0), st1, 19)) by {
        reveal_with_fuel(vm_run_cm, 1);
    }
    assert(vm_run_cm(prog, v, 0, moved(c0, 1, 0), st1, 19) == vm_run_cm(prog, v, 0, moved(c0, 2, 1), st1, 18)) by {
        reveal_with_fuel(vm_run_cm, 1);
    }
    // `(?>`: the group's mark.
    let c2 = moved(c0, 2, 1);
    let st2 = st1.push(ChoiceC::Mark(c2, MarkKind::Atomic));
    assert(group_step(prog, v, c2, st1) == GroupNext::Go(moved(c2, 3, 1), st2));
    assert(vm_run_cm(prog, v, 0, c2, st1, 18) == vm_run_cm(prog, v, 0, moved(c2, 3, 1), st2, 17)) by {
        assert(!look1_at(prog, 2));
        assert(verb_kind_m(prog, 2) is None);
        assert(skip_named(prog, 2) is None);
        assert(!accept_at(prog, 2));
        assert(!local_item(prog.insts@[2]));
        assert(!state_inst(prog.insts@[2]));
        reveal_with_fuel(vm_run_cm, 1);
    }
    // `(*:X)` inside it.
    let c3 = moved(c2, 3, 1);
    assert(verb_kind_m(prog, 3) == Some(VerbKind::Mark));
    let m3 = Config { mark: 1, ..c3 };
    assert(mark_set(prog, c3) == m3);
    let st3 = st2.push(ChoiceC::Verb(m3));
    assert(vm_run_cm(prog, v, 0, c3, st2, 17) == vm_run_cm(prog, v, 1, moved(m3, 4, 1), st3, 16)) by {
        reveal_with_fuel(vm_run_cm, 1);
        assert(!look1_at(prog, 3));
    }
    // `)`: the stack cut to below the group's mark, the mark's choice
    // point with it.
    let c4 = moved(m3, 4, 1);
    assert(st3.drop_last() == st2);
    assert(st3.last() == ChoiceC::Verb(m3));
    assert(st2.last() == ChoiceC::Mark(c2, MarkKind::Atomic));
    assert(top_mark(st2, false) == 1);
    assert(top_mark(st3, false) == top_mark(st2, false));
    assert(st3[1] == ChoiceC::Mark(c2, MarkKind::Atomic));
    assert(st3.subrange(0, 1) =~= st1);
    assert(group_step(prog, v, c4, st3) == GroupNext::Go(moved(c4, 5, 1), st1));
    assert(vm_run_cm(prog, v, 1, c4, st3, 16) == vm_run_cm(prog, v, 1, moved(c4, 5, 1), st1, 15)) by {
        assert(!look1_at(prog, 4));
        assert(verb_kind_m(prog, 4) is None);
        assert(skip_named(prog, 4) is None);
        assert(!accept_at(prog, 4));
        assert(!local_item(prog.insts@[4]));
        assert(!state_inst(prog.insts@[4]));
        reveal_with_fuel(vm_run_cm, 1);
    }
    assert(moved(c4, 5, 1) == Config { pc: 5, pos: 1, regs: seq![0int], slots: seq![n, n, n, n], start: 0, mark: 1 });
}

/// A mark inside a finished atomic group is one `(*SKIP:NAME)`'s search
/// cannot see, on an example (VS-skipname): `a(?>(*:X))(*SKIP:X)(*F)|(.)`
/// (testinput1), as the compiler emits it, `Split 1, 8; Char(a);
/// AtomicStart; Verb(MARK:0); AtomicEnd; Verb(SKIP:1); Fail; Jump 11;
/// RegSavePos 0; AnyNotNewline; Capture 1; Match` with the two names `X`,
/// over a subject that starts with `a`. The `AtomicEnd` drops the
/// `(*MARK:X)`'s choice point with the group's
/// ([`lemma_skip_cm_hidden_group`]), so backtracking onto the
/// `(*SKIP:X)` finds no mark and goes on below it, to the `Split`'s
/// choice point: the run is the second branch's from 0, with the last
/// mark X's (index 0, so 1), which matches at 0 as upstream does. Without
/// the group (`a(*:X)(*SKIP:X)(*F)|(.)`) the search finds the mark and
/// the attempt ends skipping to 1.
pub(crate) proof fn lemma_skip_cm_hidden<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>)
    requires
        prog.insts@ == skip_hidden_insts(),
        prog.verb_names@.len() == 2,
        prog.verb_names@[0]@ == prog.verb_names@[1]@,
        v.s.len() >= 1,
        v.s[0].spec_value() == 0x61,
    ensures
        ({
            let n = None::<int>;
            let c0 = Config { pc: 0, pos: 0, regs: seq![0int], slots: seq![n, n, n, n], start: 0, mark: 0 };
            vm_run_cm(prog, v, 0, c0, Seq::<ChoiceC>::empty(), 20) == vm_run_cm(
                prog,
                v,
                1,
                moved(c0, 8, 0),
                Seq::<ChoiceC>::empty(),
                12,
            )
        }),
{
    let n = None::<int>;
    let e = Seq::<ChoiceC>::empty();
    let c0 = Config { pc: 0, pos: 0, regs: seq![0int], slots: seq![n, n, n, n], start: 0, mark: 0 };
    let st1 = e.push(ChoiceC::At(moved(c0, 8, 0)));
    lemma_skip_cm_hidden_group(prog, v);
    // The `(*SKIP:X)`, then `(*F)`.
    let c5 = Config { pc: 5, pos: 1, regs: seq![0int], slots: seq![n, n, n, n], start: 0, mark: 1 };
    let st4 = st1.push(ChoiceC::Verb(c5));
    assert(skip_named(prog, 5) == Some(1u32));
    assert(vm_run_cm(prog, v, 1, c5, st1, 15) == vm_run_cm(prog, v, 1, moved(c5, 6, 1), st4, 14)) by {
        lemma_run_cm_skip(prog, v, 1, c5, st1, 14);
    }
    assert(vm_run_cm(prog, v, 1, moved(c5, 6, 1), st4, 14) == vm_back_cm(prog, v, 1, st4, 13)) by {
        assert(prog.insts@[6] == Inst::Fail);
        reveal_with_fuel(vm_run_cm, 1);
        reveal_with_fuel(vm_back_cm, 1);
        reveal_with_fuel(vm_rep_cm, 1);
    }
    // The search sees no `(*MARK)`'s choice point: not found, on below.
    assert(st4.drop_last() == st1);
    assert(st1.drop_last() =~= e);
    assert(skip_search(prog, e, 1) == SkipFound::NotFound);
    assert(skip_search(prog, st1, 1) == SkipFound::NotFound);
    // No `(*SKIP:NAME)`'s choice point below to make inert (part 2).
    assert(inert_c(prog, st1) =~= st1) by {
        assert(st1[0] == ChoiceC::At(moved(c0, 8, 0)));
    }
    assert(skip_next(prog, st1, 1) == SkipNext::Back(st1));
    lemma_back_cm_skip(prog, v, 1, st4, 12);
    assert(st1.last() == ChoiceC::At(moved(c0, 8, 0)));
    assert(vm_back_cm(prog, v, 1, st1, 12) == vm_run_cm(prog, v, 1, moved(c0, 8, 0), e, 12)) by {
        reveal_with_fuel(vm_run_cm, 1);
        reveal_with_fuel(vm_back_cm, 1);
        reveal_with_fuel(vm_rep_cm, 1);
    }
}

/// The program the compiler makes for
/// `a(*MARK:A)aa(*MARK:A)a(*SKIP:A)b|a+c` ([`lemma_skip_cm_recent`]'s,
/// `tests::the_compiler_s_skip_example_programs`): `Split 1, 9; Char(a);
/// Verb(MARK:0); Literal(0); Verb(MARK:1); Char(a); Verb(SKIP:2);
/// Char(b); Jump 12; RepeatOne 1.. possessive; Char(a); Char(c); Match`.
pub(crate) open spec fn skip_recent_insts() -> Seq<Inst> {
    seq![
        Inst::Split { first: 1, second: 9 },
        Inst::Char(0x61),
        Inst::Verb { verb: Verb::Mark, name: Some(0) },
        Inst::Literal(0),
        Inst::Verb { verb: Verb::Mark, name: Some(1) },
        Inst::Char(0x61),
        Inst::Verb { verb: Verb::Skip, name: Some(2) },
        Inst::Char(0x62),
        Inst::Jump(12),
        Inst::RepeatOne { min: 1, max: 4294967295, mode: RepeatMode::Possessive },
        Inst::Char(0x61),
        Inst::Char(0x63),
        Inst::Match,
    ]
}

/// The program the compiler makes for `(*MARK:A)a(*SKIP:B)b|ac`
/// ([`lemma_skip_cm_unfound`]'s, `tests::the_compiler_s_skip_example_programs`):
/// `Split 1, 6; Verb(MARK:0); Char(a); Verb(SKIP:1); Char(b); Jump 7;
/// Literal(0); Match`.
pub(crate) open spec fn skip_unfound_insts() -> Seq<Inst> {
    seq![
        Inst::Split { first: 1, second: 6 },
        Inst::Verb { verb: Verb::Mark, name: Some(0) },
        Inst::Char(0x61),
        Inst::Verb { verb: Verb::Skip, name: Some(1) },
        Inst::Char(0x62),
        Inst::Jump(7),
        Inst::Literal(0),
        Inst::Match,
    ]
}

/// The program the compiler makes for `a(?>(*:X))(*SKIP:X)(*F)|(.)`
/// ([`lemma_skip_cm_hidden`]'s, `tests::the_compiler_s_skip_example_programs`):
/// `Split 1, 8; Char(a); AtomicStart; Verb(MARK:0); AtomicEnd;
/// Verb(SKIP:1); Fail; Jump 11; RegSavePos 0; AnyNotNewline; Capture 1;
/// Match`.
pub(crate) open spec fn skip_hidden_insts() -> Seq<Inst> {
    seq![
        Inst::Split { first: 1, second: 8 },
        Inst::Char(0x61),
        Inst::AtomicStart,
        Inst::Verb { verb: Verb::Mark, name: Some(0) },
        Inst::AtomicEnd,
        Inst::Verb { verb: Verb::Skip, name: Some(1) },
        Inst::Fail,
        Inst::Jump(11),
        Inst::RegSavePos { reg: 0 },
        Inst::AnyNotNewline,
        Inst::Capture { group: 1, reg: 0 },
        Inst::Match,
    ]
}

/// The `(*SKIP:NAME)` examples' programs are in the new admission
/// (VS-skipname): [`skip_recent_insts`] (`which` 0), [`skip_unfound_insts`]
/// (1) and [`skip_hidden_insts`] (2), with their verb names, are
/// [`specified_sk`], not [`no_skip_name`] and so not [`specified_cm`]
/// programs, so the run with marks' admission has compiler-made
/// inhabitants with a `(*SKIP:NAME)`. Each has one `(*SKIP:NAME)`, no
/// recursion and no lookaround (the atomic group is not one).
pub(crate) proof fn lemma_skip_example_sk<U: CodeUnit>(prog: Program<U>, which: int)
    requires
        prog.insts@ == if which == 0 {
            skip_recent_insts()
        } else if which == 1 {
            skip_unfound_insts()
        } else {
            skip_hidden_insts()
        },
        prog.verb_names@.len() == if which == 0 {
            3int
        } else {
            2int
        },
    ensures
        specified_sk(prog),
        !no_skip_name(prog),
        !specified_cm(prog),
{
    let k: int = if which == 0 {
        6
    } else if which == 1 {
        3
    } else {
        5
    };
    let mk: int = if which == 0 {
        2
    } else if which == 1 {
        1
    } else {
        3
    };
    assert(skip_named(prog, k) is Some);
    assert(!no_skip_name(prog));
    assert(mark_name(prog, mk) is Some);
    assert(!no_mark(prog));
    if specified_cm(prog) {
        lemma_specified_cm_no_skip(prog);
    }
    assert forall|i: int| #[trigger] skip_named(prog, i) is Some implies i == k by {
        if 0 <= i < prog.insts@.len() {
            assert(prog.insts@[i] matches Inst::Verb { verb: Verb::Skip, name: Some(_) });
        }
    }
    assert(names_match(prog, skip_named(prog, k)->0, skip_named(prog, k)->0));
    assert(one_skip_name(prog));
    assert(no_look(prog));
    assert(no_recurse(prog));
    assert forall|j: int| 0 <= j < prog.insts@.len() implies !#[trigger] super::spec_scs::scs_at(prog, j) by {
        assert(!(prog.insts@[j] is LookStart));
    }
    if which == 0 {
        reveal(rep_local);
        assert(rep_local(prog, 9));
    }
    reveal(specified_sk);
}

/// The program the compiler makes for
/// `(?!(*:A)a(*SKIP:A)b|ac)a(?:c(*SKIP:A)z|c)` ([`lemma_skip_look_out`]'s,
/// `tests::the_compiler_s_skip_example_programs`): `LookStart(!, end 8);
/// Split 2, 7; Verb(MARK:0); Char(a); Verb(SKIP:1); Char(b); Jump 8;
/// Literal(0); LookEnd; Char(a); Split 11, 15; Char(c); Verb(SKIP:2);
/// Char(z); Jump 16; Char(c); Match`.
pub(crate) open spec fn skip_look_insts() -> Seq<Inst> {
    seq![
        Inst::LookStart {
            look: super::prog::Look { kind: LookKind::Ahead, negated: true, atomic: true },
            end: 8,
            cond_no: None,
        },
        Inst::Split { first: 2, second: 7 },
        Inst::Verb { verb: Verb::Mark, name: Some(0) },
        Inst::Char(0x61),
        Inst::Verb { verb: Verb::Skip, name: Some(1) },
        Inst::Char(0x62),
        Inst::Jump(8),
        Inst::Literal(0),
        Inst::LookEnd,
        Inst::Char(0x61),
        Inst::Split { first: 11, second: 15 },
        Inst::Char(0x63),
        Inst::Verb { verb: Verb::Skip, name: Some(2) },
        Inst::Char(0x7a),
        Inst::Jump(16),
        Inst::Char(0x63),
        Inst::Match,
    ]
}

/// Why [`specified_sk`] keeps a lookaround out of a program with a
/// `(*SKIP:NAME)` ([`no_look`], VS-skipname, PR #1944's review):
/// `(?!(*:A)a(*SKIP:A)b|ac)a(?:c(*SKIP:A)z|c)` ([`skip_look_insts`],
/// every name `A`, so [`one_skip_name`] holds) is not admitted. Over `ac`
/// libpcre2 10.49 answers no match: the first `(*SKIP:A)` finds its mark
/// inside the negative lookahead, which confines the skip and holds; the
/// second finds nothing, and the re-run ignores both by count, so the
/// lookahead's `ac` holds and fails it. Going on below the second, as
/// [`skip_next`]'s not-found arm does, matches `(0, 2)`.
pub(crate) proof fn lemma_skip_look_out<U: CodeUnit>(prog: Program<U>)
    requires
        prog.insts@ == skip_look_insts(),
        prog.verb_names@.len() == 3,
        prog.verb_names@[1]@ == prog.verb_names@[0]@,
        prog.verb_names@[2]@ == prog.verb_names@[0]@,
    ensures
        one_skip_name(prog),
        !specified_sk(prog),
{
    assert forall|i: int, j: int|
        #[trigger] skip_named(prog, i) is Some && #[trigger] skip_named(prog, j) is Some implies names_match(
        prog,
        skip_named(prog, i)->0,
        skip_named(prog, j)->0,
    ) by {
        assert(prog.insts@[i] matches Inst::Verb { verb: Verb::Skip, name: Some(_) });
        assert(prog.insts@[j] matches Inst::Verb { verb: Verb::Skip, name: Some(_) });
    }
    assert(skip_named(prog, 4) is Some);
    assert(!no_skip_name(prog));
    assert(!no_look(prog)) by {
        assert(prog.insts@[0] is LookStart);
    }
    reveal(specified_sk);
}

/// [`vm_run_cv`] has one answer: runs that ended within any two fuels
/// ended alike.
pub(crate) proof fn lemma_run_cv_unique<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    n: nat,
    m: nat,
)
    requires
        vm_run_cv(prog, v, c, stack, n) is Some,
        vm_run_cv(prog, v, c, stack, m) is Some,
    ensures
        vm_run_cv(prog, v, c, stack, n) == vm_run_cv(prog, v, c, stack, m),
{
    if n <= m {
        lemma_run_cv_fuel(prog, v, c, stack, n, m);
    } else {
        lemma_run_cv_fuel(prog, v, c, stack, m, n);
    }
}

/// A run with verbs that had not ended within fuel `n`, and ended within
/// `big`, spent more than `n` ([`lemma_run_c_none_fuel`]).
pub(crate) proof fn lemma_run_cv_none_fuel<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    n: nat,
    big: nat,
)
    requires
        vm_run_cv(prog, v, c, stack, n) is None,
        vm_run_cv(prog, v, c, stack, big) is Some,
    ensures
        n < big,
{
    if big <= n {
        lemma_run_cv_fuel(prog, v, c, stack, big, n);
    }
}

/// A backreference the state model covers: case-sensitive ([`ref_inst`],
/// VS-ref), caseless outside UTF and UCP mode ([`refi_inst`], VS-ref-i),
/// or caseless in them ([`refu_inst`], VS-ref-iU).
pub(crate) open spec fn ref_any<U>(prog: Program<U>, inst: Inst) -> bool {
    ref_inst(inst) || refi_inst(prog, inst) || refu_inst(prog, inst) || super::spec_refc::refc_inst(inst)
}

// ---- Conditions on the capture state (VS-cond, #1455) ----

/// Whether group `g` is set in `slots`, as `recurse::group_set` reads it
/// (VS-cond): both its slots set. `None` where the VM refuses: its start
/// slot is not there, or its start is set and its end slot is not there
/// (the VM reads the end slot only when the start is set).
pub(crate) open spec fn group_set_c<T>(slots: Seq<Option<T>>, g: int) -> Option<bool> {
    if !(0 <= 2 * g < slots.len()) {
        None
    } else if slots[2 * g] is None {
        Some(false)
    } else if 2 * g + 1 < slots.len() {
        Some(slots[2 * g + 1] is Some)
    } else {
        None
    }
}

/// Whether a group of `groups` from `k` on is set ([`group_set_c`]), as
/// `recurse::condition`'s loop over a duplicate name's list reads them
/// (VS-cond): the first that is set answers true, a refused one before it
/// is refused, and none set is false.
pub(crate) open spec fn group_any_c<T>(slots: Seq<Option<T>>, groups: Seq<u32>, k: int) -> Option<bool>
    decreases groups.len() - k,
{
    if 0 <= k < groups.len() {
        match group_set_c(slots, groups[k] as int) {
            Some(false) => group_any_c(slots, groups, k + 1),
            x => x,
        }
    } else {
        Some(false)
    }
}

/// A conditional group's condition the state model covers (VS-cond): one
/// that reads only the capture state, `(?(n)` ([`Condition::Group`]) and
/// `(?(<name>)` with a duplicated name ([`Condition::GroupList`]). The
/// recursion conditions read the innermost recursion ([`cond_r_inst`],
/// VS-cond-R); an assertion condition is a `LookStart`, not a `Cond`.
pub(crate) open spec fn cond_inst(inst: Inst) -> bool {
    inst matches Inst::Cond { cond, .. } && (cond is Group || cond is GroupList)
}

/// What a condition [`cond_inst`] covers answers over `slots` (VS-cond),
/// as `recurse::condition` does: `None` where the VM refuses (a group
/// without slots, a list that is not there).
pub(crate) open spec fn cond_holds_c<U, T>(prog: Program<U>, slots: Seq<Option<T>>, cond: Condition) -> Option<bool> {
    match cond {
        Condition::Group(g) => group_set_c(slots, g as int),
        Condition::GroupList(l) => if (l as int) < prog.lists@.len() {
            group_any_c(slots, prog.lists@[l as int]@, 0)
        } else {
            None
        },
        _ => None,
    }
}

/// Where a conditional group's step goes on from `c` (VS-cond), `inst` at
/// `c.pc`: past the `Cond` into its "yes" branch where the condition
/// holds, at its "no" branch where it does not, at the same position with
/// the same state and no choice point. `None` is a step the VM refuses, or
/// one this function does not specify (a recursion condition, which
/// [`cond_next_r`] does; any other instruction).
pub(crate) open spec fn cond_next_c<U>(prog: Program<U>, c: Config, inst: Inst) -> Option<int> {
    match inst {
        Inst::Cond { cond, no } => if cond is Group || cond is GroupList {
            match cond_holds_c(prog, c.slots, cond) {
                Some(true) => Some(c.pc + 1),
                Some(false) => Some(no as int),
                None => None,
            }
        } else {
            None
        },
        _ => None,
    }
}

// ---- Recursion conditions (VS-cond-R) ----

/// A recursion condition (VS-cond-R): `(?(R)` ([`Condition::Recursion`]),
/// `(?(Rn)` ([`Condition::RecursionGroup`]) and `(?(R&name)` with a
/// duplicated name ([`Condition::RecursionList`]). They read the
/// innermost recursion, which the state model has as [`rec_open`].
pub(crate) open spec fn cond_r_inst(inst: Inst) -> bool {
    inst matches Inst::Cond { cond, .. } && (cond is Recursion || cond is RecursionGroup || cond is RecursionList)
}

/// The group of the innermost open call in `stack` (VS-cond-R), as
/// `recurse::innermost_group` reads it from the call record: the group of
/// the `Recurse` at the mark [`rec_open`] finds, `None` when no call is
/// open.
pub(crate) open spec fn rec_group_c<U>(prog: Program<U>, stack: Seq<ChoiceC>) -> Option<int> {
    let i = rec_open(prog, stack, 0);
    if 0 <= i < stack.len() {
        match stack[i] {
            ChoiceC::Rec(x) => if 0 <= x.pc < prog.insts@.len() {
                match prog.insts@[x.pc] {
                    Inst::Recurse { group, .. } => Some(group as int),
                    _ => None,
                }
            } else {
                None
            },
            _ => None,
        }
    } else {
        None
    }
}

/// What a recursion condition answers over `stack` (VS-cond-R), as
/// `recurse::condition` does: `(?(R)` whether a call is open, `(?(Rn)`
/// whether the innermost open call's group is `n`, `(?(R&name)` whether
/// it is one of the list's (false with no call open, before the list is
/// read). `None` where the VM refuses: a list that is not there.
pub(crate) open spec fn cond_r_holds<U>(prog: Program<U>, stack: Seq<ChoiceC>, cond: Condition) -> Option<bool> {
    match cond {
        Condition::Recursion => Some(rec_open(prog, stack, 0) >= 0),
        Condition::RecursionGroup(g) => Some(rec_group_c(prog, stack) == Some(g as int)),
        Condition::RecursionList(l) => match rec_group_c(prog, stack) {
            None => Some(false),
            Some(r) => if (l as int) < prog.lists@.len() {
                Some(in_list(prog.lists@[l as int]@, r))
            } else {
                None
            },
        },
        _ => None,
    }
}

/// Where a conditional group's step goes on from `c` over `stack`
/// (VS-cond-R): a condition on the capture state as [`cond_next_c`] says,
/// a recursion condition ([`cond_r_inst`]) past the `Cond` where
/// [`cond_r_holds`] holds and at its "no" branch where it does not. A
/// recursion condition in a program with no recursion's instruction
/// ([`no_recurse`]) is left out (`None`), so that the state model runs
/// such programs as before (`lemma_run_cs`).
pub(crate) open spec fn cond_next_r<U>(prog: Program<U>, c: Config, stack: Seq<ChoiceC>, inst: Inst) -> Option<int> {
    match inst {
        Inst::Cond { cond, no } => if cond_r_inst(inst) {
            if no_recurse(prog) {
                None
            } else {
                match cond_r_holds(prog, stack, cond) {
                    Some(true) => Some(c.pc + 1),
                    Some(false) => Some(no as int),
                    None => None,
                }
            }
        } else {
            cond_next_c(prog, c, inst)
        },
        _ => None,
    }
}

/// [`cond_next_r`] is [`cond_next_c`] away from a recursion condition,
/// and in a program with no recursion's instruction.
pub(crate) proof fn lemma_cond_next_r<U>(prog: Program<U>, c: Config, stack: Seq<ChoiceC>, inst: Inst)
    requires
        !cond_r_inst(inst) || no_recurse(prog),
    ensures
        cond_next_r(prog, c, stack, inst) == cond_next_c(prog, c, inst),
{
}

/// [`group_set_c`] and [`group_any_c`] read only whether each slot is
/// set, so two slot sequences that agree on that agree on them (the
/// machine's slots and the state model's, VS-cond).
pub(crate) proof fn lemma_group_any_same<T, S>(a: Seq<Option<T>>, b: Seq<Option<S>>, groups: Seq<u32>, k: int)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i] is Some) == (b[i] is Some),
    ensures
        group_any_c(a, groups, k) == group_any_c(b, groups, k),
        forall|g: int| #[trigger] group_set_c(a, g) == group_set_c(b, g),
    decreases groups.len() - k,
{
    assert forall|g: int| #[trigger] group_set_c(a, g) == group_set_c(b, g) by {
        if 0 <= 2 * g < a.len() {
            assert((a[2 * g] is Some) == (b[2 * g] is Some));
            if 2 * g + 1 < a.len() {
                assert((a[2 * g + 1] is Some) == (b[2 * g + 1] is Some));
            }
        }
    }
    if 0 <= k < groups.len() {
        lemma_group_any_same(a, b, groups, k + 1);
    }
}

/// [`cond_holds_c`] over two slot sequences that agree on which slots are
/// set (VS-cond).
pub(crate) proof fn lemma_cond_same<U, T, S>(prog: Program<U>, a: Seq<Option<T>>, b: Seq<Option<S>>, cond: Condition)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i] is Some) == (b[i] is Some),
    ensures
        cond_holds_c(prog, a, cond) == cond_holds_c(prog, b, cond),
{
    if let Condition::GroupList(l) = cond {
        if (l as int) < prog.lists@.len() {
            lemma_group_any_same(a, b, prog.lists@[l as int]@, 0);
        }
    } else {
        lemma_group_any_same(a, b, Seq::<u32>::empty(), 0);
    }
}

// ---- Counted groups and empty-iteration checks (VS-count) ----

/// A counted group's test (`Repeat`) or a group repeat's empty-iteration
/// check (`NullCheck`), the two instructions that read a register the
/// state items write (VS-count).
pub(crate) open spec fn count_inst(inst: Inst) -> bool {
    inst is Repeat || inst is NullCheck
}

/// Where a [`count_inst`] step goes on from `c` (VS-count), as
/// `Machine::counted` and `Machine::step`'s `NullCheck` arm do, at the
/// same position with the same state: the target, and the choice point it
/// pushes, if any.
///
/// - `Repeat` reads its count `n`: below `min` it goes on into the body
///   (`c.pc + 1`); at `max` (when bounded) it leaves at `exit`; between,
///   a greedy one goes into the body with a choice point at `exit`, a lazy
///   one leaves at `exit` with a choice point at the body.
/// - `NullCheck` leaves at `exit` when the position is the one its
///   register saved (the iteration matched nothing), else goes on.
///
/// `None` is a register past the table, which the VM refuses, or any
/// other instruction.
pub(crate) open spec fn count_next_c(c: Config, inst: Inst) -> Option<(int, Option<Config>)> {
    match inst {
        Inst::Repeat { reg, min, max, greedy, exit } => if (reg as int) < c.regs.len() {
            let n = c.regs[reg as int];
            if n < min as int {
                Some((c.pc + 1, None))
            } else if max != u32::MAX && n >= max as int {
                Some((exit as int, None))
            } else if greedy {
                Some((c.pc + 1, Some(moved(c, exit as int, c.pos))))
            } else {
                Some((exit as int, Some(moved(c, c.pc + 1, c.pos))))
            }
        } else {
            None
        },
        Inst::NullCheck { reg, exit } => if (reg as int) < c.regs.len() {
            if c.regs[reg as int] == c.pos {
                Some((exit as int, None))
            } else {
                Some((c.pc + 1, None))
            }
        } else {
            None
        },
        _ => None,
    }
}

/// The stack after a [`count_inst`] step that [`count_next_c`] answers
/// `x` for (VS-count): its choice point pushed, if any.
pub(crate) open spec fn count_stack(stack: Seq<ChoiceC>, x: Option<Config>) -> Seq<ChoiceC> {
    match x {
        Some(ch) => stack.push(ChoiceC::At(ch)),
        None => stack,
    }
}

// ---- Recursion (VS-recurse) ----

/// A recursion's instruction (VS-recurse): a call (`Recurse`) or the end
/// of a called group (`GroupEnd`).
pub(crate) open spec fn recurse_inst(inst: Inst) -> bool {
    inst is Recurse || inst is GroupEnd
}

/// A program with no recursion's instruction (VS-recurse): those
/// [`vm_run_c`] and [`vm_run_cs`] run as [`vm_run_cv`] does
/// ([`lemma_run_cv_c`], [`lemma_run_cs_start`]). [`specified_cv`] admits
/// them only under [`rec_ready`], which gives a chain map
/// ([`lemma_rec_chain`], #1475).
pub(crate) open spec fn no_recurse<U>(prog: Program<U>) -> bool {
    forall|k: int| 0 <= k < prog.insts@.len() ==> !recurse_inst(#[trigger] prog.insts@[k])
}

/// A recursion's mark at `x` is a call's: its instruction is the
/// `Recurse`. Any other recursion's mark is a return's, at a `GroupEnd`.
pub(crate) open spec fn calls_c<U>(prog: Program<U>, x: Config) -> bool {
    0 <= x.pc < prog.insts@.len() && prog.insts@[x.pc] is Recurse
}

/// The index in `stack` of the innermost call whose recursion is active,
/// with `d` returns above it still to match, or -1 (VS-recurse): a
/// return's mark stands for a call below it that has returned, so the
/// scan down from the top matches each return with the nearest call
/// below that no return nearer has matched. With `d` 0 it is the
/// recursion the VM's `MatchState::recursion` names: a call makes its
/// record innermost, a return its parent's, popping a call frame its
/// parent's and popping a return frame its own (`recurse.rs`).
pub(crate) open spec fn rec_open<U>(prog: Program<U>, stack: Seq<ChoiceC>, d: nat) -> int
    decreases stack.len(),
{
    if stack.len() == 0 {
        -1
    } else {
        match stack.last() {
            ChoiceC::Rec(x) => if !calls_c(prog, x) {
                rec_open(prog, stack.drop_last(), d + 1)
            } else if d == 0 {
                stack.len() - 1
            } else {
                rec_open(prog, stack.drop_last(), (d - 1) as nat)
            },
            _ => rec_open(prog, stack.drop_last(), d),
        }
    }
}

/// [`rec_open`] is -1 or the index of a call's mark.
pub(crate) proof fn lemma_rec_open<U>(prog: Program<U>, stack: Seq<ChoiceC>, d: nat)
    ensures
        -1 <= rec_open(prog, stack, d) < stack.len(),
        rec_open(prog, stack, d) >= 0 ==> (stack[rec_open(prog, stack, d)] matches ChoiceC::Rec(x) && calls_c(prog, x)),
    decreases stack.len(),
{
    if stack.len() > 0 {
        let s = stack.drop_last();
        lemma_rec_open(prog, s, d + 1);
        if d > 0 {
            lemma_rec_open(prog, s, (d - 1) as nat);
        }
        lemma_rec_open(prog, s, d);
        assert(stack.last() == stack[stack.len() - 1]);
        assert forall|i: int| 0 <= i < s.len() implies #[trigger] s[i] == stack[i] by {}
    }
}

/// Returning from the innermost recursion matches its call (VS-recurse):
/// with one more return to match, the scan finds what it finds below the
/// call it found. So a return's mark pushed over a stack makes the
/// innermost recursion the returned call's parent, and popping it again
/// makes the returned call innermost.
pub(crate) proof fn lemma_rec_open_ret<U>(prog: Program<U>, stack: Seq<ChoiceC>, d: nat)
    requires
        rec_open(prog, stack, d) >= 0,
    ensures
        rec_open(prog, stack, d + 1) == rec_open(prog, stack.subrange(0, rec_open(prog, stack, d)), 0),
    decreases stack.len(),
{
    let i = rec_open(prog, stack, d);
    let s = stack.drop_last();
    lemma_rec_open(prog, stack, d);
    match stack.last() {
        ChoiceC::Rec(x) => if !calls_c(prog, x) {
            lemma_rec_open_ret(prog, s, d + 1);
            assert(s.subrange(0, i) =~= stack.subrange(0, i));
        } else if d == 0 {
            assert(stack.subrange(0, i) =~= s);
        } else {
            lemma_rec_open_ret(prog, s, (d - 1) as nat);
            assert(s.subrange(0, i) =~= stack.subrange(0, i));
        },
        _ => {
            lemma_rec_open_ret(prog, s, d);
            assert(s.subrange(0, i) =~= stack.subrange(0, i));
        },
    }
}

/// `g` is a group of the return list `list` (10.47's `(?n(grouplist))`).
pub(crate) open spec fn in_list(list: Seq<u32>, g: int) -> bool {
    exists|k: int| 0 <= k < list.len() && list[k] as int == g
}

/// The return list of a call's `returns` operand: none is the empty list,
/// a list past the program's is refused, as `recurse::restore` refuses it.
pub(crate) open spec fn returns_list<U>(prog: Program<U>, returns: Option<u32>) -> Option<Seq<u32>> {
    match returns {
        None => Some(Seq::<u32>::empty()),
        Some(l) => if (l as int) < prog.lists@.len() {
            Some(prog.lists@[l as int]@)
        } else {
            None
        },
    }
}

/// The slots a return restores (VS-recurse, `recurse::restore`): the
/// caller's `a`, as the call saved them, but for the groups of the return
/// list, whose current values in `b` are kept.
pub(crate) open spec fn ret_slots(a: Seq<Option<int>>, b: Seq<Option<int>>, list: Seq<u32>) -> Seq<Option<int>> {
    Seq::new(b.len(), |i: int| if in_list(list, i / 2) { b[i] } else { a[i] })
}

/// Where a return from the call at `x` goes on from `c` (VS-recurse):
/// after the `Recurse`, at `c`'s position, with the caller's registers and
/// its slots but the return list's ([`ret_slots`]). The match start is
/// `c`'s: a return does not restore it.
pub(crate) open spec fn ret_config(x: Config, c: Config, list: Seq<u32>) -> Config {
    Config { pc: x.pc + 1, pos: c.pos, regs: x.regs, slots: ret_slots(x.slots, c.slots, list), start: c.start, mark: c.mark }
}

/// What the `GroupEnd` of `group` does from `c` over `stack` (VS-recurse,
/// `recurse::group_end`): when the innermost recursion ([`rec_open`]) is
/// a call into `group`, it returns from it, `Some(Some((x, list)))` with
/// the call's mark's state `x` and its return list; otherwise it goes on
/// past the `GroupEnd`, `Some(None)`. `None` for a return list past the
/// program's.
pub(crate) open spec fn ret_step<U>(prog: Program<U>, stack: Seq<ChoiceC>, group: u32) -> Option<Option<(Config, Seq<u32>)>> {
    let i = rec_open(prog, stack, 0);
    if 0 <= i < stack.len() {
        match stack[i] {
            ChoiceC::Rec(x) => if 0 <= x.pc < prog.insts@.len() {
                match prog.insts@[x.pc] {
                    Inst::Recurse { group: g, returns, .. } => if g != group {
                        Some(None)
                    } else {
                        match returns_list(prog, returns) {
                            Some(list) => Some(Some((x, list))),
                            None => None,
                        }
                    },
                    _ => None,
                }
            } else {
                None
            },
            _ => None,
        }
    } else {
        Some(None)
    }
}

/// The fuel a call from `c` into `group` takes (VS-recurse): one unit,
/// a frame and two trail entries' memory (VS8), for its frame, and one
/// for each word it may add to the ext stack and the innermost table: the
/// record's 8-word header (`recurse::SAVED`), the slots and registers it
/// saves, and up to `group + 1` entries of `MatchState::innermost`. So a
/// run's memory stays within its fuel's worth.
pub(crate) open spec fn call_cost(c: Config, group: u32) -> nat {
    (c.slots.len() + c.regs.len() + group + 10) as nat
}

/// The fuel a return from `c` with the return list `list` takes
/// (VS-recurse): one unit for its frame, and one for each trail entry
/// `recurse::restore` may record (a slot's no-op write, a slot or register
/// restored, two slots per group of the list) and each word it parks on
/// the ext stack (two per group of the list).
pub(crate) open spec fn ret_cost(c: Config, list: Seq<u32>) -> nat {
    (c.slots.len() + c.regs.len() + 4 * list.len() + 2) as nat
}

/// The recursion arms on an example (VS-recurse), so that a change to
/// what they say is one Verus refuses: `RegSavePos 0; Recurse 1 (5),
/// returns [1]; NullCheck 0 (4); Match; Fail; Split 7, 6; AnyUnit;
/// GroupEnd 2; Save 2; Save 4; GroupEnd 1` over one unit. The call takes
/// the group's empty branch first, passes the `GroupEnd` of a group it is
/// not in, and returns with nothing consumed, so the `NullCheck` after the
/// call fails; backtracking goes back into the recursion (its choice
/// point outlived the return), which takes the unit and returns again.
/// The return keeps group 1's slots (the return list) and restores group
/// 2's. A return to the wrong place, a return that keeps every slot or
/// drops the recursion's choice points, or one at the wrong group's
/// `GroupEnd`, each answers otherwise.
pub(crate) proof fn lemma_recurse_example<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>)
    requires
        prog.insts@ == seq![
            Inst::RegSavePos { reg: 0 },
            Inst::Recurse { group: 1, target: 5, returns: Some(0) },
            Inst::NullCheck { reg: 0, exit: 4 },
            Inst::Match,
            Inst::Fail,
            Inst::Split { first: 7, second: 6 },
            Inst::AnyUnit,
            Inst::GroupEnd { group: 2 },
            Inst::Save(2),
            Inst::Save(4),
            Inst::GroupEnd { group: 1 },
        ],
        prog.lists@.len() == 1,
        prog.lists@[0]@ == seq![1u32],
        v.s.len() == 1,
    ensures
        ({
            let n = None::<int>;
            let c0 = Config { pc: 0, pos: 0, regs: seq![0int], slots: seq![n, n, n, n, n, n], start: 0, mark: 0 };
            vm_run_cv(prog, v, c0, Seq::<ChoiceC>::empty(), 100) == Some(
                Ended::Match((0, 1, seq![n, n, Some(1int), n, n, n])),
            )
        }),
{
    let n = None::<int>;
    let e = Seq::<ChoiceC>::empty();
    let s0 = seq![n, n, n, n, n, n];
    let r0 = seq![0int];
    let c0 = Config { pc: 0, pos: 0, regs: r0, slots: s0, start: 0, mark: 0 };
    let c1 = Config { pc: 1, ..c0 };
    assert(c0.regs.update(0, 0) =~= r0);
    assert(vm_run_cv(prog, v, c0, e, 100) == vm_run_cv(prog, v, c1, e, 99)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    // The call: its mark pushed, into the group (18 units of fuel).
    let st1 = e.push(ChoiceC::Rec(c1));
    assert(call_cost(c1, 1) == 18);
    assert(vm_run_cv(prog, v, c1, e, 99) == vm_run_cv(prog, v, moved(c1, 5, 0), st1, 81)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    // The empty branch first, the unit's as its choice point.
    let st2 = st1.push(ChoiceC::At(moved(c1, 6, 0)));
    assert(vm_run_cv(prog, v, moved(c1, 5, 0), st1, 81) == vm_run_cv(prog, v, moved(c1, 7, 0), st2, 80)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    assert(st2.drop_last() == st1);
    assert(st1.drop_last() =~= e);
    lemma_example_body(prog, v, c1, st1, st2, 0, 80);
    // The first return, after nothing consumed.
    let s1 = seq![n, n, Some(0int), n, Some(0int), n];
    assert(s0.update(2, Some(0int)).update(4, Some(0int)) =~= s1);
    let a = Config { pc: 10, pos: 0, regs: r0, slots: s1, start: 0, mark: 0 };
    let st3 = st2.push(ChoiceC::Rec(a));
    let k1 = seq![n, n, Some(0int), n, n, n];
    lemma_example_ret(prog, c1, st2);
    assert(ret_slots(s0, s1, seq![1u32]) =~= k1) by {
        lemma_example_list();
    }
    assert(ret_cost(a, seq![1u32]) == 13);
    let b = Config { pc: 2, pos: 0, regs: r0, slots: k1, start: 0, mark: 0 };
    assert(ret_config(c1, a, seq![1u32]) == b);
    assert(vm_run_cv(prog, v, a, st2, 77) == vm_run_cv(prog, v, b, st3, 64)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    // The check fails: back into the recursion, past the return's mark.
    assert(vm_run_cv(prog, v, b, st3, 64) == vm_run_cv(prog, v, moved(b, 4, 0), st3, 63)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    assert(vm_run_cv(prog, v, moved(b, 4, 0), st3, 63) == vm_back_cv(prog, v, st3, 62)) by {
        let d = moved(b, 4, 0);
        assert(0 <= d.pc < prog.insts@.len() && prog.insts@[d.pc] == Inst::Fail);
        reveal_with_fuel(vm_run_cv, 1);
        reveal_with_fuel(vm_back_cv, 1);
        reveal_with_fuel(vm_rep_cv, 1);
    }
    assert(st3.drop_last() == st2);
    assert(vm_back_cv(prog, v, st3, 62) == vm_back_cv(prog, v, st2, 61)) by {
        reveal_with_fuel(vm_back_cv, 1);
    }
    assert(vm_back_cv(prog, v, st2, 61) == vm_run_cv(prog, v, moved(c1, 6, 0), st1, 61)) by {
        lemma_back_cv_at(prog, v, st2, 61);
    }
    // The unit, then the body again.
    assert(vm_run_cv(prog, v, moved(c1, 6, 0), st1, 61) == vm_run_cv(prog, v, moved(c1, 7, 1), st1, 60)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    lemma_example_body(prog, v, c1, st1, st1, 1, 60);
    // The second return, after the unit.
    let s2 = seq![n, n, Some(1int), n, Some(1int), n];
    assert(s0.update(2, Some(1int)).update(4, Some(1int)) =~= s2);
    let a2 = Config { pc: 10, pos: 1, regs: r0, slots: s2, start: 0, mark: 0 };
    let k2 = seq![n, n, Some(1int), n, n, n];
    lemma_example_ret(prog, c1, st1);
    assert(ret_slots(s0, s2, seq![1u32]) =~= k2) by {
        lemma_example_list();
    }
    let b2 = Config { pc: 2, pos: 1, regs: r0, slots: k2, start: 0, mark: 0 };
    assert(ret_config(c1, a2, seq![1u32]) == b2);
    let st4 = st1.push(ChoiceC::Rec(a2));
    assert(vm_run_cv(prog, v, a2, st1, 57) == vm_run_cv(prog, v, b2, st4, 44)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    // The check holds now, and the match ends at the unit.
    assert(vm_run_cv(prog, v, b2, st4, 44) == vm_run_cv(prog, v, moved(b2, 3, 1), st4, 43)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    assert(vm_run_cv(prog, v, moved(b2, 3, 1), st4, 43) == Some(Ended::Match((0, 1, k2)))) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
}

/// [`lemma_recurse_example`]'s return list holds group 1 and no other.
proof fn lemma_example_list()
    ensures
        forall|g: int| #[trigger] in_list(seq![1u32], g) == (g == 1),
{
    assert forall|g: int| #[trigger] in_list(seq![1u32], g) == (g == 1) by {
        if g == 1 {
            assert(seq![1u32][0] as int == g);
        }
    }
}

/// [`lemma_recurse_example`]'s `GroupEnd 1` over a stack whose innermost
/// recursion is its call: a return, with the return list `[1]`.
proof fn lemma_example_ret<U>(prog: Program<U>, c1: Config, st: Seq<ChoiceC>)
    requires
        prog.insts@.len() == 11,
        prog.insts@[1] == (Inst::Recurse { group: 1, target: 5, returns: Some(0) }),
        prog.lists@.len() == 1,
        prog.lists@[0]@ == seq![1u32],
        c1.pc == 1,
        st.len() >= 1,
        st[0] == ChoiceC::Rec(c1),
        st.len() == 1 || (st.len() == 2 && st.last() is At),
    ensures
        rec_open(prog, st, 0) == 0,
        ret_step(prog, st, 1) == Some(Some((c1, seq![1u32]))),
        ret_step(prog, st, 2) == Some(None::<(Config, Seq<u32>)>),
{
    let s1 = st.subrange(0, 1);
    assert(s1.drop_last() =~= Seq::<ChoiceC>::empty());
    assert(s1.last() == ChoiceC::Rec(c1));
    assert(rec_open(prog, s1, 0) == 0) by {
        reveal_with_fuel(rec_open, 2);
    }
    if st.len() == 2 {
        assert(st.drop_last() =~= s1);
        assert(rec_open(prog, st, 0) == rec_open(prog, s1, 0)) by {
            reveal_with_fuel(rec_open, 1);
        }
    } else {
        assert(st =~= s1);
    }
}

/// [`lemma_recurse_example`]'s group body from `GroupEnd 2` at `pos`:
/// it passes the `GroupEnd` of group 2, which no active recursion is
/// into, and saves slots 2 and 4.
proof fn lemma_example_body<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c1: Config,
    st1: Seq<ChoiceC>,
    st: Seq<ChoiceC>,
    pos: int,
    f: nat,
)
    requires
        prog.insts@.len() == 11,
        prog.insts@[1] == (Inst::Recurse { group: 1, target: 5, returns: Some(0) }),
        prog.insts@[7] == (Inst::GroupEnd { group: 2 }),
        prog.insts@[8] == Inst::Save(2),
        prog.insts@[9] == Inst::Save(4),
        prog.lists@.len() == 1,
        prog.lists@[0]@ == seq![1u32],
        c1.pc == 1,
        c1.slots.len() == 6,
        st1 == Seq::<ChoiceC>::empty().push(ChoiceC::Rec(c1)),
        st == st1 || (st.len() == 2 && st.drop_last() == st1 && st.last() is At),
        f >= 3,
    ensures
        vm_run_cv(prog, v, moved(c1, 7, pos), st, f) == vm_run_cv(
            prog,
            v,
            Config { pc: 10, pos, slots: c1.slots.update(2, Some(pos)).update(4, Some(pos)), ..c1 },
            st,
            (f - 3) as nat,
        ),
{
    assert(st1[0] == ChoiceC::Rec(c1));
    if st.len() == 2 {
        assert(st[0] == st.drop_last()[0]);
    }
    lemma_example_ret(prog, c1, st);
    let x = moved(c1, 8, pos);
    assert(vm_run_cv(prog, v, moved(c1, 7, pos), st, f) == vm_run_cv(prog, v, x, st, (f - 1) as nat)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    let y = Config { pc: 9, slots: c1.slots.update(2, Some(pos)), ..x };
    assert(vm_run_cv(prog, v, x, st, (f - 1) as nat) == vm_run_cv(prog, v, y, st, (f - 2) as nat)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
    let z = Config { pc: 10, slots: y.slots.update(4, Some(pos)), ..y };
    assert(vm_run_cv(prog, v, y, st, (f - 2) as nat) == vm_run_cv(prog, v, z, st, (f - 3) as nat)) by {
        reveal_with_fuel(vm_run_cv, 1);
    }
}

/// [`specified_cg`] with the unnamed verbs and `(*THEN)` markers
/// (VS-verbs, [`verb_kind`]), the caseless backreferences
/// ([`refi_inst`], VS-ref-i; [`refu_inst`], VS-ref-iU), the conditions
/// on the capture state ([`cond_inst`], VS-cond) and the counted groups'
/// tests and empty-iteration checks ([`count_inst`], VS-count), and the
/// calls and called groups' ends ([`recurse_inst`], VS-recurse-b) of a
/// program whose groups nest with its called groups ([`rec_ready`]),
/// and (VS-look-cond) the assertion conditions of a program with no
/// recursion ([`look_c_inst`]), and (VS-accept-b) the unnamed
/// `(*ACCEPT)`s, with recursion too since VS-accept-c ([`accept_inst`]), and
/// (VS-sr-b) the script runs' checks of a program with no recursion
/// ([`sr_inst`]), and (VS-X-b) the lone `\X`s of a program with no
/// recursion ([`xg_inst`]), and (VS-R) the lone `\R`s of a program with
/// no recursion ([`nl_inst`]), and (VS-callout) the callout points, with
/// recursion too since VS-callout-c ([`co_inst`]), which it runs as a callout
/// with no callout function.
#[verifier::opaque]
pub(crate) open spec fn specified_cv<U>(prog: Program<U>) -> bool {
    forall|i: int|
        0 <= i < prog.insts@.len() ==> (specified_inst(#[trigger] prog.insts@[i]) || state_inst(prog.insts@[i])
            || ref_any(prog, prog.insts@[i]) || look1_inst(prog, i) || group_inst(prog, i) || verb_kind(prog, i) is Some
            || cond_inst(prog.insts@[i]) || count_inst(prog.insts@[i]) || (recurse_inst(prog.insts@[i]) && rec_ready(prog))
            || look_c_inst(prog, i) || accept_inst(prog, i) || sr_inst(prog, i) || xg_inst(prog, i) || nl_inst(prog, i)
            || cond_r_ok(prog, i) || super::spec_napl::look_n_inst(prog, i) || co_inst(prog, i) || super::spec_scs::scs_inst(prog, i)
            || super::spec_vlb::look_v_inst(prog, i)) && (prog.insts@[i] is RepeatOne ==> rep_cv(prog, i))
}

/// A `RepeatOne` [`specified_cv`] and [`specified_cm`] admit: a local
/// item's ([`rep_local`]), a greedy or possessive `\R`'s
/// (`nlrep::nl_rep_ok`, JIT-NL1 slice 2d), or (GB1 item 15, #1356) a
/// `\X`'s ([`xrep_cv`]).
pub(crate) open spec fn rep_cv<U>(prog: Program<U>, i: int) -> bool {
    rep_local(prog, i) || super::nlrep::nl_rep_ok(prog, i) || xrep_cv(prog, i)
}

/// A `\X` repeat (`xrep::xg_rep`; GB1 item 15, #1356), in any program,
/// one with recursion or a mark-setting verb too.
pub(crate) open spec fn xrep_cv<U>(prog: Program<U>, i: int) -> bool {
    super::xrep::xg_rep(prog, i)
}

/// A recursion condition [`specified_cv`] admits (VS-cond-R): one
/// ([`cond_r_inst`]) in a program with a recursion's instruction whose
/// recursion it admits ([`rec_ready`]), where the VM's recursion register
/// and call records agree with the state model's marks (`exec::rec_ok`).
pub(crate) open spec fn cond_r_ok<U>(prog: Program<U>, i: int) -> bool {
    &&& cond_r_inst(prog.insts@[i])
    &&& rec_ready(prog)
    &&& !no_recurse(prog)
}

/// A program whose recursion [`specified_cv`] admits (VS-recurse-b): its
/// atomic groups and lookarounds nest with its called groups as the
/// compiler lays them out ([`super::levels::chained`]), and every call's
/// return list is one of the program's (so its index is a record word,
/// never `NONE`). An atomic group's or a lookaround's end cuts frames at
/// once but keeps the VM's recursion register; under the nesting the cut
/// is balanced, so the register and the state model's [`rec_open`] never
/// part (#1475, `levels::lemma_lv_close`). An unnamed verb's cut is no
/// such cut: `verbs::unwind` pops each frame through its owner, so
/// `recurse::backtrack` moves the register with every recursion frame it
/// drops, and [`verb_boundary`] stops at an open call as
/// `verbs::boundary` does.
pub(crate) open spec fn rec_ready<U>(prog: Program<U>) -> bool {
    &&& super::levels::chained(prog)
    &&& forall|k: int|
        0 <= k < prog.insts@.len() ==> (#[trigger] prog.insts@[k] matches Inst::Recurse { returns: Some(l), .. } ==> (l as int)
            < prog.lists@.len())
}

/// A program with no conditional group (VS-cond): those [`vm_run_c`]
/// runs as [`vm_run_cv`] does ([`lemma_run_cv_c`]) and [`vm_run_cs`] as
/// [`vm_run_c`] does ([`lemma_run_cs_c`]).
pub(crate) open spec fn no_cond<U>(prog: Program<U>) -> bool {
    forall|k: int| 0 <= k < prog.insts@.len() ==> !(#[trigger] prog.insts@[k] is Cond)
}

/// A program with no counted group's test and no empty-iteration check
/// (VS-count): those [`vm_run_c`] runs as [`vm_run_cv`] does
/// ([`lemma_run_cv_c`]) and [`vm_run_cs`] as [`vm_run_c`] does
/// ([`lemma_run_cs_c`]).
pub(crate) open spec fn no_count<U>(prog: Program<U>) -> bool {
    forall|k: int| 0 <= k < prog.insts@.len() ==> !count_inst(#[trigger] prog.insts@[k])
}

/// A program with neither a verb, a conditional group (BT-cond), a
/// counted group's test, an empty-iteration check (BT-count) nor a
/// recursion's instruction (BT-recurse): the native code's answers for
/// it are stated over [`vm_run_c`]; for every other program over
/// [`vm_run_cv`], through the context map ([`lemma_run_cs_start`],
/// [`lemma_run_cs_nv`]). Nor a non-atomic positive lookaround
/// (VS-napl-cs, #1841, `spec_napl::no_na`), which [`vm_run_cs`] runs
/// and [`vm_run_c`] does not. Nor a script run's check (BT-sr, #1600) or
/// a `\X` (BT-X, #1668), which [`vm_run_c`] does not step: their answers
/// are over [`vm_run_cv`] too.
pub(crate) open spec fn plain<U>(prog: Program<U>) -> bool {
    no_verb(prog) && no_cond(prog) && no_count(prog) && no_recurse(prog) && no_look_c(prog) && no_accept(prog)
        && super::spec_napl::no_na(prog) && no_sr(prog) && no_xg(prog)
}

/// A `specified_cg` program has no `\R` (VS-R): an `AnyNewline` is none
/// of its kinds. A lemma of its own, so that [`lemma_specified_cg_cv`]'s
/// callers do not carry the quantifier.
pub(crate) proof fn lemma_specified_cg_no_nl<U>(prog: Program<U>)
    requires
        specified_cg(prog),
    ensures
        no_nl(prog),
{
    assert forall|k: int| 0 <= k < prog.insts@.len() implies !#[trigger] nl_at(prog, k) by {
        lemma_specified_cg_at(prog, k);
    }
}

/// A `specified_cg` program has no callout point (VS-callout): a
/// `Callout` is none of its kinds. A lemma of its own, as
/// [`lemma_specified_cg_no_nl`] is.
pub(crate) proof fn lemma_specified_cg_no_co<U>(prog: Program<U>)
    requires
        specified_cg(prog),
    ensures
        no_co(prog),
{
    assert forall|k: int| 0 <= k < prog.insts@.len() implies !#[trigger] co_at(prog, k) by {
        lemma_specified_cg_at(prog, k);
    }
}

/// A `specified_cg` program is `specified_cv`, and has no verb.
pub(crate) proof fn lemma_specified_cg_cv<U>(prog: Program<U>)
    requires
        specified_cg(prog),
    ensures
        specified_cv(prog),
        no_verb(prog),
        no_cond(prog),
        no_count(prog),
        no_recurse(prog),
        no_look_c(prog),
        no_accept(prog),
        no_sr(prog),
        no_xg(prog),
        super::spec_scs::no_scs(prog),
        super::spec_napl::no_napl(prog),
{
    reveal(specified_cg);
    reveal(specified_cv);
    lemma_specified_cg_no_verb(prog);
    assert forall|k: int| 0 <= k < prog.insts@.len() implies !#[trigger] super::spec_napl::look_n_at(prog, k)
        && !super::spec_vlb::look_v_at(prog, k) by {
        lemma_specified_cg_at(prog, k);
        if super::spec_napl::look_n_at(prog, k) {
            super::spec_napl::lemma_look_n_apart(prog, k);
        }
        // VS-vlb: nor a variable-length lookbehind.
        if super::spec_vlb::look_v_at(prog, k) {
            super::spec_vlb::lemma_look_v_apart(prog, k);
        }
    }
    assert forall|k: int| 0 <= k < prog.insts@.len() implies !#[trigger] super::spec_scs::scs_at(prog, k) by {
        lemma_specified_cg_at(prog, k);
        if super::spec_scs::scs_at(prog, k) {
            super::spec_scs::lemma_scs_apart(prog, k);
        }
    }
    assert forall|k: int| 0 <= k < prog.insts@.len() implies !#[trigger] xg_at(prog, k) by {
        lemma_specified_cg_at(prog, k);
    }
    assert forall|k: int| 0 <= k < prog.insts@.len() implies !#[trigger] look_c_at(prog, k) by {
        lemma_specified_cg_at(prog, k);
    }
    assert forall|k: int| 0 <= k < prog.insts@.len() implies !#[trigger] accept_at(prog, k) by {
        lemma_specified_cg_at(prog, k);
    }
    assert forall|k: int| 0 <= k < prog.insts@.len() implies !#[trigger] sr_at(prog, k) by {
        lemma_specified_cg_at(prog, k);
    }
    assert forall|k: int| 0 <= k < prog.insts@.len() implies !(#[trigger] prog.insts@[k] is Cond) by {
        lemma_specified_cg_at(prog, k);
    }
    assert forall|k: int| 0 <= k < prog.insts@.len() implies !count_inst(#[trigger] prog.insts@[k]) by {
        lemma_specified_cg_at(prog, k);
    }
    assert forall|k: int| 0 <= k < prog.insts@.len() implies !recurse_inst(#[trigger] prog.insts@[k]) by {
        lemma_specified_cg_at(prog, k);
    }
}

/// A [`specified_cv`] program with a recursion's instruction has a chain
/// map, [`super::levels::rec_chain`] (VS-recurse-b): `specified_cv`
/// admits `Recurse` and `GroupEnd` only under [`rec_ready`].
pub(crate) proof fn lemma_rec_chain<U>(prog: Program<U>)
    requires
        specified_cv(prog),
        !no_recurse(prog),
    ensures
        super::levels::chain_ok(prog, super::levels::rec_chain(prog)),
{
    let k = choose|k: int| 0 <= k < prog.insts@.len() && recurse_inst(#[trigger] prog.insts@[k]);
    lemma_specified_cv_at(prog, k);
    let ch = choose|ch: Seq<Seq<int>>| super::levels::chain_ok(prog, ch);
    assert(super::levels::chain_ok(prog, ch));
}

/// A `specified_cg` program has no verb: a `Verb` instruction is none of
/// the kinds it admits.
pub(crate) proof fn lemma_specified_cg_no_verb<U>(prog: Program<U>)
    requires
        specified_cg(prog),
    ensures
        no_verb(prog),
        super::spec_napl::no_na(prog),
{
    assert forall|k: int| 0 <= k < prog.insts@.len() implies #[trigger] verb_kind(prog, k) is None by {
        lemma_specified_cg_at(prog, k);
    }
    // VS-napl-cs: its lookarounds are one-step or `look_g_at` ones,
    // atomic or negative.
    assert forall|k: int| 0 <= k < prog.insts@.len() implies !super::spec_napl::na_inst(#[trigger] prog.insts@[k]) by {
        lemma_specified_cg_at(prog, k);
    }
}

/// What [`specified_cv`] says of the instruction at `i`: what
/// [`specified_cg`] does, or an unnamed verb, which is none of the others.
pub(crate) proof fn lemma_specified_cv_at<U>(prog: Program<U>, i: int)
    requires
        specified_cv(prog),
        0 <= i < prog.insts@.len(),
    ensures
        specified_inst(prog.insts@[i]) || state_inst(prog.insts@[i]) || ref_any(prog, prog.insts@[i]) || look1_inst(prog, i)
            || group_inst(prog, i) || verb_kind(prog, i) is Some || cond_inst(prog.insts@[i]) || count_inst(prog.insts@[i])
            || recurse_inst(prog.insts@[i]) || look_c_at(prog, i) || accept_at(prog, i) || sr_at(prog, i) || xg_at(prog, i)
            || nl_at(prog, i) || cond_r_ok(prog, i) || super::spec_napl::look_n_at(prog, i) || co_at(prog, i) || super::spec_scs::scs_at(prog, i)
            || super::spec_vlb::look_v_at(prog, i),
        recurse_inst(prog.insts@[i]) ==> rec_ready(prog),
        // VS-callout: a callout point is admitted naming one of the
        // program's callout points (with recursion too since VS-callout-c).
        co_at(prog, i) ==> co_inst(prog, i),
        // VS-cond-R: a recursion condition is admitted only with
        // recursion that `specified_cv` admits.
        cond_r_inst(prog.insts@[i]) ==> cond_r_ok(prog, i),
        // VS-X-b: a lone `\X` is admitted only with no recursion.
        xg_at(prog, i) ==> xg_inst(prog, i),
        // VS-R: so is a lone `\R`.
        nl_at(prog, i) ==> nl_inst(prog, i),
        // VS-sr-b: a script run's check is admitted only with no
        // recursion.
        sr_at(prog, i) ==> sr_inst(prog, i),
        // VS-accept-b: an unnamed `(*ACCEPT)` is admitted (with recursion
        // too since VS-accept-c), and is none of the other kinds.
        accept_at(prog, i) ==> accept_inst(prog, i) && verb_kind(prog, i) is None && !(specified_inst(prog.insts@[i])
            || state_inst(prog.insts@[i]) || ref_any(prog, prog.insts@[i]) || look1_inst(prog, i) || group_inst(prog, i)),
        prog.insts@[i] is Cond ==> cond_inst(prog.insts@[i]) || cond_r_inst(prog.insts@[i]),
        verb_kind(prog, i) is Some ==> prog.insts@[i] is Verb,
        look1_inst(prog, i) || group_inst(prog, i) || look_c_at(prog, i) || super::spec_napl::look_n_at(prog, i) || super::spec_scs::scs_at(prog, i)
            || super::spec_vlb::look_v_at(prog, i) ==> !(specified_inst(prog.insts@[i]) || state_inst(
            prog.insts@[i],
        ) || ref_any(prog, prog.insts@[i])) && (prog.insts@[i] is LookStart || prog.insts@[i] is LookEnd
            || prog.insts@[i] is AtomicStart || prog.insts@[i] is AtomicEnd),
        prog.insts@[i] is LookStart && look1_inst(prog, i) ==> look1_at(prog, i),
        // JIT-NL1 slice 2d: or a greedy or possessive `\R` one.
        prog.insts@[i] is RepeatOne ==> rep_cv(prog, i),
        prog.insts@[i] is LookStart ==> look1_at(prog, i) || look_g_at(prog, i) || look_c_at(prog, i) || super::spec_napl::look_n_at(prog, i)
            || super::spec_scs::scs_at(prog, i) || super::spec_vlb::look_v_at(prog, i),
        // VS-scs: a scan_substring is admitted only in a program
        // `spec_scs::scs_prog` names.
        super::spec_scs::scs_at(prog, i) ==> super::spec_scs::scs_inst(prog, i),
        // VS-vlb part 2: a variable-length lookbehind is admitted only in a
        // program `spec_vlb::vlb_prog` names.
        super::spec_vlb::look_v_at(prog, i) ==> super::spec_vlb::look_v_inst(prog, i),
        // VS-napl: a non-atomic lookaround is admitted only in a program
        // `spec_napl::napl_prog` names.
        super::spec_napl::look_n_at(prog, i) ==> super::spec_napl::look_n_inst(prog, i),
        look_g_at(prog, i) ==> !look1_at(prog, i),
        // VS-look-cond: an assertion condition is admitted only with no
        // recursion.
        look_c_at(prog, i) ==> look_c_inst(prog, i) && !look1_at(prog, i) && !look_g_at(prog, i),
{
    reveal(specified_cv);
    reveal(xg_inst);
    reveal(nl_inst);
    reveal(co_inst);
    if look_c_at(prog, i) {
        lemma_look_g_not_c(prog, i);
    }
    if super::spec_scs::scs_at(prog, i) {
        super::spec_scs::lemma_scs_apart(prog, i);
    }
    if super::spec_vlb::look_v_at(prog, i) {
        super::spec_vlb::lemma_look_v_apart(prog, i);
    }
    if super::spec_napl::look_n_at(prog, i) {
        super::spec_napl::lemma_look_n_apart(prog, i);
    }
    if prog.insts@[i] is LookStart {
        if !look1_at(prog, i) && !look_g_at(prog, i) && !look_c_at(prog, i) && !super::spec_napl::look_n_at(prog, i)
            && !super::spec_scs::scs_at(prog, i) && !super::spec_vlb::look_v_at(prog, i) {
            assert(!look1_inst(prog, i) || look1_at(prog, i));
        }
    }
    if prog.insts@[i] is LookEnd && i >= 2 {
        assert(look1_at(prog, i - 2) ==> prog.insts@[i - 2] is LookStart);
    }
}

/// A `specified_cv` program with a recursion's instruction has no
/// assertion condition (VS-look-cond), no script run's check and no
/// `\X`: `specified_cv` admits them only in a program with none
/// ([`look_c_inst`], [`sr_inst`], [`xg_inst`]). An `(*ACCEPT)` it admits
/// beside recursion too (VS-accept-c).
pub(crate) proof fn lemma_specified_cv_no_look_c<U>(prog: Program<U>)
    requires
        specified_cv(prog),
        !no_recurse(prog),
    ensures
        no_look_c(prog),
        no_sr(prog),
        no_xg(prog),
        no_nl(prog),
{
    assert forall|k: int| 0 <= k < prog.insts@.len() implies !#[trigger] look_c_at(prog, k) by {
        lemma_specified_cv_at(prog, k);
    }
    lemma_specified_cv_no_sr(prog);
    lemma_specified_cv_no_xg(prog);
    lemma_specified_cv_no_nl(prog);
}

/// A `specified_cv` program with a recursion's instruction has no `\R`
/// (VS-R, #1783): `specified_cv` admits a lone one only in a program with
/// none ([`nl_inst`]), and a repeated one not at all.
pub(crate) proof fn lemma_specified_cv_no_nl<U>(prog: Program<U>)
    requires
        specified_cv(prog),
        !no_recurse(prog),
    ensures
        no_nl(prog),
{
    reveal(nl_inst);
    assert forall|k: int| 0 <= k < prog.insts@.len() implies !#[trigger] nl_at(prog, k) by {
        lemma_specified_cv_at(prog, k);
    }
}

/// A `specified_cv` program with a recursion's instruction has no `\X`
/// (VS-X-b, #1668): `specified_cv` admits a lone one only in a program
/// with none ([`xg_inst`]), and a repeated one not at all.
pub(crate) proof fn lemma_specified_cv_no_xg<U>(prog: Program<U>)
    requires
        specified_cv(prog),
        !no_recurse(prog),
    ensures
        no_xg(prog),
{
    reveal(xg_inst);
    assert forall|k: int| 0 <= k < prog.insts@.len() implies !#[trigger] xg_at(prog, k) by {
        lemma_specified_cv_at(prog, k);
    }
}

/// A `specified_cv` program with a recursion's instruction has no script
/// run's check (VS-sr-b, #1600): `specified_cv` admits one only in a
/// program with none ([`sr_inst`]).
pub(crate) proof fn lemma_specified_cv_no_sr<U>(prog: Program<U>)
    requires
        specified_cv(prog),
        !no_recurse(prog),
    ensures
        no_sr(prog),
{
    assert forall|k: int| 0 <= k < prog.insts@.len() implies !#[trigger] sr_at(prog, k) by {
        lemma_specified_cv_at(prog, k);
    }
}

/// `specified_c`, `specified_cl` and `specified_cg` admit no assertion
/// condition (VS-look-cond); `specified_cv` does ([`look_c_inst`]).
pub(crate) proof fn lemma_specified_no_look_c<U>(prog: Program<U>)
    requires
        specified_c(prog) || specified_cl(prog) || specified_cg(prog),
    ensures
        no_look_c(prog),
        no_accept(prog),
        no_sr(prog),
        no_xg(prog),
        no_nl(prog),
{
    if specified_c(prog) {
        lemma_specified_c_cl(prog);
    }
    if specified_cl(prog) {
        lemma_specified_cl_cg(prog);
    }
    lemma_specified_cg_cv(prog);
    lemma_specified_cg_no_nl(prog);
}

/// [`lemma_specified_cv_at`] at an instruction that is no condition
/// (VS-cond) and no counted group's test or empty-iteration check
/// (VS-count): what it says without the [`cond_inst`] and [`count_inst`]
/// cases, so that a caller that handles those on their own does not case
/// on them.
pub(crate) proof fn lemma_specified_cv_at_nc<U>(prog: Program<U>, i: int)
    requires
        specified_cv(prog),
        0 <= i < prog.insts@.len(),
        !cond_inst(prog.insts@[i]),
        // VS-cond-R: nor a recursion condition.
        !cond_r_inst(prog.insts@[i]),
        !count_inst(prog.insts@[i]),
        !recurse_inst(prog.insts@[i]),
        !look_c_at(prog, i),
        !accept_at(prog, i),
        // VS-sr-b: nor a script run's check.
        !sr_at(prog, i),
        // VS-X-b: nor a lone `\X`.
        !xg_at(prog, i),
        // VS-R: nor a lone `\R`.
        !nl_at(prog, i),
        // VS-napl: nor a non-atomic lookaround's start.
        !super::spec_napl::look_n_hid(prog, i),
        // VS-callout: nor a callout point.
        !co_at(prog, i),
        // VS-scs: nor a scan_substring's start.
        !super::spec_scs::scs_hid(prog, i),
        // VS-vlb part 2: nor a variable-length lookbehind's start.
        !super::spec_vlb::vlb_hid(prog, i),
    ensures
        specified_inst(prog.insts@[i]) || state_inst(prog.insts@[i]) || ref_any(prog, prog.insts@[i]) || look1_inst(prog, i)
            || group_inst(prog, i) || verb_kind(prog, i) is Some,
        !(prog.insts@[i] is Cond),
        verb_kind(prog, i) is Some ==> prog.insts@[i] is Verb,
        look1_inst(prog, i) || group_inst(prog, i) ==> !(specified_inst(prog.insts@[i]) || state_inst(prog.insts@[i])
            || ref_any(prog, prog.insts@[i])) && (prog.insts@[i] is LookStart || prog.insts@[i] is LookEnd
            || prog.insts@[i] is AtomicStart || prog.insts@[i] is AtomicEnd),
        prog.insts@[i] is LookStart && look1_inst(prog, i) ==> look1_at(prog, i),
        // JIT-NL1 slice 2d: or a greedy or possessive `\R` one.
        prog.insts@[i] is RepeatOne ==> rep_cv(prog, i),
        prog.insts@[i] is LookStart ==> look1_at(prog, i) || look_g_at(prog, i),
        look_g_at(prog, i) ==> !look1_at(prog, i),
{
    reveal(super::spec_scs::scs_hid);
    reveal(super::spec_vlb::vlb_hid);
    reveal(super::spec_napl::look_n_hid);
    lemma_specified_cv_at(prog, i);
}

/// A group's step keeps a stack with no verb's choice point with none.
pub(crate) proof fn lemma_group_step_no_verb<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>)
    requires
        no_verb_stack(stack),
        0 <= c.pc < prog.insts@.len(),
    ensures
        group_step(prog, v, c, stack) matches GroupNext::Go(_, st) ==> no_verb_stack(st),
        group_step(prog, v, c, stack) matches GroupNext::Back(st) ==> no_verb_stack(st),
{
    if let Inst::LookStart { look, end, .. } = prog.insts@[c.pc] {
        if let LookKind::Behind { max, .. } = look.kind {
            // VS-lbu-c: where the UTF walk back goes (#1826).
            crate::vm::spec_lbu::lemma_behind_u_places(prog, v, c, stack, max, look.negated, end as int);
        }
    }
    lemma_no_verb_stack(stack);
    match prog.insts@[c.pc] {
        Inst::AtomicStart => {
            assert(no_verb_stack(stack.push(ChoiceC::Mark(c, MarkKind::Atomic))));
        },
        Inst::AtomicEnd => {
            let i = top_mark(stack, false);
            lemma_top_mark(stack, false);
            if 0 <= i {
                assert(no_verb_stack(stack.subrange(0, i)));
            }
        },
        Inst::LookStart { .. } => {
            if look_g_at(prog, c.pc) {
                assert(no_verb_stack(stack.push(ChoiceC::Mark(c, MarkKind::Look))));
            }
        },
        Inst::LookEnd => {
            let i = top_mark(stack, true);
            lemma_top_mark(stack, true);
            if 0 <= i {
                assert(no_verb_stack(stack.subrange(0, i)));
            }
        },
        _ => {},
    }
}

/// [`no_verb_stack`] holds of a prefix of such a stack, and of it with a
/// choice point that is not a verb's pushed.
pub(crate) proof fn lemma_no_verb_stack(stack: Seq<ChoiceC>)
    requires
        no_verb_stack(stack),
    ensures
        forall|i: int| 0 <= i <= stack.len() ==> #[trigger] no_verb_stack(stack.subrange(0, i)),
        forall|ch: ChoiceC| !(ch is Verb) && !(ch is Rec) && !super::spec_napl::is_closed(ch) && !super::spec_scs::is_restore(ch) ==> #[trigger] no_verb_stack(
            stack.push(ch),
        ),
        stack.len() > 0 ==> no_verb_stack(stack.drop_last()),
{
    assert forall|i: int| 0 <= i <= stack.len() implies #[trigger] no_verb_stack(stack.subrange(0, i)) by {
        assert forall|j: int| 0 <= j < stack.subrange(0, i).len() implies !(#[trigger] stack.subrange(0, i)[j] is Verb)
            && !(stack.subrange(0, i)[j] is Rec) && !super::spec_napl::is_closed(stack.subrange(0, i)[j]) && !super::spec_scs::is_restore(stack.subrange(0, i)[j]) by {
            assert(stack.subrange(0, i)[j] == stack[j]);
        }
    }
    assert forall|ch: ChoiceC| !(ch is Verb) && !(ch is Rec) && !super::spec_napl::is_closed(ch) && !super::spec_scs::is_restore(ch) implies #[trigger] no_verb_stack(
        stack.push(ch),
    ) by {
        assert forall|j: int| 0 <= j < stack.push(ch).len() implies !(#[trigger] stack.push(ch)[j] is Verb) && !(stack.push(
            ch,
        )[j] is Rec) && !super::spec_napl::is_closed(stack.push(ch)[j]) && !super::spec_scs::is_restore(stack.push(ch)[j]) by {
            if j < stack.len() {
                assert(stack.push(ch)[j] == stack[j]);
            }
        }
    }
    if stack.len() > 0 {
        assert(stack.drop_last() == stack.subrange(0, stack.len() - 1));
    }
}

/// On a program with no verb, no conditional group ([`no_cond`]) and no
/// counted group's test or empty-iteration check ([`no_count`]), from a
/// stack with no verb's choice point, [`vm_run_cv`] is [`vm_run_c`]
/// (VS-verbs): the answer's image
/// ([`ended`]), so every clause over [`vm_run_c`] carries over.
pub(crate) proof fn lemma_run_cv_c<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        no_verb(prog),
        no_verb_stack(stack),
        no_cond(prog),
        no_count(prog),
        no_recurse(prog),
        no_look_c(prog),
        no_accept(prog),
        (no_sr(prog) && no_xg(prog) && no_nl(prog) && super::spec_napl::no_napl(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && super::nlrep::nlw_free(prog)) || vm_run_c(prog, v, c, stack, fuel) is Some,
    ensures
        vm_run_cv(prog, v, c, stack, fuel) == ended(vm_run_c(prog, v, c, stack, fuel)),
    decreases fuel, 0nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
    lemma_no_verb_stack(stack);
    lemma_no_look_c(prog, v, c, stack);
    if fuel == 0 || !(0 <= c.pc < prog.insts@.len()) {
    } else {
        let f = (fuel - 1) as nat;
        let inst = prog.insts@[c.pc];
        let pos = c.pos;
        assert(verb_kind(prog, c.pc) is None);
        assert(!(inst is Cond));
        assert(!count_inst(inst));
        assert(!recurse_inst(inst));
        assert(!sr_at(prog, c.pc));
        assert(!xg_at(prog, c.pc));
        assert(!nl_at(prog, c.pc));
        assert(!co_at(prog, c.pc));
        match inst {
            Inst::Jump(t) => {
                lemma_run_cv_c(prog, v, moved(c, t as int, pos), stack, f);
            },
            Inst::Split { first, second } => {
                lemma_run_cv_c(prog, v, moved(c, first as int, pos), stack.push(ChoiceC::At(moved(c, second as int, pos))), f);
            },
            Inst::Fail => {
                if (no_sr(prog) && no_xg(prog) && no_nl(prog) && super::spec_napl::no_napl(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && super::nlrep::nlw_free(prog)) || vm_back_c(prog, v, stack, f) is Some {
                    lemma_back_cv_c(prog, v, stack, f);
                }
            },
            Inst::Match => {
                if (no_sr(prog) && no_xg(prog) && no_nl(prog) && super::spec_napl::no_napl(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && super::nlrep::nlw_free(prog)) || vm_back_c(prog, v, stack, f) is Some {
                    lemma_back_cv_c(prog, v, stack, f);
                }
            },
            Inst::Assert(a) => {
                if (no_sr(prog) && no_xg(prog) && no_nl(prog) && super::spec_napl::no_napl(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && super::nlrep::nlw_free(prog)) || vm_run_c(prog, v, moved(c, c.pc + 1, pos), stack, f) is Some {
                    lemma_run_cv_c(prog, v, moved(c, c.pc + 1, pos), stack, f);
                }
                if (no_sr(prog) && no_xg(prog) && no_nl(prog) && super::spec_napl::no_napl(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && super::nlrep::nlw_free(prog)) || vm_back_c(prog, v, stack, f) is Some {
                    lemma_back_cv_c(prog, v, stack, f);
                }
            },
            Inst::WordBoundary { negated } => {
                if (no_sr(prog) && no_xg(prog) && no_nl(prog) && super::spec_napl::no_napl(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && super::nlrep::nlw_free(prog)) || vm_run_c(prog, v, moved(c, c.pc + 1, pos), stack, f) is Some {
                    lemma_run_cv_c(prog, v, moved(c, c.pc + 1, pos), stack, f);
                }
                if (no_sr(prog) && no_xg(prog) && no_nl(prog) && super::spec_napl::no_napl(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && super::nlrep::nlw_free(prog)) || vm_back_c(prog, v, stack, f) is Some {
                    lemma_back_cv_c(prog, v, stack, f);
                }
            },
            Inst::UcpWordBoundary { negated } => {
                if (no_sr(prog) && no_xg(prog) && no_nl(prog) && super::spec_napl::no_napl(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && super::nlrep::nlw_free(prog)) || vm_run_c(prog, v, moved(c, c.pc + 1, pos), stack, f) is Some {
                    lemma_run_cv_c(prog, v, moved(c, c.pc + 1, pos), stack, f);
                }
                if (no_sr(prog) && no_xg(prog) && no_nl(prog) && super::spec_napl::no_napl(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && super::nlrep::nlw_free(prog)) || vm_back_c(prog, v, stack, f) is Some {
                    lemma_back_cv_c(prog, v, stack, f);
                }
            },
            Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } | Inst::BackrefCaseless { .. } => {
                if let Some(Some(e)) = ref_next_c(prog, v, c, inst) {
                    lemma_run_cv_c(prog, v, moved(c, c.pc + 1, e), stack, f);
                }
                if (no_sr(prog) && no_xg(prog) && no_nl(prog) && super::spec_napl::no_napl(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && super::nlrep::nlw_free(prog)) || vm_back_c(prog, v, stack, f) is Some {
                    lemma_back_cv_c(prog, v, stack, f);
                }
            },
            // BT-wide: the same arm in both runs.
            Inst::LiteralAlt { first, count } => {
                if (no_sr(prog) && no_xg(prog) && no_nl(prog) && super::spec_napl::no_napl(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && super::nlrep::nlw_free(prog)) || vm_back_c(prog, v, stack, f) is Some {
                    lemma_back_cv_c(prog, v, stack, f);
                }
                if let Some(e) = super::spec_lalt::lalt_spec(prog.literals@, v.s, pos, first, count) {
                    lemma_run_cv_c(prog, v, moved(c, c.pc + 1, e), stack, f);
                }
            },
            // VS-wany: the same arm in both runs.
            Inst::AnyWide { nl } => {
                if (no_sr(prog) && no_xg(prog) && no_nl(prog) && super::spec_napl::no_napl(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && super::nlrep::nlw_free(prog)) || vm_back_c(prog, v, stack, f) is Some {
                    lemma_back_cv_c(prog, v, stack, f);
                }
                if let Some(e) = wany_spec(prog, v.s, pos, nl) {
                    lemma_run_cv_c(prog, v, moved(c, c.pc + 1, e), stack, f);
                }
            },
            // VS-nlw: the same arm in both runs.
            Inst::NlWide => {
                if (no_sr(prog) && no_xg(prog) && no_nl(prog) && super::spec_napl::no_napl(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && super::nlrep::nlw_free(prog)) || vm_back_c(prog, v, stack, f) is Some {
                    lemma_back_cv_c(prog, v, stack, f);
                }
                if let Some(e) = nlw_next(prog, v, pos) {
                    lemma_run_cv_c(prog, v, moved(c, c.pc + 1, e), stack, f);
                }
            },
            Inst::RepeatOne { min, max, mode } => {
                if super::xrep::xg_rep(prog, c.pc) {
                    // `vm_run_c` is stuck on a `\X` repeat (GB1 item 6).
                    super::xrep::lemma_xg_rep_not_local(prog, c.pc);
                    assert(xg_at(prog, c.pc + 1));
                    assert(vm_rep_c(prog, v, c, RepNext::Stuck, stack, f) is None);
                    assert(vm_run_c(prog, v, c, stack, fuel) == vm_rep_c(prog, v, c, rep_start(prog, v.s, c.pc, pos, min, max, mode), stack, f));
                } else if super::nlrep::nl_rep(prog, c.pc) {
                    // `vm_run_c` is stuck on a `\R` repeat (JIT-NL1), and on
                    // the view's `NlWide` one (VS-nlw-rep, `nlw_free`).
                    super::nlrep::lemma_nl_rep_c(prog, v, c, stack, f, c.pc);
                    assert(prog.insts@[c.pc + 1] is AnyNewline || !super::nlrep::nlw_free(prog));
                    assert(vm_run_c(prog, v, c, stack, fuel) == vm_rep_c(prog, v, c, rep_start(prog, v.s, c.pc, pos, min, max, mode), stack, f));
                } else {
                    lemma_rep_cv_c(prog, v, c, rep_start(prog, v.s, c.pc, pos, min, max, mode), stack, f);
                }
            },
            _ => {
                if local_item(inst) {
                    if (no_sr(prog) && no_xg(prog) && no_nl(prog) && super::spec_napl::no_napl(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && super::nlrep::nlw_free(prog)) || vm_back_c(prog, v, stack, f) is Some {
                        lemma_back_cv_c(prog, v, stack, f);
                    }
                    if let Some(e) = local_item_spec(prog, v.s, pos, inst) {
                        lemma_run_cv_c(prog, v, moved(c, c.pc + 1, e), stack, f);
                    }
                } else if state_inst(inst) {
                    if let Some(x) = state_step(inst, c) {
                        lemma_run_cv_c(prog, v, x, stack, f);
                    }
                } else if look1_at(prog, c.pc) {
                    if (no_sr(prog) && no_xg(prog) && no_nl(prog) && super::spec_napl::no_napl(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && super::nlrep::nlw_free(prog)) || vm_run_c(prog, v, moved(c, c.pc + 3, pos), stack, f) is Some {
                        lemma_run_cv_c(prog, v, moved(c, c.pc + 3, pos), stack, f);
                    }
                    if (no_sr(prog) && no_xg(prog) && no_nl(prog) && super::spec_napl::no_napl(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && super::nlrep::nlw_free(prog)) || vm_back_c(prog, v, stack, f) is Some {
                        lemma_back_cv_c(prog, v, stack, f);
                    }
                } else {
                    lemma_group_step_no_verb(prog, v, c, stack);
                    match group_step(prog, v, c, stack) {
                        GroupNext::Go(x, st) => {
                            lemma_run_cv_c(prog, v, x, st, f);
                        },
                        GroupNext::Back(st) => {
                            lemma_back_cv_c(prog, v, st, f);
                        },
                        // VS-napl: nor a non-atomic lookaround's step.
                        GroupNext::Stuck => {
                            if super::spec_napl::no_napl(prog) {
                                assert(super::spec_napl::no_closed(stack));
                                super::spec_napl::lemma_napl_stuck(prog, v, c, stack);
                                // VS-vlb: nor a variable-length lookbehind's.
                                super::spec_vlb::lemma_no_napl_vlb(prog, v, c, stack);
                            }
                            // VS-scs: nor a scan_substring's step.
                            if super::spec_scs::no_scs(prog) {
                                super::spec_scs::lemma_scs_stuck(prog, v, c, stack);
                            }
                        },
                    }
                }
            },
        }
    }
}

/// [`lemma_run_cv_c`] for backtracking.
pub(crate) proof fn lemma_back_cv_c<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, stack: Seq<ChoiceC>, fuel: nat)
    requires
        no_verb(prog),
        no_verb_stack(stack),
        no_cond(prog),
        no_count(prog),
        no_recurse(prog),
        no_look_c(prog),
        no_accept(prog),
        (no_sr(prog) && no_xg(prog) && no_nl(prog) && super::spec_napl::no_napl(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && super::nlrep::nlw_free(prog)) || vm_back_c(prog, v, stack, fuel) is Some,
    ensures
        vm_back_cv(prog, v, stack, fuel) == ended(vm_back_c(prog, v, stack, fuel)),
    decreases fuel, 1nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
    lemma_no_verb_stack(stack);
    lemma_no_look_c(prog, v, Config { pc: -1, pos: 0, regs: Seq::empty(), slots: Seq::empty(), start: 0, mark: 0 }, stack);
    if stack.len() > 0 {
        let d = stack.drop_last();
        assert(stack.last() == stack[stack.len() - 1]);
        match stack.last() {
            ChoiceC::At(x) => {
                lemma_run_cv_c(prog, v, x, d, fuel);
            },
            ChoiceC::Rep(x, aux) => {
                if fuel > 0 && super::spec_vlb::retry_x(prog, x) {
                    // VS-vlb: no retry here (`no_napl`), or `vm_back_c` ends at it.
                    super::spec_vlb::lemma_retry_not_rep(prog, v.s, v.floor, x.pc, x.pos, aux);
                } else if fuel > 0 {
                    if super::xrep::xg_rep(prog, x.pc) {
                        super::xrep::lemma_xg_rep_not_local(prog, x.pc);
                        assert(xg_at(prog, x.pc + 1));
                    } else if super::nlrep::nl_rep(prog, x.pc) {
                        super::nlrep::lemma_nl_rep_c(prog, v, x, d, (fuel - 1) as nat, x.pc);
                        assert(prog.insts@[x.pc + 1] is AnyNewline || !super::nlrep::nlw_free(prog));
                    } else {
                        lemma_rep_cv_c(prog, v, x, rep_back(prog, v.s, x.pc, x.pos, aux), d, (fuel - 1) as nat);
                    }
                }
            },
            ChoiceC::Mark(x, k) => {
                if mark_neg(prog, x, k) {
                    lemma_run_cv_c(prog, v, moved(x, prog.insts@[x.pc]->end as int + 1, x.pos), d, fuel);
                } else if fuel > 0 {
                    // VS-scs: no restore marker on such a stack.
                    assert(stack.last() == stack[stack.len() - 1]);
                    super::spec_scs::lemma_back_view(v, stack.last());
                    lemma_back_cv_c(prog, v, d, (fuel - 1) as nat);
                }
            },
            ChoiceC::Verb(..) | ChoiceC::Rec(..) => {},
        }
    }
}

/// [`lemma_run_cv_c`] for a `RepeatOne`'s answer.
pub(crate) proof fn lemma_rep_cv_c<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    rn: RepNext,
    stack: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        no_verb(prog),
        no_verb_stack(stack),
        no_cond(prog),
        no_count(prog),
        no_recurse(prog),
        no_look_c(prog),
        no_accept(prog),
        (no_sr(prog) && no_xg(prog) && no_nl(prog) && super::spec_napl::no_napl(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && super::nlrep::nlw_free(prog)) || vm_rep_c(prog, v, c, rn, stack, fuel) is Some,
    ensures
        vm_rep_cv(prog, v, c, rn, stack, fuel) == ended(vm_rep_c(prog, v, c, rn, stack, fuel)),
    decreases fuel, 2nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
    lemma_no_verb_stack(stack);
    match rn {
        RepNext::Go(e, ch) => {
            if let Some(ch) = ch {
                assert(!(lift(ch, c) is Verb));
            }
            lemma_run_cv_c(prog, v, moved(c, c.pc + 2, e), push_lift(stack, ch, c), fuel);
        },
        RepNext::Fail => {
            lemma_back_cv_c(prog, v, stack, fuel);
        },
        RepNext::Stuck => {},
    }
}

/// On a program with no verb, no conditional group ([`no_cond`]) and no
/// counted group's test or empty-iteration check ([`no_count`]),
/// together [`plain`], from a stack with no verb's choice point,
/// [`vm_run_cs`] is [`vm_run_c`] (BT-verbs, BT-cond, BT-count): the
/// native code's run equations over [`vm_run_cs`] carry to those
/// programs. A `Cond`, a `Repeat` or a `NullCheck` goes on in
/// [`vm_run_cs`] where [`vm_run_c`] stops, so the premises are needed.
pub(crate) proof fn lemma_run_cs_c<U: CodeUnit>(prog: Program<U>, ctx: Seq<int>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        no_verb(prog),
        no_verb_stack(stack),
        no_cond(prog),
        no_count(prog),
        no_recurse(prog),
        no_look_c(prog),
        no_accept(prog),
        no_sr(prog),
        no_nl(prog),
        no_xg(prog),
        super::spec_napl::no_na(prog),
        no_co(prog),
        super::nlrep::nlw_free(prog),
    ensures
        vm_run_cs(prog, ctx, v, c, stack, fuel) == ended(vm_run_c(prog, v, c, stack, fuel)),
    decreases fuel, 0nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    reveal_with_fuel(vm_run_cs, 1);
    reveal_with_fuel(vm_back_cs, 1);
    reveal_with_fuel(vm_rep_cs, 1);
    lemma_no_verb_stack(stack);
    lemma_no_look_c(prog, v, c, stack);
    if fuel == 0 || !(0 <= c.pc < prog.insts@.len()) {
    } else {
        let f = (fuel - 1) as nat;
        let inst = prog.insts@[c.pc];
        let pos = c.pos;
        assert(!nl_at(prog, c.pc));
        assert(!xg_at(prog, c.pc));
        assert(verb_kind(prog, c.pc) is None);
        assert(!(inst is Cond));
        assert(!count_inst(inst));
        assert(!recurse_inst(inst));
        assert(!accept_at(prog, c.pc));
        assert(!sr_at(prog, c.pc));
        assert(!co_at(prog, c.pc));
        match inst {
            Inst::Jump(t) => {
                lemma_run_cs_c(prog, ctx, v, moved(c, t as int, pos), stack, f);
            },
            Inst::Split { first, second } => {
                lemma_run_cs_c(prog, ctx, v, moved(c, first as int, pos), stack.push(ChoiceC::At(moved(c, second as int, pos))), f);
            },
            Inst::Fail => {
                lemma_back_cs_c(prog, ctx, v, stack, f);
            },
            Inst::Match => {
                lemma_back_cs_c(prog, ctx, v, stack, f);
            },
            Inst::Assert(a) => {
                lemma_run_cs_c(prog, ctx, v, moved(c, c.pc + 1, pos), stack, f);
                lemma_back_cs_c(prog, ctx, v, stack, f);
            },
            Inst::WordBoundary { negated } => {
                lemma_run_cs_c(prog, ctx, v, moved(c, c.pc + 1, pos), stack, f);
                lemma_back_cs_c(prog, ctx, v, stack, f);
            },
            Inst::UcpWordBoundary { negated } => {
                lemma_run_cs_c(prog, ctx, v, moved(c, c.pc + 1, pos), stack, f);
                lemma_back_cs_c(prog, ctx, v, stack, f);
            },
            Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } | Inst::BackrefCaseless { .. } => {
                if let Some(Some(e)) = ref_next_c(prog, v, c, inst) {
                    lemma_run_cs_c(prog, ctx, v, moved(c, c.pc + 1, e), stack, f);
                }
                lemma_back_cs_c(prog, ctx, v, stack, f);
            },
            Inst::RepeatOne { min, max, mode } => {
                assert(!nl_at(prog, c.pc + 1));
                assert(!super::nlrep::nl_rep(prog, c.pc)) by {
                    if c.pc + 1 < prog.insts@.len() {
                        assert(!(prog.insts@[c.pc + 1] is NlWide && prog.insts@[c.pc + 1 - 1] is RepeatOne));
                    }
                }
                // BT-X-rep (#2292): nor a `\X` one.
                assert(!super::xrep::xg_rep(prog, c.pc)) by {
                    if 0 <= c.pc && c.pc + 1 < prog.insts@.len() {
                        assert(!xg_at(prog, c.pc + 1));
                    }
                }
                lemma_rep_cs_c(prog, ctx, v, c, rep_start(prog, v.s, c.pc, pos, min, max, mode), stack, f);
            },
            // BT-wide: the same arm in both runs.
            Inst::LiteralAlt { first, count } => {
                lemma_back_cs_c(prog, ctx, v, stack, f);
                if let Some(e) = super::spec_lalt::lalt_spec(prog.literals@, v.s, pos, first, count) {
                    lemma_run_cs_c(prog, ctx, v, moved(c, c.pc + 1, e), stack, f);
                }
            },
            // VS-wany: the same arm in both runs.
            Inst::AnyWide { nl } => {
                lemma_back_cs_c(prog, ctx, v, stack, f);
                if let Some(e) = wany_spec(prog, v.s, pos, nl) {
                    lemma_run_cs_c(prog, ctx, v, moved(c, c.pc + 1, e), stack, f);
                }
            },
            // VS-nlw: the same arm in both runs.
            Inst::NlWide => {
                lemma_back_cs_c(prog, ctx, v, stack, f);
                if let Some(e) = nlw_next(prog, v, pos) {
                    lemma_run_cs_c(prog, ctx, v, moved(c, c.pc + 1, e), stack, f);
                }
            },
            _ => {
                if local_item(inst) {
                    lemma_back_cs_c(prog, ctx, v, stack, f);
                    if let Some(e) = local_item_spec(prog, v.s, pos, inst) {
                        lemma_run_cs_c(prog, ctx, v, moved(c, c.pc + 1, e), stack, f);
                    }
                } else if state_inst(inst) {
                    if let Some(x) = state_step(inst, c) {
                        lemma_run_cs_c(prog, ctx, v, x, stack, f);
                    }
                } else if look1_at(prog, c.pc) {
                    lemma_run_cs_c(prog, ctx, v, moved(c, c.pc + 3, pos), stack, f);
                    lemma_back_cs_c(prog, ctx, v, stack, f);
                } else {
                    lemma_group_step_no_verb(prog, v, c, stack);
                    match group_step(prog, v, c, stack) {
                        GroupNext::Go(x, st) => {
                            lemma_run_cs_c(prog, ctx, v, x, st, f);
                        },
                        GroupNext::Back(st) => {
                            lemma_back_cs_c(prog, ctx, v, st, f);
                        },
                        // VS-napl-cs: nor a non-atomic lookaround's step.
                        GroupNext::Stuck => {
                            super::spec_napl::lemma_napl_stuck_c(prog, v, c, stack);
                            // VS-vlb: nor a variable-length lookbehind's.
                            super::spec_napl::lemma_no_na(prog);
                            super::spec_vlb::lemma_no_napl_vlb(prog, v, c, stack);
                            // BT-scs: nor a scan_substring's.
                            super::spec_scs::lemma_no_na_scs(prog, v, c, stack);
                        },
                    }
                }
            },
        }
    }
}

/// [`lemma_run_cs_c`] for backtracking.
pub(crate) proof fn lemma_back_cs_c<U: CodeUnit>(prog: Program<U>, ctx: Seq<int>, v: AttemptView<U>, stack: Seq<ChoiceC>, fuel: nat)
    requires
        no_verb(prog),
        no_verb_stack(stack),
        no_cond(prog),
        no_count(prog),
        no_recurse(prog),
        no_look_c(prog),
        no_accept(prog),
        no_sr(prog),
        no_nl(prog),
        no_xg(prog),
        super::spec_napl::no_na(prog),
        no_co(prog),
        super::nlrep::nlw_free(prog),
    ensures
        vm_back_cs(prog, ctx, v, stack, fuel) == ended(vm_back_c(prog, v, stack, fuel)),
    decreases fuel, 1nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    reveal_with_fuel(vm_run_cs, 1);
    reveal_with_fuel(vm_back_cs, 1);
    reveal_with_fuel(vm_rep_cs, 1);
    lemma_no_verb_stack(stack);
    lemma_no_look_c(prog, v, Config { pc: -1, pos: 0, regs: Seq::empty(), slots: Seq::empty(), start: 0, mark: 0 }, stack);
    if stack.len() > 0 {
        let d = stack.drop_last();
        assert(stack.last() == stack[stack.len() - 1]);
        match stack.last() {
            ChoiceC::At(x) => {
                lemma_run_cs_c(prog, ctx, v, x, d, fuel);
            },
            ChoiceC::Rep(x, aux) => {
                if fuel > 0 {
                    assert(!nl_at(prog, x.pc + 1));
                    assert(!super::nlrep::nl_rep(prog, x.pc)) by {
                        if 0 <= x.pc && x.pc + 1 < prog.insts@.len() {
                            assert(!(prog.insts@[x.pc + 1] is NlWide && prog.insts@[x.pc + 1 - 1] is RepeatOne));
                        }
                    }
                    // BT-X-rep (#2292): nor a `\X` one.
                    assert(!super::xrep::xg_rep(prog, x.pc)) by {
                        if 0 <= x.pc && x.pc + 1 < prog.insts@.len() {
                            assert(!xg_at(prog, x.pc + 1));
                        }
                    }
                    lemma_rep_cs_c(prog, ctx, v, x, rep_back(prog, v.s, x.pc, x.pos, aux), d, (fuel - 1) as nat);
                }
            },
            ChoiceC::Mark(x, k) => {
                if mark_neg(prog, x, k) {
                    lemma_run_cs_c(prog, ctx, v, moved(x, prog.insts@[x.pc]->end as int + 1, x.pos), d, fuel);
                } else if fuel > 0 {
                    // BT-scs: no restore marker's view in such a program.
                    super::spec_scs::lemma_no_na_no_scs(prog);
                    super::spec_scs::lemma_cs_view(prog, v, stack.last());
                    lemma_back_cs_c(prog, ctx, v, d, (fuel - 1) as nat);
                }
            },
            ChoiceC::Verb(..) | ChoiceC::Rec(..) => {},
        }
    }
}

/// [`lemma_run_cs_c`] for a `RepeatOne`'s answer.
pub(crate) proof fn lemma_rep_cs_c<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    c: Config,
    rn: RepNext,
    stack: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        no_verb(prog),
        no_verb_stack(stack),
        no_cond(prog),
        no_count(prog),
        no_recurse(prog),
        no_look_c(prog),
        no_accept(prog),
        no_sr(prog),
        no_nl(prog),
        no_xg(prog),
        super::spec_napl::no_na(prog),
        no_co(prog),
        super::nlrep::nlw_free(prog),
    ensures
        vm_rep_cs(prog, ctx, v, c, rn, stack, fuel) == ended(vm_rep_c(prog, v, c, rn, stack, fuel)),
    decreases fuel, 2nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    reveal_with_fuel(vm_run_cs, 1);
    reveal_with_fuel(vm_back_cs, 1);
    reveal_with_fuel(vm_rep_cs, 1);
    lemma_no_verb_stack(stack);
    match rn {
        RepNext::Go(e, ch) => {
            if let Some(ch) = ch {
                assert(!(lift(ch, c) is Verb));
            }
            lemma_run_cs_c(prog, ctx, v, moved(c, c.pc + 2, e), push_lift(stack, ch, c), fuel);
        },
        RepNext::Fail => {
            lemma_back_cs_c(prog, ctx, v, stack, fuel);
        },
        RepNext::Stuck => {},
    }
}


/// [`vm_run_cs`]'s arm for a variable-length lookbehind (VS-vlb), or
/// where none steps a scan_substring's (BT-scs, `spec_scs::scs_run_cs`),
/// folded so that [`lemma_cs_group_step`]'s callers, which step no such
/// lookbehind, do not weigh it. Reveal it to read it.
#[verifier::opaque]
pub(crate) open spec fn cs_vlb_next<U: CodeUnit>(prog: Program<U>, ctx: Seq<int>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, k: nat) -> Option<Ended> {
    if super::spec_vlb::vlb_step(prog, v, c, stack) is Stuck {
        super::spec_scs::scs_run_cs(prog, ctx, v, c, stack, k + 1)
    } else if k + 1 >= super::spec_vlb::vlb_cost(prog, c, stack) {
        match super::spec_vlb::vlb_step(prog, v, c, stack) {
            GroupNext::Go(n, st) => vm_run_cs(prog, ctx, v, n, st, (k + 1 - super::spec_vlb::vlb_cost(prog, c, stack)) as nat),
            GroupNext::Back(st) => vm_back_cs(prog, ctx, v, st, (k + 1 - super::spec_vlb::vlb_cost(prog, c, stack)) as nat),
            GroupNext::Stuck => None,
        }
    } else {
        None
    }
}

/// For [`vm_run_cs`] (BT-verbs): A part of a group at `c`'s place ([`group_inst`]) that is not a
/// one-step lookaround takes one step, as [`group_step`] says (VS-group).
pub(crate) proof fn lemma_cs_group_step<U: CodeUnit>(prog: Program<U>, ctx: Seq<int>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, k: nat)
    requires
        0 <= c.pc < prog.insts@.len(),
        group_inst(prog, c.pc) || look_c_at(prog, c.pc),
        !look1_at(prog, c.pc),
    ensures
        vm_run_cs(prog, ctx, v, c, stack, k + 1) == match group_step(prog, v, c, stack) {
            GroupNext::Go(n, st) => vm_run_cs(prog, ctx, v, n, st, k),
            GroupNext::Back(st) => vm_back_cs(prog, ctx, v, st, k),
            // An assertion condition (BT-look-cond).
            GroupNext::Stuck => match cond_step(prog, v, c, stack) {
                GroupNext::Go(n, st) => vm_run_cs(prog, ctx, v, n, st, k),
                GroupNext::Back(st) => vm_back_cs(prog, ctx, v, st, k),
                // A non-atomic lookaround (VS-napl-cs, #1841;
                // `spec_napl::lemma_run_cs_napl`).
                GroupNext::Stuck => if rv_verbs(prog) && k + 1 >= super::spec_napl::napl_cost(prog, c) {
                    match super::spec_napl::napl_step(prog, v, c, stack) {
                        GroupNext::Go(n, st) => vm_run_cs(prog, ctx, v, n, st, (k + 1 - super::spec_napl::napl_cost(prog, c)) as nat),
                        GroupNext::Back(st) => vm_back_cs(prog, ctx, v, st, (k + 1 - super::spec_napl::napl_cost(prog, c)) as nat),
                        // VS-vlb: a variable-length lookbehind's step, as in `vm_run_cs`
                        // ([`cs_vlb_next`]).
                        GroupNext::Stuck => cs_vlb_next(prog, ctx, v, c, stack, k),
                    }
                } else {
                    None
                },
            },
        },
{
    reveal(cs_vlb_next);
    reveal_with_fuel(vm_run_cs, 1);
    reveal_with_fuel(vm_back_cs, 1);
    reveal_with_fuel(vm_rep_cs, 1);
}

/// For [`vm_run_cs`] (BT-verbs): A one-step lookaround at `c`'s place ([`look1_at`]) takes one step:
/// on past its `LookEnd` at the same position where it holds, else
/// backtracking (VS-look).
pub(crate) proof fn lemma_run_cs_look1<U: CodeUnit>(prog: Program<U>, ctx: Seq<int>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, k: nat)
    requires
        look1_at(prog, c.pc),
    ensures
        vm_run_cs(prog, ctx, v, c, stack, 0) is None,
        vm_run_cs(prog, ctx, v, c, stack, k + 1) == if look1_holds(prog, v, c.pc, c.pos) {
            vm_run_cs(prog, ctx, v, moved(c, c.pc + 3, c.pos), stack, k)
        } else {
            vm_back_cs(prog, ctx, v, stack, k)
        },
{
    reveal_with_fuel(vm_run_cs, 1);
    reveal_with_fuel(vm_back_cs, 1);
    reveal_with_fuel(vm_rep_cs, 1);
}

/// For [`vm_run_cs`] (BT-verbs): A backreference's step in the state model: on after it where
/// [`ref_next_c`] goes on, backtracking where it fails.
pub(crate) proof fn lemma_run_cs_ref<U: CodeUnit>(prog: Program<U>, ctx: Seq<int>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, k: nat)
    requires
        0 <= c.pc < prog.insts@.len(),
        ref_next_c(prog, v, c, prog.insts@[c.pc]) is Some,
    ensures
        vm_run_cs(prog, ctx, v, c, stack, 0) is None,
        vm_run_cs(prog, ctx, v, c, stack, k + 1) == match ref_next_c(prog, v, c, prog.insts@[c.pc]) {
            Some(Some(e)) => vm_run_cs(prog, ctx, v, moved(c, c.pc + 1, e), stack, k),
            _ => vm_back_cs(prog, ctx, v, stack, k),
        },
{
    reveal_with_fuel(vm_run_cs, 1);
    reveal_with_fuel(vm_back_cs, 1);
    reveal_with_fuel(vm_rep_cs, 1);
}

/// [`lemma_back_c_at`] for [`vm_run_cs`] (BT-verbs).
pub(crate) proof fn lemma_back_cs_at<U: CodeUnit>(prog: Program<U>, ctx: Seq<int>, v: AttemptView<U>, stack: Seq<ChoiceC>, k: nat)
    requires
        stack.len() > 0,
        stack.last() is At,
    ensures
        vm_back_cs(prog, ctx, v, stack, k) == vm_run_cs(prog, ctx, v, snap(stack.last()), stack.drop_last(), k),
{
    reveal_with_fuel(vm_run_cs, 1);
    reveal_with_fuel(vm_back_cs, 1);
    reveal_with_fuel(vm_rep_cs, 1);
}

/// [`vm_back_cs`] unfolded once (BT-verbs), as `witness::lemma_back_c_unfold`
/// unfolds `vm_back_c`.
pub(crate) proof fn lemma_back_cs_unfold<U: CodeUnit>(prog: Program<U>, ctx: Seq<int>, v: AttemptView<U>, st: Seq<ChoiceC>, fuel: nat)
    ensures
        vm_back_cs(prog, ctx, v, st, fuel) == if st.len() == 0 {
            Some(Ended::NoMatch)
        } else {
            match st.last() {
                ChoiceC::At(x) => vm_run_cs(prog, ctx, v, x, st.drop_last(), fuel),
                ChoiceC::Rep(x, aux) => if fuel == 0 {
                    None
                } else if rv_verbs(prog) && super::spec_vlb::retry_x(prog, x) {
                    // VS-vlb: a retry, as in `vm_back_cs`.
                    match super::spec_vlb::retry_step(prog, v, x, aux, st.drop_last()) {
                        GroupNext::Go(n, s2) => vm_run_cs(prog, ctx, v, n, s2, (fuel - 1) as nat),
                        GroupNext::Back(s2) => vm_back_cs(prog, ctx, v, s2, (fuel - 1) as nat),
                        GroupNext::Stuck => None,
                    }
                } else {
                    vm_rep_cs(
                        prog,
                        ctx,
                        v,
                        x,
                        super::spec_xrep_cs::cs_rep_back(prog, v.s, v.floor, x.pc, x.pos, aux),
                        st.drop_last(),
                        (fuel - 1) as nat,
                    )
                },
                ChoiceC::Mark(x, k) => if mark_neg(prog, x, k) {
                    vm_run_cs(prog, ctx, v, moved(x, prog.insts@[x.pc]->end as int + 1, x.pos), st.drop_last(), fuel)
                } else if mark_cond(prog, x, k) {
                    vm_run_cs(prog, ctx, v, moved(x, cond_target(prog, x.pc, false), x.pos), st.drop_last(), fuel)
                } else if fuel == 0 {
                    None
                } else {
                    vm_back_cs(prog, ctx, super::spec_scs::cs_view(prog, v, st.last()), st.drop_last(), (fuel - 1) as nat)
                },
                ChoiceC::Verb(x) => if fuel == 0 {
                    None
                } else {
                    match verb_kind(prog, x.pc) {
                        Some(k) => if k is Branch || k is GroupEnd {
                            vm_back_cs(prog, ctx, v, st.drop_last(), (fuel - 1) as nat)
                        } else {
                            let b = static_boundary(prog, ctx, st.drop_last(), k, x.pc);
                            if b < 0 {
                                Some(verb_end(k, x))
                            } else {
                                vm_back_cs(prog, ctx, v, st.subrange(0, b + 1), (fuel - 1) as nat)
                            }
                        },
                        None => None,
                    }
                },
                ChoiceC::Rec(_) => if fuel == 0 {
                    None
                } else {
                    vm_back_cs(prog, ctx, v, st.drop_last(), (fuel - 1) as nat)
                },
            }
        },
{
    reveal_with_fuel(vm_run_cs, 1);
    reveal_with_fuel(vm_back_cs, 1);
    reveal_with_fuel(vm_rep_cs, 1);
}

/// Backtracking onto a choice point on top of [`vm_run_cv`]'s stack runs
/// from its snapshot.
pub(crate) proof fn lemma_back_cv_at<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, stack: Seq<ChoiceC>, k: nat)
    requires
        stack.len() > 0,
        stack.last() is At,
    ensures
        vm_back_cv(prog, v, stack, k) == vm_run_cv(prog, v, snap(stack.last()), stack.drop_last(), k),
{
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
}

/// [`lemma_back_c_mark`] for [`vm_run_cv`].
pub(crate) proof fn lemma_back_cv_mark<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, stack: Seq<ChoiceC>, k: nat)
    requires
        stack.len() > 0,
        stack.last() is Mark,
    ensures
        stack.last() matches ChoiceC::Mark(x, kd) ==> (mark_neg(prog, x, kd) ==> vm_back_cv(prog, v, stack, k) == vm_run_cv(
            prog,
            v,
            moved(x, prog.insts@[x.pc]->end as int + 1, x.pos),
            stack.drop_last(),
            k,
        )),
        stack.last() matches ChoiceC::Mark(x, kd) ==> (!mark_neg(prog, x, kd) && !mark_cond(prog, x, kd) ==> vm_back_cv(
            prog,
            v,
            stack,
            k + 1,
        ) == vm_back_cv(prog, super::spec_scs::back_view(v, stack.last()), stack.drop_last(), k)),
        stack.last() matches ChoiceC::Mark(x, kd) ==> (!mark_neg(prog, x, kd) && !mark_cond(prog, x, kd) ==> vm_back_cv(
            prog,
            v,
            stack,
            0,
        ) is None),
        // VS-look-cond: a positive assertion condition's body failed.
        stack.last() matches ChoiceC::Mark(x, kd) ==> (mark_cond(prog, x, kd) ==> vm_back_cv(prog, v, stack, k) == vm_run_cv(
            prog,
            v,
            moved(x, cond_target(prog, x.pc, false), x.pos),
            stack.drop_last(),
            k,
        )),
{
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
}

/// [`lemma_back_c_rep`] for [`vm_run_cv`].
pub(crate) proof fn lemma_back_cv_rep<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, stack: Seq<ChoiceC>, k: nat)
    requires
        stack.len() > 0,
        stack.last() matches ChoiceC::Rep(_, _),
    ensures
        vm_back_cv(prog, v, stack, 0) is None,
        match stack.last() {
            ChoiceC::Rep(x, aux) => !super::spec_vlb::retry_x(prog, x) ==> vm_back_cv(prog, v, stack, k + 1) == vm_rep_cv(
                prog,
                v,
                x,
                if super::nlrep::nl_rep(prog, x.pc) {
                    super::nlrep::nrep_back(prog, v.s, x.pc, x.pos, aux)
                } else {
                    super::xrep::xrep_back(prog, v.s, v.floor, x.pc, x.pos, aux)
                },
                stack.drop_last(),
                k,
            ),
            _ => true,
        },
        // A local item's repeat is no `\X` one: `rep_back`'s step.
        match stack.last() {
            ChoiceC::Rep(x, aux) => rep_local(prog, x.pc) ==> vm_back_cv(prog, v, stack, k + 1) == vm_rep_cv(
                prog,
                v,
                x,
                rep_back(prog, v.s, x.pc, x.pos, aux),
                stack.drop_last(),
                k,
            ),
            _ => true,
        },
{
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
    if let ChoiceC::Rep(x, _) = stack.last() {
        // VS-vlb: a local item's repeat is no retry.
        if super::spec_vlb::retry_x(prog, x) {
            super::spec_vlb::lemma_retry_not_rep(prog, v.s, v.floor, x.pc, x.pos, 0);
        }
        if super::xrep::xg_rep(prog, x.pc) {
            super::xrep::lemma_xg_rep_not_local(prog, x.pc);
        } else if super::nlrep::nl_rep(prog, x.pc) {
            super::nlrep::lemma_nl_rep_not_local(prog, x.pc);
        }
    }
}

/// With no choice point left, backtracking in [`vm_run_cv`] finds no
/// match.
pub(crate) proof fn lemma_back_cv_empty<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, stack: Seq<ChoiceC>, k: nat)
    requires
        stack.len() == 0,
    ensures
        vm_back_cv(prog, v, stack, k) == Some(Ended::NoMatch),
{
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
}

/// Backtracking onto a verb's choice point on top (VS-verbs), a step of
/// its own: a `(*THEN)` marker's backtracks on below it; a cutting verb's
/// backtracks onto its boundary with the stack cut to it, or ends with
/// the verb's outcome when it has none.
pub(crate) proof fn lemma_back_cv_verb<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, stack: Seq<ChoiceC>, k: nat)
    requires
        stack.len() > 0,
        stack.last() is Verb,
    ensures
        vm_back_cv(prog, v, stack, 0) is None,
        ({
            let x = stack.last()->Verb_0;
            let d = stack.drop_last();
            match verb_kind(prog, x.pc) {
                Some(kd) => if kd is Branch || kd is GroupEnd {
                    vm_back_cv(prog, v, stack, k + 1) == vm_back_cv(prog, v, d, k)
                } else {
                    let b = verb_boundary(prog, d, kd is Then, x.pc, 0);
                    &&& b < 0 ==> vm_back_cv(prog, v, stack, k + 1) == Some(verb_end(kd, x))
                    &&& b >= 0 ==> vm_back_cv(prog, v, stack, k + 1) == vm_back_cv(prog, v, stack.subrange(0, b + 1), k)
                },
                None => vm_back_cv(prog, v, stack, k + 1) is None,
            }
        }),
{
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
}

/// Backtracking onto a recursion's mark on top (VS-recurse), a step of
/// its own: it backtracks on below it.
pub(crate) proof fn lemma_back_cv_rec<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, stack: Seq<ChoiceC>, k: nat)
    requires
        stack.len() > 0,
        stack.last() is Rec,
    ensures
        vm_back_cv(prog, v, stack, 0) is None,
        vm_back_cv(prog, v, stack, k + 1) == vm_back_cv(prog, v, stack.drop_last(), k),
{
    reveal_with_fuel(vm_back_cv, 1);
}

/// [`lemma_rep_c_next`] for [`vm_run_cv`].
pub(crate) proof fn lemma_rep_cv_next<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    r: RepNext,
    stack: Seq<ChoiceC>,
    k: nat,
)
    ensures
        r matches RepNext::Go(e, ch) ==> vm_rep_cv(prog, v, c, r, stack, k) == vm_run_cv(
            prog,
            v,
            moved(c, c.pc + 2, e),
            push_lift(stack, ch, c),
            k,
        ),
        r is Fail ==> vm_rep_cv(prog, v, c, r, stack, k) == vm_back_cv(prog, v, stack, k),
{
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
}

/// [`lemma_run_c_fail`] for [`vm_run_cv`].
pub(crate) proof fn lemma_run_cv_fail<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, k: nat)
    requires
        0 <= c.pc < prog.insts@.len(),
        local_item(prog.insts@[c.pc]),
        local_item_spec(prog, v.s, c.pos, prog.insts@[c.pc]) is None,
    ensures
        vm_run_cv(prog, v, c, stack, 0) is None,
        vm_run_cv(prog, v, c, stack, k + 1) == vm_back_cv(prog, v, stack, k),
{
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
}

/// [`lemma_run_c_group`] for [`vm_run_cv`].
pub(crate) proof fn lemma_run_cv_group<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, k: nat)
    requires
        0 <= c.pc < prog.insts@.len(),
        group_inst(prog, c.pc),
        !look1_at(prog, c.pc),
    ensures
        vm_run_cv(prog, v, c, stack, k + 1) == match group_step(prog, v, c, stack) {
            GroupNext::Go(n, st) => vm_run_cv(prog, v, n, st, k),
            GroupNext::Back(st) => vm_back_cv(prog, v, st, k),
            GroupNext::Stuck => match cond_step(prog, v, c, stack) {
                GroupNext::Go(n, st) => vm_run_cv(prog, v, n, st, k),
                GroupNext::Back(st) => vm_back_cv(prog, v, st, k),
                // VS-napl: a non-atomic lookaround's step, for its cost.
                GroupNext::Stuck => if k + 1 >= super::spec_napl::napl_cost(prog, c) {
                    match super::spec_napl::napl_step(prog, v, c, stack) {
                        GroupNext::Go(n, st) => vm_run_cv(prog, v, n, st, (k + 1 - super::spec_napl::napl_cost(prog, c)) as nat),
                        GroupNext::Back(st) => vm_back_cv(prog, v, st, (k + 1 - super::spec_napl::napl_cost(prog, c)) as nat),
                        // VS-vlb: a variable-length lookbehind's step, for its cost.
                        GroupNext::Stuck => if super::spec_vlb::vlb_step(prog, v, c, stack) is Stuck {
                            super::spec_scs::scs_run_cv(prog, v, c, stack, k + 1)
                        } else if k + 1 >= super::spec_vlb::vlb_cost(prog, c, stack) {
                            match super::spec_vlb::vlb_step(prog, v, c, stack) {
                                GroupNext::Go(n, st) => vm_run_cv(prog, v, n, st, (k + 1 - super::spec_vlb::vlb_cost(prog, c, stack)) as nat),
                                GroupNext::Back(st) => vm_back_cv(prog, v, st, (k + 1 - super::spec_vlb::vlb_cost(prog, c, stack)) as nat),
                                GroupNext::Stuck => None,
                            }
                        } else {
                            None
                        },
                    }
                } else {
                    None
                },
            },
        },
{
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
    assert(verb_kind(prog, c.pc) is None);
}

/// An assertion condition's `LookStart` (VS-look-cond) runs as
/// [`cond_step`] says.
pub(crate) proof fn lemma_run_cv_cond<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, k: nat)
    requires
        look_c_at(prog, c.pc),
    ensures
        vm_run_cv(prog, v, c, stack, k + 1) == match cond_step(prog, v, c, stack) {
            GroupNext::Go(n, st) => vm_run_cv(prog, v, n, st, k),
            GroupNext::Back(st) => vm_back_cv(prog, v, st, k),
            GroupNext::Stuck => None,
        },
        cond_step(prog, v, c, stack) is Go,
{
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
    assert(verb_kind(prog, c.pc) is None);
    assert(!look1_at(prog, c.pc));
    assert(!look_g_at(prog, c.pc));
}

/// [`lemma_run_c_look1`] for [`vm_run_cv`].
pub(crate) proof fn lemma_run_cv_look1<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, k: nat)
    requires
        look1_at(prog, c.pc),
    ensures
        vm_run_cv(prog, v, c, stack, 0) is None,
        vm_run_cv(prog, v, c, stack, k + 1) == if look1_holds(prog, v, c.pc, c.pos) {
            vm_run_cv(prog, v, moved(c, c.pc + 3, c.pos), stack, k)
        } else {
            vm_back_cv(prog, v, stack, k)
        },
{
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
}

/// A verb at `c`'s place (VS-verbs) pushes its choice point and goes on
/// past it.
pub(crate) proof fn lemma_run_cv_verb<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, k: nat)
    requires
        verb_kind(prog, c.pc) is Some,
    ensures
        vm_run_cv(prog, v, c, stack, 0) is None,
        vm_run_cv(prog, v, c, stack, k + 1) == vm_run_cv(prog, v, moved(c, c.pc + 1, c.pos), stack.push(ChoiceC::Verb(c)), k),
{
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
    assert(prog.insts@[c.pc] is Verb);
    assert(!look1_at(prog, c.pc));
}

/// An unnamed `(*ACCEPT)` at `c`'s place (VS-accept-b) ends the attempt
/// as [`accept_end`] says, or steps as [`accept_step`] says.
pub(crate) proof fn lemma_run_cv_accept<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, k: nat)
    requires
        accept_at(prog, c.pc),
    ensures
        vm_run_cv(prog, v, c, stack, k + 1) == match accept_end(prog, v, c, stack) {
            Some(e) => Some(e),
            None => match accept_step(prog, v, c, stack) {
                GroupNext::Go(n, st) => vm_run_cv(prog, v, n, st, k),
                GroupNext::Back(st) => vm_back_cv(prog, v, st, k),
                GroupNext::Stuck => None,
            },
        },
{
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
    assert(prog.insts@[c.pc] is Verb);
    assert(!look1_at(prog, c.pc));
    assert(verb_kind(prog, c.pc) is None);
}

/// [`lemma_follow_fails_c`] for [`vm_run_cv`].
pub(crate) proof fn lemma_follow_fails_cv<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, k: nat)
    requires
        ruled_out(prog, v.s, c.pc, c.pos, c.regs.len() as int, c.slots.len() as int),
    ensures
        follow_fuel(prog, c.pc, c.regs.len() as int, c.slots.len() as int) >= 1,
        vm_run_cv(prog, v, c, stack, k + follow_fuel(prog, c.pc, c.regs.len() as int, c.slots.len() as int))
            == vm_back_cv(prog, v, stack, k),
    decreases prog.insts@.len() - c.pc,
{
    let (nr, ns) = (c.regs.len() as int, c.slots.len() as int);
    lemma_follow_at(prog, c.pc, nr, ns);
    let inst = prog.insts@[c.pc];
    match inst {
        Inst::Save(_) | Inst::Capture { .. } => {
            assert(state_inst(inst));
            assert(state_step(inst, c) is Some);
            let n = state_step(inst, c)->0;
            lemma_state_step_shape(inst, c);
            assert(follow_spec(prog, c.pc, nr, ns) == follow_spec(prog, n.pc, nr, ns));
            lemma_follow_fails_cv(prog, v, n, stack, k);
            lemma_follow_at(prog, n.pc, nr, ns);
            let f = k + follow_fuel(prog, n.pc, nr, ns);
            assert(follow_fuel(prog, c.pc, nr, ns) == follow_fuel(prog, n.pc, nr, ns) + 1);
            assert(vm_run_cv(prog, v, c, stack, f + 1) == vm_run_cv(prog, v, n, stack, f)) by {
                reveal_with_fuel(vm_run_cv, 1);
            }
        },
        _ => {
            assert(local_item(inst));
            assert(local_item_spec(prog, v.s, c.pos, inst) is None) by {
                lemma_follow_unit_fails(prog, v.s, c.pos, inst);
            }
            lemma_run_cv_fail(prog, v, c, stack, k);
        },
    }
}

/// [`lemma_skips_c`] for [`vm_run_cv`], whose step onto a repeat's frame
/// is `xrep::xrep_back`'s, over `xrep::xlazy_skips` (#1356: a lazy `\X`
/// repeat's skipped counts too).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_skips_cv<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    x: Config,
    aux: int,
    stack: Seq<ChoiceC>,
    k: nat,
    n: nat,
)
    requires
        super::xrep::xlazy_skips(prog, v.s, v.floor, x.pc, x.pos, aux, x.regs.len() as int, x.slots.len() as int, k) is Some,
    ensures
        ({
            let (pk, ak) = super::xrep::xlazy_skips(prog, v.s, v.floor, x.pc, x.pos, aux, x.regs.len() as int, x.slots.len() as int, k)->0;
            let w = 1 + follow_fuel(prog, x.pc + 2, x.regs.len() as int, x.slots.len() as int);
            vm_back_cv(prog, v, stack.push(ChoiceC::Rep(x, aux)), n + k * w) == vm_back_cv(
                prog,
                v,
                stack.push(ChoiceC::Rep(moved(x, x.pc, pk), ak)),
                n,
            )
        }),
    decreases k,
{
    let (nr, ns) = (x.regs.len() as int, x.slots.len() as int);
    let w = 1 + follow_fuel(prog, x.pc + 2, nr, ns);
    if k == 0 {
        assert(moved(x, x.pc, x.pos) == x);
    } else {
        if let RepNext::Go(e, Some(Choice::Rep(p2, e2, m))) = super::xrep::xrep_back(prog, v.s, v.floor, x.pc, x.pos, aux) {
            let st = stack.push(ChoiceC::Rep(x, aux));
            let x2 = moved(x, x.pc, e);
            let c = moved(x, x.pc + 2, e);
            if super::nlrep::nl_rep(prog, x.pc) {
                super::nlrep::lemma_nl_rep_not_local(prog, x.pc);
            }
            lemma_skips_cv(prog, v, x2, m, stack, (k - 1) as nat, n);
            assert(n + k * w == (n + (k - 1) * w) + w) by (nonlinear_arith)
                requires
                    k >= 1,
            ;
            let n2 = (n + (k - 1) * w) as nat;
            lemma_back_cv_rep(prog, v, st, n2 + (w - 1) as nat);
            assert(st.drop_last() == stack);
            lemma_rep_cv_next(prog, v, x, super::xrep::xrep_back(prog, v.s, v.floor, x.pc, x.pos, aux), stack, n2 + (w - 1) as nat);
            assert(push_lift(stack, Some(Choice::Rep(p2, e2, m)), x) == stack.push(ChoiceC::Rep(x2, m)));
            lemma_follow_fails_cv(prog, v, c, stack.push(ChoiceC::Rep(x2, m)), n2);
            assert(super::xrep::xlazy_skips(prog, v.s, v.floor, x2.pc, x2.pos, m, nr, ns, (k - 1) as nat)
                == super::xrep::xlazy_skips(prog, v.s, v.floor, x.pc, x.pos, aux, nr, ns, k));
            assert(moved(x2, x2.pc, (super::xrep::xlazy_skips(prog, v.s, v.floor, x.pc, x.pos, aux, nr, ns, k)->0).0) == moved(
                x,
                x.pc,
                (super::xrep::xlazy_skips(prog, v.s, v.floor, x.pc, x.pos, aux, nr, ns, k)->0).0,
            ));
        }
    }
}

/// [`lemma_run_cv_fail`] in the run with marks (VS-mark-b, part 2f).
pub(crate) proof fn lemma_run_cm_fail<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, last: int, c: Config, stack: Seq<ChoiceC>, k: nat)
    requires
        0 <= c.pc < prog.insts@.len(),
        local_item(prog.insts@[c.pc]),
        local_item_spec(prog, v.s, c.pos, prog.insts@[c.pc]) is None,
    ensures
        vm_run_cm(prog, v, last, c, stack, 0) is None,
        vm_run_cm(prog, v, last, c, stack, k + 1) == vm_back_cm(prog, v, last, stack, k),
{
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
}

/// [`lemma_run_cv_nl`] in the run with marks (VS-mark-b, part 2f).
pub(crate) proof fn lemma_run_cm_nl<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, last: int, c: Config, stack: Seq<ChoiceC>, f: nat)
    requires
        nl_at(prog, c.pc),
    ensures
        vm_run_cm(prog, v, last, c, stack, f + 1) == match nl_end(v.s, prog.utf, prog.bsr, c.pos) {
            Some(e) => vm_run_cm(prog, v, last, moved(c, c.pc + 1, e), stack, f),
            None => vm_back_cm(prog, v, last, stack, f),
        },
{
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
}

/// [`lemma_run_cv_look1`] in the run with marks (VS-mark-b, part 2f).
pub(crate) proof fn lemma_run_cm_look1<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, last: int, c: Config, stack: Seq<ChoiceC>, k: nat)
    requires
        look1_at(prog, c.pc),
    ensures
        vm_run_cm(prog, v, last, c, stack, 0) is None,
        vm_run_cm(prog, v, last, c, stack, k + 1) == if look1_holds(prog, v, c.pc, c.pos) {
            vm_run_cm(prog, v, last, moved(c, c.pc + 3, c.pos), stack, k)
        } else {
            vm_back_cm(prog, v, last, stack, k)
        },
{
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
}

/// [`lemma_follow_fails_cv`] in the run with marks (VS-mark-b, part 2f):
/// a ruled-out continuation's capture writes and its unit set no mark.
pub(crate) proof fn lemma_follow_fails_cm<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    stack: Seq<ChoiceC>,
    k: nat,
)
    requires
        ruled_out(prog, v.s, c.pc, c.pos, c.regs.len() as int, c.slots.len() as int),
    ensures
        follow_fuel(prog, c.pc, c.regs.len() as int, c.slots.len() as int) >= 1,
        vm_run_cm(prog, v, last, c, stack, k + follow_fuel(prog, c.pc, c.regs.len() as int, c.slots.len() as int))
            == vm_back_cm(prog, v, last, stack, k),
    decreases prog.insts@.len() - c.pc,
{
    let (nr, ns) = (c.regs.len() as int, c.slots.len() as int);
    lemma_follow_at(prog, c.pc, nr, ns);
    let inst = prog.insts@[c.pc];
    match inst {
        Inst::Save(_) | Inst::Capture { .. } => {
            assert(state_inst(inst));
            assert(state_step(inst, c) is Some);
            let n = state_step(inst, c)->0;
            lemma_state_step_shape(inst, c);
            assert(follow_spec(prog, c.pc, nr, ns) == follow_spec(prog, n.pc, nr, ns));
            lemma_follow_fails_cm(prog, v, last, n, stack, k);
            lemma_follow_at(prog, n.pc, nr, ns);
            let f = k + follow_fuel(prog, n.pc, nr, ns);
            assert(follow_fuel(prog, c.pc, nr, ns) == follow_fuel(prog, n.pc, nr, ns) + 1);
            assert(vm_run_cm(prog, v, last, c, stack, f + 1) == vm_run_cm(prog, v, last, n, stack, f)) by {
                reveal_with_fuel(vm_run_cm, 1);
            }
        },
        _ => {
            assert(local_item(inst));
            assert(local_item_spec(prog, v.s, c.pos, inst) is None) by {
                lemma_follow_unit_fails(prog, v.s, c.pos, inst);
            }
            lemma_run_cm_fail(prog, v, last, c, stack, k);
        },
    }
}

/// [`lemma_skips_cv`] in the run with marks (VS-mark-b, part 2f): `k`
/// skipped counts of a lazy repeat, the last mark carried.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_skips_cm<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    last: int,
    x: Config,
    aux: int,
    stack: Seq<ChoiceC>,
    k: nat,
    n: nat,
)
    requires
        super::xrep::xlazy_skips(prog, v.s, v.floor, x.pc, x.pos, aux, x.regs.len() as int, x.slots.len() as int, k) is Some,
    ensures
        ({
            let (pk, ak) = super::xrep::xlazy_skips(prog, v.s, v.floor, x.pc, x.pos, aux, x.regs.len() as int, x.slots.len() as int, k)->0;
            let w = 1 + follow_fuel(prog, x.pc + 2, x.regs.len() as int, x.slots.len() as int);
            vm_back_cm(prog, v, last, stack.push(ChoiceC::Rep(x, aux)), n + k * w) == vm_back_cm(
                prog,
                v,
                last,
                stack.push(ChoiceC::Rep(moved(x, x.pc, pk), ak)),
                n,
            )
        }),
    decreases k,
{
    let (nr, ns) = (x.regs.len() as int, x.slots.len() as int);
    let w = 1 + follow_fuel(prog, x.pc + 2, nr, ns);
    if k == 0 {
        assert(moved(x, x.pc, x.pos) == x);
    } else {
        if let RepNext::Go(e, Some(Choice::Rep(p2, e2, m))) = super::xrep::xrep_back(prog, v.s, v.floor, x.pc, x.pos, aux) {
            let st = stack.push(ChoiceC::Rep(x, aux));
            let x2 = moved(x, x.pc, e);
            let c = moved(x, x.pc + 2, e);
            if super::nlrep::nl_rep(prog, x.pc) {
                super::nlrep::lemma_nl_rep_not_local(prog, x.pc);
            }
            lemma_skips_cm(prog, v, last, x2, m, stack, (k - 1) as nat, n);
            assert(n + k * w == (n + (k - 1) * w) + w) by (nonlinear_arith)
                requires
                    k >= 1,
            ;
            let n2 = (n + (k - 1) * w) as nat;
            lemma_back_cm_rep(prog, v, last, st, n2 + (w - 1) as nat);
            assert(st.drop_last() == stack);
            lemma_rep_cm_next(
                prog,
                v,
                last,
                x,
                super::xrep::xrep_back(prog, v.s, v.floor, x.pc, x.pos, aux),
                stack,
                n2 + (w - 1) as nat,
            );
            assert(push_lift(stack, Some(Choice::Rep(p2, e2, m)), x) == stack.push(ChoiceC::Rep(x2, m)));
            lemma_follow_fails_cm(prog, v, last, c, stack.push(ChoiceC::Rep(x2, m)), n2);
            assert(super::xrep::xlazy_skips(prog, v.s, v.floor, x2.pc, x2.pos, m, nr, ns, (k - 1) as nat)
                == super::xrep::xlazy_skips(prog, v.s, v.floor, x.pc, x.pos, aux, nr, ns, k));
            assert(moved(x2, x2.pc, (super::xrep::xlazy_skips(prog, v.s, v.floor, x.pc, x.pos, aux, nr, ns, k)->0).0) == moved(
                x,
                x.pc,
                (super::xrep::xlazy_skips(prog, v.s, v.floor, x.pc, x.pos, aux, nr, ns, k)->0).0,
            ));
        }
    }
}

// ---- The contexts on the stack (VS-verbs-b, #1400) ----

/// A choice point that stands for an open context (VS-verbs-b): a mark,
/// or a `ThenBranch` marker's choice point.
pub(crate) open spec fn open_entry<U>(prog: Program<U>, ch: ChoiceC) -> bool {
    match ch {
        ChoiceC::Mark(..) => true,
        ChoiceC::Verb(y) => verb_kind(prog, y.pc) == Some(VerbKind::Branch),
        _ => false,
    }
}

/// The indices of the choice points of `stack` that stand for the open
/// contexts, bottom first (VS-verbs-b): every mark, and every `ThenBranch`
/// choice point that no `ThenGroupEnd` choice point above it closes, a
/// group end closing the topmost open one.
pub(crate) open spec fn open_idx<U>(prog: Program<U>, stack: Seq<ChoiceC>) -> Seq<int>
    decreases stack.len(),
{
    if stack.len() == 0 {
        Seq::empty()
    } else {
        let d = stack.drop_last();
        let r = open_idx(prog, d);
        match stack.last() {
            ChoiceC::Mark(..) => r.push(d.len() as int),
            ChoiceC::Verb(y) => if verb_kind(prog, y.pc) == Some(VerbKind::Branch) {
                r.push(d.len() as int)
            } else if verb_kind(prog, y.pc) == Some(VerbKind::GroupEnd) && r.len() > 0 {
                r.drop_last()
            } else {
                r
            },
            _ => r,
        }
    }
}

/// The opener of the innermost open context of `stack`, or -1.
pub(crate) open spec fn open_top<U>(prog: Program<U>, stack: Seq<ChoiceC>) -> int {
    let r = open_idx(prog, stack);
    if r.len() == 0 {
        -1
    } else {
        snap(stack[r.last()]).pc
    }
}

/// The open contexts of `stack` are chained by `ctx`, each one's opener
/// the context of the next one's.
pub(crate) open spec fn open_linked<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>) -> bool {
    forall|i: int| 0 <= i < open_idx(prog, stack).len() ==> #[trigger] link_at(prog, ctx, stack, i)
}

/// The `i`th open context's opener of `stack` has the one below it, or
/// none, as its context.
pub(crate) open spec fn link_at<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>, i: int) -> bool {
    ctx[opc(prog, stack, i)] == if i == 0 {
        -1
    } else {
        opc(prog, stack, i - 1)
    }
}

/// The pc of the `i`th open context's choice point of `stack`.
pub(crate) open spec fn opc<U>(prog: Program<U>, stack: Seq<ChoiceC>, i: int) -> int {
    snap(stack[open_idx(prog, stack)[i]]).pc
}

/// Control may stand at `pc` over `stack` (VS-verbs-b): the stack's open
/// contexts are those `ctx` gives `pc`.
pub(crate) open spec fn pt_ctx<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>, pc: int) -> bool {
    open_linked(prog, ctx, stack) && at_ctx(prog, ctx, open_top(prog, stack), pc)
}

/// Every choice point of `stack` was pushed where control may stand over
/// the stack below it, at its instruction ([`pt_ctx`]), and its marks are
/// the program's groups (VS-verbs-b).
#[verifier::opaque]
pub(crate) open spec fn stack_ctx<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>) -> bool {
    &&& marks_ok(prog, stack)
    // VS-napl: and no non-atomic lookaround's mark nor closed marker.
    &&& super::spec_napl::marks_gc(prog, stack)
    &&& forall|j: int| 0 <= j < stack.len() ==> pt_ctx(prog, ctx, stack.subrange(0, j), snap(#[trigger] stack[j]).pc)
}

/// The run's invariant over contexts (VS-verbs-b): [`stack_ctx`] of the
/// stack, and control may stand at `pc` over it.
pub(crate) open spec fn run_ctx<U>(prog: Program<U>, ctx: Seq<int>, pc: int, stack: Seq<ChoiceC>) -> bool {
    stack_ctx(prog, ctx, stack) && pt_ctx(prog, ctx, stack, pc)
}

/// What [`open_idx`] is of any stack: indices of open entries, rising,
/// and those below the top are the ones the stack below has, in place.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_open_basic<U>(prog: Program<U>, stack: Seq<ChoiceC>)
    ensures
        forall|i: int|
            0 <= i < open_idx(prog, stack).len() ==> 0 <= #[trigger] open_idx(prog, stack)[i] < stack.len() && open_entry(
                prog,
                stack[open_idx(prog, stack)[i]],
            ),
        forall|i: int, j: int|
            0 <= i < j < open_idx(prog, stack).len() ==> #[trigger] open_idx(prog, stack)[i] < #[trigger] open_idx(
                prog,
                stack,
            )[j],
        stack.len() > 0 ==> forall|i: int|
            0 <= i < open_idx(prog, stack).len() && #[trigger] open_idx(prog, stack)[i] < stack.len() - 1 ==> i < open_idx(
                prog,
                stack.drop_last(),
            ).len() && open_idx(prog, stack.drop_last())[i] == open_idx(prog, stack)[i],
    decreases stack.len(),
{
    if stack.len() > 0 {
        let d = stack.drop_last();
        lemma_open_basic(prog, d);
        let r = open_idx(prog, d);
        let q = open_idx(prog, stack);
        assert(stack.last() == stack[d.len() as int]);
        assert forall|i: int| 0 <= i < r.len() implies stack[#[trigger] r[i]] == d[r[i]] by {}
    }
}

/// What [`stack_ctx`] says of the choice point at `j`, and the marks.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_stack_ctx_at<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>, j: int)
    requires
        stack_ctx(prog, ctx, stack),
    ensures
        marks_ok(prog, stack),
        super::spec_napl::marks_gc(prog, stack),
        0 <= j < stack.len() ==> pt_ctx(prog, ctx, stack.subrange(0, j), snap(stack[j]).pc),
{
    reveal(stack_ctx);
}

/// The open entries of a stack below `j` are its prefix's, in place.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_open_prefix<U>(prog: Program<U>, stack: Seq<ChoiceC>, i: int, j: int)
    requires
        0 <= i < open_idx(prog, stack).len(),
        open_idx(prog, stack)[i] < j <= stack.len(),
    ensures
        i < open_idx(prog, stack.subrange(0, j)).len(),
        open_idx(prog, stack.subrange(0, j))[i] == open_idx(prog, stack)[i],
    decreases stack.len(),
{
    if j == stack.len() {
        assert(stack.subrange(0, j) =~= stack);
    } else {
        lemma_open_basic(prog, stack);
        let d = stack.drop_last();
        lemma_open_prefix(prog, d, i, j);
        assert(d.subrange(0, j) =~= stack.subrange(0, j));
    }
}

/// [`stack_ctx`] holds of a prefix of such a stack.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_stack_ctx_prefix<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>, n: int)
    requires
        stack_ctx(prog, ctx, stack),
        0 <= n <= stack.len(),
    ensures
        stack_ctx(prog, ctx, stack.subrange(0, n)),
{
    reveal(stack_ctx);
    let p = stack.subrange(0, n);
    lemma_marks_ok(prog, stack);
    super::spec_napl::lemma_marks_gc(prog, stack);
    assert forall|j: int| 0 <= j < p.len() implies pt_ctx(prog, ctx, p.subrange(0, j), snap(#[trigger] p[j]).pc) by {
        assert(p.subrange(0, j) =~= stack.subrange(0, j));
        assert(p[j] == stack[j]);
    }
}

/// [`stack_ctx`] is kept by a push of a choice point of the program
/// pushed where control may stand over the stack.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_stack_ctx_push<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>, ch: ChoiceC)
    requires
        stack_ctx(prog, ctx, stack),
        pt_ctx(prog, ctx, stack, snap(ch).pc),
        mark_ok(prog, ch),
        super::spec_napl::mark_gc(prog, ch),
    ensures
        stack_ctx(prog, ctx, stack.push(ch)),
{
    reveal(stack_ctx);
    let s = stack.push(ch);
    lemma_marks_ok(prog, stack);
    super::spec_napl::lemma_marks_gc(prog, stack);
    assert forall|j: int| 0 <= j < s.len() implies pt_ctx(prog, ctx, s.subrange(0, j), snap(#[trigger] s[j]).pc) by {
        if j < stack.len() {
            assert(s.subrange(0, j) =~= stack.subrange(0, j));
            assert(s[j] == stack[j]);
        } else {
            assert(s.subrange(0, j) =~= stack);
        }
    }
}

/// A push of a choice point that stands for no context, nor closes one,
/// keeps the open contexts.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_open_push_plain<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>, ch: ChoiceC)
    requires
        !(ch is Mark),
        ch matches ChoiceC::Verb(y) ==> verb_kind(prog, y.pc) != Some(VerbKind::Branch) && verb_kind(prog, y.pc) != Some(
            VerbKind::GroupEnd,
        ),
    ensures
        open_idx(prog, stack.push(ch)) == open_idx(prog, stack),
        open_top(prog, stack.push(ch)) == open_top(prog, stack),
        open_linked(prog, ctx, stack.push(ch)) == open_linked(prog, ctx, stack),
        forall|pc: int| pt_ctx(prog, ctx, stack.push(ch), pc) == pt_ctx(prog, ctx, stack, pc),
{
    let s = stack.push(ch);
    assert(s.drop_last() =~= stack);
    lemma_open_basic(prog, stack);
    let r = open_idx(prog, stack);
    assert(open_idx(prog, s) == r);
    assert forall|i: int| 0 <= i < r.len() implies #[trigger] opc(prog, s, i) == opc(prog, stack, i) by {
        assert(s[r[i]] == stack[r[i]]);
    }
    if r.len() > 0 {
        assert(s[r.last()] == stack[r.last()]);
    }
    assert forall|i: int| 0 <= i < r.len() implies #[trigger] link_at(prog, ctx, s, i) == link_at(prog, ctx, stack, i) by {
        assert(opc(prog, s, i) == opc(prog, stack, i));
        if i > 0 {
            assert(opc(prog, s, i - 1) == opc(prog, stack, i - 1));
        }
    }
    if open_linked(prog, ctx, stack) {
        assert forall|i: int| 0 <= i < r.len() implies #[trigger] link_at(prog, ctx, s, i) by {
            assert(link_at(prog, ctx, stack, i));
        }
    }
    if open_linked(prog, ctx, s) {
        assert forall|i: int| 0 <= i < r.len() implies #[trigger] link_at(prog, ctx, stack, i) by {
            assert(link_at(prog, ctx, s, i));
        }
    }
}

/// A push of an opener's choice point at `k`, where control may stand
/// over the stack, opens its context: `k` is the innermost.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_open_push_opener<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>, ch: ChoiceC)
    requires
        open_entry(prog, ch),
        pt_ctx(prog, ctx, stack, snap(ch).pc),
        !(verb_kind(prog, snap(ch).pc) == Some(VerbKind::GroupEnd)),
    ensures
        open_linked(prog, ctx, stack.push(ch)),
        open_top(prog, stack.push(ch)) == snap(ch).pc,
        open_idx(prog, stack.push(ch)) == open_idx(prog, stack).push(stack.len() as int),
{
    let s = stack.push(ch);
    let k = snap(ch).pc;
    assert(s.drop_last() =~= stack);
    lemma_open_basic(prog, stack);
    let r = open_idx(prog, stack);
    let q = open_idx(prog, s);
    assert(q == r.push(stack.len() as int));
    assert forall|i: int| 0 <= i < r.len() implies #[trigger] opc(prog, s, i) == opc(prog, stack, i) by {
        assert(s[r[i]] == stack[r[i]]);
        assert(q[i] == r[i]);
    }
    assert(opc(prog, s, r.len() as int) == k);
    reveal_with_fuel(at_ctx, 1);
    assert(ctx[k] == open_top(prog, stack));
    assert forall|i: int| 0 <= i < q.len() implies #[trigger] link_at(prog, ctx, s, i) by {
        if i < r.len() {
            assert(link_at(prog, ctx, stack, i));
            assert(opc(prog, s, i) == opc(prog, stack, i));
            if i > 0 {
                assert(opc(prog, s, i - 1) == opc(prog, stack, i - 1));
            }
        } else if i > 0 {
            assert(r.last() == r[i - 1]);
            assert(opc(prog, s, i - 1) == opc(prog, stack, i - 1));
        }
    }
}

/// A push of a `ThenGroupEnd`'s choice point where control may stand
/// over the stack closes the innermost context, the alternative's
/// `ThenBranch`: control may stand past the group end.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_open_push_end<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>, y: Config)
    requires
        pt_ctx(prog, ctx, stack, y.pc),
        verb_kind(prog, y.pc) == Some(VerbKind::GroupEnd),
        ctx.len() == prog.insts@.len(),
    ensures
        pt_ctx(prog, ctx, stack.push(ChoiceC::Verb(y)), y.pc + 1),
        open_idx(prog, stack).len() > 0,
        open_idx(prog, stack.push(ChoiceC::Verb(y))) == open_idx(prog, stack).drop_last(),
{
    let s = stack.push(ChoiceC::Verb(y));
    assert(s.drop_last() =~= stack);
    lemma_open_basic(prog, stack);
    let r = open_idx(prog, stack);
    let o = open_top(prog, stack);
    reveal_with_fuel(at_ctx, 1);
    assert(verb_kind(prog, o) == Some(VerbKind::Branch));
    assert(r.len() > 0);
    let q = open_idx(prog, s);
    assert(q == r.drop_last());
    assert forall|i: int| 0 <= i < q.len() implies #[trigger] opc(prog, s, i) == opc(prog, stack, i) by {
        assert(s[r[i]] == stack[r[i]]);
        assert(q[i] == r[i]);
    }
    assert forall|i: int| 0 <= i < q.len() implies #[trigger] link_at(prog, ctx, s, i) by {
        assert(link_at(prog, ctx, stack, i));
        assert(opc(prog, s, i) == opc(prog, stack, i));
        if i > 0 {
            assert(opc(prog, s, i - 1) == opc(prog, stack, i - 1));
        }
    }
    let n = r.len() - 1;
    assert(r.last() == r[n]);
    assert(link_at(prog, ctx, stack, n));
    if n > 0 {
        assert(q.last() == q[n - 1]);
        assert(opc(prog, s, n - 1) == opc(prog, stack, n - 1));
    }
    assert(open_top(prog, s) == ctx[o]);
}


/// A `ThenGroupEnd`'s choice point, pushed where control may stand,
/// closes a `ThenBranch`'s.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_open_end_branch<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>, y: Config)
    requires
        pt_ctx(prog, ctx, stack, y.pc),
        verb_kind(prog, y.pc) == Some(VerbKind::GroupEnd),
        marks_ok(prog, stack),
    ensures
        open_idx(prog, stack).len() > 0,
        stack[open_idx(prog, stack).last()] matches ChoiceC::Verb(z) && verb_kind(prog, z.pc) == Some(VerbKind::Branch),
{
    lemma_open_basic(prog, stack);
    let r = open_idx(prog, stack);
    reveal_with_fuel(at_ctx, 1);
    assert(r.len() > 0);
    let t = r.last();
    assert(r[r.len() - 1] == t);
    assert(open_entry(prog, stack[t]));
    assert(mark_ok(prog, stack[t]));
}

/// Every mark of a stack of [`stack_ctx`] stands for an open context: a
/// group end closes only a `ThenBranch`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_open_marks<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>)
    requires
        stack_ctx(prog, ctx, stack),
    ensures
        forall|m: int| 0 <= m < stack.len() && #[trigger] stack[m] is Mark ==> open_idx(prog, stack).contains(m),
    decreases stack.len(),
{
    if stack.len() > 0 {
        let n = stack.len() - 1;
        let d = stack.drop_last();
        assert(d =~= stack.subrange(0, n));
        lemma_stack_ctx_prefix(prog, ctx, stack, n);
        lemma_stack_ctx_at(prog, ctx, stack, n);
        lemma_open_marks(prog, ctx, d);
        lemma_open_basic(prog, d);
        let r = open_idx(prog, d);
        let q = open_idx(prog, stack);
        assert(stack.last() == stack[n]);
        assert forall|m: int| 0 <= m < stack.len() && #[trigger] stack[m] is Mark implies q.contains(m) by {
            if m == n {
                assert(q.last() == n);
                assert(q[q.len() - 1] == n);
            } else {
                assert(d[m] == stack[m]);
                assert(r.contains(m));
                let i = choose|i: int| 0 <= i < r.len() && r[i] == m;
                match stack[n] {
                    ChoiceC::Verb(y) => {
                        if verb_kind(prog, y.pc) == Some(VerbKind::GroupEnd) {
                            lemma_marks_ok(prog, stack);
                            lemma_marks_ok(prog, d);
                            lemma_stack_ctx_at(prog, ctx, stack, n);
                            lemma_open_end_branch(prog, ctx, d, y);
                            assert(i != r.len() - 1);
                            assert(q[i] == r[i]);
                        } else if verb_kind(prog, y.pc) == Some(VerbKind::Branch) {
                            assert(q[i] == r[i]);
                        }
                    },
                    ChoiceC::Mark(..) => {
                        assert(q[i] == r[i]);
                    },
                    _ => {},
                }
            }
        }
    }
}

/// In a stack of [`stack_ctx`] whose innermost open context is a mark's,
/// that mark is the topmost one ([`top_mark`]), and a lookaround's mark
/// is also the topmost lookaround's.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_open_top_mark<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>)
    requires
        stack_ctx(prog, ctx, stack),
        open_idx(prog, stack).len() > 0,
        stack[open_idx(prog, stack).last()] is Mark,
    ensures
        top_mark(stack, false) == open_idx(prog, stack).last(),
        stack[open_idx(prog, stack).last()] matches ChoiceC::Mark(_, k) && k is Look ==> top_mark(stack, true)
            == open_idx(prog, stack).last(),
{
    let r = open_idx(prog, stack);
    let t = r.last();
    lemma_open_basic(prog, stack);
    lemma_open_marks(prog, ctx, stack);
    // VS-scs: no restore marker, which `passed` passes over.
    super::spec_scs::lemma_ctx_no_rs(prog, ctx, stack);
    assert(r[r.len() - 1] == t);
    assert forall|j: int| t < j < stack.len() implies !(#[trigger] stack[j] is Mark) by {
        if stack[j] is Mark {
            let i = choose|i: int| 0 <= i < r.len() && r[i] == j;
            if i < r.len() - 1 {
                assert(r[i] < r[r.len() - 1]);
            }
        }
    }
    assert forall|j: int| t < j < stack.len() implies passed(#[trigger] stack[j], false) by {}
    assert(!super::spec_scs::is_restore(stack[t]));
    lemma_top_mark_is(stack, false, t);
    if stack[t] matches ChoiceC::Mark(_, k) && k is Look {
        assert forall|j: int| t < j < stack.len() implies passed(#[trigger] stack[j], true) by {}
        lemma_top_mark_is(stack, true, t);
    }
}

/// The open contexts of a linked stack rise: each opener is before the
/// next.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_chain_rise<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>, i: int, j: int)
    requires
        ctx_ok(prog, ctx),
        marks_ok(prog, stack),
        super::spec_napl::marks_gc(prog, stack),
        open_linked(prog, ctx, stack),
        0 <= i < j < open_idx(prog, stack).len(),
    ensures
        opc(prog, stack, i) < opc(prog, stack, j),
    decreases j - i,
{
    let r = open_idx(prog, stack);
    lemma_open_basic(prog, stack);
    let k = opc(prog, stack, j);
    assert(open_entry(prog, stack[r[j]]));
    assert(mark_ok(prog, stack[r[j]]));
    assert(0 <= k < prog.insts@.len());
    assert(ctx_at(prog, ctx, k));
    assert(link_at(prog, ctx, stack, j));
    assert(ctx[k] == opc(prog, stack, j - 1));
    if i < j - 1 {
        lemma_chain_rise(prog, ctx, stack, i, j - 1);
    }
}

/// The opener of each open context of a linked stack is in the program,
/// and so is its context.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_chain_at<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>, i: int)
    requires
        ctx_ok(prog, ctx),
        marks_ok(prog, stack),
        super::spec_napl::marks_gc(prog, stack),
        open_linked(prog, ctx, stack),
        0 <= i < open_idx(prog, stack).len(),
    ensures
        0 <= opc(prog, stack, i) < prog.insts@.len(),
        ctx_at(prog, ctx, opc(prog, stack, i)),
        ctx[opc(prog, stack, i)] == if i == 0 {
            -1
        } else {
            opc(prog, stack, i - 1)
        },
{
    let r = open_idx(prog, stack);
    lemma_open_basic(prog, stack);
    assert(open_entry(prog, stack[r[i]]));
    assert(mark_ok(prog, stack[r[i]]));
    assert(link_at(prog, ctx, stack, i));
}

/// The lookarounds whose bodies hold the `i`th open context's opener of a
/// linked stack are the open contexts below it that are lookarounds
/// ([`ctx_at`]'s bodies rule, by induction down the chain).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_chain_looks<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>, i: int)
    requires
        ctx_ok(prog, ctx),
        marks_ok(prog, stack),
        super::spec_napl::marks_gc(prog, stack),
        open_linked(prog, ctx, stack),
        0 <= i < open_idx(prog, stack).len(),
    ensures
        forall|j: int| 0 <= j < i && look_gc_at(prog, opc(prog, stack, j)) ==> in_look_g(prog, #[trigger] opc(prog, stack, j), opc(prog, stack, i)),
        forall|s: int| #[trigger] in_look_g(prog, s, opc(prog, stack, i)) ==> exists|j: int| 0 <= j < i && #[trigger] opc(prog, stack, j) == s,
    decreases i,
{
    lemma_chain_at(prog, ctx, stack, i);
    let k = opc(prog, stack, i);
    reveal(ctx_bodies);
    assert(ctx_bodies(prog, ctx, k));
    if i > 0 {
        lemma_chain_looks(prog, ctx, stack, i - 1);
        lemma_chain_at(prog, ctx, stack, i - 1);
        assert forall|j: int| 0 <= j < i && look_gc_at(prog, opc(prog, stack, j)) implies in_look_g(prog, #[trigger] opc(prog, stack, j), k) by {
            assert(in_look_g(prog, opc(prog, stack, j), k) <==> (opc(prog, stack, j) == ctx[k] && look_gc_at(prog, opc(prog, stack, j)) || ctx[k] >= 0 && in_look_g(prog, opc(prog, stack, j), ctx[k])));
        }
        assert forall|s: int| #[trigger] in_look_g(prog, s, k) implies exists|j: int| 0 <= j < i && #[trigger] opc(prog, stack, j) == s by {
            if s == ctx[k] {
                assert(opc(prog, stack, i - 1) == s);
            } else {
                assert(in_look_g(prog, s, ctx[k]));
                let j = choose|j: int| 0 <= j < i - 1 && #[trigger] opc(prog, stack, j) == s;
                assert(opc(prog, stack, j) == s);
            }
        }
    } else {
        assert forall|s: int| #[trigger] in_look_g(prog, s, k) implies exists|j: int| 0 <= j < i && #[trigger] opc(prog, stack, j) == s by {
            assert(in_look_g(prog, s, k) <==> (s == ctx[k] && look_gc_at(prog, s) || ctx[k] >= 0 && in_look_g(prog, s, ctx[k])));
            assert(look_gc_at(prog, s) ==> s >= 0);
        }
    }
}

/// The lookarounds whose bodies hold an instruction `q` control may stand
/// at over a linked stack, with `q` in the context the stack's innermost
/// is, are the stack's open lookarounds.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_chain_pc<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>, q: int)
    requires
        ctx_ok(prog, ctx),
        marks_ok(prog, stack),
        super::spec_napl::marks_gc(prog, stack),
        open_linked(prog, ctx, stack),
        0 <= q < prog.insts@.len(),
        ctx[q] == open_top(prog, stack),
    ensures
        forall|j: int|
            0 <= j < open_idx(prog, stack).len() && look_gc_at(prog, opc(prog, stack, j)) ==> in_look_g(
                prog,
                #[trigger] opc(prog, stack, j),
                q,
            ),
        forall|s: int| #[trigger] in_look_g(prog, s, q) ==> exists|j: int| 0 <= j < open_idx(prog, stack).len() && #[trigger] opc(prog, stack, j) == s,
{
    let r = open_idx(prog, stack);
    let n = r.len();
    assert(ctx_at(prog, ctx, q));
    reveal(ctx_bodies);
    assert(forall|s: int| #[trigger] in_look_g(prog, s, q) <==> (s == ctx[q] && look_gc_at(prog, s) || ctx[q] >= 0 && in_look_g(prog, s, ctx[q])));
    if n > 0 {
        assert(r.last() == r[n - 1]);
        assert(ctx[q] == opc(prog, stack, n - 1));
        lemma_chain_looks(prog, ctx, stack, n - 1);
        lemma_chain_at(prog, ctx, stack, n - 1);
        assert forall|s: int| #[trigger] in_look_g(prog, s, q) implies exists|j: int| 0 <= j < n && #[trigger] opc(prog, stack, j) == s by {
            if s == ctx[q] {
                assert(opc(prog, stack, n - 1) == s);
            } else {
                assert(in_look_g(prog, s, opc(prog, stack, n - 1)));
                let j = choose|j: int| 0 <= j < n - 1 && #[trigger] opc(prog, stack, j) == s;
                assert(opc(prog, stack, j) == s);
            }
        }
        assert forall|j: int| 0 <= j < n && look_gc_at(prog, opc(prog, stack, j)) implies in_look_g(prog, #[trigger] opc(prog, stack, j), q) by {
            if j < n - 1 {
                assert(in_look_g(prog, opc(prog, stack, j), opc(prog, stack, n - 1)));
            }
        }
    } else {
        assert forall|s: int| #[trigger] in_look_g(prog, s, q) implies exists|j: int| 0 <= j < n && #[trigger] opc(prog, stack, j) == s by {
            assert(look_gc_at(prog, s) ==> s >= 0);
        }
    }
}

/// A lookaround's mark at `s` at `i` puts [`top_at`] at or above `i`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_top_at_some(stack: Seq<ChoiceC>, s: int, i: int)
    requires
        0 <= i < stack.len(),
        mark_at(stack[i], s),
    ensures
        top_at(stack, s) >= i,
    decreases stack.len(),
{
    let n = stack.len() - 1;
    assert(stack.last() == stack[n]);
    if i < n {
        let d = stack.drop_last();
        assert(d[i] == stack[i]);
        lemma_top_at_some(d, s, i);
    }
}

/// The static boundary of `(*COMMIT)`, `(*PRUNE)` and `(*SKIP)` with no
/// nesting premise (VS-verbs-b): over a stack of [`stack_ctx`] where
/// control may stand at the verb, as the run pushes every verb's choice
/// point ([`lemma_run_cs_cv`]), its boundary is none or the topmost mark
/// at its scope's `LookStart`, as [`lemma_static_boundary`] says.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_static_boundary_ctx<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>, pc: int)
    requires
        ctx_ok(prog, ctx),
        stack_ctx(prog, ctx, stack),
        pt_ctx(prog, ctx, stack, pc),
        verb_kind(prog, pc) is Some,
        verb_kind(prog, pc) != Some(VerbKind::GroupEnd),
        no_recurse(prog),
    ensures
        verb_scope(prog, pc, false) < 0 ==> verb_boundary(prog, stack, false, pc, 0) == -1,
        verb_scope(prog, pc, false) >= 0 ==> verb_boundary(prog, stack, false, pc, 0) == top_at(stack, verb_scope(prog, pc, false)),
{
    // VS-vlb part 2: a program with a verb has no variable-length lookbehind.
    if super::spec_vlb::vlb_prog(prog) {
        super::spec_vlb::lemma_vlb_prog(prog);
    }
    let r = open_idx(prog, stack);
    reveal_with_fuel(at_ctx, 1);
    assert(ctx[pc] == open_top(prog, stack));
    if r.len() > 0 {
        assert(r.last() == r[r.len() - 1]);
    }
    lemma_stack_ctx_at(prog, ctx, stack, 0);
    lemma_open_basic(prog, stack);
    lemma_open_marks(prog, ctx, stack);
    lemma_chain_pc(prog, ctx, stack, pc);
    let s = verb_scope(prog, pc, false);
    lemma_scope_from(prog, pc, false, pc - 1);
    reveal(look_stops_c);
    if s >= 0 {
        assert forall|i: int, j: int|
            0 <= i < j < stack.len() && stops_mark(prog, #[trigger] stack[i], pc, false) && stops_mark(prog, #[trigger] stack[j], pc, false)
                implies snap(stack[i]).pc <= snap(stack[j]).pc by {
            let pi = choose|p: int| 0 <= p < r.len() && r[p] == i;
            let pj = choose|p: int| 0 <= p < r.len() && r[p] == j;
            if pj < pi {
                assert(r[pj] < r[pi]);
            }
            assert(pi != pj);
            lemma_chain_rise(prog, ctx, stack, pi, pj);
        }
        reveal(in_look_g);
        assert(in_look_g(prog, s, pc));
        let j = choose|j: int| 0 <= j < r.len() && #[trigger] opc(prog, stack, j) == s;
        assert(open_entry(prog, stack[r[j]]));
        assert(mark_ok(prog, stack[r[j]]));
        assert(mark_at(stack[r[j]], s));
        lemma_top_at_some(stack, s, r[j]);
    }
    lemma_static_boundary(prog, stack, pc);
}

/// `ch` is a lookaround's mark only if its lookaround encloses `pc`.
pub(crate) open spec fn look_mark_encl<U>(prog: Program<U>, ch: ChoiceC, pc: int) -> bool {
    match ch {
        ChoiceC::Mark(y, k) => k is Look ==> look_encl(prog, y.pc, pc),
        _ => true,
    }
}

/// `ch` is a `ThenBranch` marker's choice point.
pub(crate) open spec fn branch_ch<U>(prog: Program<U>, ch: ChoiceC) -> bool {
    match ch {
        ChoiceC::Verb(z) => verb_kind(prog, z.pc) == Some(VerbKind::Branch),
        _ => false,
    }
}

/// `ch` is an atomic group's mark.
pub(crate) open spec fn atomic_ch(ch: ChoiceC) -> bool {
    match ch {
        ChoiceC::Mark(_, k) => k is Atomic,
        _ => false,
    }
}

// ---- The static boundary of (*THEN) (VS-verbs-b, #1400) ----

/// The scope of a `(*THEN)` in context `o` (VS-verbs-b): the innermost
/// open context that is not an atomic group, a lookaround of either sign
/// or the alternative's `ThenBranch`, found up `ctx` from `o`; -1 when
/// there is none.
pub(crate) open spec fn then_scope<U>(prog: Program<U>, ctx: Seq<int>, o: int) -> int
    decreases o + 1,
{
    if o < 0 || o >= prog.insts@.len() || o >= ctx.len() {
        -1
    } else if prog.insts@[o] is AtomicStart {
        if -1 <= ctx[o] < o {
            then_scope(prog, ctx, ctx[o])
        } else {
            -1
        }
    } else {
        o
    }
}

/// `ch` is a lookaround's mark at `s` or a verb's choice point at `s`:
/// what the native scan for a `(*THEN)`'s boundary compares with its
/// scope.
pub(crate) open spec fn then_at(ch: ChoiceC, s: int) -> bool {
    match ch {
        ChoiceC::Mark(y, k) => k is Look && y.pc == s,
        ChoiceC::Verb(y) => y.pc == s,
        _ => false,
    }
}

/// The topmost choice point of `stack` at `s` ([`then_at`]), or -1.
pub(crate) open spec fn top_then(stack: Seq<ChoiceC>, s: int) -> int
    decreases stack.len(),
{
    if stack.len() == 0 {
        -1
    } else if then_at(stack.last(), s) {
        stack.len() - 1
    } else {
        top_then(stack.drop_last(), s)
    }
}

/// [`top_then`] is the one index it can be.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_top_then_is(stack: Seq<ChoiceC>, s: int, t: int)
    requires
        0 <= t < stack.len(),
        then_at(stack[t], s),
        forall|j: int| t < j < stack.len() ==> !then_at(#[trigger] stack[j], s),
    ensures
        top_then(stack, s) == t,
    decreases stack.len(),
{
    let n = stack.len() - 1;
    assert(stack.last() == stack[n]);
    if t < n {
        let d = stack.drop_last();
        assert forall|j: int| t < j < d.len() implies !then_at(#[trigger] d[j], s) by {
            assert(d[j] == stack[j]);
        }
        assert(d[t] == stack[t]);
        lemma_top_then_is(d, s, t);
    }
}

/// The index of the topmost of the first `m` open contexts of `stack`
/// that is not an atomic group's, or -1.
pub(crate) open spec fn inner_na<U>(prog: Program<U>, stack: Seq<ChoiceC>, m: int) -> int
    decreases m,
{
    if m <= 0 {
        -1
    } else {
        let t = open_idx(prog, stack)[m - 1];
        if stack[t] matches ChoiceC::Mark(_, k) && k is Atomic {
            inner_na(prog, stack, m - 1)
        } else {
            t
        }
    }
}

/// [`inner_na`] reads only the first `m` open contexts.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_inner_na_same<U>(prog: Program<U>, d: Seq<ChoiceC>, e: Seq<ChoiceC>, m: int)
    requires
        0 <= m <= open_idx(prog, d).len(),
        m <= open_idx(prog, e).len(),
        forall|p: int|
            0 <= p < m ==> #[trigger] open_idx(prog, d)[p] == open_idx(prog, e)[p] && d[open_idx(prog, d)[p]]
                == e[open_idx(prog, e)[p]],
    ensures
        inner_na(prog, d, m) == inner_na(prog, e, m),
    decreases m,
{
    if m > 0 {
        assert(open_idx(prog, d)[m - 1] == open_idx(prog, e)[m - 1]);
        lemma_inner_na_same(prog, d, e, m - 1);
    }
}

/// The scan for a `(*THEN)`'s boundary ([`verb_boundary`]), over a stack
/// of [`stack_ctx`] whose lookarounds' marks all enclose the verb, with
/// `n` group ends pending above whose `ThenBranch`es are the stack's top
/// `n` open contexts, finds the topmost of the others that is not an
/// atomic group's.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_then_scan<U>(prog: Program<U>, ctx: Seq<int>, d: Seq<ChoiceC>, pc: int, n: int)
    requires
        stack_ctx(prog, ctx, d),
        // VS-recurse-then (#2420): or no recursion's mark on the stack.
        no_recurse(prog) || no_rec_stack(d),
        forall|i: int| 0 <= i < d.len() ==> look_mark_encl(prog, #[trigger] d[i], pc),
        0 <= n <= open_idx(prog, d).len(),
        forall|p: int|
            open_idx(prog, d).len() - n <= p < open_idx(prog, d).len() ==> branch_ch(prog, d[#[trigger] open_idx(prog, d)[p]]),
    ensures
        verb_boundary(prog, d, true, pc, n as nat) == inner_na(prog, d, open_idx(prog, d).len() - n),
    decreases d.len(),
{
    if d.len() > 0 {
        let k = d.len() - 1;
        let e = d.drop_last();
        assert(e =~= d.subrange(0, k));
        assert(d.last() == d[k]);
        lemma_stack_ctx_prefix(prog, ctx, d, k);
        lemma_stack_ctx_at(prog, ctx, d, k);
        lemma_open_basic(prog, d);
        lemma_open_basic(prog, e);
        lemma_marks_ok(prog, d);
        let r = open_idx(prog, d);
        let re = open_idx(prog, e);
        assert forall|i: int| 0 <= i < e.len() implies look_mark_encl(prog, #[trigger] e[i], pc) by {
            assert(e[i] == d[i]);
        }
        assert forall|p: int| 0 <= p < re.len() implies e[#[trigger] re[p]] == d[re[p]] by {}
        match d[k] {
            ChoiceC::Mark(y, kind) => {
                assert(r == re.push(k));
                if n > 0 {
                    assert(r[r.len() - 1] == k);
                }
                if !(kind is Look) {
                    lemma_then_scan(prog, ctx, e, pc, 0);
                    assert forall|p: int|
                        0 <= p < re.len() implies #[trigger] open_idx(prog, d)[p] == open_idx(prog, e)[p] && d[open_idx(
                            prog,
                            d,
                        )[p]] == e[open_idx(prog, e)[p]] by {
                        assert(r[p] == re[p]);
                    }
                    lemma_inner_na_same(prog, d, e, re.len() as int);
                    assert(r[r.len() - 1] == k);
                }
            },
            ChoiceC::Verb(y) => {
                if verb_kind(prog, y.pc) == Some(VerbKind::GroupEnd) {
                    lemma_stack_ctx_at(prog, ctx, d, k);
                    lemma_marks_ok(prog, e);
                    lemma_open_end_branch(prog, ctx, e, y);
                    assert(r == re.drop_last());
                    assert forall|p: int| re.len() - (n + 1) <= p < re.len() implies branch_ch(prog, e[#[trigger] re[p]]) by {
                        if p < re.len() - 1 {
                            assert(r[p] == re[p]);
                        } else {
                            assert(re.last() == re[p]);
                        }
                    }
                    lemma_then_scan(prog, ctx, e, pc, n + 1);
                    assert forall|p: int|
                        0 <= p < r.len() - n implies #[trigger] open_idx(prog, d)[p] == open_idx(prog, e)[p] && d[open_idx(
                            prog,
                            d,
                        )[p]] == e[open_idx(prog, e)[p]] by {
                        assert(r[p] == re[p]);
                    }
                    lemma_inner_na_same(prog, d, e, r.len() - n);
                } else if verb_kind(prog, y.pc) == Some(VerbKind::Branch) {
                    assert(r == re.push(k));
                    if n > 0 {
                        assert forall|p: int| re.len() - (n - 1) <= p < re.len() implies branch_ch(prog, e[#[trigger] re[p]]) by {
                            assert(r[p] == re[p]);
                        }
                        lemma_then_scan(prog, ctx, e, pc, n - 1);
                        assert forall|p: int|
                            0 <= p < r.len() - n implies #[trigger] open_idx(prog, d)[p] == open_idx(prog, e)[p] && d[open_idx(
                                prog,
                                d,
                            )[p]] == e[open_idx(prog, e)[p]] by {
                            assert(r[p] == re[p]);
                        }
                        lemma_inner_na_same(prog, d, e, r.len() - n);
                    } else {
                        assert(r[r.len() - 1] == k);
                    }
                } else {
                    assert(r == re);
                    lemma_then_scan(prog, ctx, e, pc, n);
                    lemma_inner_na_same(prog, d, e, r.len() - n);
                }
            },
            _ => {
                if let ChoiceC::Rec(x) = d[k] {
                    // VS-recurse-b: no recursion's mark in a program with
                    // no recursion (VS-recurse-then: nor on a stack with
                    // none).
                    if no_recurse(prog) {
                        assert(mark_ok(prog, d[k]));
                        assert(recurse_inst(prog.insts@[x.pc]));
                    } else {
                        assert(!(d[k] is Rec));
                    }
                }
                // Redundant for Verus, but it keeps the solver's work down
                // (#2425: 26.3% of the default with it, 33.8% without).
                assert(no_recurse(prog) || no_rec_stack(e)) by {
                    if no_rec_stack(d) {
                        assert forall|i: int| 0 <= i < e.len() implies !(#[trigger] e[i] is Rec) by {
                            assert(e[i] == d[i]);
                        }
                    }
                }
                assert(r == re);
                lemma_then_scan(prog, ctx, e, pc, n);
                lemma_inner_na_same(prog, d, e, r.len() - n);
            },
        }
    }
}

/// What [`inner_na`] of a linked stack is: -1 and no scope, or the `p`th
/// open context, the [`then_scope`] of the `m`th's opener, with only
/// atomic groups' marks among the open contexts above it up to `m`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_inner_na_scope<U>(prog: Program<U>, ctx: Seq<int>, d: Seq<ChoiceC>, m: int) -> (p: int)
    requires
        ctx_ok(prog, ctx),
        marks_ok(prog, d),
        super::spec_napl::marks_gc(prog, d),
        open_linked(prog, ctx, d),
        0 <= m <= open_idx(prog, d).len(),
    ensures
        ({
            let o = if m == 0 {
                -1
            } else {
                opc(prog, d, m - 1)
            };
            let t = inner_na(prog, d, m);
            &&& t == -1 ==> p == -1 && then_scope(prog, ctx, o) == -1
            &&& t != -1 ==> 0 <= p < m && open_idx(prog, d)[p] == t && then_scope(prog, ctx, o) == snap(d[t]).pc && 0
                <= snap(d[t]).pc && then_at(d[t], snap(d[t]).pc) && forall|q: int|
                p < q < m ==> atomic_ch(d[#[trigger] open_idx(prog, d)[q]])
        }),
    decreases m,
{
    if m == 0 {
        -1
    } else {
        lemma_open_basic(prog, d);
        lemma_chain_at(prog, ctx, d, m - 1);
        let r = open_idx(prog, d);
        let tt = r[m - 1];
        let o = opc(prog, d, m - 1);
        assert(open_entry(prog, d[tt]));
        assert(mark_ok(prog, d[tt]));
        assert(-1 <= ctx[o] < o);
        if d[tt] matches ChoiceC::Mark(_, k) && k is Atomic {
            assert(prog.insts@[o] is AtomicStart);
            let p = lemma_inner_na_scope(prog, ctx, d, m - 1);
            p
        } else {
            assert(!(prog.insts@[o] is AtomicStart));
            m - 1
        }
    }
}

/// The static boundary of `(*THEN)` (VS-verbs-b): over a stack of
/// [`stack_ctx`] where control may stand at the verb, its boundary is
/// none when it has no scope ([`then_scope`] of its context), and
/// otherwise the topmost choice point at its scope ([`top_then`]): the
/// topmost lookaround's mark there, or its alternative's `ThenBranch`
/// choice point, the one site BT-verbs' scan compares with.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_then_boundary_ctx<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>, pc: int)
    requires
        ctx_ok(prog, ctx),
        stack_ctx(prog, ctx, stack),
        pt_ctx(prog, ctx, stack, pc),
        verb_kind(prog, pc) == Some(VerbKind::Then),
        // VS-recurse-then (#2420): or a stack with no recursion's mark,
        // as a call's level is (`spec_rt::lvl`).
        no_recurse(prog) || no_rec_stack(stack),
    ensures
        ({
            let s = then_scope(prog, ctx, ctx[pc]);
            verb_boundary(prog, stack, true, pc, 0) == if s < 0 {
                -1
            } else {
                top_then(stack, s)
            }
        }),
{
    let r = open_idx(prog, stack);
    reveal_with_fuel(at_ctx, 1);
    assert(ctx[pc] == open_top(prog, stack));
    if r.len() > 0 {
        assert(r.last() == r[r.len() - 1]);
    }
    lemma_open_basic(prog, stack);
    lemma_stack_ctx_at(prog, ctx, stack, 0);
    lemma_open_marks(prog, ctx, stack);
    lemma_marks_ok(prog, stack);
    lemma_chain_pc(prog, ctx, stack, pc);
    reveal(in_look_g);
    assert forall|i: int| 0 <= i < stack.len() implies look_mark_encl(prog, #[trigger] stack[i], pc) by {
      if stack[i] matches ChoiceC::Mark(_, k) && k is Look {
        let y = snap(stack[i]);
        let p = choose|p: int| 0 <= p < r.len() && r[p] == i;
        assert(mark_ok(prog, stack[i]));
        assert(opc(prog, stack, p) == y.pc);
        assert(in_look_g(prog, opc(prog, stack, p), pc));
      }
    }
    lemma_then_scan(prog, ctx, stack, pc, 0);
    let p = lemma_inner_na_scope(prog, ctx, stack, r.len() as int);
    let t = inner_na(prog, stack, r.len() as int);
    let s = then_scope(prog, ctx, ctx[pc]);
    if t != -1 {
        assert forall|j: int| t < j < stack.len() implies !then_at(#[trigger] stack[j], s) by {
            if then_at(stack[j], s) {
                assert(mark_ok(prog, stack[j]));
                if let ChoiceC::Verb(y) = stack[j] {
                    lemma_verb_ok_m(prog, y.pc);
                    lemma_verb_kind_m(prog, y.pc);
                }
                if stack[j] is Mark {
                    let q = choose|q: int| 0 <= q < r.len() && r[q] == j;
                    if q <= p {
                        if q < p {
                            assert(r[q] < r[p]);
                        }
                    }
                    assert(atomic_ch(stack[r[q]]));
                } else {
                    assert(prog.insts@[s] is Verb);
                    assert(open_entry(prog, stack[t]));
                    assert(mark_ok(prog, stack[t]));
                    assert(verb_kind(prog, s) == Some(VerbKind::Branch));
                    let sub = stack.subrange(0, j);
                    lemma_stack_ctx_at(prog, ctx, stack, j);
                    assert(at_ctx(prog, ctx, open_top(prog, sub), s));
                    assert(open_top(prog, sub) == ctx[s]);
                    lemma_open_prefix(prog, stack, p, j);
                    lemma_marks_ok(prog, stack);
                    let ls = open_idx(prog, sub).len();
                    assert(sub[t] == stack[t]);
                    assert(opc(prog, sub, p) == s);
                    assert(ctx_at(prog, ctx, s));
                    assert(open_idx(prog, sub).last() == open_idx(prog, sub)[ls - 1]);
                    if p < ls - 1 {
                        lemma_chain_rise(prog, ctx, sub, p, ls - 1);
                    }
                }
            }
        }
        lemma_top_then_is(stack, s, t);
    }
}

/// The boundary of the verb `k` at `pc` read statically (VS-verbs-b), as
/// the native scan finds it: for `(*COMMIT)`, `(*PRUNE)` and `(*SKIP)`
/// the topmost lookaround's mark at its scope ([`verb_scope`]), for
/// `(*THEN)` the topmost choice point at its scope ([`then_scope`] of its
/// context), or -1 with no scope. With no scope in a program with
/// recursion (BT-recurse-v), the open call's mark ([`rec_open`]), the
/// scan a `GroupEnd`'s template runs; with none, -1. That holds for
/// `(*THEN)` too since BT-recurse-v's second slice.
pub(crate) open spec fn static_boundary<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>, k: VerbKind, pc: int) -> int {
    if k is Then {
        let s = then_scope(prog, ctx, ctx[pc]);
        if s < 0 {
            if no_recurse(prog) {
                -1
            } else {
                rec_open(prog, stack, 0)
            }
        } else {
            top_then(stack, s)
        }
    } else {
        let s = verb_scope(prog, pc, false);
        if s < 0 {
            if no_recurse(prog) {
                -1
            } else {
                rec_open(prog, stack, 0)
            }
        } else {
            top_at(stack, s)
        }
    }
}

/// The attempt's run with the verbs' static boundaries (VS-verbs-b):
/// [`vm_run_cv`], but backtracking onto a cutting verb cuts the stack to
/// its [`static_boundary`] over the context map `ctx`, the site the native
/// code compares with. A condition (VS-cond) goes on as in
/// [`vm_run_cv`] (BT-cond), the context map following both its branches
/// ([`ctx_moves`]), and so do a counted group's test and an
/// empty-iteration check (VS-count, BT-count), the map following both
/// their ways. From the attempt's start it is [`vm_run_cv`]
/// ([`lemma_run_cs_start`]).
#[verifier::opaque]
pub(crate) open spec fn vm_run_cs<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    fuel: nat,
) -> Option<Ended>
    decreases fuel, 0nat,
{
    if fuel == 0 || !(0 <= c.pc < prog.insts@.len()) {
        None
    } else {
        let f = (fuel - 1) as nat;
        let inst = prog.insts@[c.pc];
        let pos = c.pos;
        match inst {
            Inst::Jump(t) => vm_run_cs(prog, ctx, v, moved(c, t as int, pos), stack, f),
            Inst::Split { first, second } => vm_run_cs(
                prog,
                ctx,
                v,
                moved(c, first as int, pos),
                stack.push(ChoiceC::At(moved(c, second as int, pos))),
                f,
            ),
            Inst::Fail => vm_back_cs(prog, ctx, v, stack, f),
            Inst::Match => if match_ok(state_view(v, c), pos) {
                Some(Ended::Match((c.start, pos, c.slots)))
            } else {
                vm_back_cs(prog, ctx, v, stack, f)
            },
            Inst::Assert(a) => if anchor_spec(
                a,
                v.s,
                v.whole,
                v.true_end,
                v.notbol,
                v.noteol,
                v.start_offset,
                prog.newline,
                prog.utf,
                pos,
            ) {
                vm_run_cs(prog, ctx, v, moved(c, c.pc + 1, pos), stack, f)
            } else {
                vm_back_cs(prog, ctx, v, stack, f)
            },
            Inst::WordBoundary { negated } => if boundary_spec(prog.tables, v.s, v.floor, prog.utf, pos, negated) {
                vm_run_cs(prog, ctx, v, moved(c, c.pc + 1, pos), stack, f)
            } else {
                vm_back_cs(prog, ctx, v, stack, f)
            },
            Inst::UcpWordBoundary { negated } => if ucp_boundary_spec(v.s, v.floor, prog.utf, pos, negated) {
                vm_run_cs(prog, ctx, v, moved(c, c.pc + 1, pos), stack, f)
            } else {
                vm_back_cs(prog, ctx, v, stack, f)
            },
            Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } | Inst::BackrefCaseless { .. } => match ref_next_c(prog, v, c, inst) {
                Some(Some(e)) => vm_run_cs(prog, ctx, v, moved(c, c.pc + 1, e), stack, f),
                Some(None) => vm_back_cs(prog, ctx, v, stack, f),
                None => None,
            },
            // A condition on the capture state (BT-cond) or a recursion
            // condition (VS-cond-R), as in [`vm_run_cv`].
            Inst::Cond { .. } => match cond_next_r(prog, c, stack, inst) {
                Some(t) => vm_run_cs(prog, ctx, v, moved(c, t, pos), stack, f),
                None => None,
            },
            // A counted group's test or an empty-iteration check
            // (BT-count), as in [`vm_run_cv`].
            Inst::Repeat { .. } | Inst::NullCheck { .. } => match count_next_c(c, inst) {
                Some((t, x)) => vm_run_cs(prog, ctx, v, moved(c, t, pos), count_stack(stack, x), f),
                None => None,
            },
            // A call and a called group's end (BT-recurse), as in
            // [`vm_run_cv`].
            Inst::Recurse { group, target, .. } => if fuel >= call_cost(c, group) {
                vm_run_cs(
                    prog,
                    ctx,
                    v,
                    moved(c, target as int, pos),
                    stack.push(ChoiceC::Rec(c)),
                    (fuel - call_cost(c, group)) as nat,
                )
            } else {
                None
            },
            Inst::GroupEnd { group } => match ret_step(prog, stack, group) {
                Some(Some((x, list))) => if fuel >= ret_cost(c, list) {
                    vm_run_cs(
                        prog,
                        ctx,
                        v,
                        ret_config(x, c, list),
                        stack.push(ChoiceC::Rec(c)),
                        (fuel - ret_cost(c, list)) as nat,
                    )
                } else {
                    None
                },
                Some(None) => vm_run_cs(prog, ctx, v, moved(c, c.pc + 1, pos), stack, f),
                None => None,
            },
            // `\R` (VS-R-c), as in [`vm_run_cv`].
            Inst::AnyNewline => match nl_next(prog, v, pos) {
                Some(e) => vm_run_cs(prog, ctx, v, moved(c, c.pc + 1, e), stack, f),
                None => vm_back_cs(prog, ctx, v, stack, f),
            },
            // A callout point (BT-callout-nop, #1831), as in [`vm_run_cv`]:
            // on at the same position, for a step's fuel.
            Inst::Callout(_) => vm_run_cs(prog, ctx, v, moved(c, c.pc + 1, pos), stack, f),
            // The native view's `LiteralAlt` (BT-wide), as in [`vm_run_c`].
            Inst::LiteralAlt { first, count } => match super::spec_lalt::lalt_spec(prog.literals@, v.s, pos, first, count) {
                Some(e) => vm_run_cs(prog, ctx, v, moved(c, c.pc + 1, e), stack, f),
                None => vm_back_cs(prog, ctx, v, stack, f),
            },
            // The native view's mode-free `.` (VS-wany), as in [`vm_run_c`].
            Inst::AnyWide { nl } => match wany_spec(prog, v.s, pos, nl) {
                Some(e) => vm_run_cs(prog, ctx, v, moved(c, c.pc + 1, e), stack, f),
                None => vm_back_cs(prog, ctx, v, stack, f),
            },
            // The native view's mode-free `\R` (VS-nlw), as in [`vm_run_cv`].
            Inst::NlWide => match nlw_next(prog, v, pos) {
                Some(e) => vm_run_cs(prog, ctx, v, moved(c, c.pc + 1, e), stack, f),
                None => vm_back_cs(prog, ctx, v, stack, f),
            },
            // A lone `\X` (VS-X-c), as in [`vm_run_cv`].
            Inst::ExtGrapheme => match xg_next(prog, v, pos) {
                Some(e) => vm_run_cs(prog, ctx, v, moved(c, c.pc + 1, e), stack, f),
                None => vm_back_cs(prog, ctx, v, stack, f),
            },
            // A script run's check (VS-sr-c), as in [`vm_run_cv`].
            Inst::ScriptRun { reg } => if fuel >= sr_cost(c, reg) {
                match sr_next(prog, v, c, reg) {
                    Some(ok) => if ok {
                        vm_run_cs(prog, ctx, v, moved(c, c.pc + 1, pos), stack, (fuel - sr_cost(c, reg)) as nat)
                    } else {
                        vm_back_cs(prog, ctx, v, stack, (fuel - sr_cost(c, reg)) as nat)
                    },
                    None => None,
                }
            } else {
                None
            },
            // A repeat, a repeated `\R` as in [`vm_run_cv`] (#1784).
            Inst::RepeatOne { min, max, mode } => vm_rep_cs(
                prog,
                ctx,
                v,
                c,
                super::spec_xrep_cs::cs_rep_start(prog, v.s, v.floor, c.pc, pos, min, max, mode),
                stack,
                f,
            ),
            _ => if local_item(inst) {
                match local_item_spec(prog, v.s, pos, inst) {
                    Some(e) => vm_run_cs(prog, ctx, v, moved(c, c.pc + 1, e), stack, f),
                    None => vm_back_cs(prog, ctx, v, stack, f),
                }
            } else if state_inst(inst) {
                match state_step(inst, c) {
                    Some(n) => vm_run_cs(prog, ctx, v, n, stack, f),
                    None => None,
                }
            } else if look1_at(prog, c.pc) {
                if look1_holds(prog, v, c.pc, pos) {
                    vm_run_cs(prog, ctx, v, moved(c, c.pc + 3, pos), stack, f)
                } else {
                    vm_back_cs(prog, ctx, v, stack, f)
                }
            } else if verb_kind(prog, c.pc) is Some {
                // A verb (VS-verbs): its choice point pushed, on past it.
                vm_run_cs(prog, ctx, v, moved(c, c.pc + 1, pos), stack.push(ChoiceC::Verb(c)), f)
            } else if accept_at(prog, c.pc) {
                // `(*ACCEPT)` (BT-accept), as in [`vm_run_cv`].
                match accept_end(prog, v, c, stack) {
                    Some(e) => Some(e),
                    None => match accept_step(prog, v, c, stack) {
                        GroupNext::Go(n, st) => vm_run_cs(prog, ctx, v, n, st, f),
                        GroupNext::Back(st) => vm_back_cs(prog, ctx, v, st, f),
                        GroupNext::Stuck => None,
                    },
                }
            } else {
                match group_step(prog, v, c, stack) {
                    GroupNext::Go(n, st) => vm_run_cs(prog, ctx, v, n, st, f),
                    GroupNext::Back(st) => vm_back_cs(prog, ctx, v, st, f),
                    // An assertion condition (VS-look-cond, BT-look-cond),
                    // as in [`vm_run_cv`].
                    GroupNext::Stuck => match cond_step(prog, v, c, stack) {
                        GroupNext::Go(n, st) => vm_run_cs(prog, ctx, v, n, st, f),
                        GroupNext::Back(st) => vm_back_cs(prog, ctx, v, st, f),
                        // A non-atomic lookaround (VS-napl-cs, #1841), as
                        // in [`vm_run_cv`], in a program whose verbs need
                        // no context map ([`rv_verbs`]): its marks are no
                        // context's (`spec_napl::napl_cs`).
                        GroupNext::Stuck => if rv_verbs(prog) && fuel >= super::spec_napl::napl_cost(prog, c) {
                            match super::spec_napl::napl_step(prog, v, c, stack) {
                                GroupNext::Go(n, st) => vm_run_cs(
                                    prog,
                                    ctx,
                                    v,
                                    n,
                                    st,
                                    (fuel - super::spec_napl::napl_cost(prog, c)) as nat,
                                ),
                                GroupNext::Back(st) => vm_back_cs(
                                    prog,
                                    ctx,
                                    v,
                                    st,
                                    (fuel - super::spec_napl::napl_cost(prog, c)) as nat,
                                ),
                                // A scan_substring (BT-scs) where no
                                // variable-length lookbehind steps, as in
                                // [`vm_run_cv`].
                                GroupNext::Stuck => if super::spec_vlb::vlb_step(prog, v, c, stack) is Stuck {
                                    if fuel >= super::spec_scs::scs_cost(prog, c) {
                                        match super::spec_scs::scs_step(prog, v, c, stack) {
                                            super::spec_scs::ScsNext::Go(w, n, st) => vm_run_cs(prog, ctx, w, n, st, (fuel - super::spec_scs::scs_cost(prog, c)) as nat),
                                            super::spec_scs::ScsNext::Back(st) => vm_back_cs(prog, ctx, v, st, (fuel - super::spec_scs::scs_cost(prog, c)) as nat),
                                            super::spec_scs::ScsNext::Stuck => None,
                                        }
                                    } else {
                                        None
                                    }
                                // A variable-length lookbehind (VS-vlb), as
                                // in [`vm_run_cv`].
                                } else if fuel >= super::spec_vlb::vlb_cost(prog, c, stack) {
                                    match super::spec_vlb::vlb_step(prog, v, c, stack) {
                                        GroupNext::Go(n, st) => vm_run_cs(prog, ctx, v, n, st, (fuel - super::spec_vlb::vlb_cost(prog, c, stack)) as nat),
                                        GroupNext::Back(st) => vm_back_cs(prog, ctx, v, st, (fuel - super::spec_vlb::vlb_cost(prog, c, stack)) as nat),
                                        GroupNext::Stuck => None,
                                    }
                                } else {
                                    None
                                },
                            }
                        } else {
                            None
                        },
                    },
                }
            },
        }
    }
}

/// Backtracking in [`vm_run_cs`]: [`vm_back_cv`] with the static boundary.
#[verifier::opaque]
pub(crate) open spec fn vm_back_cs<U: CodeUnit>(prog: Program<U>, ctx: Seq<int>, v: AttemptView<U>, stack: Seq<ChoiceC>, fuel: nat) -> Option<
    Ended,
>
    decreases fuel, 1nat,
{
    if stack.len() == 0 {
        Some(Ended::NoMatch)
    } else {
        match stack.last() {
            ChoiceC::At(x) => vm_run_cs(prog, ctx, v, x, stack.drop_last(), fuel),
            ChoiceC::Rep(x, aux) => if fuel == 0 {
                None
            } else if rv_verbs(prog) && super::spec_vlb::retry_x(prog, x) {
                // A variable-length lookbehind's retry (VS-vlb), as in
                // [`vm_back_cv`].
                match super::spec_vlb::retry_step(prog, v, x, aux, stack.drop_last()) {
                    GroupNext::Go(n, st) => vm_run_cs(prog, ctx, v, n, st, (fuel - 1) as nat),
                    GroupNext::Back(st) => vm_back_cs(prog, ctx, v, st, (fuel - 1) as nat),
                    GroupNext::Stuck => None,
                }
            } else {
                vm_rep_cs(
                    prog,
                    ctx,
                    v,
                    x,
                    super::spec_xrep_cs::cs_rep_back(prog, v.s, v.floor, x.pc, x.pos, aux),
                    stack.drop_last(),
                    (fuel - 1) as nat,
                )
            },
            ChoiceC::Mark(x, k) => if mark_neg(prog, x, k) {
                vm_run_cs(prog, ctx, v, moved(x, prog.insts@[x.pc]->end as int + 1, x.pos), stack.drop_last(), fuel)
            } else if mark_cond(prog, x, k) {
                // A positive assertion condition's body failed
                // (BT-look-cond), as in [`vm_back_cv`].
                vm_run_cs(prog, ctx, v, moved(x, cond_target(prog, x.pc, false), x.pos), stack.drop_last(), fuel)
            } else if fuel == 0 {
                None
            } else {
                // BT-scs: a restore marker puts its view back.
                vm_back_cs(prog, ctx, super::spec_scs::cs_view(prog, v, stack.last()), stack.drop_last(), (fuel - 1) as nat)
            },
            ChoiceC::Verb(x) => if fuel == 0 {
                None
            } else {
                match verb_kind(prog, x.pc) {
                    Some(k) => if k is Branch || k is GroupEnd {
                        vm_back_cs(prog, ctx, v, stack.drop_last(), (fuel - 1) as nat)
                    } else {
                        let b = static_boundary(prog, ctx, stack.drop_last(), k, x.pc);
                        if b < 0 {
                            Some(verb_end(k, x))
                        } else {
                            vm_back_cs(prog, ctx, v, stack.subrange(0, b + 1), (fuel - 1) as nat)
                        }
                    },
                    None => None,
                }
            },
            // A recursion's mark (VS-recurse, BT-recurse): dropped, as in
            // `vm_back_cv`.
            ChoiceC::Rec(_) => if fuel == 0 {
                None
            } else {
                vm_back_cs(prog, ctx, v, stack.drop_last(), (fuel - 1) as nat)
            },
        }
    }
}

/// [`vm_run_cs`] after the `RepeatOne` at `c.pc` answered `r`, as
/// [`vm_rep_c`].
#[verifier::opaque]
pub(crate) open spec fn vm_rep_cs<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    c: Config,
    r: RepNext,
    stack: Seq<ChoiceC>,
    fuel: nat,
) -> Option<Ended>
    decreases fuel, 2nat,
{
    match r {
        RepNext::Go(e, ch) => vm_run_cs(prog, ctx, v, moved(c, c.pc + 2, e), push_lift(stack, ch, c), fuel),
        RepNext::Fail => vm_back_cs(prog, ctx, v, stack, fuel),
        RepNext::Stuck => None,
    }
}

/// A `RepeatOne`'s answer at `pc` goes on only from a `RepeatOne`, and
/// pushes only its own choice point.
pub(crate) open spec fn rep_at<U>(prog: Program<U>, rn: RepNext, pc: int) -> bool {
    match rn {
        RepNext::Go(_, ch) => 0 <= pc < prog.insts@.len() && prog.insts@[pc] is RepeatOne && match ch {
            Some(Choice::Rep(p, _, _)) => p == pc,
            Some(_) => false,
            None => true,
        },
        _ => true,
    }
}

/// [`vm_run_cs`] is stuck on a `\X` repeat (GB1 item 6, #1356): its
/// [`rep_start`] and [`rep_back`] are, its item is a `\X`
/// ([`xg_at`]), and a stuck repeat's run has no answer. A lone `\X`
/// steps (VS-X-c, `spec_xg::lemma_xg_cs_step`); a `\X` repeat stays
/// stuck (`spec_xg::lemma_xg_rep_stuck`).
pub(crate) proof fn lemma_xg_rep_cs<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    fuel: nat,
    pc: int,
)
    requires
        super::xrep::xg_rep(prog, pc),
    ensures
        xg_at(prog, pc + 1),
        forall|s: Seq<U>, pos: int, min: u32, max: u32, mode: RepeatMode| #[trigger] rep_start(prog, s, pc, pos, min, max, mode) is Stuck,
        forall|s: Seq<U>, pos: int, aux: int| #[trigger] rep_back(prog, s, pc, pos, aux) is Stuck,
        vm_rep_cs(prog, ctx, v, c, RepNext::Stuck, stack, fuel) is None,
{
    super::xrep::lemma_xg_rep_not_local(prog, pc);
    reveal_with_fuel(vm_rep_cs, 1);
}

/// [`rep_start`] and [`rep_back`] answer as [`rep_at`] says.
pub(crate) proof fn lemma_rep_at<U: CodeUnit>(prog: Program<U>, s: Seq<U>, pc: int, pos: int, aux: int, min: u32, max: u32, mode: RepeatMode)
    ensures
        rep_at(prog, rep_start(prog, s, pc, pos, min, max, mode), pc),
        rep_at(prog, rep_back(prog, s, pc, pos, aux), pc),
{
    reveal(rep_local);
    let a = rep_start(prog, s, pc, pos, min, max, mode);
    let b = rep_back(prog, s, pc, pos, aux);
    if rep_local(prog, pc) {
        let item = prog.insts@[pc + 1];
        if !rep_quick_fail(prog, s, pos, min, item) {
            let r = take_run(prog, s, item, pos, rep_want(min, max, mode));
            let ch = rep_choice(pc, r.1, take_run(prog, s, item, pos, min as nat).1, min, max, mode);
            if r.0 >= min {
                assert(a == RepNext::Go(r.1, ch));
                match ch {
                    Some(Choice::Rep(p, _, _)) => assert(p == pc),
                    Some(Choice::At(..)) => assert(false),
                    None => {},
                }
            }
        }
        match b {
            RepNext::Go(_, Some(Choice::Rep(p, _, _))) => assert(p == pc),
            RepNext::Go(_, Some(Choice::At(..))) => assert(false),
            _ => {},
        }
    }
}

/// Control may go on at `pc2` over the stack, from `pc`, which is no
/// group end, where it may stand, when `ctx` says the move keeps the
/// context.
pub(crate) proof fn lemma_ctx_go<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>, pc: int, pc2: int)
    requires
        pt_ctx(prog, ctx, stack, pc),
        0 <= pc < prog.insts@.len(),
        verb_kind(prog, pc) != Some(VerbKind::GroupEnd),
        at_ctx(prog, ctx, ctx[pc], pc2),
    ensures
        pt_ctx(prog, ctx, stack, pc2),
        open_top(prog, stack) == ctx[pc],
{
    reveal_with_fuel(at_ctx, 1);
}

/// What [`ctx_ok`] says of the moves from `k`.
pub(crate) proof fn lemma_ctx_moves<U>(prog: Program<U>, ctx: Seq<int>, k: int)
    requires
        ctx_ok(prog, ctx),
        0 <= k < prog.insts@.len(),
    ensures
        ctx_moves(prog, ctx, k),
        -1 <= ctx[k] < k,
{
    assert(ctx_at(prog, ctx, k));
}

/// The innermost open context of a stack of [`stack_ctx`] whose opener
/// is no `ThenBranch` is a mark's, the topmost one, and the stack below
/// it is where control stood at the opener.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ctx_top<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>)
    requires
        stack_ctx(prog, ctx, stack),
        open_top(prog, stack) >= 0,
        verb_kind(prog, open_top(prog, stack)) is None,
    ensures
        open_idx(prog, stack).len() > 0,
        top_mark(stack, false) == open_idx(prog, stack).last(),
        ({
            let i = open_idx(prog, stack).last();
            &&& 0 <= i < stack.len()
            &&& stack[i] is Mark
            &&& snap(stack[i]).pc == open_top(prog, stack)
            &&& !atomic_ch(stack[i]) ==> top_mark(stack, true) == i
            &&& pt_ctx(prog, ctx, stack.subrange(0, i), open_top(prog, stack))
            &&& stack_ctx(prog, ctx, stack.subrange(0, i))
            &&& mark_ok(prog, stack[i])
        }),
{
    let r = open_idx(prog, stack);
    lemma_open_basic(prog, stack);
    assert(r.len() > 0);
    let i = r.last();
    assert(r[r.len() - 1] == i);
    assert(open_entry(prog, stack[i]));
    lemma_stack_ctx_at(prog, ctx, stack, i);
    lemma_open_top_mark(prog, ctx, stack);
    lemma_stack_ctx_prefix(prog, ctx, stack, i);
}

/// From the attempt's start, the run with static boundaries is the run
/// with verbs ([`vm_run_cv`]), for any context map of a program with no
/// recursion's instruction ([`no_recurse`]) (VS-verbs-b; conditions,
/// BT-cond; counted groups' tests and empty-iteration checks, BT-count):
/// the run keeps [`run_ctx`], under which every cutting
/// verb's boundary is its static one ([`lemma_static_boundary_ctx`],
/// [`lemma_then_boundary_ctx`]).
pub(crate) proof fn lemma_run_cs_start<U: CodeUnit>(prog: Program<U>, ctx: Seq<int>, v: AttemptView<U>, c: Config, fuel: nat)
    requires
        ctx_ok(prog, ctx),
        no_recurse(prog),
        (no_xg(prog) && super::spec_napl::napl_cs(prog) && no_co(prog)) || vm_run_cs(prog, ctx, v, c, Seq::empty(), fuel) is Some,
        c.pc == 0,
    ensures
        vm_run_cs(prog, ctx, v, c, Seq::empty(), fuel) == vm_run_cv(prog, v, c, Seq::empty(), fuel),
{
    reveal_with_fuel(vm_run_cs, 1);
    reveal_with_fuel(vm_run_cv, 1);
    if prog.insts@.len() > 0 {
        let e = Seq::<ChoiceC>::empty();
        reveal(stack_ctx);
        lemma_marks_ok(prog, e);
        assert(open_idx(prog, e).len() == 0);
        assert(stack_ctx(prog, ctx, e));
        assert(pt_ctx(prog, ctx, e, 0));
        lemma_run_cs(prog, ctx, v, c, e, fuel);
    }
}

/// [`vm_run_cs`] is [`vm_run_cv`] from a state of [`run_ctx`].
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_cs<U: CodeUnit>(prog: Program<U>, ctx: Seq<int>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        ctx_ok(prog, ctx),
        no_recurse(prog),
        (no_xg(prog) && super::spec_napl::napl_cs(prog) && no_co(prog)) || vm_run_cs(prog, ctx, v, c, stack, fuel) is Some,
        run_ctx(prog, ctx, c.pc, stack),
    ensures
        vm_run_cs(prog, ctx, v, c, stack, fuel) == vm_run_cv(prog, v, c, stack, fuel),
    decreases fuel, 0nat, 1nat,
{
    reveal_with_fuel(vm_run_cs, 1);
    reveal_with_fuel(vm_run_cv, 1);
    if fuel > 0 && 0 <= c.pc < prog.insts@.len() {
        let f = (fuel - 1) as nat;
        let inst = prog.insts@[c.pc];
        let pos = c.pos;
        lemma_ctx_moves(prog, ctx, c.pc);
        reveal(ctx_moves);
        assert(!recurse_inst(inst));
        super::spec_napl::lemma_napl_other(prog, v, c, stack);
        // VS-scs: no scan_substring step where `vm_run_cs` takes none.
        if super::spec_scs::no_scs(prog) {
            super::spec_scs::lemma_scs_stuck(prog, v, c, stack);
        }
        // BT-scs: and none at an instruction that is no lookaround's.
        if !(inst is LookStart) && !(inst is LookEnd) {
            super::spec_scs::lemma_scs_other(prog, v, c, stack);
        }
        if verb_kind(prog, c.pc) is Some {
            lemma_run_cs_verb(prog, ctx, v, c, stack, fuel);
        } else if accept_at(prog, c.pc) {
            lemma_run_cs_accept(prog, ctx, v, c, stack, fuel);
        } else {
            match inst {
                Inst::Jump(t) => {
                    lemma_ctx_go(prog, ctx, stack, c.pc, t as int);
                    lemma_run_cs(prog, ctx, v, moved(c, t as int, pos), stack, f);
                },
                Inst::Split { first, second } => {
                    let ch = ChoiceC::At(moved(c, second as int, pos));
                    lemma_ctx_go(prog, ctx, stack, c.pc, second as int);
                    lemma_ctx_go(prog, ctx, stack, c.pc, first as int);
                    lemma_stack_ctx_push(prog, ctx, stack, ch);
                    lemma_open_push_plain(prog, ctx, stack, ch);
                    lemma_run_cs(prog, ctx, v, moved(c, first as int, pos), stack.push(ch), f);
                },
                // A condition (BT-cond): into either branch, in its context.
                Inst::Cond { no, .. } => {
                    if let Some(t) = cond_next_r(prog, c, stack, inst) {
                        if t == c.pc + 1 {
                            lemma_ctx_go(prog, ctx, stack, c.pc, c.pc + 1);
                        } else {
                            lemma_ctx_go(prog, ctx, stack, c.pc, no as int);
                        }
                        lemma_run_cs(prog, ctx, v, moved(c, t, pos), stack, f);
                    }
                },
                // A counted group's test or an empty-iteration check
                // (BT-count): on to the next instruction or the exit, a
                // `Repeat` between its bounds pushing the other.
                Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => {
                    if let Some((t, x)) = count_next_c(c, inst) {
                        lemma_ctx_go(prog, ctx, stack, c.pc, c.pc + 1);
                        lemma_ctx_go(prog, ctx, stack, c.pc, exit as int);
                        if let Some(y) = x {
                            let ch = ChoiceC::At(y);
                            lemma_stack_ctx_push(prog, ctx, stack, ch);
                            lemma_open_push_plain(prog, ctx, stack, ch);
                        }
                        lemma_run_cs(prog, ctx, v, moved(c, t, pos), count_stack(stack, x), f);
                    }
                },
                Inst::Fail | Inst::Match => {
                    if (no_xg(prog) && super::spec_napl::napl_cs(prog) && no_co(prog)) || vm_back_cs(prog, ctx, v, stack, f) is Some {
                        lemma_back_cs(prog, ctx, v, stack, f);
                    }
                },
                Inst::RepeatOne { min, max, mode } => {
                    // A `\X` repeat and a `\R` one step as in `vm_run_cv`
                    // (BT-X-rep, #2292; #1784).
                    let rn = super::spec_xrep_cs::cs_rep_start(prog, v.s, v.floor, c.pc, pos, min, max, mode);
                    super::spec_xrep_cs::lemma_cs_rep_at(prog, v.s, v.floor, c.pc, pos, 0, min, max, mode);
                    lemma_rep_cs(prog, ctx, v, c, rn, stack, f);
                },
                // A script run's check (VS-sr-c): on past it in its
                // context, or backtracking, for its cost in fuel.
                Inst::ScriptRun { reg } => {
                    if fuel >= sr_cost(c, reg) {
                        let g = (fuel - sr_cost(c, reg)) as nat;
                        if let Some(ok) = sr_next(prog, v, c, reg) {
                            if ok {
                                lemma_ctx_go(prog, ctx, stack, c.pc, c.pc + 1);
                                lemma_run_cs(prog, ctx, v, moved(c, c.pc + 1, pos), stack, g);
                            } else {
                                lemma_back_cs(prog, ctx, v, stack, g);
                            }
                        }
                    }
                },
                // `\R` (VS-R-c): on past the newline in its context, or
                // backtracking, for a step's fuel.
                Inst::AnyNewline => {
                    if let Some(e) = nl_next(prog, v, pos) {
                        lemma_ctx_go(prog, ctx, stack, c.pc, c.pc + 1);
                        lemma_run_cs(prog, ctx, v, moved(c, c.pc + 1, e), stack, f);
                    } else {
                        lemma_back_cs(prog, ctx, v, stack, f);
                    }
                },
                // A callout point (BT-callout-nop, #1831): on at the same
                // position in its context, for a step's fuel.
                Inst::Callout(_) => {
                    lemma_ctx_go(prog, ctx, stack, c.pc, c.pc + 1);
                    lemma_run_cs(prog, ctx, v, moved(c, c.pc + 1, pos), stack, f);
                },
                // BT-wide: as `\R`.
                Inst::LiteralAlt { first, count } => {
                    if let Some(e) = super::spec_lalt::lalt_spec(prog.literals@, v.s, pos, first, count) {
                        lemma_ctx_go(prog, ctx, stack, c.pc, c.pc + 1);
                        lemma_run_cs(prog, ctx, v, moved(c, c.pc + 1, e), stack, f);
                    } else {
                        lemma_back_cs(prog, ctx, v, stack, f);
                    }
                },
                // VS-wany: as `LiteralAlt`.
                Inst::AnyWide { nl } => {
                    if let Some(e) = wany_spec(prog, v.s, pos, nl) {
                        lemma_ctx_go(prog, ctx, stack, c.pc, c.pc + 1);
                        lemma_run_cs(prog, ctx, v, moved(c, c.pc + 1, e), stack, f);
                    } else {
                        lemma_back_cs(prog, ctx, v, stack, f);
                    }
                },
                // VS-nlw: as `AnyWide`.
                Inst::NlWide => {
                    if let Some(e) = nlw_next(prog, v, pos) {
                        lemma_ctx_go(prog, ctx, stack, c.pc, c.pc + 1);
                        lemma_run_cs(prog, ctx, v, moved(c, c.pc + 1, e), stack, f);
                    } else {
                        lemma_back_cs(prog, ctx, v, stack, f);
                    }
                },
                // VS-X-c: a lone `\X`, as `AnyWide`.
                Inst::ExtGrapheme => {
                    if let Some(e) = xg_next(prog, v, pos) {
                        lemma_ctx_go(prog, ctx, stack, c.pc, c.pc + 1);
                        lemma_run_cs(prog, ctx, v, moved(c, c.pc + 1, e), stack, f);
                    } else {
                        lemma_back_cs(prog, ctx, v, stack, f);
                    }
                },
                Inst::LookStart { .. } | Inst::LookEnd | Inst::AtomicStart | Inst::AtomicEnd => {
                    if look1_at(prog, c.pc) {
                        lemma_ctx_go(prog, ctx, stack, c.pc, c.pc + 3);
                        if (no_xg(prog) && super::spec_napl::napl_cs(prog) && no_co(prog)) || vm_run_cs(prog, ctx, v, moved(c, c.pc + 3, pos), stack, f) is Some {
                            lemma_run_cs(prog, ctx, v, moved(c, c.pc + 3, pos), stack, f);
                        }
                        if (no_xg(prog) && super::spec_napl::napl_cs(prog) && no_co(prog)) || vm_back_cs(prog, ctx, v, stack, f) is Some {
                            lemma_back_cs(prog, ctx, v, stack, f);
                        }
                    } else if rv_verbs(prog) {
                        // VS-napl-cs: a group's step, a non-atomic
                        // lookaround's too, with no context map.
                        super::spec_scs::lemma_ctx_no_rs(prog, ctx, stack);
                        lemma_run_cs_nv(prog, ctx, v, c, stack, fuel);
                    } else {
                        lemma_run_cs_group(prog, ctx, v, c, stack, fuel);
                    }
                },
                _ => {
                    // #1838: no group's instruction, so no non-atomic
                    // lookaround's step either.
                    assert(super::spec_napl::napl_step(prog, v, c, stack) is Stuck) by {
                        reveal(super::spec_napl::napl_step);
                    }
                    super::spec_scs::lemma_scs_other(prog, v, c, stack);
                    if (no_xg(prog) && super::spec_napl::napl_cs(prog) && no_co(prog)) || vm_back_cs(prog, ctx, v, stack, f) is Some {
                        lemma_back_cs(prog, ctx, v, stack, f);
                    }
                    if !(inst is Verb) {
                        lemma_ctx_go(prog, ctx, stack, c.pc, c.pc + 1);
                        if (no_xg(prog) && super::spec_napl::napl_cs(prog) && no_co(prog)) || vm_run_cs(prog, ctx, v, moved(c, c.pc + 1, pos), stack, f) is Some {
                            lemma_run_cs(prog, ctx, v, moved(c, c.pc + 1, pos), stack, f);
                        }
                        if let Some(x) = state_step(inst, c) {
                            assert(x.pc == c.pc + 1);
                            if (no_xg(prog) && super::spec_napl::napl_cs(prog) && no_co(prog)) || vm_run_cs(prog, ctx, v, x, stack, f) is Some {
                                lemma_run_cs(prog, ctx, v, x, stack, f);
                            }
                        }
                        match inst {
                            Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } | Inst::BackrefCaseless { .. } => {
                                if let Some(Some(e)) = ref_next_c(prog, v, c, inst) {
                                    if (no_xg(prog) && super::spec_napl::napl_cs(prog) && no_co(prog)) || vm_run_cs(prog, ctx, v, moved(c, c.pc + 1, e), stack, f) is Some {
                                        lemma_run_cs(prog, ctx, v, moved(c, c.pc + 1, e), stack, f);
                                    }
                                }
                            },
                            _ => {
                                if let Some(e) = local_item_spec(prog, v.s, pos, inst) {
                                    if (no_xg(prog) && super::spec_napl::napl_cs(prog) && no_co(prog)) || vm_run_cs(prog, ctx, v, moved(c, c.pc + 1, e), stack, f) is Some {
                                        lemma_run_cs(prog, ctx, v, moved(c, c.pc + 1, e), stack, f);
                                    }
                                }
                            },
                        }
                    }
                },
            }
        }
    }
}

/// [`lemma_run_cs`] at a verb: its choice point pushed, on past it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_cs_verb<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        ctx_ok(prog, ctx),
        no_recurse(prog),
        (no_xg(prog) && super::spec_napl::napl_cs(prog) && no_co(prog)) || vm_run_cs(prog, ctx, v, c, stack, fuel) is Some,
        run_ctx(prog, ctx, c.pc, stack),
        fuel > 0,
        verb_kind(prog, c.pc) is Some,
    ensures
        vm_run_cs(prog, ctx, v, c, stack, fuel) == vm_run_cv(prog, v, c, stack, fuel),
    decreases fuel, 0nat, 0nat,
{
    reveal_with_fuel(vm_run_cs, 1);
    reveal_with_fuel(vm_run_cv, 1);
    let f = (fuel - 1) as nat;
    let ch = ChoiceC::Verb(c);
    let n = moved(c, c.pc + 1, c.pos);
    let st = stack.push(ch);
    lemma_ctx_moves(prog, ctx, c.pc);
    reveal(ctx_moves);
    assert(prog.insts@[c.pc] is Verb);
    lemma_verb_kind_m(prog, c.pc);
    lemma_verb_ok_m(prog, c.pc);
    assert(mark_ok(prog, ch));
    lemma_stack_ctx_push(prog, ctx, stack, ch);
    if verb_kind(prog, c.pc) == Some(VerbKind::GroupEnd) {
        lemma_open_push_end(prog, ctx, stack, c);
    } else if verb_kind(prog, c.pc) == Some(VerbKind::Branch) {
        lemma_open_push_opener(prog, ctx, stack, ch);
    } else {
        lemma_ctx_go(prog, ctx, stack, c.pc, c.pc + 1);
        lemma_open_push_plain(prog, ctx, stack, ch);
    }
    lemma_run_cs(prog, ctx, v, n, st, f);
}

/// [`lemma_run_cs`] at an `(*ACCEPT)` (BT-accept-b, #1588): both runs
/// take [`accept_end`] and [`accept_step`]. Inside a lookaround the stack
/// is cut to below the topmost lookaround's mark ([`top_mark`]), where
/// control stood at the mark's `LookStart` ([`stack_ctx`]), and a positive
/// one goes on past its `LookEnd`, a move the map gives the `LookStart`
/// ([`ctx_moves`]), as an assertion condition's goes on where a matched
/// body sends it (BT-look-cond-v); at the top level an empty match barred
/// backtracks over the stack as it is.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_cs_accept<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        ctx_ok(prog, ctx),
        no_recurse(prog),
        (no_xg(prog) && super::spec_napl::napl_cs(prog) && no_co(prog)) || vm_run_cs(prog, ctx, v, c, stack, fuel) is Some,
        run_ctx(prog, ctx, c.pc, stack),
        fuel > 0,
        accept_at(prog, c.pc),
    ensures
        vm_run_cs(prog, ctx, v, c, stack, fuel) == vm_run_cv(prog, v, c, stack, fuel),
    decreases fuel, 0nat, 0nat,
{
    reveal_with_fuel(vm_run_cs, 1);
    reveal_with_fuel(vm_run_cv, 1);
    let f = (fuel - 1) as nat;
    let pc = c.pc;
    assert(prog.insts@[pc] is Verb);
    assert(!look1_at(prog, pc));
    assert(verb_kind(prog, pc) is None);
    assert(!local_item(prog.insts@[pc]) && !state_inst(prog.insts@[pc]));
    if accept_end(prog, v, c, stack) is None {
        lemma_accept_to_norec(prog, stack, pc);
        let i = accept_to(prog, stack, pc, 0);
        if i >= 0 {
            let t = top_mark(stack, true);
            lemma_top_mark(stack, true);
            assert(t >= i) by {
                if t < i {
                    assert(passed(stack[i], true));
                }
            }
            lemma_stack_ctx_at(prog, ctx, stack, t);
            lemma_stack_ctx_prefix(prog, ctx, stack, t);
            assert(mark_ok(prog, stack[t]));
            let m = snap(stack[t]);
            let cut = stack.subrange(0, t);
            if let ChoiceC::Mark(mm, k) = stack[t] {
                assert(mm == m);
                assert(k is Look);
                lemma_look_g_not_c(prog, m.pc);
                if look_c_at(prog, m.pc) {
                    // An assertion condition's assertion (BT-look-cond-v):
                    // on where a matched body sends it, in the context
                    // outside it.
                    lemma_ctx_moves(prog, ctx, m.pc);
                    reveal(ctx_moves);
                    lemma_ctx_go(prog, ctx, cut, m.pc, prog.insts@[m.pc]->end as int + 1);
                    if let Some(t2) = prog.insts@[m.pc]->cond_no {
                        lemma_ctx_go(prog, ctx, cut, m.pc, t2 as int);
                    }
                    let n = Config {
                        pc: cond_target(prog, m.pc, !mark_neg(prog, m, MarkKind::Look)),
                        pos: m.pos,
                        start: m.start,
                        mark: m.mark,
                        ..c
                    };
                    assert(accept_step(prog, v, c, stack) == GroupNext::Go(n, cut));
                    lemma_run_cs(prog, ctx, v, n, cut, f);
                } else if look_g_at(prog, m.pc) && !mark_neg(prog, m, MarkKind::Look) {
                    let end = prog.insts@[m.pc]->end as int;
                    lemma_ctx_moves(prog, ctx, m.pc);
                    reveal(ctx_moves);
                    lemma_ctx_go(prog, ctx, cut, m.pc, end + 1);
                    let n = Config { pc: end + 1, pos: m.pos, start: m.start, ..c };
                    assert(accept_step(prog, v, c, stack) == GroupNext::Go(n, cut));
                    lemma_run_cs(prog, ctx, v, n, cut, f);
                } else {
                    lemma_back_cs(prog, ctx, v, cut, f);
                }
            }
        } else {
            lemma_back_cs(prog, ctx, v, stack, f);
        }
    }
}

/// [`lemma_run_cs`] at a group's instruction ([`group_step`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_cs_group<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        ctx_ok(prog, ctx),
        no_recurse(prog),
        (no_xg(prog) && super::spec_napl::napl_cs(prog) && no_co(prog)) || vm_run_cs(prog, ctx, v, c, stack, fuel) is Some,
        run_ctx(prog, ctx, c.pc, stack),
        fuel > 0,
        0 <= c.pc < prog.insts@.len(),
        verb_kind(prog, c.pc) is None,
        !look1_at(prog, c.pc),
        !rv_verbs(prog),
        prog.insts@[c.pc] is LookStart || prog.insts@[c.pc] is LookEnd || prog.insts@[c.pc] is AtomicStart
            || prog.insts@[c.pc] is AtomicEnd,
    ensures
        vm_run_cs(prog, ctx, v, c, stack, fuel) == vm_run_cv(prog, v, c, stack, fuel),
    decreases fuel, 0nat, 0nat,
{
    if let Inst::LookStart { look, end, .. } = prog.insts@[c.pc] {
        if let LookKind::Behind { max, .. } = look.kind {
            // VS-lbu-c: where the UTF walk back goes (#1826).
            crate::vm::spec_lbu::lemma_behind_u_places(prog, v, c, stack, max, look.negated, end as int);
        }
    }
    reveal_with_fuel(vm_run_cs, 1);
    reveal_with_fuel(vm_run_cv, 1);
    let f = (fuel - 1) as nat;
    let pc = c.pc;
    lemma_ctx_moves(prog, ctx, pc);
    reveal(ctx_moves);
    lemma_look_g_not_c(prog, pc);
    assert(!local_item(prog.insts@[pc]) && !state_inst(prog.insts@[pc]));
    // #1838: with no non-atomic lookaround, nor its step; VS-napl-cs:
    // where there is one (`rv_verbs`, `lemma_run_cs_nv`), the caller
    // does not come here, and otherwise `vm_run_cs` takes none.
    if super::spec_napl::no_napl(prog) {
        super::spec_napl::lemma_napl_stuck_gc(prog, ctx, v, c, stack);
        // VS-vlb: nor a variable-length lookbehind's.
        super::spec_vlb::lemma_no_napl_vlb(prog, v, c, stack);
    }
    // VS-scs: nor a scan_substring's, which `vm_run_cs` takes none of.
    if super::spec_scs::no_scs(prog) {
        super::spec_scs::lemma_scs_stuck(prog, v, c, stack);
    }
    match prog.insts@[pc] {
        Inst::AtomicStart => {
            let ch = ChoiceC::Mark(c, MarkKind::Atomic);
            lemma_stack_ctx_push(prog, ctx, stack, ch);
            lemma_open_push_opener(prog, ctx, stack, ch);
            lemma_run_cs(prog, ctx, v, moved(c, pc + 1, c.pos), stack.push(ch), f);
        },
        Inst::AtomicEnd => {
            let o = ctx[pc];
            lemma_ctx_go(prog, ctx, stack, pc, pc);
            lemma_ctx_top(prog, ctx, stack);
            let i = top_mark(stack, false);
            lemma_ctx_moves(prog, ctx, o);
            assert(snap(stack[i]).pc == o);
            lemma_ctx_go(prog, ctx, stack.subrange(0, i), o, pc + 1);
            lemma_run_cs(prog, ctx, v, moved(c, pc + 1, c.pos), stack.subrange(0, i), f);
        },
        Inst::LookStart { look, end, .. } => {
            if look_g_at(prog, pc) {
                let ch = ChoiceC::Mark(c, MarkKind::Look);
                lemma_stack_ctx_push(prog, ctx, stack, ch);
                lemma_open_push_opener(prog, ctx, stack, ch);
                lemma_ctx_go(prog, ctx, stack, pc, end + 1);
                match group_step(prog, v, c, stack) {
                    GroupNext::Go(n, st) => {
                        lemma_run_cs(prog, ctx, v, n, st, f);
                    },
                    GroupNext::Back(st) => {
                        lemma_back_cs(prog, ctx, v, st, f);
                    },
                    GroupNext::Stuck => {},
                }
            } else if look_c_at(prog, pc) {
                // An assertion condition (BT-look-cond-v): it opens its
                // context as a lookaround does, or, a lookbehind too near
                // the floor, goes on at once in its own.
                assert(group_step(prog, v, c, stack) is Stuck);
                let ch = ChoiceC::Mark(c, MarkKind::Look);
                lemma_stack_ctx_push(prog, ctx, stack, ch);
                lemma_open_push_opener(prog, ctx, stack, ch);
                lemma_ctx_go(prog, ctx, stack, pc, end + 1);
                if let Some(t) = prog.insts@[pc]->cond_no {
                    lemma_ctx_go(prog, ctx, stack, pc, t as int);
                }
                match cond_step(prog, v, c, stack) {
                    GroupNext::Go(n, st) => {
                        lemma_run_cs(prog, ctx, v, n, st, f);
                    },
                    GroupNext::Back(st) => {
                        lemma_back_cs(prog, ctx, v, st, f);
                    },
                    GroupNext::Stuck => {},
                }
            }
        },
        Inst::LookEnd => {
            let i = top_mark(stack, true);
            lemma_top_mark(stack, true);
            if 0 <= i < stack.len() {
                if let ChoiceC::Mark(m, _) = stack[i] {
                    if look_g_at(prog, m.pc) && prog.insts@[m.pc]->end as int == pc {
                        lemma_ctx_moves(prog, ctx, m.pc);
                        lemma_ctx_go(prog, ctx, stack, pc, pc);
                        assert(open_top(prog, stack) == m.pc);
                        lemma_ctx_top(prog, ctx, stack);
                        let j = open_idx(prog, stack).last();
                        assert(!atomic_ch(stack[j]));
                        assert(j == i);
                        lemma_ctx_go(prog, ctx, stack.subrange(0, i), m.pc, pc + 1);
                        match group_step(prog, v, c, stack) {
                            GroupNext::Go(n, st) => {
                                lemma_run_cs(prog, ctx, v, n, st, f);
                            },
                            GroupNext::Back(st) => {
                                lemma_back_cs(prog, ctx, v, st, f);
                            },
                            GroupNext::Stuck => {},
                        }
                    } else if look_c_at(prog, m.pc) && prog.insts@[m.pc]->end as int == pc {
                        // An assertion condition's `LookEnd`
                        // (BT-look-cond-v): its context closed, on into
                        // the branch its assertion chose, in the context
                        // outside it.
                        lemma_look_g_not_c(prog, m.pc);
                        assert(group_step(prog, v, c, stack) is Stuck);
                        lemma_ctx_moves(prog, ctx, m.pc);
                        lemma_ctx_go(prog, ctx, stack, pc, pc);
                        assert(open_top(prog, stack) == m.pc);
                        lemma_ctx_top(prog, ctx, stack);
                        let j = open_idx(prog, stack).last();
                        assert(!atomic_ch(stack[j]));
                        assert(j == i);
                        lemma_ctx_go(prog, ctx, stack.subrange(0, i), m.pc, prog.insts@[m.pc]->end as int + 1);
                        if let Some(t) = prog.insts@[m.pc]->cond_no {
                            lemma_ctx_go(prog, ctx, stack.subrange(0, i), m.pc, t as int);
                        }
                        match cond_step(prog, v, c, stack) {
                            GroupNext::Go(n, st) => {
                                lemma_run_cs(prog, ctx, v, n, st, f);
                            },
                            GroupNext::Back(st) => {
                                lemma_back_cs(prog, ctx, v, st, f);
                            },
                            GroupNext::Stuck => {},
                        }
                    }
                }
            }
        },
        _ => {},
    }
}

/// [`lemma_run_cs`] for backtracking, from a stack of [`stack_ctx`].
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_back_cs<U: CodeUnit>(prog: Program<U>, ctx: Seq<int>, v: AttemptView<U>, stack: Seq<ChoiceC>, fuel: nat)
    requires
        ctx_ok(prog, ctx),
        no_recurse(prog),
        (no_xg(prog) && super::spec_napl::napl_cs(prog) && no_co(prog)) || vm_back_cs(prog, ctx, v, stack, fuel) is Some,
        stack_ctx(prog, ctx, stack),
    ensures
        vm_back_cs(prog, ctx, v, stack, fuel) == vm_back_cv(prog, v, stack, fuel),
    decreases fuel, 1nat, 0nat,
{
    reveal_with_fuel(vm_back_cs, 1);
    reveal_with_fuel(vm_back_cv, 1);
    if stack.len() > 0 {
        let n = stack.len() - 1;
        let d = stack.drop_last();
        assert(d =~= stack.subrange(0, n));
        assert(stack.last() == stack[n]);
        lemma_stack_ctx_at(prog, ctx, stack, n);
        lemma_stack_ctx_prefix(prog, ctx, stack, n);
        lemma_marks_ok(prog, stack);
        match stack.last() {
            ChoiceC::At(x) => {
                lemma_run_cs(prog, ctx, v, x, d, fuel);
            },
            ChoiceC::Rep(x, aux) => {
                if fuel > 0 && super::spec_vlb::retry_x(prog, x) {
                    // VS-vlb: a retry (`spec_vlb::lemma_back_cs_retry`).
                    super::spec_scs::lemma_ctx_no_rs(prog, ctx, stack);
                    super::spec_vlb::lemma_back_cs_retry(prog, ctx, v, stack, fuel);
                } else if fuel > 0 {
                    let rn = super::spec_xrep_cs::cs_rep_back(prog, v.s, v.floor, x.pc, x.pos, aux);
                    super::spec_xrep_cs::lemma_cs_rep_at(prog, v.s, v.floor, x.pc, x.pos, aux, 0, 0, RepeatMode::Greedy);
                    lemma_rep_cs(prog, ctx, v, x, rn, d, (fuel - 1) as nat);
                }
            },
            ChoiceC::Mark(x, k) => {
                if mark_neg(prog, x, k) {
                    assert(look_gc_at(prog, x.pc));
                    lemma_look_g_not_c(prog, x.pc);
                    lemma_ctx_moves(prog, ctx, x.pc);
                    reveal(ctx_moves);
                    lemma_ctx_go(prog, ctx, d, x.pc, prog.insts@[x.pc]->end as int + 1);
                    lemma_run_cs(prog, ctx, v, moved(x, prog.insts@[x.pc]->end as int + 1, x.pos), d, fuel);
                } else if mark_cond(prog, x, k) {
                    // A positive assertion condition's assertion failed
                    // (BT-look-cond-v): on into its "no" branch, in the
                    // context outside it.
                    lemma_ctx_moves(prog, ctx, x.pc);
                    reveal(ctx_moves);
                    let t = cond_target(prog, x.pc, false);
                    lemma_look_g_not_c(prog, x.pc);
                    lemma_ctx_go(prog, ctx, d, x.pc, t);
                    lemma_run_cs(prog, ctx, v, moved(x, t, x.pos), d, fuel);
                } else if fuel > 0 {
                    // VS-scs: no restore marker on a stack of the contexts.
                    super::spec_scs::lemma_ctx_no_rs(prog, ctx, stack);
                    assert(stack.last() == stack[stack.len() - 1]);
                    super::spec_scs::lemma_back_view(v, stack.last());
                    super::spec_scs::lemma_cs_view(prog, v, stack.last());
                    lemma_back_cs(prog, ctx, v, d, (fuel - 1) as nat);
                }
            },
            ChoiceC::Verb(x) => {
                if fuel > 0 {
                    if let Some(k) = verb_kind(prog, x.pc) {
                        if k is Branch || k is GroupEnd {
                            lemma_back_cs(prog, ctx, v, d, (fuel - 1) as nat);
                        } else {
                            if k is Then {
                                lemma_then_boundary_ctx(prog, ctx, d, x.pc);
                            } else {
                                lemma_static_boundary_ctx(prog, ctx, d, x.pc);
                            }
                            let b = verb_boundary(prog, d, k is Then, x.pc, 0);
                            assert(b == static_boundary(prog, ctx, d, k, x.pc));
                            lemma_verb_boundary(prog, d, k is Then, x.pc, 0);
                            if b >= 0 {
                                lemma_stack_ctx_prefix(prog, ctx, stack, b + 1);
                                lemma_back_cs(prog, ctx, v, stack.subrange(0, b + 1), (fuel - 1) as nat);
                            }
                        }
                    }
                }
            },
            ChoiceC::Rec(_) => {
                if fuel > 0 {
                    lemma_back_cs(prog, ctx, v, d, (fuel - 1) as nat);
                }
            },
        }
    }
}

/// [`lemma_run_cs`] for a `RepeatOne`'s answer at `c.pc`, where control
/// may stand.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rep_cs<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    c: Config,
    rn: RepNext,
    stack: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        ctx_ok(prog, ctx),
        no_recurse(prog),
        (no_xg(prog) && super::spec_napl::napl_cs(prog) && no_co(prog)) || vm_rep_cs(prog, ctx, v, c, rn, stack, fuel) is Some,
        stack_ctx(prog, ctx, stack),
        pt_ctx(prog, ctx, stack, c.pc),
        rep_at(prog, rn, c.pc),
    ensures
        vm_rep_cs(prog, ctx, v, c, rn, stack, fuel) == vm_rep_cv(prog, v, c, rn, stack, fuel),
    decreases fuel, 2nat, 0nat,
{
    reveal_with_fuel(vm_rep_cs, 1);
    reveal_with_fuel(vm_rep_cv, 1);
    match rn {
        RepNext::Go(e, ch) => {
            lemma_ctx_moves(prog, ctx, c.pc);
            reveal(ctx_moves);
            lemma_ctx_go(prog, ctx, stack, c.pc, c.pc + 2);
            if let Some(ch) = ch {
                let l = lift(ch, c);
                assert(snap(l).pc == c.pc);
                lemma_stack_ctx_push(prog, ctx, stack, l);
                lemma_open_push_plain(prog, ctx, stack, l);
            }
            lemma_run_cs(prog, ctx, v, moved(c, c.pc + 2, e), push_lift(stack, ch, c), fuel);
        },
        RepNext::Fail => {
            lemma_back_cs(prog, ctx, v, stack, fuel);
        },
        RepNext::Stuck => {},
    }
}

/// On a program with no verb ([`no_verb`]), [`vm_run_cs`] is
/// [`vm_run_cv`] for any context map and from any state (BT-recurse):
/// the two differ only at a verb's choice point, and a program with no
/// verb has none to backtrack onto (a stray one stops both). The
/// recursion's instructions go on alike, so this carries the native
/// code's run equations to programs with recursion and no verb. Since
/// BT-recurse-v it takes the verbs [`rv_verbs`] admits too: their
/// boundary is the open call's mark in both runs ([`lemma_rv_boundary`]),
/// for a `(*THEN)` under a context map ([`ctx_ok`], its second slice).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_cs_nv<U: CodeUnit>(prog: Program<U>, ctx: Seq<int>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        rv_verbs(prog),
        ctx_ok(prog, ctx),
        (no_xg(prog) && no_co(prog) && super::spec_scs::no_scs(prog)) || vm_run_cs(prog, ctx, v, c, stack, fuel) is Some,
        // BT-scs: or the program has a scan_substring, whose steps and
        // restore markers both runs take alike.
        super::spec_scs::no_rs(stack) || !super::spec_scs::no_scs(prog),
    ensures
        vm_run_cs(prog, ctx, v, c, stack, fuel) == vm_run_cv(prog, v, c, stack, fuel),
    decreases fuel, 0nat,
{
    reveal_with_fuel(vm_run_cs, 1);
    reveal_with_fuel(vm_run_cv, 1);
    if fuel > 0 && 0 <= c.pc < prog.insts@.len() {
        let f = (fuel - 1) as nat;
        let inst = prog.insts@[c.pc];
        let pos = c.pos;
        super::spec_napl::lemma_napl_other(prog, v, c, stack);
        // VS-scs: the stacks hold no restore marker (BT-scs: in a program
        // with no scan_substring).
        if super::spec_scs::no_rs(stack) {
            super::spec_scs::lemma_no_rs(stack);
            super::spec_scs::lemma_steps_no_rs(prog, v, c, stack);
            super::spec_scs::lemma_vlb_no_rs(prog, v, c, stack, c, 0);
        }
        if !(inst is LookStart) && !(inst is LookEnd) {
            super::spec_scs::lemma_scs_other(prog, v, c, stack);
        }
        match inst {
            Inst::Jump(t) => {
                lemma_run_cs_nv(prog, ctx, v, moved(c, t as int, pos), stack, f);
            },
            Inst::Split { first, second } => {
                lemma_run_cs_nv(prog, ctx, v, moved(c, first as int, pos), stack.push(ChoiceC::At(moved(c, second as int, pos))), f);
            },
            Inst::Fail | Inst::Match => {
                if (no_xg(prog) && no_co(prog) && super::spec_scs::no_scs(prog)) || vm_back_cs(prog, ctx, v, stack, f) is Some {
                    lemma_back_cs_nv(prog, ctx, v, stack, f);
                }
            },
            Inst::Assert(_) | Inst::WordBoundary { .. } | Inst::UcpWordBoundary { .. } => {
                if (no_xg(prog) && no_co(prog) && super::spec_scs::no_scs(prog)) || vm_run_cs(prog, ctx, v, moved(c, c.pc + 1, pos), stack, f) is Some {
                    lemma_run_cs_nv(prog, ctx, v, moved(c, c.pc + 1, pos), stack, f);
                }
                if (no_xg(prog) && no_co(prog) && super::spec_scs::no_scs(prog)) || vm_back_cs(prog, ctx, v, stack, f) is Some {
                    lemma_back_cs_nv(prog, ctx, v, stack, f);
                }
            },
            Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } | Inst::BackrefCaseless { .. } => {
                if let Some(Some(e)) = ref_next_c(prog, v, c, inst) {
                    lemma_run_cs_nv(prog, ctx, v, moved(c, c.pc + 1, e), stack, f);
                }
                if (no_xg(prog) && no_co(prog) && super::spec_scs::no_scs(prog)) || vm_back_cs(prog, ctx, v, stack, f) is Some {
                    lemma_back_cs_nv(prog, ctx, v, stack, f);
                }
            },
            Inst::Cond { .. } => {
                if let Some(t) = cond_next_r(prog, c, stack, inst) {
                    lemma_run_cs_nv(prog, ctx, v, moved(c, t, pos), stack, f);
                }
            },
            Inst::Repeat { .. } | Inst::NullCheck { .. } => {
                if let Some((t, x)) = count_next_c(c, inst) {
                    lemma_run_cs_nv(prog, ctx, v, moved(c, t, pos), count_stack(stack, x), f);
                }
            },
            Inst::Recurse { group, target, .. } => {
                if fuel >= call_cost(c, group) {
                    lemma_run_cs_nv(
                        prog,
                        ctx,
                        v,
                        moved(c, target as int, pos),
                        stack.push(ChoiceC::Rec(c)),
                        (fuel - call_cost(c, group)) as nat,
                    );
                }
            },
            Inst::GroupEnd { group } => {
                match ret_step(prog, stack, group) {
                    Some(Some((x, list))) => {
                        if fuel >= ret_cost(c, list) {
                            lemma_run_cs_nv(
                                prog,
                                ctx,
                                v,
                                ret_config(x, c, list),
                                stack.push(ChoiceC::Rec(c)),
                                (fuel - ret_cost(c, list)) as nat,
                            );
                        }
                    },
                    Some(None) => {
                        if (no_xg(prog) && no_co(prog) && super::spec_scs::no_scs(prog)) || vm_run_cs(prog, ctx, v, moved(c, c.pc + 1, pos), stack, f) is Some {
                    lemma_run_cs_nv(prog, ctx, v, moved(c, c.pc + 1, pos), stack, f);
                }
                    },
                    None => {},
                }
            },
            Inst::RepeatOne { min, max, mode } => {
                // A `\X` repeat and a `\R` one step as in `vm_run_cv`
                // (BT-X-rep, #2292; #1784).
                let rn = super::spec_xrep_cs::cs_rep_start(prog, v.s, v.floor, c.pc, pos, min, max, mode);
                lemma_rep_cs_nv(prog, ctx, v, c, rn, stack, f);
            },
            // `\R` (VS-R-c): the same arm in both runs.
            Inst::AnyNewline => {
                if let Some(e) = nl_next(prog, v, pos) {
                    lemma_run_cs_nv(prog, ctx, v, moved(c, c.pc + 1, e), stack, f);
                } else {
                    lemma_back_cs_nv(prog, ctx, v, stack, f);
                }
            },
            // A callout point (BT-callout-nop, #1831): the same arm in both
            // runs.
            Inst::Callout(_) => {
                lemma_run_cs_nv(prog, ctx, v, moved(c, c.pc + 1, pos), stack, f);
            },
            // BT-wide: the same arm in both runs.
            Inst::LiteralAlt { first, count } => {
                if let Some(e) = super::spec_lalt::lalt_spec(prog.literals@, v.s, pos, first, count) {
                    lemma_run_cs_nv(prog, ctx, v, moved(c, c.pc + 1, e), stack, f);
                } else {
                    lemma_back_cs_nv(prog, ctx, v, stack, f);
                }
            },
            // VS-wany: the same arm in both runs.
            Inst::AnyWide { nl } => {
                if let Some(e) = wany_spec(prog, v.s, pos, nl) {
                    lemma_run_cs_nv(prog, ctx, v, moved(c, c.pc + 1, e), stack, f);
                } else {
                    lemma_back_cs_nv(prog, ctx, v, stack, f);
                }
            },
            // VS-nlw: the same arm in both runs.
            Inst::NlWide => {
                if let Some(e) = nlw_next(prog, v, pos) {
                    lemma_run_cs_nv(prog, ctx, v, moved(c, c.pc + 1, e), stack, f);
                } else {
                    lemma_back_cs_nv(prog, ctx, v, stack, f);
                }
            },
            // VS-X-c: the same arm in both runs.
            Inst::ExtGrapheme => {
                if let Some(e) = xg_next(prog, v, pos) {
                    lemma_run_cs_nv(prog, ctx, v, moved(c, c.pc + 1, e), stack, f);
                } else {
                    lemma_back_cs_nv(prog, ctx, v, stack, f);
                }
            },
            // A script run's check (VS-sr-c): the same arm in both runs.
            Inst::ScriptRun { reg } => {
                if fuel >= sr_cost(c, reg) {
                    let g = (fuel - sr_cost(c, reg)) as nat;
                    if let Some(ok) = sr_next(prog, v, c, reg) {
                        if ok {
                            lemma_run_cs_nv(prog, ctx, v, moved(c, c.pc + 1, pos), stack, g);
                        } else {
                            lemma_back_cs_nv(prog, ctx, v, stack, g);
                        }
                    }
                }
            },
            _ => {
                if local_item(inst) {
                    if (no_xg(prog) && no_co(prog) && super::spec_scs::no_scs(prog)) || vm_back_cs(prog, ctx, v, stack, f) is Some {
                    lemma_back_cs_nv(prog, ctx, v, stack, f);
                }
                    if let Some(e) = local_item_spec(prog, v.s, pos, inst) {
                        lemma_run_cs_nv(prog, ctx, v, moved(c, c.pc + 1, e), stack, f);
                    }
                } else if state_inst(inst) {
                    if let Some(x) = state_step(inst, c) {
                        lemma_run_cs_nv(prog, ctx, v, x, stack, f);
                    }
                } else if look1_at(prog, c.pc) {
                    if (no_xg(prog) && no_co(prog) && super::spec_scs::no_scs(prog)) || vm_run_cs(prog, ctx, v, moved(c, c.pc + 3, pos), stack, f) is Some {
                    lemma_run_cs_nv(prog, ctx, v, moved(c, c.pc + 3, pos), stack, f);
                }
                    if (no_xg(prog) && no_co(prog) && super::spec_scs::no_scs(prog)) || vm_back_cs(prog, ctx, v, stack, f) is Some {
                    lemma_back_cs_nv(prog, ctx, v, stack, f);
                }
                } else if verb_kind(prog, c.pc) is Some {
                    // A verb beside recursion (BT-recurse-v): its choice
                    // point pushed in both runs.
                    lemma_run_cs_nv(prog, ctx, v, moved(c, c.pc + 1, pos), stack.push(ChoiceC::Verb(c)), f);
                } else if accept_at(prog, c.pc) {
                    // `(*ACCEPT)` (BT-accept): the same arm in both runs.
                    if accept_end(prog, v, c, stack) is None {
                        match accept_step(prog, v, c, stack) {
                            GroupNext::Go(x, st) => {
                                lemma_run_cs_nv(prog, ctx, v, x, st, f);
                            },
                            GroupNext::Back(st) => {
                                lemma_back_cs_nv(prog, ctx, v, st, f);
                            },
                            GroupNext::Stuck => {},
                        }
                    }
                } else {
                    match group_step(prog, v, c, stack) {
                        GroupNext::Go(x, st) => {
                            lemma_run_cs_nv(prog, ctx, v, x, st, f);
                        },
                        GroupNext::Back(st) => {
                            lemma_back_cs_nv(prog, ctx, v, st, f);
                        },
                        // An assertion condition (BT-look-cond).
                        GroupNext::Stuck => match cond_step(prog, v, c, stack) {
                            GroupNext::Go(x, st) => {
                                lemma_run_cs_nv(prog, ctx, v, x, st, f);
                            },
                            GroupNext::Back(st) => {
                                lemma_back_cs_nv(prog, ctx, v, st, f);
                            },
                            // A non-atomic lookaround (VS-napl-cs, #1841):
                            // the same arm in both runs.
                            GroupNext::Stuck => {
                                if fuel >= super::spec_napl::napl_cost(prog, c) {
                                    let g = (fuel - super::spec_napl::napl_cost(prog, c)) as nat;
                                    match super::spec_napl::napl_step(prog, v, c, stack) {
                                        GroupNext::Go(x, st) => {
                                            lemma_run_cs_nv(prog, ctx, v, x, st, g);
                                        },
                                        GroupNext::Back(st) => {
                                            lemma_back_cs_nv(prog, ctx, v, st, g);
                                        },
                                        // VS-vlb: and a variable-length
                                        // lookbehind's, the same in both.
                                        // VS-scs: `vm_run_cs` takes no
                                        // scan_substring step, which a program
                                        // with none never takes.
                                        GroupNext::Stuck => {
                                            if super::spec_scs::no_scs(prog) {
                                                super::spec_scs::lemma_scs_stuck(prog, v, c, stack);
                                            }
                                            // BT-scs: a scan_substring's step,
                                            // the same in both.
                                            if super::spec_vlb::vlb_step(prog, v, c, stack) is Stuck && fuel >= super::spec_scs::scs_cost(prog, c) {
                                                let h = (fuel - super::spec_scs::scs_cost(prog, c)) as nat;
                                                match super::spec_scs::scs_step(prog, v, c, stack) {
                                                    super::spec_scs::ScsNext::Go(w, x, st) => {
                                                        lemma_run_cs_nv(prog, ctx, w, x, st, h);
                                                    },
                                                    super::spec_scs::ScsNext::Back(st) => {
                                                        lemma_back_cs_nv(prog, ctx, v, st, h);
                                                    },
                                                    super::spec_scs::ScsNext::Stuck => {},
                                                }
                                            }
                                            if fuel >= super::spec_vlb::vlb_cost(prog, c, stack) {
                                                let h = (fuel - super::spec_vlb::vlb_cost(prog, c, stack)) as nat;
                                                match super::spec_vlb::vlb_step(prog, v, c, stack) {
                                                    GroupNext::Go(x, st) => {
                                                        lemma_run_cs_nv(prog, ctx, v, x, st, h);
                                                    },
                                                    GroupNext::Back(st) => {
                                                        lemma_back_cs_nv(prog, ctx, v, st, h);
                                                    },
                                                    GroupNext::Stuck => {},
                                                }
                                            }
                                        },
                                    }
                                }
                            },
                        },
                    }
                }
            },
        }
    }
}

/// [`lemma_run_cs_nv`] for backtracking.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_back_cs_nv<U: CodeUnit>(prog: Program<U>, ctx: Seq<int>, v: AttemptView<U>, stack: Seq<ChoiceC>, fuel: nat)
    requires
        rv_verbs(prog),
        ctx_ok(prog, ctx),
        (no_xg(prog) && no_co(prog) && super::spec_scs::no_scs(prog)) || vm_back_cs(prog, ctx, v, stack, fuel) is Some,
        // BT-scs: or the program has a scan_substring, whose steps and
        // restore markers both runs take alike.
        super::spec_scs::no_rs(stack) || !super::spec_scs::no_scs(prog),
    ensures
        vm_back_cs(prog, ctx, v, stack, fuel) == vm_back_cv(prog, v, stack, fuel),
    decreases fuel, 1nat,
{
    reveal_with_fuel(vm_back_cs, 1);
    reveal_with_fuel(vm_back_cv, 1);
    if stack.len() > 0 {
        let d = stack.drop_last();
        if super::spec_scs::no_rs(stack) {
            super::spec_scs::lemma_no_rs(stack);
        }
        assert(stack.last() == stack[stack.len() - 1]);
        match stack.last() {
            ChoiceC::At(x) => {
                lemma_run_cs_nv(prog, ctx, v, x, d, fuel);
            },
            ChoiceC::Rep(x, aux) => {
                if fuel > 0 && super::spec_vlb::retry_x(prog, x) {
                    // VS-vlb: a retry, the same in both.
                    if super::spec_scs::no_rs(stack) {
                        super::spec_scs::lemma_vlb_no_rs(prog, v, x, d, x, aux);
                    }
                    match super::spec_vlb::retry_step(prog, v, x, aux, d) {
                        GroupNext::Go(y, st) => {
                            lemma_run_cs_nv(prog, ctx, v, y, st, (fuel - 1) as nat);
                        },
                        GroupNext::Back(st) => {
                            lemma_back_cs_nv(prog, ctx, v, st, (fuel - 1) as nat);
                        },
                        GroupNext::Stuck => {},
                    }
                } else if fuel > 0 {
                    let rn = super::spec_xrep_cs::cs_rep_back(prog, v.s, v.floor, x.pc, x.pos, aux);
                    lemma_rep_cs_nv(prog, ctx, v, x, rn, d, (fuel - 1) as nat);
                }
            },
            ChoiceC::Mark(x, k) => {
                if mark_neg(prog, x, k) {
                    lemma_run_cs_nv(prog, ctx, v, moved(x, prog.insts@[x.pc]->end as int + 1, x.pos), d, fuel);
                } else if mark_cond(prog, x, k) {
                    lemma_run_cs_nv(prog, ctx, v, moved(x, cond_target(prog, x.pc, false), x.pos), d, fuel);
                } else if fuel > 0 {
                    // BT-scs: the view a restore marker puts back, in both.
                    super::spec_scs::lemma_cs_view(prog, v, stack.last());
                    if super::spec_scs::no_scs(prog) {
                        super::spec_scs::lemma_back_view(v, stack.last());
                    }
                    lemma_back_cs_nv(prog, ctx, super::spec_scs::back_view(v, stack.last()), d, (fuel - 1) as nat);
                }
            },
            ChoiceC::Verb(x) => {
                // A verb [`rv_verbs`] admits (BT-recurse-v): the same
                // boundary in both runs; a stray verb's choice point stops
                // both.
                if fuel > 0 && 0 <= x.pc < prog.insts@.len() && verb_kind(prog, x.pc) is Some {
                    let k = verb_kind(prog, x.pc)->0;
                    assert(rv_verb(prog, x.pc));
                    lemma_rv_boundary(prog, ctx, d, k, x.pc);
                    lemma_verb_boundary(prog, d, k is Then, x.pc, 0);
                    let b = static_boundary(prog, ctx, d, k, x.pc);
                    if b >= 0 {
                        lemma_back_cs_nv(prog, ctx, v, stack.subrange(0, b + 1), (fuel - 1) as nat);
                    }
                }
            },
            ChoiceC::Rec(_) => {
                if fuel > 0 {
                    lemma_back_cs_nv(prog, ctx, v, d, (fuel - 1) as nat);
                }
            },
        }
    }
}

/// [`lemma_run_cs_nv`] for a `RepeatOne`'s answer.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rep_cs_nv<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    c: Config,
    rn: RepNext,
    stack: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        rv_verbs(prog),
        ctx_ok(prog, ctx),
        (no_xg(prog) && no_co(prog) && super::spec_scs::no_scs(prog)) || vm_rep_cs(prog, ctx, v, c, rn, stack, fuel) is Some,
        // BT-scs: or the program has a scan_substring, whose steps and
        // restore markers both runs take alike.
        super::spec_scs::no_rs(stack) || !super::spec_scs::no_scs(prog),
    ensures
        vm_rep_cs(prog, ctx, v, c, rn, stack, fuel) == vm_rep_cv(prog, v, c, rn, stack, fuel),
    decreases fuel, 2nat,
{
    reveal_with_fuel(vm_rep_cs, 1);
    reveal_with_fuel(vm_rep_cv, 1);
    if super::spec_scs::no_rs(stack) {
        super::spec_scs::lemma_no_rs(stack);
    }
    match rn {
        RepNext::Go(e, ch) => {
            lemma_run_cs_nv(prog, ctx, v, moved(c, c.pc + 2, e), push_lift(stack, ch, c), fuel);
        },
        RepNext::Fail => {
            lemma_back_cs_nv(prog, ctx, v, stack, fuel);
        },
        RepNext::Stuck => {},
    }
}

// ---- Verbs beside recursion (BT-recurse-v, #1702) ----

/// No negative lookaround and no assertion condition encloses `pc`
/// (BT-recurse-v): no lookaround's mark is ever a verb's boundary there
/// ([`verb_boundary`] stops only at a negative one's or a condition's
/// for verbs but `(*THEN)`).
pub(crate) open spec fn rv_free<U>(prog: Program<U>, pc: int) -> bool {
    forall|s: int|
        0 <= s < prog.insts@.len() ==> (#[trigger] prog.insts@[s] matches Inst::LookStart { look, end, cond_no } ==> (s
            < pc < end as int ==> !look.negated && cond_no is None))
}

/// No lookaround of either sign encloses `pc` (its `LookEnd` included),
/// and `prog` has no `ThenBranch` marker (BT-recurse-v's second slice):
/// a `(*THEN)` there has no scope ([`then_scope`], [`lemma_rv_then_scope`])
/// and its boundary stops at no lookaround's mark and no marker's choice
/// point, only at an open call ([`verb_boundary`]).
pub(crate) open spec fn rv_then<U>(prog: Program<U>, pc: int) -> bool {
    &&& forall|s: int|
        0 <= s < prog.insts@.len() ==> (#[trigger] prog.insts@[s] matches Inst::LookStart { end, .. } ==> !(s < pc
            <= end as int))
    &&& forall|k: int| 0 <= k < prog.insts@.len() ==> #[trigger] verb_kind(prog, k) != Some(VerbKind::Branch)
}

/// A verb native code takes beside recursion (BT-recurse-v): `(*COMMIT)`,
/// `(*PRUNE)` or `(*SKIP)`, unnamed, that [`rv_free`] holds at (the first
/// slice), or an unnamed `(*THEN)` that [`rv_then`] holds at (the second).
pub(crate) open spec fn rv_verb<U>(prog: Program<U>, pc: int) -> bool {
    ||| {
        &&& (verb_kind(prog, pc) == Some(VerbKind::Commit) || verb_kind(prog, pc) == Some(VerbKind::Prune) || verb_kind(
            prog,
            pc,
        ) == Some(VerbKind::Skip))
        &&& rv_free(prog, pc)
    }
    ||| verb_kind(prog, pc) == Some(VerbKind::Then) && rv_then(prog, pc)
}

/// Every verb of `prog` is one [`rv_verb`] admits (BT-recurse-v); a
/// program with no verb ([`no_verb`]) has none ([`lemma_nv_rv`]).
pub(crate) open spec fn rv_verbs<U>(prog: Program<U>) -> bool {
    forall|k: int| 0 <= k < prog.insts@.len() && #[trigger] verb_kind(prog, k) is Some ==> rv_verb(prog, k)
}

/// [`no_verb`] gives [`rv_verbs`].
pub(crate) proof fn lemma_nv_rv<U>(prog: Program<U>)
    requires
        no_verb(prog),
    ensures
        rv_verbs(prog),
{
}

/// With no recursion's instruction, [`rec_open`] finds no call.
pub(crate) proof fn lemma_rec_open_nr<U>(prog: Program<U>, stack: Seq<ChoiceC>, d: nat)
    requires
        no_recurse(prog),
    ensures
        rec_open(prog, stack, d) == -1,
    decreases stack.len(),
{
    if stack.len() > 0 {
        let s = stack.drop_last();
        if let ChoiceC::Rec(x) = stack.last() {
            if calls_c(prog, x) {
                assert(recurse_inst(prog.insts@[x.pc]));
            }
        }
        lemma_rec_open_nr(prog, s, d + 1);
        lemma_rec_open_nr(prog, s, d);
        if d > 0 {
            lemma_rec_open_nr(prog, s, (d - 1) as nat);
        }
    }
}

/// [`rv_free`] leaves a verb no scope ([`verb_scope`]) but `(*THEN)`'s.
pub(crate) proof fn lemma_rv_scope<U>(prog: Program<U>, pc: int)
    requires
        rv_free(prog, pc),
    ensures
        verb_scope(prog, pc, false) == -1,
{
    lemma_scope_from(prog, pc, false, pc - 1);
    let s = verb_scope(prog, pc, false);
    assert(s == scope_from(prog, pc, false, pc - 1));
    if s >= 0 {
        assert(look_stops_c(prog, s, false));
        reveal(look_stops_c);
        assert(look_encl(prog, s, pc));
        if let Inst::LookStart { look, end, cond_no } = prog.insts@[s] {
            assert(s < pc < end as int);
            assert(look.negated || cond_no is Some);
            assert(!look.negated && cond_no is None);
        }
        assert(false);
    }
}

/// Where [`rv_free`] holds at `pc`, a verb's boundary but `(*THEN)`'s is
/// the open call's mark ([`rec_open`]): no lookaround's mark stops it,
/// and both scans pair the returns' marks with the calls' alike; inside
/// `rets` returned recursions, [`verb_boundary_in`] is `rec_open` with
/// `rets` returns to pair.
pub(crate) proof fn lemma_rv_vb<U>(prog: Program<U>, stack: Seq<ChoiceC>, pc: int, ends: nat, rets: nat)
    requires
        rv_free(prog, pc),
    ensures
        verb_boundary(prog, stack, false, pc, ends) == rec_open(prog, stack, 0),
        rets >= 1 ==> verb_boundary_in(prog, stack, false, pc, ends, rets) == rec_open(prog, stack, rets),
    decreases stack.len(),
{
    if stack.len() == 0 {
        assert(verb_boundary(prog, stack, false, pc, ends) == -1);
        assert(verb_boundary_in(prog, stack, false, pc, ends, rets) == -1);
        assert(rec_open(prog, stack, rets) == -1);
        assert(rec_open(prog, stack, 0) == -1);
    } else {
        let d = stack.drop_last();
        lemma_rv_vb(prog, d, pc, ends, 1);
        lemma_rv_vb(prog, d, pc, ends, rets);
        lemma_rv_vb(prog, d, pc, ends, rets + 1);
        if rets > 1 {
            lemma_rv_vb(prog, d, pc, ends, (rets - 1) as nat);
        }
        assert(rets >= 1 ==> verb_boundary_in(prog, d, false, pc, ends, rets + 1) == rec_open(prog, d, rets + 1));
        assert(rets > 1 ==> verb_boundary_in(prog, d, false, pc, ends, (rets - 1) as nat) == rec_open(
            prog,
            d,
            (rets - 1) as nat,
        ));
        match stack.last() {
            ChoiceC::Mark(y, k) => {
                if k is Look && (mark_neg(prog, y, k) || mark_cond(prog, y, k)) && look_encl(prog, y.pc, pc) {
                    assert(prog.insts@[y.pc] matches Inst::LookStart { look, end, cond_no } && y.pc < pc < end as int);
                    if mark_cond(prog, y, k) {
                        assert(look_c_at(prog, y.pc));
                    }
                }
                assert(verb_boundary(prog, stack, false, pc, ends) == verb_boundary(prog, d, false, pc, ends));
                if rets >= 1 {
                    assert(verb_boundary_in(prog, stack, false, pc, ends, rets) == verb_boundary_in(
                        prog,
                        d,
                        false,
                        pc,
                        ends,
                        rets,
                    ));
                    assert(rec_open(prog, stack, rets) == rec_open(prog, d, rets));
                }
            },
            ChoiceC::Rec(y) => {
                if rets >= 1 {
                    if !calls_c(prog, y) {
                        assert(verb_boundary_in(prog, stack, false, pc, ends, rets) == verb_boundary_in(
                            prog,
                            d,
                            false,
                            pc,
                            ends,
                            rets + 1,
                        ));
                        assert(rec_open(prog, stack, rets) == rec_open(prog, d, rets + 1));
                    } else if rets <= 1 {
                        assert(verb_boundary_in(prog, stack, false, pc, ends, rets) == verb_boundary(prog, d, false, pc, ends));
                        assert(rec_open(prog, stack, rets) == rec_open(prog, d, 0));
                    } else {
                        assert(verb_boundary_in(prog, stack, false, pc, ends, rets) == verb_boundary_in(
                            prog,
                            d,
                            false,
                            pc,
                            ends,
                            (rets - 1) as nat,
                        ));
                        assert(rec_open(prog, stack, rets) == rec_open(prog, d, (rets - 1) as nat));
                    }
                }
            },
            _ => {
                assert(verb_boundary(prog, stack, false, pc, ends) == verb_boundary(prog, d, false, pc, ends));
                if rets >= 1 {
                    assert(verb_boundary_in(prog, stack, false, pc, ends, rets) == verb_boundary_in(
                        prog,
                        d,
                        false,
                        pc,
                        ends,
                        rets,
                    ));
                    assert(rec_open(prog, stack, rets) == rec_open(prog, d, rets));
                }
            },
        }
    }
}

/// A verb [`rv_verb`] admits has [`verb_boundary`] for its
/// [`static_boundary`] (BT-recurse-v).
/// For `(*THEN)` (BT-recurse-v's second slice) it takes the context map
/// ([`ctx_ok`]), under which the verb has no scope
/// ([`lemma_rv_then_scope`]).
pub(crate) proof fn lemma_rv_boundary<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>, k: VerbKind, pc: int)
    requires
        rv_verb(prog, pc),
        verb_kind(prog, pc) == Some(k),
        k is Then ==> ctx_ok(prog, ctx),
    ensures
        !(k is Branch) && !(k is GroupEnd),
        static_boundary(prog, ctx, stack, k, pc) == verb_boundary(prog, stack, k is Then, pc, 0),
{
    if k is Then {
        lemma_rv_then_scope(prog, ctx, pc);
        lemma_rv_vb_then(prog, stack, pc, 0, 1);
    } else {
        lemma_rv_scope(prog, pc);
        lemma_rv_vb(prog, stack, pc, 0, 1);
    }
    if no_recurse(prog) {
        lemma_rec_open_nr(prog, stack, 0);
    }
}

/// Where [`rv_then`] holds at `pc`, a `(*THEN)` has no scope
/// ([`then_scope`] of its context) under a context map ([`ctx_ok`]): the
/// contexts up the map from `pc` are atomic groups' (no `ThenBranch`
/// marker, and a lookaround's would enclose `pc`).
pub(crate) proof fn lemma_rv_then_scope<U>(prog: Program<U>, ctx: Seq<int>, pc: int)
    requires
        ctx_ok(prog, ctx),
        rv_then(prog, pc),
        0 <= pc < prog.insts@.len(),
    ensures
        then_scope(prog, ctx, ctx[pc]) == -1,
{
    assert(ctx_at(prog, ctx, pc));
    reveal(ctx_bodies);
    let o = ctx[pc];
    assert forall|s: int| #[trigger] in_look_g(prog, s, o) implies in_look_g(prog, s, pc) by {
        if o < 0 {
            reveal(in_look_g);
            assert(false);
        }
    }
    lemma_rv_then_chain(prog, ctx, pc, o);
}

/// [`lemma_rv_then_scope`]'s step: from a context `o` whose lookarounds'
/// bodies (its own, if it is one) hold `pc`, [`then_scope`] finds none.
proof fn lemma_rv_then_chain<U>(prog: Program<U>, ctx: Seq<int>, pc: int, o: int)
    requires
        ctx_ok(prog, ctx),
        rv_then(prog, pc),
        0 <= pc < prog.insts@.len(),
        o >= 0 ==> ctx_opener(prog, o),
        forall|s: int| (s == o && #[trigger] look_gc_at(prog, s)) ==> in_look_g(prog, s, pc),
        forall|s: int| #[trigger] in_look_g(prog, s, o) ==> in_look_g(prog, s, pc),
    ensures
        then_scope(prog, ctx, o) == -1,
    decreases o + 1,
{
    if 0 <= o < prog.insts@.len() && o < ctx.len() {
        reveal(in_look_g);
        if look_gc_at(prog, o) {
            assert(in_look_g(prog, o, pc));
            assert(prog.insts@[o] is LookStart);
            assert(false);
        } else if verb_kind(prog, o) == Some(VerbKind::Branch) {
            assert(false);
        } else {
            assert(prog.insts@[o] is AtomicStart);
            assert(ctx_at(prog, ctx, o));
            let t = ctx[o];
            reveal(ctx_bodies);
            assert forall|s: int| #[trigger] in_look_g(prog, s, t) implies in_look_g(prog, s, pc) by {
                assert(in_look_g(prog, s, o));
            }
            assert forall|s: int| (s == t && #[trigger] look_gc_at(prog, s)) implies in_look_g(prog, s, pc) by {
                assert(in_look_g(prog, s, o));
            }
            lemma_rv_then_chain(prog, ctx, pc, t);
        }
    }
}

/// Where [`rv_then`] holds at `pc`, a `(*THEN)`'s boundary is the open
/// call's mark ([`rec_open`]), as [`lemma_rv_vb`] says of the other
/// verbs: no lookaround's mark and no `ThenBranch` choice point stops it,
/// whatever group ends it counts.
pub(crate) proof fn lemma_rv_vb_then<U>(prog: Program<U>, stack: Seq<ChoiceC>, pc: int, ends: nat, rets: nat)
    requires
        rv_then(prog, pc),
    ensures
        verb_boundary(prog, stack, true, pc, ends) == rec_open(prog, stack, 0),
        rets >= 1 ==> verb_boundary_in(prog, stack, true, pc, ends, rets) == rec_open(prog, stack, rets),
    decreases stack.len(),
{
    if stack.len() == 0 {
        assert(verb_boundary(prog, stack, true, pc, ends) == -1);
        assert(verb_boundary_in(prog, stack, true, pc, ends, rets) == -1);
        assert(rec_open(prog, stack, rets) == -1);
        assert(rec_open(prog, stack, 0) == -1);
    } else {
        let d = stack.drop_last();
        lemma_rv_vb_then(prog, d, pc, ends, 1);
        lemma_rv_vb_then(prog, d, pc, ends, rets);
        lemma_rv_vb_then(prog, d, pc, ends, rets + 1);
        lemma_rv_vb_then(prog, d, pc, ends + 1, 1);
        lemma_rv_vb_then(prog, d, pc, ends + 1, rets);
        if rets > 1 {
            lemma_rv_vb_then(prog, d, pc, ends, (rets - 1) as nat);
        }
        assert(rets >= 1 ==> verb_boundary_in(prog, d, true, pc, ends, rets + 1) == rec_open(prog, d, rets + 1));
        assert(rets > 1 ==> verb_boundary_in(prog, d, true, pc, ends, (rets - 1) as nat) == rec_open(
            prog,
            d,
            (rets - 1) as nat,
        ));
        match stack.last() {
            ChoiceC::Mark(y, k) => {
                if k is Look && look_encl(prog, y.pc, pc) {
                    assert(prog.insts@[y.pc] matches Inst::LookStart { end, .. } && y.pc < pc < end as int);
                    assert(false);
                }
                assert(verb_boundary(prog, stack, true, pc, ends) == verb_boundary(prog, d, true, pc, ends));
                if rets >= 1 {
                    assert(verb_boundary_in(prog, stack, true, pc, ends, rets) == verb_boundary_in(
                        prog,
                        d,
                        true,
                        pc,
                        ends,
                        rets,
                    ));
                    assert(rec_open(prog, stack, rets) == rec_open(prog, d, rets));
                }
            },
            ChoiceC::Verb(y) => {
                if 0 <= y.pc < prog.insts@.len() {
                    assert(verb_kind(prog, y.pc) != Some(VerbKind::Branch));
                }
                assert(verb_kind(prog, y.pc) != Some(VerbKind::Branch));
                assert(rec_open(prog, stack, 0) == rec_open(prog, d, 0));
                if verb_kind(prog, y.pc) == Some(VerbKind::GroupEnd) {
                    assert(verb_boundary(prog, stack, true, pc, ends) == verb_boundary(prog, d, true, pc, ends + 1));
                } else {
                    assert(verb_boundary(prog, stack, true, pc, ends) == verb_boundary(prog, d, true, pc, ends));
                }
                if rets >= 1 {
                    assert(rec_open(prog, stack, rets) == rec_open(prog, d, rets));
                    if verb_kind(prog, y.pc) == Some(VerbKind::GroupEnd) {
                        assert(verb_boundary_in(prog, stack, true, pc, ends, rets) == verb_boundary_in(
                            prog,
                            d,
                            true,
                            pc,
                            ends + 1,
                            rets,
                        ));
                    } else {
                        assert(verb_boundary_in(prog, stack, true, pc, ends, rets) == verb_boundary_in(
                            prog,
                            d,
                            true,
                            pc,
                            ends,
                            rets,
                        ));
                    }
                }
            },
            ChoiceC::Rec(y) => {
                if rets >= 1 {
                    if !calls_c(prog, y) {
                        assert(verb_boundary_in(prog, stack, true, pc, ends, rets) == verb_boundary_in(
                            prog,
                            d,
                            true,
                            pc,
                            ends,
                            rets + 1,
                        ));
                        assert(rec_open(prog, stack, rets) == rec_open(prog, d, rets + 1));
                    } else if rets <= 1 {
                        assert(verb_boundary_in(prog, stack, true, pc, ends, rets) == verb_boundary(prog, d, true, pc, ends));
                        assert(rec_open(prog, stack, rets) == rec_open(prog, d, 0));
                    } else {
                        assert(verb_boundary_in(prog, stack, true, pc, ends, rets) == verb_boundary_in(
                            prog,
                            d,
                            true,
                            pc,
                            ends,
                            (rets - 1) as nat,
                        ));
                        assert(rec_open(prog, stack, rets) == rec_open(prog, d, (rets - 1) as nat));
                    }
                }
            },
            _ => {
                assert(verb_boundary(prog, stack, true, pc, ends) == verb_boundary(prog, d, true, pc, ends));
                if rets >= 1 {
                    assert(verb_boundary_in(prog, stack, true, pc, ends, rets) == verb_boundary_in(
                        prog,
                        d,
                        true,
                        pc,
                        ends,
                        rets,
                    ));
                    assert(rec_open(prog, stack, rets) == rec_open(prog, d, rets));
                }
            },
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::super::prog::{Inst, Verb};

    fn insts(pattern: &[u8]) -> Vec<Inst> {
        let re =
            crate::regex::Regex::new(pattern, &crate::options::CompileOptions::default()).unwrap();
        let prog = re.program().vm().unwrap().as_program();
        assert!(!prog.utf);
        prog.insts.clone()
    }

    /// `spec::lemma_mark_example_cm`'s and `spec::lemma_cut_example_cm`'s
    /// programs are the ones the compiler makes for `(*MARK:A)x|y`,
    /// `(*PRUNE:A)x|y` (`mark_example_insts`) and `(*THEN:A)x|y`
    /// (`then_example_insts`).
    #[test]
    fn the_compiler_s_mark_example_programs() {
        for (pattern, verb) in [
            (&b"(*MARK:A)x|y"[..], Verb::Mark),
            (&b"(*PRUNE:A)x|y"[..], Verb::Prune),
        ] {
            assert_eq!(
                insts(pattern),
                vec![
                    Inst::Split {
                        first: 1,
                        second: 4
                    },
                    Inst::Verb {
                        verb,
                        name: Some(0)
                    },
                    Inst::Char(0x78),
                    Inst::Jump(5),
                    Inst::Char(0x79),
                    Inst::Match,
                ]
            );
        }
        assert_eq!(
            insts(b"(*THEN:A)x|y"),
            vec![
                Inst::Split {
                    first: 1,
                    second: 5
                },
                Inst::Verb {
                    verb: Verb::ThenBranch,
                    name: None
                },
                Inst::Verb {
                    verb: Verb::Then,
                    name: Some(0)
                },
                Inst::Char(0x78),
                Inst::Jump(7),
                Inst::Verb {
                    verb: Verb::ThenBranch,
                    name: None
                },
                Inst::Char(0x79),
                Inst::Verb {
                    verb: Verb::ThenGroupEnd,
                    name: None
                },
                Inst::Match,
            ]
        );
    }

    fn program(pattern: &[u8]) -> super::super::prog::Program<u8> {
        let re =
            crate::regex::Regex::new(pattern, &crate::options::CompileOptions::default()).unwrap();
        let prog = re.program().vm().unwrap().as_program().clone();
        assert!(!prog.utf);
        prog
    }

    /// `spec::lemma_skip_cm_recent`'s, `spec::lemma_skip_cm_unfound`'s and
    /// `spec::lemma_skip_cm_hidden`'s programs (`skip_recent_insts`,
    /// `skip_unfound_insts`, `skip_hidden_insts`), with the verb names and
    /// literals their lemmas and `spec::lemma_skip_example_sk` take, are
    /// the ones the compiler makes for their patterns.
    #[test]
    fn the_compiler_s_skip_example_programs() {
        use super::super::prog::{Look, LookKind, RepeatMode};
        let p = program(b"a(*MARK:A)aa(*MARK:A)a(*SKIP:A)b|a+c");
        assert_eq!(
            p.insts,
            vec![
                Inst::Split {
                    first: 1,
                    second: 9
                },
                Inst::Char(0x61),
                Inst::Verb {
                    verb: Verb::Mark,
                    name: Some(0)
                },
                Inst::Literal(0),
                Inst::Verb {
                    verb: Verb::Mark,
                    name: Some(1)
                },
                Inst::Char(0x61),
                Inst::Verb {
                    verb: Verb::Skip,
                    name: Some(2)
                },
                Inst::Char(0x62),
                Inst::Jump(12),
                Inst::RepeatOne {
                    min: 1,
                    max: u32::MAX,
                    mode: RepeatMode::Possessive
                },
                Inst::Char(0x61),
                Inst::Char(0x63),
                Inst::Match,
            ]
        );
        assert_eq!(p.verb_names, vec![b"A".to_vec(); 3]);
        assert_eq!(p.literals, vec![b"aa".to_vec()]);

        let p = program(b"(*MARK:A)a(*SKIP:B)b|ac");
        assert_eq!(
            p.insts,
            vec![
                Inst::Split {
                    first: 1,
                    second: 6
                },
                Inst::Verb {
                    verb: Verb::Mark,
                    name: Some(0)
                },
                Inst::Char(0x61),
                Inst::Verb {
                    verb: Verb::Skip,
                    name: Some(1)
                },
                Inst::Char(0x62),
                Inst::Jump(7),
                Inst::Literal(0),
                Inst::Match,
            ]
        );
        assert_eq!(p.verb_names, vec![b"A".to_vec(), b"B".to_vec()]);
        assert_eq!(p.literals, vec![b"ac".to_vec()]);

        let p = program(b"a(?>(*:X))(*SKIP:X)(*F)|(.)");
        assert_eq!(
            p.insts,
            vec![
                Inst::Split {
                    first: 1,
                    second: 8
                },
                Inst::Char(0x61),
                Inst::AtomicStart,
                Inst::Verb {
                    verb: Verb::Mark,
                    name: Some(0)
                },
                Inst::AtomicEnd,
                Inst::Verb {
                    verb: Verb::Skip,
                    name: Some(1)
                },
                Inst::Fail,
                Inst::Jump(11),
                Inst::RegSavePos { reg: 0 },
                Inst::AnyNotNewline,
                Inst::Capture { group: 1, reg: 0 },
                Inst::Match,
            ]
        );
        assert_eq!(p.verb_names, vec![b"X".to_vec(); 2]);

        // `spec::lemma_skip_look_out`'s (`skip_look_insts`).
        let p = program(b"(?!(*:A)a(*SKIP:A)b|ac)a(?:c(*SKIP:A)z|c)");
        assert_eq!(
            p.insts,
            vec![
                Inst::LookStart {
                    look: Look {
                        kind: LookKind::Ahead,
                        negated: true,
                        atomic: true
                    },
                    end: 8,
                    cond_no: None
                },
                Inst::Split {
                    first: 2,
                    second: 7
                },
                Inst::Verb {
                    verb: Verb::Mark,
                    name: Some(0)
                },
                Inst::Char(0x61),
                Inst::Verb {
                    verb: Verb::Skip,
                    name: Some(1)
                },
                Inst::Char(0x62),
                Inst::Jump(8),
                Inst::Literal(0),
                Inst::LookEnd,
                Inst::Char(0x61),
                Inst::Split {
                    first: 11,
                    second: 15
                },
                Inst::Char(0x63),
                Inst::Verb {
                    verb: Verb::Skip,
                    name: Some(2)
                },
                Inst::Char(0x7a),
                Inst::Jump(16),
                Inst::Char(0x63),
                Inst::Match,
            ]
        );
        assert_eq!(p.verb_names, vec![b"A".to_vec(); 3]);
    }
}
