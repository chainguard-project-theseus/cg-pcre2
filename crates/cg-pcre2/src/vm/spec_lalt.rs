//! `Inst::LiteralAlt` in the state model (BT-wide, #1825,
//! verus/theorems/JIT-UTF-wide.md).
//!
//! A `LiteralAlt { first, count }` moves the position past the first of
//! the program's literals `first..first + count` that is there, and fails
//! when none is ([`lalt_spec`]). Its answer reads the units alone, in
//! either mode. The compiler never emits one and `verify` refuses it: it
//! is the item the native code's view of a UTF program puts where a wide
//! caseless item was (`linear::native::btwide::wview`), each literal one
//! member's UTF-8 encoding.
//!
//! [`lemma_wide_item`] is the bridge: in UTF mode a caseless item whose
//! members are scalars steps as the `LiteralAlt` over its members'
//! encodings does, on any subject, valid UTF-8 or not. The well-formed
//! character at the position is a member exactly where a member's
//! encoding is there ([`lemma_enc_read`], [`lemma_read_enc`]): the forms
//! read without a check are surrogates, never a scalar.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::exec::CodeUnit;
#[cfg(verus_keep_ghost)]
use super::prog::{Inst, Program};
#[cfg(verus_keep_ghost)]
use super::spec::{char_at_spec, char_ok, literal_spec, local_item_spec};
#[cfg(verus_keep_ghost)]
use vstd::utf8::{
    codepoint_width_2, codepoint_width_3, codepoint_width_4, encode_scalar, has_width_1_encoding,
    has_width_2_encoding, has_width_3_encoding, has_width_4_encoding, is_continuation_byte,
    is_leading_byte_width_1, is_leading_byte_width_2, is_leading_byte_width_3,
    is_leading_byte_width_4, is_scalar, last_continuation_byte, leading_byte_width_2,
    leading_byte_width_3, leading_byte_width_4, not_overlong_encoding, not_surrogate,
    second_last_continuation_byte, third_last_continuation_byte,
};

verus! {

// ---- The step ----

/// The first of the literals `lits[j..end]` that is there at `pos` of
/// `s`, and not empty: the position past it; nothing when none is.
pub(crate) open spec fn lalt_from<U>(lits: Seq<Vec<U>>, s: Seq<U>, pos: int, j: int, end: int) -> Option<int>
    decreases end - j,
{
    if j < 0 || j >= end || j >= lits.len() {
        None
    } else if lits[j]@.len() > 0 && literal_spec(s, pos, lits[j]@) {
        Some(pos + lits[j]@.len())
    } else {
        lalt_from(lits, s, pos, j + 1, end)
    }
}

/// `LiteralAlt { first, count }`'s step at `pos` of `s` over the
/// program's literals `lits` (`spec::local_item_spec`'s arm): the same in
/// either mode. Opaque, as `local_item_spec` is unfolded wherever an
/// item's kind is cased on.
#[verifier::opaque]
pub(crate) open spec fn lalt_spec<U>(lits: Seq<Vec<U>>, s: Seq<U>, pos: int, first: u32, count: u32) -> Option<int> {
    lalt_from(lits, s, pos, first as int, first as int + count as int)
}

/// The step moves forward, at most to the window's end.
pub(crate) proof fn lemma_lalt_from_moves<U>(lits: Seq<Vec<U>>, s: Seq<U>, pos: int, j: int, end: int)
    ensures
        lalt_from(lits, s, pos, j, end) matches Some(e) ==> 0 <= pos < e <= s.len(),
    decreases end - j,
{
    reveal(literal_spec);
    if !(j < 0 || j >= end || j >= lits.len()) && !(lits[j]@.len() > 0 && literal_spec(s, pos, lits[j]@)) {
        lemma_lalt_from_moves(lits, s, pos, j + 1, end);
    }
}

/// [`lalt_spec`] moves forward, at most to the window's end.
pub(crate) proof fn lemma_lalt_moves<U>(lits: Seq<Vec<U>>, s: Seq<U>, pos: int, first: u32, count: u32)
    ensures
        lalt_spec(lits, s, pos, first, count) matches Some(e) ==> 0 <= pos < e <= s.len(),
{
    reveal(lalt_spec);
    lemma_lalt_from_moves(lits, s, pos, first as int, first as int + count as int);
}

/// The step is local: in the window cut at `f`, it moves as in the
/// window where it ends by `f` or fails ([`super::spec::lemma_literal_local`]
/// at each literal).
pub(crate) proof fn lemma_lalt_from_local<U>(lits: Seq<Vec<U>>, w: Seq<U>, f: int, pos: int, j: int, end: int)
    requires
        0 <= f <= w.len(),
        lalt_from(lits, w, pos, j, end) matches Some(e) ==> e <= f,
    ensures
        lalt_from(lits, w.subrange(0, f), pos, j, end) == lalt_from(lits, w, pos, j, end),
    decreases end - j,
{
    if !(j < 0 || j >= end || j >= lits.len()) {
        super::spec::lemma_literal_local(w, f, pos, lits[j]@);
        if !(lits[j]@.len() > 0 && literal_spec(w, pos, lits[j]@)) {
            lemma_lalt_from_local(lits, w, f, pos, j + 1, end);
        }
    }
}

/// [`lalt_spec`] is local ([`lemma_lalt_from_local`]).
pub(crate) proof fn lemma_lalt_local<U>(lits: Seq<Vec<U>>, w: Seq<U>, f: int, pos: int, first: u32, count: u32)
    requires
        0 <= f <= w.len(),
        lalt_spec(lits, w, pos, first, count) matches Some(e) ==> e <= f,
    ensures
        lalt_spec(lits, w.subrange(0, f), pos, first, count) == lalt_spec(lits, w, pos, first, count),
{
    reveal(lalt_spec);
    lemma_lalt_from_local(lits, w, f, pos, first as int, first as int + count as int);
}

// ---- UTF-8: a scalar's encoding and the character read there ----

/// Encode then decode, two units (vstd's `encode_decode_width_2`).
proof fn lemma_ed2(c: u32)
    by (bit_vector)
    requires
        has_width_2_encoding(c),
    ensures
        is_leading_byte_width_2(leading_byte_width_2(c)),
        is_continuation_byte(last_continuation_byte(c)),
        codepoint_width_2(leading_byte_width_2(c), last_continuation_byte(c)) == c,
{
}

/// Encode then decode, three units.
proof fn lemma_ed3(c: u32)
    by (bit_vector)
    requires
        has_width_3_encoding(c),
    ensures
        is_leading_byte_width_3(leading_byte_width_3(c)),
        is_continuation_byte(second_last_continuation_byte(c)),
        is_continuation_byte(last_continuation_byte(c)),
        codepoint_width_3(leading_byte_width_3(c), second_last_continuation_byte(c), last_continuation_byte(c)) == c,
{
}

/// Encode then decode, four units.
proof fn lemma_ed4(c: u32)
    by (bit_vector)
    requires
        has_width_4_encoding(c),
    ensures
        is_leading_byte_width_4(leading_byte_width_4(c)),
        is_continuation_byte(third_last_continuation_byte(c)),
        is_continuation_byte(second_last_continuation_byte(c)),
        is_continuation_byte(last_continuation_byte(c)),
        codepoint_width_4(
            leading_byte_width_4(c),
            third_last_continuation_byte(c),
            second_last_continuation_byte(c),
            last_continuation_byte(c),
        ) == c,
{
}

/// Decode then encode, two units (vstd's `decode_encode_width_2`).
proof fn lemma_de2(b1: u8, b2: u8)
    by (bit_vector)
    requires
        is_leading_byte_width_2(b1),
        is_continuation_byte(b2),
        not_overlong_encoding(codepoint_width_2(b1, b2), 2),
    ensures
        has_width_2_encoding(codepoint_width_2(b1, b2)),
        leading_byte_width_2(codepoint_width_2(b1, b2)) == b1,
        last_continuation_byte(codepoint_width_2(b1, b2)) == b2,
{
}

/// Decode then encode, three units.
proof fn lemma_de3(b1: u8, b2: u8, b3: u8)
    by (bit_vector)
    requires
        is_leading_byte_width_3(b1),
        is_continuation_byte(b2),
        is_continuation_byte(b3),
        not_overlong_encoding(codepoint_width_3(b1, b2, b3), 3),
        not_surrogate(codepoint_width_3(b1, b2, b3)),
    ensures
        has_width_3_encoding(codepoint_width_3(b1, b2, b3)),
        leading_byte_width_3(codepoint_width_3(b1, b2, b3)) == b1,
        second_last_continuation_byte(codepoint_width_3(b1, b2, b3)) == b2,
        last_continuation_byte(codepoint_width_3(b1, b2, b3)) == b3,
{
}

/// Decode then encode, four units.
proof fn lemma_de4(b1: u8, b2: u8, b3: u8, b4: u8)
    by (bit_vector)
    requires
        is_leading_byte_width_4(b1),
        is_continuation_byte(b2),
        is_continuation_byte(b3),
        is_continuation_byte(b4),
        not_overlong_encoding(codepoint_width_4(b1, b2, b3, b4), 4),
    ensures
        has_width_4_encoding(codepoint_width_4(b1, b2, b3, b4)),
        leading_byte_width_4(codepoint_width_4(b1, b2, b3, b4)) == b1,
        third_last_continuation_byte(codepoint_width_4(b1, b2, b3, b4)) == b2,
        second_last_continuation_byte(codepoint_width_4(b1, b2, b3, b4)) == b3,
        last_continuation_byte(codepoint_width_4(b1, b2, b3, b4)) == b4,
{
}

/// The widths are exclusive.
proof fn lemma_widths(c: u32)
    by (bit_vector)
    ensures
        has_width_1_encoding(c) ==> !has_width_2_encoding(c) && !has_width_3_encoding(c) && !has_width_4_encoding(c),
        has_width_2_encoding(c) ==> !has_width_3_encoding(c) && !has_width_4_encoding(c),
        has_width_3_encoding(c) ==> !has_width_4_encoding(c),
        has_width_1_encoding(c) <==> c < 0x80,
{
}

/// The lead bytes' kinds are exclusive, and a continuation byte leads
/// none.
proof fn lemma_leads(b: u8)
    by (bit_vector)
    ensures
        is_leading_byte_width_1(b) <==> b < 0x80,
        is_leading_byte_width_2(b) ==> !is_leading_byte_width_3(b) && !is_leading_byte_width_4(b) && b >= 0x80,
        is_leading_byte_width_3(b) ==> !is_leading_byte_width_4(b) && b >= 0x80,
        is_leading_byte_width_4(b) ==> b >= 0x80,
        is_continuation_byte(b) ==> b >= 0x80 && !is_leading_byte_width_2(b) && !is_leading_byte_width_3(b)
            && !is_leading_byte_width_4(b),
{
}

/// Where a scalar's encoding is at `pos` of `s`, UTF mode reads that
/// scalar there, over all its units.
pub(crate) proof fn lemma_enc_read(s: Seq<u8>, pos: int, c: u32)
    requires
        is_scalar(c),
        literal_spec(s, pos, encode_scalar(c)),
    ensures
        char_at_spec(s, true, pos) == Some((c, encode_scalar(c).len() as int)),
{
    reveal(literal_spec);
    reveal(char_at_spec);
    let e = encode_scalar(c);
    let n = e.len() as int;
    assert(s.subrange(pos, pos + n) == e);
    lemma_widths(c);
    if has_width_1_encoding(c) {
        assert(s[pos] == e[0]);
        assert(e[0] == (c & 0x7F) as u8);
        assert((c & 0x7F) as u8 == c) by (bit_vector)
            requires
                c < 0x80,
        ;
        assert(s[pos].spec_single());
        assert(s[pos].spec_value() == c);
    } else {
        let r = cg_pcre2_syntax::utf::rest(s, pos);
        assert forall|j: int| 0 <= j < n implies r[j] == #[trigger] e[j] by {
            assert(s.subrange(pos, pos + n)[j] == s[pos + j]);
        }
        if has_width_2_encoding(c) {
            lemma_ed2(c);
            lemma_leads(e[0]);
        } else if has_width_3_encoding(c) {
            lemma_ed3(c);
            lemma_leads(e[0]);
        } else {
            lemma_ed4(c);
            lemma_leads(e[0]);
        }
        assert(!s[pos].spec_single());
        assert(cg_pcre2_syntax::utf::char_at(s, pos));
        assert(u8::spec_char_at(s, pos));
    }
}

/// Where UTF mode reads a scalar at `pos` of `s`, its encoding is there,
/// as many units as it read: a form read without a check is a surrogate.
pub(crate) proof fn lemma_read_enc(s: Seq<u8>, pos: int, c: u32, n: int)
    requires
        char_at_spec(s, true, pos) == Some((c, n)),
        is_scalar(c),
    ensures
        literal_spec(s, pos, encode_scalar(c)),
        n == encode_scalar(c).len(),
{
    reveal(literal_spec);
    reveal(char_at_spec);
    lemma_widths(c);
    if s[pos].spec_single() {
        let u = s[pos];
        assert(c == u as u32);
        assert((c & 0x7F) as u8 == u) by (bit_vector)
            requires
                c == u as u32,
                u < 0x80,
        ;
        assert(s.subrange(pos, pos + 1) =~= encode_scalar(c));
    } else if u8::spec_char_at(s, pos) {
        let r = cg_pcre2_syntax::utf::rest(s, pos);
        lemma_leads(r[0]);
        assert(r[0] == s[pos]);
        let e = encode_scalar(c);
        if is_leading_byte_width_2(r[0]) {
            lemma_de2(r[0], r[1]);
            assert(s.subrange(pos, pos + 2) =~= e);
        } else if is_leading_byte_width_3(r[0]) {
            lemma_de3(r[0], r[1], r[2]);
            assert(s.subrange(pos, pos + 3) =~= e);
        } else {
            lemma_de4(r[0], r[1], r[2], r[3]);
            assert(s.subrange(pos, pos + 4) =~= e);
        }
    } else {
        // The unchecked form is a surrogate, which is no scalar.
        let (b, d) = (s[pos + 1], s[pos + 2]);
        lemma_surrogate8(b, d, c);
    }
}

/// The surrogate form's value is no scalar.
proof fn lemma_surrogate8(b: u8, d: u8, c: u32)
    by (bit_vector)
    requires
        0xa0 <= b <= 0xbf,
        c == 0xd000 | (((b & 0x3f) as u32) << 6) | ((d & 0x3f) as u32),
    ensures
        !is_scalar(c),
{
}

// ---- The bridge ----

/// The members `ms` each a scalar, and `lits[first + j]` the encoding of
/// `ms[j]`.
pub(crate) open spec fn encodes(lits: Seq<Vec<u8>>, first: int, ms: Seq<u32>) -> bool {
    &&& 0 <= first
    &&& first + ms.len() <= lits.len()
    &&& forall|j: int| 0 <= j < ms.len() ==> is_scalar(#[trigger] ms[j])
    &&& forall|j: int| 0 <= j < ms.len() ==> #[trigger] lits[first + j]@ == encode_scalar(ms[j])
}

/// Every literal of `lits[j..end]` that is there at `pos` ends at `e`,
/// and one is there: the step ends at `e`.
proof fn lemma_lalt_found(lits: Seq<Vec<u8>>, s: Seq<u8>, pos: int, j: int, end: int, e: int, w: int)
    requires
        0 <= j <= w < end <= lits.len(),
        lits[w]@.len() > 0 && literal_spec(s, pos, lits[w]@),
        forall|i: int| j <= i < end && lits[i]@.len() > 0 && literal_spec(s, pos, lits[i]@) ==> pos + lits[i]@.len() == e,
    ensures
        lalt_from(lits, s, pos, j, end) == Some(e),
    decreases end - j,
{
    if !(lits[j]@.len() > 0 && literal_spec(s, pos, lits[j]@)) {
        lemma_lalt_found(lits, s, pos, j + 1, end, e, w);
    }
}

/// No literal of `lits[j..end]` is there at `pos`: the step fails.
proof fn lemma_lalt_none(lits: Seq<Vec<u8>>, s: Seq<u8>, pos: int, j: int, end: int)
    requires
        forall|i: int| j <= i < end && 0 <= i < lits.len() ==> !(lits[i]@.len() > 0 && literal_spec(s, pos, lits[i]@)),
    ensures
        lalt_from(lits, s, pos, j, end) is None,
    decreases end - j,
{
    if !(j < 0 || j >= end || j >= lits.len()) {
        lemma_lalt_none(lits, s, pos, j + 1, end);
    }
}

/// The bridge: in UTF mode, an item whose passing characters are the
/// scalars `ms` (`char_ok`) steps as the `LiteralAlt` over their
/// encodings does, on any subject.
pub(crate) proof fn lemma_wide_item(p: Program<u8>, s: Seq<u8>, pos: int, inst: Inst, lits: Seq<Vec<u8>>, first: u32, ms: Seq<u32>)
    requires
        p.utf,
        !(inst is AnyUnit || inst is Any || inst is AnyNotNewline || inst is Literal || inst is LiteralAlt),
        forall|v: u32| char_ok(p, inst, v) <==> #[trigger] ms.contains(v),
        encodes(lits, first as int, ms),
        ms.len() <= u32::MAX,
    ensures
        local_item_spec(p, s, pos, inst) == lalt_spec(lits, s, pos, first, ms.len() as u32),
{
    reveal(lalt_spec);
    let end = first as int + ms.len();
    // Each literal there reads its member.
    assert forall|i: int| first <= i < end && lits[i]@.len() > 0 && literal_spec(s, pos, lits[i]@) implies
        #[trigger] char_at_spec(s, true, pos) == Some((ms[i - first], lits[i]@.len() as int)) by {
        assert(lits[first + (i - first)]@ == encode_scalar(ms[i - first]));
        lemma_enc_read(s, pos, ms[i - first]);
    }
    match char_at_spec(s, true, pos) {
        Some((v, n)) => {
            if ms.contains(v) {
                let w = choose|j: int| 0 <= j < ms.len() && ms[j] == v;
                lemma_read_enc(s, pos, v, n);
                assert(lits[first + w]@ == encode_scalar(ms[w]));
                lemma_widths(v);
                assert(encode_scalar(v).len() > 0);
                assert forall|i: int| first <= i < end && lits[i]@.len() > 0 && literal_spec(s, pos, lits[i]@) implies
                    pos + lits[i]@.len() == pos + n by {
                    assert(char_at_spec(s, true, pos) == Some((ms[i - first], lits[i]@.len() as int)));
                }
                lemma_lalt_found(lits, s, pos, first as int, end, pos + n, first + w);
            } else {
                assert forall|i: int| first <= i < end && 0 <= i < lits.len() implies !(lits[i]@.len() > 0
                    && literal_spec(s, pos, lits[i]@)) by {
                    if lits[i]@.len() > 0 && literal_spec(s, pos, lits[i]@) {
                        assert(char_at_spec(s, true, pos) == Some((ms[i - first], lits[i]@.len() as int)));
                        assert(ms.contains(ms[i - first]));
                    }
                }
                lemma_lalt_none(lits, s, pos, first as int, end);
            }
        },
        None => {
            assert forall|i: int| first <= i < end && 0 <= i < lits.len() implies !(lits[i]@.len() > 0 && literal_spec(
                s,
                pos,
                lits[i]@,
            )) by {
                if lits[i]@.len() > 0 && literal_spec(s, pos, lits[i]@) {
                    assert(char_at_spec(s, true, pos) == Some((ms[i - first], lits[i]@.len() as int)));
                }
            }
            lemma_lalt_none(lits, s, pos, first as int, end);
        },
    }
}

} // verus!
