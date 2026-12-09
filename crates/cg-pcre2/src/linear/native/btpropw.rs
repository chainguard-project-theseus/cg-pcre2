//! BT-propw (#2094): native backtracking code for `Inst::PropWide`, the
//! view-only `\p{..}` that steps as UTF mode's whatever the program's mode
//! (`vm::spec_propw`; verus/theorems/JIT-UTF-propw.md).
//!
//! This first part is the wide test's proof core (slice S2a's trie):
//!
//! - [`gdec`]: what UTF mode reads at a unit at or above 0x80, as byte
//!   ranges ([`lemma_gdec`]): a lead C2..F4, then the units its length
//!   needs, the first in the lead's range (E0: A0..BF, F0: 90..BF, F4:
//!   80..8F, else 80..BF, ED's A0..BF the surrogates `spec_unchecked`
//!   reads), the rest continuation units; the value vstd's
//!   `codepoint_width_n`.
//! - The trie ([`walk`]): from a prefix of a form, the next unit decides
//!   by the class of the longer prefix ([`cls`]): all of its code points
//!   in the set, none, or some (a child). [`lemma_walk`] shows the walk
//!   accepts exactly the forms whose value is in the set; the class's
//!   interval bounds every completion ([`lemma_mono3`], [`lemma_mono4`]).
// The verified builders compare bounds and take their state as
// arguments, as `btemit`'s do.
#![allow(
    clippy::manual_range_contains,
    clippy::vec_init_then_push,
    clippy::too_many_arguments
)]

use vstd::prelude::*;

use super::btvalidate::{b_to_x, bc_x};
use super::check::Cond;
use super::op::{Op, Ops};

#[cfg(verus_keep_ghost)]
use super::btcert::{at_f, bd, cb, fcf, lctx, lemma_at_f_split, lemma_br, lok, ut_out};
#[cfg(verus_keep_ghost)]
use super::btcheck::{Facts, Shape, sub};
#[cfg(verus_keep_ghost)]
use super::btref::{lemma_s_addimm, lemma_s_ldrb};
#[cfg(verus_keep_ghost)]
use super::btrun::{
    lemma_at, lemma_s_b, lemma_s_bc, lemma_s_cmp9, lemma_s_cmpreg, lemma_then, place, regs_ok,
};
#[cfg(verus_keep_ghost)]
use super::btsim::BtLay;
#[cfg(verus_keep_ghost)]
use super::btsim::{BMem, Bm, exec_b};
#[cfg(verus_keep_ghost)]
use super::btsim::{b_to, bc};
#[cfg(verus_keep_ghost)]
use super::btwide::{adv_f, f151f, l15f, lemma_adv_cert, ltf};
#[cfg(verus_keep_ghost)]
use super::btwide::{adv_insns, kept2915, lemma_adv_len, lemma_adv_run};
#[cfg(verus_keep_ghost)]
use super::check::{Insn, m64};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
#[cfg(verus_keep_ghost)]
use crate::vm::exec::CodeUnit;
#[cfg(verus_keep_ghost)]
use crate::vm::spec::char_at_spec;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::{covers, in_range, wf};
#[cfg(verus_keep_ghost)]
use vstd::utf8::{
    codepoint_width_2, codepoint_width_3, codepoint_width_4, is_continuation_byte,
    not_overlong_encoding, not_surrogate,
};

verus! {

// ---- UTF mode's read at a wide unit, as byte ranges ----

/// The units of the form a lead `b0` starts: 2, 3 or 4, else 0.
pub(crate) open spec fn lead_n(b0: u8) -> int {
    if 0xc2 <= b0 <= 0xdf {
        2
    } else if 0xe0 <= b0 <= 0xef {
        3
    } else if 0xf0 <= b0 <= 0xf4 {
        4
    } else {
        0
    }
}

/// The least unit at index `j` (1 to 3) of a form led by `b0`.
pub(crate) open spec fn ulo(b0: u8, j: int) -> u8 {
    if j == 1 && b0 == 0xe0 {
        0xa0
    } else if j == 1 && b0 == 0xf0 {
        0x90
    } else {
        0x80
    }
}

/// The greatest unit at index `j` (1 to 3) of a form led by `b0`.
pub(crate) open spec fn uhi(b0: u8, j: int) -> u8 {
    if j == 1 && b0 == 0xf4 {
        0x8f
    } else {
        0xbf
    }
}

/// The unit at index `j` of the form at `pos` of `s` is in its range.
pub(crate) open spec fn unit_in(s: Seq<u8>, pos: int, j: int) -> bool {
    ulo(s[pos], j) <= s[pos + j] <= uhi(s[pos], j)
}

/// A form of [`lead_n`] units at `pos` of `s`, every unit in its range.
pub(crate) open spec fn gform(s: Seq<u8>, pos: int) -> bool {
    let n = lead_n(s[pos]);
    &&& 0 <= pos
    &&& n >= 2
    &&& pos + n <= s.len()
    &&& unit_in(s, pos, 1)
    &&& n >= 3 ==> unit_in(s, pos, 2)
    &&& n >= 4 ==> unit_in(s, pos, 3)
}

/// The value of the `n` units from `pos` of `s` (2 to 4).
pub(crate) open spec fn gval(s: Seq<u8>, pos: int, n: int) -> u32 {
    if n == 2 {
        codepoint_width_2(s[pos], s[pos + 1])
    } else if n == 3 {
        codepoint_width_3(s[pos], s[pos + 1], s[pos + 2])
    } else {
        codepoint_width_4(s[pos], s[pos + 1], s[pos + 2], s[pos + 3])
    }
}

/// What UTF mode reads at `pos` of `s` where the unit is at or above
/// 0x80 ([`lemma_gdec`]).
pub(crate) open spec fn gdec(s: Seq<u8>, pos: int) -> Option<(u32, int)> {
    if gform(s, pos) {
        Some((gval(s, pos, lead_n(s[pos])), lead_n(s[pos])))
    } else {
        None
    }
}

/// Two units: well-formed exactly from the lead C2.
proof fn lemma_w2(b0: u8, b1: u8)
    by (bit_vector)
    requires
        0xc0 <= b0 <= 0xdf,
        0x80 <= b1 <= 0xbf,
    ensures
        (codepoint_width_2(b0, b1) >= 0x80) == (b0 >= 0xc2),
        codepoint_width_2(b0, b1) <= 0x7ff,
{
}

/// Three units: well-formed exactly in E0's and ED's ranges; ED's
/// surrogate form's value is the surrogate's.
proof fn lemma_w3(b0: u8, b1: u8, b2: u8)
    by (bit_vector)
    requires
        0xe0 <= b0 <= 0xef,
        0x80 <= b1 <= 0xbf,
        0x80 <= b2 <= 0xbf,
    ensures
        (codepoint_width_3(b0, b1, b2) >= 0x800 && !(0xD800 <= codepoint_width_3(b0, b1, b2) <= 0xDFFF)) == ((b0
            == 0xe0 ==> b1 >= 0xa0) && (b0 == 0xed ==> b1 <= 0x9f)),
        b0 == 0xed ==> codepoint_width_3(b0, b1, b2) == (0xd000u32 | (((b1 & 0x3f) as u32) << 6u32) | ((b2
            & 0x3f) as u32)),
{
}

/// Four units: well-formed exactly up to F4, in F0's and F4's ranges.
proof fn lemma_w4(b0: u8, b1: u8, b2: u8, b3: u8)
    by (bit_vector)
    requires
        0xf0 <= b0 <= 0xf7,
        0x80 <= b1 <= 0xbf,
        0x80 <= b2 <= 0xbf,
        0x80 <= b3 <= 0xbf,
    ensures
        (0x10000 <= codepoint_width_4(b0, b1, b2, b3) <= 0x10ffff) == (b0 <= 0xf4 && (b0 == 0xf0 ==> b1 >= 0x90)
            && (b0 == 0xf4 ==> b1 <= 0x8f)),
{
}

/// UTF mode's read at a unit at or above 0x80 is [`gdec`]: the
/// well-formed character there, or `spec_unchecked`'s surrogate form, as
/// byte ranges.
pub(crate) proof fn lemma_gdec(s: Seq<u8>, pos: int)
    requires
        0 <= pos < s.len(),
        s[pos] >= 0x80,
    ensures
        char_at_spec(s, true, pos) == gdec(s, pos),
{
    reveal(char_at_spec);
    let r = cg_pcre2_syntax::utf::rest(s, pos);
    let len = s.len() - pos;
    assert(r.len() == len);
    assert(r[0] == s[pos]);
    if len >= 2 {
        assert(r[1] == s[pos + 1]);
    }
    if len >= 3 {
        assert(r[2] == s[pos + 2]);
    }
    if len >= 4 {
        assert(r[3] == s[pos + 3]);
    }
    let b0 = s[pos];
    assert(!b0.spec_single());
    let ok = cg_pcre2_syntax::utf::char_at(s, pos);
    assert(ok == vstd::utf8::valid_first_scalar(r));
    let un = <u8 as CodeUnit>::spec_unchecked(s, pos);
    if 0xc0 <= b0 <= 0xdf {
        assert(un is None);
        if len >= 2 && is_continuation_byte(s[pos + 1]) {
            lemma_w2(b0, s[pos + 1]);
            assert(vstd::utf8::decode_first_codepoint(r) == codepoint_width_2(b0, s[pos + 1]));
            assert(vstd::utf8::length_of_first_codepoint(r) == 2);
            assert(not_surrogate(codepoint_width_2(b0, s[pos + 1])));
            assert(not_overlong_encoding(codepoint_width_2(b0, s[pos + 1]), 2) == (b0 >= 0xc2));
            assert(ok == (b0 >= 0xc2));
            if ok {
                assert(<u8 as CodeUnit>::spec_step(s, pos) == pos + 2);
            }
        } else {
            assert(!ok);
        }
        assert(char_at_spec(s, true, pos) == gdec(s, pos));
    } else if 0xe0 <= b0 <= 0xef {
        if len >= 3 && is_continuation_byte(s[pos + 1]) && is_continuation_byte(s[pos + 2]) {
            lemma_w3(b0, s[pos + 1], s[pos + 2]);
            assert(vstd::utf8::decode_first_codepoint(r) == codepoint_width_3(b0, s[pos + 1], s[pos + 2]));
            assert(ok == ((b0 == 0xe0 ==> s[pos + 1] >= 0xa0) && (b0 == 0xed ==> s[pos + 1] <= 0x9f)));
            if ok {
                assert(<u8 as CodeUnit>::spec_step(s, pos) == pos + 3);
            } else if b0 == 0xed {
                assert(un == Some((cg_pcre2_syntax::utf::surrogate_value8(s, pos), 3int)));
            } else {
                assert(un is None);
            }
        } else {
            assert(!ok);
            assert(un is None);
        }
        assert(char_at_spec(s, true, pos) == gdec(s, pos));
    } else if 0xf0 <= b0 <= 0xf7 {
        assert(un is None);
        if len >= 4 && is_continuation_byte(s[pos + 1]) && is_continuation_byte(s[pos + 2]) && is_continuation_byte(
            s[pos + 3],
        ) {
            lemma_w4(b0, s[pos + 1], s[pos + 2], s[pos + 3]);
            assert(vstd::utf8::decode_first_codepoint(r) == codepoint_width_4(
                b0,
                s[pos + 1],
                s[pos + 2],
                s[pos + 3],
            ));
            if ok {
                assert(<u8 as CodeUnit>::spec_step(s, pos) == pos + 4);
            }
        } else {
            assert(!ok);
        }
        assert(char_at_spec(s, true, pos) == gdec(s, pos));
    } else {
        assert(!ok);
        assert(un is None);
        assert(char_at_spec(s, true, pos) == gdec(s, pos));
    }
}

// ---- The trie: a prefix's class, and the walk ----

/// The least unit a node for the prefix `p` takes next: a lead C2 at the
/// root, else the unit's range ([`ulo`]).
pub(crate) open spec fn nlo(p: Seq<u8>) -> u8 {
    if p.len() == 0 {
        0xc2
    } else {
        ulo(p[0], p.len() as int)
    }
}

/// The greatest unit a node for the prefix `p` takes next.
pub(crate) open spec fn nhi(p: Seq<u8>) -> u8 {
    if p.len() == 0 {
        0xf4
    } else {
        uhi(p[0], p.len() as int)
    }
}

/// The unit at index `i` of the prefix `q` completed with the least
/// (greatest, with `hi`) units of its form.
pub(crate) open spec fn padu(q: Seq<u8>, i: int, hi: bool) -> u8 {
    if i < q.len() {
        q[i]
    } else if hi {
        uhi(q[0], i)
    } else {
        ulo(q[0], i)
    }
}

/// The value of the prefix `q` completed with the least (greatest)
/// units: the least (greatest) code point of a form it starts.
pub(crate) open spec fn pv(q: Seq<u8>, hi: bool) -> u32 {
    let n = lead_n(q[0]);
    if n == 2 {
        codepoint_width_2(padu(q, 0, hi), padu(q, 1, hi))
    } else if n == 3 {
        codepoint_width_3(padu(q, 0, hi), padu(q, 1, hi), padu(q, 2, hi))
    } else {
        codepoint_width_4(padu(q, 0, hi), padu(q, 1, hi), padu(q, 2, hi), padu(q, 3, hi))
    }
}

/// A lead whose second unit's range is not every continuation unit.
pub(crate) open spec fn special(b0: u8) -> bool {
    b0 == 0xe0 || b0 == 0xf0 || b0 == 0xf4
}

/// No code point from `lo` to `hi` is in `set`.
pub(crate) open spec fn none_in(set: spec_fn(u32) -> bool, lo: u32, hi: u32) -> bool {
    forall|c: u32| lo <= c <= hi ==> !#[trigger] set(c)
}

/// Every code point from `lo` to `hi` is in `set`.
pub(crate) open spec fn all_in(set: spec_fn(u32) -> bool, lo: u32, hi: u32) -> bool {
    forall|c: u32| lo <= c <= hi ==> #[trigger] set(c)
}

/// The class of the prefix `q` of a form: 0 where no form it starts has
/// its value in `set`, 1 where every one has (and the rest of the form
/// is continuation units: not a special lead alone), else 2 (a child).
pub(crate) open spec fn cls(set: spec_fn(u32) -> bool, q: Seq<u8>) -> int {
    if none_in(set, pv(q, false), pv(q, true)) {
        0
    } else if all_in(set, pv(q, false), pv(q, true)) && !(q.len() == 1 && special(q[0])) {
        1
    } else {
        2
    }
}

/// The units from index `d` to `n` of the form at `pos` of `s` are there
/// and continuation units.
pub(crate) open spec fn tail_ok(s: Seq<u8>, pos: int, d: int, n: int) -> bool {
    &&& pos + n <= s.len()
    &&& forall|i: int| d <= i < n ==> is_continuation_byte(#[trigger] s[pos + i])
}

/// The trie's walk from the node at depth `j` (the prefix `s[pos..pos +
/// j]`): the form's length where it accepts, else nothing.
pub(crate) open spec fn walk(set: spec_fn(u32) -> bool, s: Seq<u8>, pos: int, j: int) -> Option<int>
    decreases 4 - j,
{
    if j < 0 || j > 3 || pos < 0 || pos + j >= s.len() {
        None
    } else {
        let p = s.subrange(pos, pos + j);
        let b = s[pos + j];
        if b < nlo(p) || b > nhi(p) {
            None
        } else {
            let q = s.subrange(pos, pos + j + 1);
            let c = cls(set, q);
            if c == 0 {
                None
            } else if c == 1 {
                if tail_ok(s, pos, j + 1, lead_n(s[pos])) {
                    Some(lead_n(s[pos]))
                } else {
                    None
                }
            } else {
                walk(set, s, pos, j + 1)
            }
        }
    }
}

/// Two units: the value grows with the continuation unit.
proof fn lemma_mono2(a0: u8, a1: u8, b1: u8)
    by (bit_vector)
    requires
        0xc0 <= a0 <= 0xdf,
        0x80 <= a1 <= b1 <= 0xbf,
    ensures
        codepoint_width_2(a0, a1) <= codepoint_width_2(a0, b1),
{
}

/// Three units: the value grows with each unit.
proof fn lemma_mono3(a0: u8, a1: u8, a2: u8, b1: u8, b2: u8)
    by (bit_vector)
    requires
        0xe0 <= a0 <= 0xef,
        0x80 <= a1 <= b1 <= 0xbf,
        0x80 <= a2 <= b2 <= 0xbf,
    ensures
        codepoint_width_3(a0, a1, a2) <= codepoint_width_3(a0, b1, b2),
{
}

/// Four units: the value grows with each unit.
proof fn lemma_mono4(a0: u8, a1: u8, a2: u8, a3: u8, b1: u8, b2: u8, b3: u8)
    by (bit_vector)
    requires
        0xf0 <= a0 <= 0xf4,
        0x80 <= a1 <= b1 <= 0xbf,
        0x80 <= a2 <= b2 <= 0xbf,
        0x80 <= a3 <= b3 <= 0xbf,
    ensures
        codepoint_width_4(a0, a1, a2, a3) <= codepoint_width_4(a0, b1, b2, b3),
{
}

/// The units of the form at `pos` of `s` before index `j` are in their
/// ranges.
pub(crate) open spec fn pre_ok(s: Seq<u8>, pos: int, j: int) -> bool {
    &&& j >= 1 ==> lead_n(s[pos]) >= 2 && j <= lead_n(s[pos])
    &&& j >= 2 ==> unit_in(s, pos, 1)
    &&& j >= 3 ==> unit_in(s, pos, 2)
    &&& j >= 4 ==> unit_in(s, pos, 3)
}

/// The per-length-class lemma: a form's value lies between its prefix's
/// least and greatest completions ([`pv`]).
pub(crate) proof fn lemma_pv(s: Seq<u8>, pos: int, m: int)
    requires
        1 <= m,
        gform(s, pos),
        m <= lead_n(s[pos]),
    ensures
        pv(s.subrange(pos, pos + m), false) <= gval(s, pos, lead_n(s[pos])) <= pv(s.subrange(pos, pos + m), true),
{
    let q = s.subrange(pos, pos + m);
    let n = lead_n(s[pos]);
    assert(q[0] == s[pos]);
    assert forall|i: int| 0 <= i < n implies padu(q, i, false) <= s[pos + i] <= padu(q, i, true) && (i < m
        ==> padu(q, i, false) == s[pos + i]) by {
        if i < m {
            assert(q[i] == s[pos + i]);
        } else {
            assert(unit_in(s, pos, i));
        }
    }
    assert(padu(q, 0, false) == s[pos] && padu(q, 0, true) == s[pos]);
    if n == 2 {
        lemma_mono2(s[pos], padu(q, 1, false), s[pos + 1]);
        lemma_mono2(s[pos], s[pos + 1], padu(q, 1, true));
    } else if n == 3 {
        lemma_mono3(s[pos], padu(q, 1, false), padu(q, 2, false), s[pos + 1], s[pos + 2]);
        lemma_mono3(s[pos], s[pos + 1], s[pos + 2], padu(q, 1, true), padu(q, 2, true));
    } else {
        lemma_mono4(s[pos], padu(q, 1, false), padu(q, 2, false), padu(q, 3, false), s[pos + 1], s[pos + 2], s[pos + 3]);
        lemma_mono4(s[pos], s[pos + 1], s[pos + 2], s[pos + 3], padu(q, 1, true), padu(q, 2, true), padu(q, 3, true));
    }
}

/// The walk from depth `j` accepts exactly the forms whose value is in
/// `set`, with their length.
pub(crate) proof fn lemma_walk(set: spec_fn(u32) -> bool, s: Seq<u8>, pos: int, j: int)
    requires
        0 <= pos < s.len(),
        0 <= j <= 3,
        pos + j <= s.len(),
        pre_ok(s, pos, j),
        j >= 1 ==> j < lead_n(s[pos]),
    ensures
        walk(set, s, pos, j) == (if gform(s, pos) && set(gval(s, pos, lead_n(s[pos]))) {
            Some(lead_n(s[pos]))
        } else {
            None
        }),
    decreases 4 - j,
{
    let n = lead_n(s[pos]);
    if pos + j >= s.len() {
        assert(!gform(s, pos));
        return;
    }
    let p = s.subrange(pos, pos + j);
    let b = s[pos + j];
    if j >= 1 {
        assert(p[0] == s[pos]);
    }
    if b < nlo(p) || b > nhi(p) {
        assert(!gform(s, pos));
        return;
    }
    let q = s.subrange(pos, pos + j + 1);
    assert(q[0] == s[pos]);
    assert(n >= 2 && j + 1 <= n);
    assert(pre_ok(s, pos, j + 1));
    if gform(s, pos) {
        lemma_pv(s, pos, j + 1);
    }
    let c = cls(set, q);
    if j + 1 == n {
        // A whole form: one code point.
        assert forall|i: int| 0 <= i < n implies padu(q, i, false) == padu(q, i, true) by {
            assert(i < q.len());
        }
        assert(pv(q, false) == pv(q, true));
        assert(gform(s, pos));
        assert(c != 2) by {
            let v = pv(q, false);
            if !set(v) {
                assert(none_in(set, pv(q, false), pv(q, true))) by {
                    assert forall|x: u32| pv(q, false) <= x <= pv(q, true) implies !#[trigger] set(x) by {
                        assert(x == v);
                    }
                }
            } else {
                assert(all_in(set, pv(q, false), pv(q, true))) by {
                    assert forall|x: u32| pv(q, false) <= x <= pv(q, true) implies #[trigger] set(x) by {
                        assert(x == v);
                    }
                }
                assert(!(q.len() == 1 && special(q[0])));
            }
        }
    }
    if c == 0 {
        return;
    } else if c == 1 {
        assert(tail_ok(s, pos, j + 1, n) == gform(s, pos)) by {
            if tail_ok(s, pos, j + 1, n) {
                assert forall|i: int| j + 1 <= i < n implies unit_in(s, pos, i) by {
                    assert(is_continuation_byte(s[pos + i]));
                }
            }
            if gform(s, pos) {
                assert forall|i: int| j + 1 <= i < n implies is_continuation_byte(#[trigger] s[pos + i]) by {
                    assert(unit_in(s, pos, i));
                }
            }
        }
        return;
    } else {
        lemma_walk(set, s, pos, j + 1);
    }
}

// ---- The trie's code ----

/// The units of the form that the prefix `p`, then `b`, starts.
pub(crate) open spec fn qn(p: Seq<u8>, b: int) -> int {
    if p.len() == 0 {
        lead_n(b as u8)
    } else {
        lead_n(p[0])
    }
}

/// The unit `b` after the prefix `p` leads to a child node.
pub(crate) open spec fn mix(set: spec_fn(u32) -> bool, p: Seq<u8>, b: int) -> bool {
    p.len() < 3 && cls(set, p.push(b as u8)) == 2
}

/// The unit `b + 1` after `p` goes where `b` goes: one compare serves both.
pub(crate) open spec fn runs_on(set: spec_fn(u32) -> bool, p: Seq<u8>, b: int) -> bool {
    &&& b + 1 <= nhi(p)
    &&& !mix(set, p, b)
    &&& !mix(set, p, b + 1)
    &&& cls(set, p.push((b + 1) as u8)) == cls(set, p.push(b as u8))
    &&& qn(p, b + 1) == qn(p, b)
}

/// The first word of the tails of forms of `n` units: 15 words for two
/// units, 26 for three, 37 for four.
pub(crate) open spec fn tail_base(n: int) -> int {
    if n == 2 {
        0
    } else if n == 3 {
        15
    } else {
        41
    }
}

/// The tails' words.
pub(crate) open spec fn tails_len() -> int {
    78
}

/// The tail that checks the units `d..n` of a form of `n` units, then
/// moves past it, the tails at `tb`.
pub(crate) open spec fn tail_at(tb: int, n: int, d: int) -> int {
    tb + tail_base(n) + 8 * (d - 1)
}

/// Where a unit `b` after `p` of no child goes: to its tail where its
/// class is 1, else to `back`.
pub(crate) open spec fn run_to(set: spec_fn(u32) -> bool, p: Seq<u8>, b: int, tb: int, back: int) -> int {
    if cls(set, p.push(b as u8)) == 1 {
        tail_at(tb, qn(p, b), p.len() as int + 1)
    } else {
        back
    }
}

/// A node's head at `a` at depth `j`: the cursor at the unit, to `back`
/// past the window, the unit.
pub(crate) open spec fn hdr(a: int, j: int, back: int) -> Seq<Insn> {
    seq![
        Insn::AddImm { d: 15, n: 2, imm: j as u32 },
        Insn::CmpReg { n: 15, m: 1 },
        bc(a + 2, Cond::Hs, back),
        Insn::LdrbSubject { t: 9, m: 15 },
    ]
}

/// The node for the prefix `p` at `a` (the root, `p` empty, has the lead
/// in w9 already): below its least unit to `back`, then [`ivs`].
pub(crate) open spec fn ncode(set: spec_fn(u32) -> bool, p: Seq<u8>, a: int, tb: int, back: int) -> Seq<Insn>
    decreases 4 - p.len(), 0x101int,
{
    if p.len() > 3 {
        Seq::empty()
    } else {
        let h = if p.len() == 0 {
            Seq::empty()
        } else {
            hdr(a, p.len() as int, back)
        };
        let a1 = a + h.len();
        h + seq![Insn::CmpImm { n: 9, imm: nlo(p) as u32 }, bc(a1 + 1, Cond::Lo, back)] + ivs(
            set,
            p,
            nlo(p) as int,
            a1 + 2,
            tb,
            back,
        )
    }
}

/// The node's compares from the unit `b` at `a`, w9 at least `b`: a
/// child's unit `b` selects the child inlined after its compare; a run's
/// last unit goes to the run's target ([`run_to`]); past the greatest
/// unit, to `back`.
pub(crate) open spec fn ivs(set: spec_fn(u32) -> bool, p: Seq<u8>, b: int, a: int, tb: int, back: int) -> Seq<Insn>
    decreases 4 - p.len(), 0x100 - b,
{
    if p.len() > 3 || b < 0 || b > nhi(p) {
        seq![b_to(a, back)]
    } else if mix(set, p, b) {
        let ch = ncode(set, p.push(b as u8), a + 2, tb, back);
        seq![Insn::CmpImm { n: 9, imm: b as u32 }, bc(a + 1, Cond::Hi, a + 2 + ch.len())] + ch + ivs(
            set,
            p,
            b + 1,
            a + 2 + ch.len(),
            tb,
            back,
        )
    } else if runs_on(set, p, b) {
        ivs(set, p, b + 1, a, tb, back)
    } else {
        seq![Insn::CmpImm { n: 9, imm: b as u32 }, bc(a + 1, Cond::Ls, run_to(set, p, b, tb, back))] + ivs(
            set,
            p,
            b + 1,
            a + 2,
            tb,
            back,
        )
    }
}

// ---- The builder ----

/// `set` is the code points `v` covers, or with `neg` those it does not.
pub(crate) open spec fn exact(set: spec_fn(u32) -> bool, v: Seq<(u32, u32)>, neg: bool) -> bool {
    forall|c: u32| c <= 0x10ffff ==> #[trigger] set(c) == (covers(v, c as int) != neg)
}

/// A prefix of a form, every unit in its range.
pub(crate) open spec fn qok(q: Seq<u8>) -> bool {
    &&& 1 <= q.len() <= lead_n(q[0])
    &&& forall|i: int| 1 <= i < q.len() ==> ulo(q[0], i) <= #[trigger] q[i] <= uhi(q[0], i)
}

/// A node's prefix: empty (the root), or a prefix shorter than its form.
pub(crate) open spec fn pok(p: Seq<u8>) -> bool {
    p.len() == 0 || (qok(p) && p.len() < lead_n(p[0]))
}

/// The greatest values of each length.
proof fn lemma_max(a0: u8, a1: u8, a2: u8, a3: u8)
    by (bit_vector)
    requires
        0x80 <= a1 <= 0xbf,
        0x80 <= a2 <= 0xbf,
        0x80 <= a3 <= 0xbf,
    ensures
        0xc0 <= a0 <= 0xdf ==> codepoint_width_2(a0, a1) <= 0x7ff,
        0xe0 <= a0 <= 0xef ==> codepoint_width_3(a0, a1, a2) <= 0xffff,
        (0xf0 <= a0 <= 0xf4 && (a0 == 0xf4 ==> a1 <= 0x8f)) ==> codepoint_width_4(a0, a1, a2, a3) <= 0x10ffff,
{
}

/// A prefix's least completion is at most its greatest, a code point.
proof fn lemma_pv_bounds(q: Seq<u8>)
    requires
        qok(q),
    ensures
        pv(q, false) <= pv(q, true) <= 0x10ffff,
{
    let n = lead_n(q[0]);
    assert forall|i: int| 1 <= i < 4 implies ulo(q[0], i) <= #[trigger] padu(q, i, false) <= padu(q, i, true)
        <= uhi(q[0], i) by {
        if i < q.len() {
            assert(ulo(q[0], i) <= q[i] <= uhi(q[0], i));
        }
    }
    let (l1, l2, l3) = (padu(q, 1, false), padu(q, 2, false), padu(q, 3, false));
    let (h1, h2, h3) = (padu(q, 1, true), padu(q, 2, true), padu(q, 3, true));
    assert(padu(q, 0, false) == q[0] && padu(q, 0, true) == q[0]);
    lemma_max(q[0], h1, h2, h3);
    if n == 2 {
        lemma_mono2(q[0], l1, h1);
    } else if n == 3 {
        lemma_mono3(q[0], l1, l2, h1, h2);
    } else {
        lemma_mono4(q[0], l1, l2, l3, h1, h2, h3);
    }
}

/// A whole form's class is 0 or 1: its one code point is in `set` or not.
proof fn lemma_cls_whole(set: spec_fn(u32) -> bool, q: Seq<u8>)
    requires
        qok(q),
        q.len() == lead_n(q[0]),
    ensures
        cls(set, q) != 2,
{
    assert forall|i: int| 0 <= i < q.len() implies padu(q, i, false) == padu(q, i, true) by {}
    let v = pv(q, false);
    assert(pv(q, false) == pv(q, true));
    if !set(v) {
        assert forall|x: u32| pv(q, false) <= x <= pv(q, true) implies !#[trigger] set(x) by {
            assert(x == v);
        }
    } else {
        assert forall|x: u32| pv(q, false) <= x <= pv(q, true) implies #[trigger] set(x) by {
            assert(x == v);
        }
    }
}

/// Every code point from `lo` to `hi` covered by normalized ranges is
/// covered by one range.
proof fn lemma_one_range(v: Seq<(u32, u32)>, lo: int, hi: int)
    requires
        wf(v),
        lo <= hi,
        forall|c: int| lo <= c <= hi ==> #[trigger] covers(v, c),
    ensures
        exists|k: int| 0 <= k < v.len() && v[k].0 <= lo && hi <= v[k].1,
{
    assert(covers(v, lo));
    let k = choose|k: int| 0 <= k < v.len() && #[trigger] in_range(v[k], lo);
    if v[k].1 < hi {
        let c = v[k].1 + 1;
        assert(covers(v, c));
        let k2 = choose|k2: int| 0 <= k2 < v.len() && #[trigger] in_range(v[k2], c);
        if k2 < k {
            assert(v[k2].1 + 1 < v[k].0);
        } else if k < k2 {
            assert(v[k].1 + 1 < v[k2].0);
        }
        assert(false);
    }
}

/// Whether ranges `v` overlap `lo..=hi`, and whether one holds it all:
/// some code point there covered, and every one.
fn span_x(v: &[(u32, u32)], lo: u32, hi: u32) -> (r: (bool, bool))
    requires
        wf(v@),
        lo <= hi,
    ensures
        r.0 == !(forall|c: int| lo <= c <= hi ==> !#[trigger] covers(v@, c)),
        r.1 == (forall|c: int| lo <= c <= hi ==> #[trigger] covers(v@, c)),
{
    // The first range that ends at or past `lo`, by bisection: every one
    // before it ends below `lo`, every one after it starts past its end.
    let mut a: usize = 0;
    let mut b: usize = v.len();
    while a < b
        invariant
            a <= b <= v.len(),
            wf(v@),
            forall|k: int| 0 <= k < a ==> (#[trigger] v@[k]).1 < lo,
            forall|k: int| b <= k < v.len() ==> (#[trigger] v@[k]).1 >= lo,
        decreases b - a,
    {
        let m = a + (b - a) / 2;
        if v[m].1 < lo {
            proof {
                assert forall|k: int| 0 <= k < m + 1 implies (#[trigger] v@[k]).1 < lo by {
                    if k < m {
                        assert(v@[k].1 + 1 < v@[m as int].0);
                    }
                }
            }
            a = m + 1;
        } else {
            proof {
                assert forall|k: int| m <= k < v.len() implies (#[trigger] v@[k]).1 >= lo by {
                    if m < k {
                        assert(v@[m as int].1 + 1 < v@[k].0);
                    }
                }
            }
            b = m;
        }
    }
    let i = a;
    let some = i < v.len() && v[i].0 <= hi;
    let all = i < v.len() && v[i].0 <= lo && hi <= v[i].1;
    proof {
        assert(some == (exists|k: int| 0 <= k < v@.len() && #[trigger] v@[k].0 <= hi && lo <= v@[k].1)) by {
            if !some {
                assert forall|k: int| 0 <= k < v@.len() implies !(#[trigger] v@[k].0 <= hi && lo <= v@[k].1) by {
                    if k > i {
                        assert(v@[i as int].1 + 1 < v@[k].0);
                        assert(v@[i as int].0 <= v@[i as int].1);
                    }
                }
            } else {
                assert(v@[i as int].0 <= hi && lo <= v@[i as int].1);
            }
        }
        assert(all == (exists|k: int| 0 <= k < v@.len() && #[trigger] v@[k].0 <= lo && hi <= v@[k].1)) by {
            if !all {
                assert forall|k: int| 0 <= k < v@.len() implies !(#[trigger] v@[k].0 <= lo && hi <= v@[k].1) by {
                    if k > i {
                        assert(v@[i as int].1 + 1 < v@[k].0);
                    }
                }
            } else {
                assert(v@[i as int].0 <= lo && hi <= v@[i as int].1);
            }
        }
    }
    proof {
        if some {
            let k = choose|k: int| 0 <= k < v@.len() && #[trigger] v@[k].0 <= hi && lo <= v@[k].1;
            let c: int = if v@[k].0 <= lo {
                lo as int
            } else {
                v@[k].0 as int
            };
            assert(in_range(v@[k], c));
            assert(covers(v@, c));
        } else {
            assert forall|c: int| lo <= c <= hi implies !#[trigger] covers(v@, c) by {
                if covers(v@, c) {
                    let k = choose|k: int| 0 <= k < v@.len() && #[trigger] in_range(v@[k], c);
                    assert(v@[k].0 <= hi && lo <= v@[k].1);
                }
            }
        }
        if all {
            let k = choose|k: int| 0 <= k < v@.len() && #[trigger] v@[k].0 <= lo && hi <= v@[k].1;
            assert forall|c: int| lo <= c <= hi implies #[trigger] covers(v@, c) by {
                assert(in_range(v@[k], c));
            }
        } else if forall|c: int| lo <= c <= hi ==> #[trigger] covers(v@, c) {
            lemma_one_range(v@, lo as int, hi as int);
            let k = choose|k: int| 0 <= k < v@.len() && v@[k].0 <= lo && hi <= v@[k].1;
            assert(v@[k].0 <= lo && hi <= v@[k].1);
        }
    }
    (some, all)
}

/// [`lead_n`], computed.
fn lead_n_x(b0: u8) -> (r: u8)
    ensures
        r as int == lead_n(b0),
{
    if 0xc2 <= b0 && b0 <= 0xdf {
        2
    } else if 0xe0 <= b0 && b0 <= 0xef {
        3
    } else if 0xf0 <= b0 && b0 <= 0xf4 {
        4
    } else {
        0
    }
}

/// [`padu`], computed.
fn padu_x(q: &Vec<u8>, i: usize, hi: bool) -> (r: u8)
    requires
        q@.len() >= 1,
    ensures
        r == padu(q@, i as int, hi),
{
    if i < q.len() {
        q[i]
    } else if hi {
        if i == 1 && q[0] == 0xf4 {
            0x8f
        } else {
            0xbf
        }
    } else if i == 1 && q[0] == 0xe0 {
        0xa0
    } else if i == 1 && q[0] == 0xf0 {
        0x90
    } else {
        0x80
    }
}

/// [`pv`], computed.
fn pv_x(q: &Vec<u8>, hi: bool) -> (r: u32)
    requires
        q@.len() >= 1,
    ensures
        r == pv(q@, hi),
{
    let n = lead_n_x(q[0]);
    let b0 = padu_x(q, 0, hi);
    let b1 = padu_x(q, 1, hi);
    if n == 2 {
        (((b0 & 0x1f) as u32) << 6u32) | ((b1 & 0x3f) as u32)
    } else {
        let b2 = padu_x(q, 2, hi);
        if n == 3 {
            (((b0 & 0x0f) as u32) << 12u32) | (((b1 & 0x3f) as u32) << 6u32) | ((b2 & 0x3f) as u32)
        } else {
            let b3 = padu_x(q, 3, hi);
            (((b0 & 0x07) as u32) << 18u32) | (((b1 & 0x3f) as u32) << 12u32) | (((b2 & 0x3f) as u32) << 6u32) | ((b3
                & 0x3f) as u32)
        }
    }
}

/// [`cls`], computed from the normalized ranges `v` that `set` is
/// ([`exact`]).
fn cls_x(v: &[(u32, u32)], neg: bool, q: &Vec<u8>, Ghost(set): Ghost<spec_fn(u32) -> bool>) -> (r: u8)
    requires
        qok(q@),
        wf(v@),
        exact(set, v@, neg),
    ensures
        r as int == cls(set, q@),
{
    let lo = pv_x(q, false);
    let hi = pv_x(q, true);
    proof {
        lemma_pv_bounds(q@);
    }
    let (some, all) = span_x(v, lo, hi);
    let none = if neg {
        all
    } else {
        !some
    };
    let every = if neg {
        !some
    } else {
        all
    };
    proof {
        assert(none == none_in(set, lo, hi)) by {
            if none {
                assert forall|c: u32| lo <= c <= hi implies !#[trigger] set(c) by {
                    assert(covers(v@, c as int) == neg);
                }
            } else {
                if neg {
                    let c = choose|c: int| lo <= c <= hi && !#[trigger] covers(v@, c);
                    assert(set(c as u32));
                } else {
                    let c = choose|c: int| lo <= c <= hi && #[trigger] covers(v@, c);
                    assert(set(c as u32));
                }
            }
        }
        assert(every == all_in(set, lo, hi)) by {
            if every {
                assert forall|c: u32| lo <= c <= hi implies #[trigger] set(c) by {
                    assert(covers(v@, c as int) != neg);
                }
            } else {
                if neg {
                    let c = choose|c: int| lo <= c <= hi && #[trigger] covers(v@, c);
                    assert(!set(c as u32));
                } else {
                    let c = choose|c: int| lo <= c <= hi && !#[trigger] covers(v@, c);
                    assert(!set(c as u32));
                }
            }
        }
    }
    if none {
        0
    } else if every && !(q.len() == 1 && (q[0] == 0xe0 || q[0] == 0xf0 || q[0] == 0xf4)) {
        1
    } else {
        2
    }
}

/// The class of the unit `b` after the prefix `p`.
fn cls_at(v: &[(u32, u32)], neg: bool, p: &mut Vec<u8>, b: u8, Ghost(set): Ghost<spec_fn(u32) -> bool>) -> (r: u8)
    requires
        pok(old(p)@),
        old(p)@.len() <= 3,
        nlo(old(p)@) <= b <= nhi(old(p)@),
        wf(v@),
        exact(set, v@, neg),
    ensures
        r as int == cls(set, old(p)@.push(b)),
        final(p)@ == old(p)@,
        qok(old(p)@.push(b)),
{
    let ghost p0 = p@;
    p.push(b);
    proof {
        let q = p@;
        assert(q[0] == if p0.len() == 0 { b } else { p0[0] });
        assert forall|i: int| 1 <= i < q.len() implies ulo(q[0], i) <= #[trigger] q[i] <= uhi(q[0], i) by {
            if i < p0.len() {
                assert(q[i] == p0[i]);
            }
        }
    }
    let r = cls_x(v, neg, p, Ghost(set));
    p.pop();
    assert(p@ =~= p0);
    r
}

/// [`tail_base`], computed.
fn tail_base_x(n: u8) -> (r: usize)
    ensures
        r as int == tail_base(n as int),
{
    if n == 2 {
        0
    } else if n == 3 {
        15
    } else {
        41
    }
}

/// [`ncode`] for a prefix of at most three units, one level unfolded:
/// the header, the compare with the least unit, then [`ivs`].
proof fn lemma_ncode_head(set: spec_fn(u32) -> bool, p: Seq<u8>, a: int, tb: int, back: int)
    requires
        p.len() <= 3,
    ensures
        ({
            let h = if p.len() == 0 {
                Seq::<Insn>::empty()
            } else {
                hdr(a, p.len() as int, back)
            };
            ncode(set, p, a, tb, back) == h + seq![
                Insn::CmpImm { n: 9, imm: nlo(p) as u32 },
                bc(a + h.len() + 1, Cond::Lo, back),
            ] + ivs(set, p, nlo(p) as int, a + h.len() + 2, tb, back)
        }),
{
}

/// Appends the node for the prefix `p` at `a` ([`ncode`]) to `out`, the
/// tails at `tb`, from the normalized ranges `v` that `set` is.
#[verifier::spinoff_prover]
fn node_b(
    out: &mut Ops,
    v: &[(u32, u32)],
    neg: bool,
    p: &mut Vec<u8>,
    a: usize,
    tb: usize,
    back: usize,
    Ghost(set): Ghost<spec_fn(u32) -> bool>,
)
    requires
        old(out).body(),
        pok(old(p)@),
        old(p)@.len() <= 3,
        wf(v@),
        exact(set, v@, neg),
        a + ncode(set, old(p)@, a as int, tb as int, back as int).len() < 0x4000_0000,
        tb + 78 < 0x4000_0000,
        back < 0x4000_0000,
    ensures
        final(out).body(),
        final(out)@ == old(out)@ + ncode(set, old(p)@, a as int, tb as int, back as int),
        final(p)@ == old(p)@,
    decreases 4 - old(p)@.len(), 1int,
{
    let ghost p0 = p@;
    let ghost o0 = out@;
    let ghost want = o0 + ncode(set, p0, a as int, tb as int, back as int);
    let j = p.len();
    let mut at: usize = a;
    if j > 0 {
        out.push(Op::AddImm { d: 15, n: 2, imm: j as u32 });
        out.push(Op::CmpReg { n: 15, m: 1 });
        out.push(bc_x(a + 2, Cond::Hs, back));
        out.push(Op::LoadUnit { t: 9, m: 15 });
        at = a + 4;
    }
    let lo: u32 = if j == 0 {
        0xc2
    } else if j == 1 && p[0] == 0xe0 {
        0xa0
    } else if j == 1 && p[0] == 0xf0 {
        0x90
    } else {
        0x80
    };
    let hi: u32 = if j == 0 {
        0xf4
    } else if j == 1 && p[0] == 0xf4 {
        0x8f
    } else {
        0xbf
    };
    assert(lo == nlo(p0) && hi == nhi(p0));
    out.push(Op::CmpWImm { n: 9, imm: lo });
    out.push(bc_x(at + 1, Cond::Lo, back));
    at += 2;
    proof {
        lemma_ncode_head(set, p0, a as int, tb as int, back as int);
        assert(want =~= out@ + ivs(set, p0, lo as int, at as int, tb as int, back as int));
    }
    let mut b: u32 = lo;
    let mut c = cls_at(v, neg, p, b as u8, Ghost(set));
    while b <= hi
        invariant
            lo <= b <= hi + 1,
            lo == nlo(p0),
            hi == nhi(p0),
            hi <= 0xf4,
            j == p0.len(),
            j <= 3,
            pok(p0),
            p@ == p0,
            old(p)@ == p0,
            wf(v@),
            exact(set, v@, neg),
            tb + 78 < 0x4000_0000,
            back < 0x4000_0000,
            out.body(),
            b <= hi ==> c as int == cls(set, p0.push(b as u8)),
            want == out@ + ivs(set, p0, b as int, at as int, tb as int, back as int),
            out@.len() - o0.len() == at - a,
            want.len() == o0.len() + ncode(set, p0, a as int, tb as int, back as int).len(),
            a + ncode(set, p0, a as int, tb as int, back as int).len() < 0x4000_0000,
        decreases hi + 1 - b,
    {
        let ghost w0 = out@;
        let ghost at0 = at;
        assert(at + ivs(set, p0, b as int, at as int, tb as int, back as int).len() < 0x4000_0000);
        let more = b < hi;
        let nc: u8 = if more {
            cls_at(v, neg, p, (b + 1) as u8, Ghost(set))
        } else {
            0
        };
        if j < 3 && c == 2 {
            at = child_b(out, v, neg, p, b, at, tb, back, Ghost(set));
        } else {
            at = run_b(out, p, b, c, nc, more, at, tb, back, Ghost(set));
        }
        b += 1;
        c = nc;
    }
    proof {
        assert(ivs(set, p0, b as int, at as int, tb as int, back as int) == seq![b_to(at as int, back as int)]);
    }
    out.push(b_to_x(at, back));
    assert(want =~= out@);
}

/// The child of the unit `b` after `p` at `at` ([`ivs`]' arm): its
/// compare, then its node ([`node_b`]); the next word's address.
fn child_b(
    out: &mut Ops,
    v: &[(u32, u32)],
    neg: bool,
    p: &mut Vec<u8>,
    b: u32,
    at: usize,
    tb: usize,
    back: usize,
    Ghost(set): Ghost<spec_fn(u32) -> bool>,
) -> (r: usize)
    requires
        old(out).body(),
        pok(old(p)@),
        old(p)@.len() < 3,
        nlo(old(p)@) <= b <= nhi(old(p)@),
        cls(set, old(p)@.push(b as u8)) == 2,
        wf(v@),
        exact(set, v@, neg),
        at + ivs(set, old(p)@, b as int, at as int, tb as int, back as int).len() < 0x4000_0000,
        tb + 78 < 0x4000_0000,
        back < 0x4000_0000,
    ensures
        final(out).body(),
        final(p)@ == old(p)@,
        final(out)@ + ivs(set, old(p)@, b + 1, r as int, tb as int, back as int) == old(out)@ + ivs(
            set,
            old(p)@,
            b as int,
            at as int,
            tb as int,
            back as int,
        ),
        r - at == final(out)@.len() - old(out)@.len(),
    decreases 4 - old(p)@.len(), 0int,
{
    let ghost p0 = p@;
    let ghost o0 = out@;
    assert(mix(set, p0, b as int));
    let ghost ch = ncode(set, p0.push(b as u8), at + 2, tb as int, back as int);
    assert(ivs(set, p0, b as int, at as int, tb as int, back as int) == seq![
        Insn::CmpImm { n: 9, imm: b },
        bc(at + 1, Cond::Hi, at + 2 + ch.len()),
    ] + ch + ivs(set, p0, b + 1, at + 2 + ch.len(), tb as int, back as int));
    p.push(b as u8);
    proof {
        let q = p@;
        assert(q == p0.push(b as u8));
        assert(q[0] == if p0.len() == 0 {
            b as u8
        } else {
            p0[0]
        });
        assert forall|i: int| 1 <= i < q.len() implies ulo(q[0], i) <= #[trigger] q[i] <= uhi(q[0], i) by {
            if i < p0.len() {
                assert(q[i] == p0[i]);
            }
        }
        assert(qok(q));
        if q.len() == lead_n(q[0]) {
            lemma_cls_whole(set, q);
        }
        assert(pok(q));
    }
    let mut t = Ops::new();
    assert(p@.len() == p0.len() + 1);
    node_b(&mut t, v, neg, p, at + 2, tb, back, Ghost(set));
    p.pop();
    assert(p@ =~= p0);
    let l = t.len();
    out.push(Op::CmpWImm { n: 9, imm: b });
    out.push(bc_x(at + 1, Cond::Hi, at + 2 + l));
    out.append(t);
    let r = at + 2 + l;
    assert(out@ + ivs(set, p0, b + 1, r as int, tb as int, back as int) =~= o0 + ivs(
        set,
        p0,
        b as int,
        at as int,
        tb as int,
        back as int,
    ));
    r
}

/// A unit `b` after `p` with no child, at `at` ([`ivs`]' arms): nothing
/// where `b + 1` goes where it goes, else its compare and branch; the
/// next word's address.
fn run_b(
    out: &mut Ops,
    p: &Vec<u8>,
    b: u32,
    c: u8,
    nc: u8,
    more: bool,
    at: usize,
    tb: usize,
    back: usize,
    Ghost(set): Ghost<spec_fn(u32) -> bool>,
) -> (r: usize)
    requires
        old(out).body(),
        pok(p@),
        p@.len() <= 3,
        nlo(p@) <= b <= nhi(p@),
        nhi(p@) <= 0xf4,
        c as int == cls(set, p@.push(b as u8)),
        !mix(set, p@, b as int),
        more == (b < nhi(p@)),
        more ==> nc as int == cls(set, p@.push((b + 1) as u8)),
        at + ivs(set, p@, b as int, at as int, tb as int, back as int).len() < 0x4000_0000,
        tb + 78 < 0x4000_0000,
        back < 0x4000_0000,
    ensures
        final(out).body(),
        final(out)@ + ivs(set, p@, b + 1, r as int, tb as int, back as int) == old(out)@ + ivs(
            set,
            p@,
            b as int,
            at as int,
            tb as int,
            back as int,
        ),
        r - at == final(out)@.len() - old(out)@.len(),
{
    let ghost p0 = p@;
    let ghost o0 = out@;
    let j = p.len();
    proof {
        if p0.len() == 0 {
            assert(p0.push(b as u8)[0] == b as u8);
        } else {
            assert(p0.push(b as u8)[0] == p0[0]);
        }
    }
    let n = if j == 0 {
        lead_n_x(b as u8)
    } else {
        lead_n_x(p[0])
    };
    let runs = more && !(j < 3 && nc == 2) && nc == c && (j > 0 || lead_n_x((b + 1) as u8) == n);
    assert(runs == runs_on(set, p0, b as int));
    if runs {
        assert(ivs(set, p0, b as int, at as int, tb as int, back as int) == ivs(
            set,
            p0,
            b + 1,
            at as int,
            tb as int,
            back as int,
        ));
        return at;
    }
    let to = if c == 1 {
        tb + tail_base_x(n) + 8 * j
    } else {
        back
    };
    assert(to == run_to(set, p0, b as int, tb as int, back as int));
    assert(ivs(set, p0, b as int, at as int, tb as int, back as int) == seq![
        Insn::CmpImm { n: 9, imm: b },
        bc(at + 1, Cond::Ls, to as int),
    ] + ivs(set, p0, b + 1, at + 2, tb as int, back as int));
    out.push(Op::CmpWImm { n: 9, imm: b });
    out.push(bc_x(at + 1, Cond::Ls, to));
    let r = at + 2;
    assert(out@ + ivs(set, p0, b + 1, r as int, tb as int, back as int) =~= o0 + ivs(
        set,
        p0,
        b as int,
        at as int,
        tb as int,
        back as int,
    ));
    r
}

// ---- The tails ----

/// The check at `a` of the unit `d` past the position: the cursor at it,
/// to `back` past the window, the unit, to `back` where it is no
/// continuation unit.
pub(crate) open spec fn tchk(a: int, d: int, back: int) -> Seq<Insn> {
    seq![
        Insn::AddImm { d: 15, n: 2, imm: d as u32 },
        Insn::CmpReg { n: 15, m: 1 },
        bc(a + 2, Cond::Hs, back),
        Insn::LdrbSubject { t: 9, m: 15 },
        Insn::CmpImm { n: 9, imm: 0x80 },
        bc(a + 5, Cond::Lo, back),
        Insn::CmpImm { n: 9, imm: 0xbf },
        bc(a + 7, Cond::Hi, back),
    ]
}

/// The tail at `a` of forms of `n` units from the unit `d`: the checks of
/// the units `d..n`, the moves of `n` units, `b fin`.
pub(crate) open spec fn tblock(a: int, n: int, d: int, back: int, fin: int) -> Seq<Insn>
    decreases n - d,
{
    if d >= n {
        adv_insns(a, n, back) + seq![b_to(a + 3 * n, fin)]
    } else {
        tchk(a, d, back) + tblock(a + 8, n, d + 1, back, fin)
    }
}

/// The tails at `tb`: of two units, three and four.
pub(crate) open spec fn tails(tb: int, back: int, fin: int) -> Seq<Insn> {
    tblock(tb, 2, 1, back, fin) + tblock(tb + 15, 3, 1, back, fin) + tblock(tb + 41, 4, 1, back, fin)
}

/// [`tblock`]'s length.
proof fn lemma_tblock_len(a: int, n: int, d: int, back: int, fin: int)
    requires
        1 <= d <= n,
    ensures
        tblock(a, n, d, back, fin).len() == 8 * (n - d) + 3 * n + 1,
    decreases n - d,
{
    if d < n {
        lemma_tblock_len(a + 8, n, d + 1, back, fin);
    } else {
        lemma_adv_len(a, n, back);
    }
}

/// [`tblock`] from `d` holds, `8 * (e - d)` words on, the tail from `e`.
proof fn lemma_tblock_from(is: Seq<Insn>, a: int, n: int, d: int, e: int, back: int, fin: int)
    requires
        at_code(is, a, tblock(a, n, d, back, fin)),
        1 <= d <= e <= n,
    ensures
        at_code(is, a + 8 * (e - d), tblock(a + 8 * (e - d), n, e, back, fin)),
    decreases e - d,
{
    if d < e {
        lemma_at_code_split(is, a, tchk(a, d, back), tblock(a + 8, n, d + 1, back, fin));
        lemma_tblock_from(is, a + 8, n, d + 1, e, back, fin);
    }
}

/// The tails hold the tail of forms of `n` units from `d` at
/// [`tail_at`].
pub(crate) proof fn lemma_tails_at(is: Seq<Insn>, tb: int, n: int, d: int, back: int, fin: int)
    requires
        at_code(is, tb, tails(tb, back, fin)),
        2 <= n <= 4,
        1 <= d <= n,
    ensures
        at_code(is, tail_at(tb, n, d), tblock(tail_at(tb, n, d), n, d, back, fin)),
        tails(tb, back, fin).len() == tails_len(),
{
    let t2 = tblock(tb, 2, 1, back, fin);
    let t3 = tblock(tb + 15, 3, 1, back, fin);
    let t4 = tblock(tb + 41, 4, 1, back, fin);
    lemma_tblock_len(tb, 2, 1, back, fin);
    lemma_tblock_len(tb + 15, 3, 1, back, fin);
    lemma_tblock_len(tb + 41, 4, 1, back, fin);
    lemma_at_code_split(is, tb, t2 + t3, t4);
    lemma_at_code_split(is, tb, t2, t3);
    if n == 2 {
        lemma_tblock_from(is, tb, 2, 1, d, back, fin);
    } else if n == 3 {
        lemma_tblock_from(is, tb + 15, 3, 1, d, back, fin);
    } else {
        lemma_tblock_from(is, tb + 41, 4, 1, d, back, fin);
    }
}

/// What a run in the wide test needs of the machine: the length in x1,
/// the position below it.
pub(crate) open spec fn mok(c: Bm, mem: BMem) -> bool {
    &&& regs_ok(c.m)
    &&& c.m.x[1] == mem.subj.len()
    &&& 0 <= c.m.x[2] < c.m.x[1]
    &&& c.m.x[1] < 0x8000_0000_0000_0000
}

/// The unit `d` past the position at `a` ([`hdr`]'s and [`tchk`]'s first
/// four words): to `back` past the window, else on with the unit in x9
/// and its index in x15.
proof fn lemma_hdr_run(is: Seq<Insn>, c: Bm, mem: BMem, a: int, d: int, back: int) -> (r: (nat, Bm))
    requires
        at_code(is, a, hdr(a, d, back)),
        1 <= d <= 4,
        c.m.pc == a,
        mok(c, mem),
        place(a + 4),
        place(back),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept2915(r.1, c),
        r.1.m.x[2] == c.m.x[2],
        r.1.m.x[1] == c.m.x[1],
        r.1.m.pc == if c.m.x[2] + d >= mem.subj.len() {
            back
        } else {
            a + 4
        },
        c.m.x[2] + d < mem.subj.len() ==> r.1.m.x[9] == mem.subj[c.m.x[2] + d] && r.1.m.x[15] == c.m.x[2] + d,
{
    let x2 = c.m.x[2];
    let s = mem.subj;
    let h = hdr(a, d, back);
    lemma_at(is, a, h, 0);
    lemma_at(is, a, h, 1);
    lemma_at(is, a, h, 2);
    lemma_s_addimm(is, c, mem, 15, 2, d as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod((x2 + d) as nat, m64() as nat);
    assert(c1.m.x[15] == x2 + d);
    lemma_s_cmpreg(is, c1, mem, 15, 1);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    lemma_s_bc(is, c2, mem, Cond::Hs, back);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    assert(kept2915(c3, c));
    if x2 + d >= s.len() {
        return (3, c3);
    }
    lemma_at(is, a, h, 3);
    lemma_s_ldrb(is, c3, mem, 9, 15);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    assert(kept2915(c4, c));
    (4, c4)
}

/// `cmp w9, #imm; b.cond to` at `a`: to `to` where the condition holds of
/// x9 and `imm`, else on; only the flags written.
proof fn lemma_cb9(is: Seq<Insn>, c: Bm, mem: BMem, a: int, imm: u32, cond: Cond, to: int) -> (r: (nat, Bm))
    requires
        at_code(is, a, seq![Insn::CmpImm { n: 9, imm }, bc(a + 1, cond, to)]),
        c.m.pc == a,
        regs_ok(c.m),
        c.m.x[9] < 256,
        place(a + 2),
        place(to),
        cond == Cond::Lo || cond == Cond::Hi || cond == Cond::Ls || cond == Cond::Hs,
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 == 2,
        r.1.m.x == c.m.x,
        r.1.blk == c.blk,
        r.1.fr == c.fr,
        r.1.m.pc == if (cond == Cond::Lo && c.m.x[9] < imm) || (cond == Cond::Hi && c.m.x[9] > imm) || (cond
            == Cond::Ls && c.m.x[9] <= imm) || (cond == Cond::Hs && c.m.x[9] >= imm) {
            to
        } else {
            a + 2
        },
{
    let h = seq![Insn::CmpImm { n: 9, imm }, bc(a + 1, cond, to)];
    lemma_at(is, a, h, 0);
    lemma_at(is, a, h, 1);
    lemma_s_cmp9(is, c, mem, imm);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, cond, to);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    (2, c2)
}

/// The tail of forms of `n` units from `d` at `a`: to `fin` with the
/// position past the form where its units `d..n` are there and
/// continuation units ([`tail_ok`]), else to `back`.
pub(crate) proof fn lemma_tblock_run(is: Seq<Insn>, c: Bm, mem: BMem, a: int, n: int, d: int, back: int, fin: int) -> (r: (
    nat,
    Bm,
))
    requires
        at_code(is, a, tblock(a, n, d, back, fin)),
        2 <= n <= 4,
        1 <= d <= n,
        c.m.pc == a,
        mok(c, mem),
        c.m.x[2] + d <= mem.subj.len(),
        place(a + 8 * (n - d) + 3 * n + 1),
        place(back),
        place(fin),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept2915(r.1, c),
        r.1.m.pc == if tail_ok(mem.subj, c.m.x[2], d, n) {
            fin
        } else {
            back
        },
        r.1.m.x[2] == if tail_ok(mem.subj, c.m.x[2], d, n) {
            c.m.x[2] + n
        } else {
            c.m.x[2]
        },
    decreases n - d,
{
    let x2 = c.m.x[2];
    let s = mem.subj;
    if d >= n {
        let ad = adv_insns(a, n, back);
        lemma_adv_len(a, n, back);
        assert(tblock(a, n, d, back, fin) == ad + seq![b_to(a + 3 * n, fin)]);
        lemma_at_code_split(is, a, ad, seq![b_to(a + 3 * n, fin)]);
        let (k1, c1) = lemma_adv_run(is, c, mem, a, n, back);
        lemma_at(is, a + 3 * n, seq![b_to(a + 3 * n, fin)], 0);
        lemma_s_b(is, c1, mem, fin);
        let c2 = exec_b(is, c1, mem, 1)->0;
        lemma_then(is, c, c1, c2, mem, k1, 1);
        assert(tail_ok(s, x2, d, n));
        return ((k1 + 1) as nat, c2);
    }
    let h = tchk(a, d, back);
    let t = tblock(a + 8, n, d + 1, back, fin);
    lemma_at_code_split(is, a, h, t);
    assert(h == hdr(a, d, back) + seq![
        Insn::CmpImm { n: 9, imm: 0x80 },
        bc(a + 5, Cond::Lo, back),
        Insn::CmpImm { n: 9, imm: 0xbf },
        bc(a + 7, Cond::Hi, back),
    ]);
    lemma_at_code_split(is, a, hdr(a, d, back), seq![
        Insn::CmpImm { n: 9, imm: 0x80 },
        bc(a + 5, Cond::Lo, back),
        Insn::CmpImm { n: 9, imm: 0xbf },
        bc(a + 7, Cond::Hi, back),
    ]);
    let (k1, c1) = lemma_hdr_run(is, c, mem, a, d, back);
    if x2 + d >= s.len() {
        assert(!tail_ok(s, x2, d, n));
        return (k1, c1);
    }
    let u = s[x2 + d];
    lemma_at_code_split(is, a + 4, seq![Insn::CmpImm { n: 9, imm: 0x80 }, bc(a + 5, Cond::Lo, back)], seq![
        Insn::CmpImm { n: 9, imm: 0xbf },
        bc(a + 7, Cond::Hi, back),
    ]);
    let (k2, c2) = lemma_cb9(is, c1, mem, a + 4, 0x80, Cond::Lo, back);
    lemma_then(is, c, c1, c2, mem, k1, k2);
    assert(kept2915(c2, c));
    if u < 0x80 {
        assert(!tail_ok(s, x2, d, n));
        return ((k1 + k2) as nat, c2);
    }
    let (k3, c3) = lemma_cb9(is, c2, mem, a + 6, 0xbf, Cond::Hi, back);
    lemma_then(is, c, c2, c3, mem, (k1 + k2) as nat, k3);
    assert(kept2915(c3, c));
    if u > 0xbf {
        assert(!tail_ok(s, x2, d, n));
        return ((k1 + k2 + k3) as nat, c3);
    }
    lemma_tblock_len(a + 8, n, d + 1, back, fin);
    let (k4, c4) = lemma_tblock_run(is, c3, mem, a + 8, n, d + 1, back, fin);
    lemma_then(is, c, c3, c4, mem, (k1 + k2 + k3) as nat, k4);
    assert(tail_ok(s, x2, d, n) == tail_ok(s, x2, d + 1, n)) by {
        if tail_ok(s, x2, d + 1, n) {
            assert forall|i: int| d <= i < n implies is_continuation_byte(#[trigger] s[x2 + i]) by {
                if i > d {
                    assert(is_continuation_byte(s[x2 + i]));
                }
            }
        }
    }
    ((k1 + k2 + k3 + k4) as nat, c4)
}

// ---- JS3': the trie's run ----

/// The prefix `p` is at `pos` of `s`.
pub(crate) open spec fn at_pre(s: Seq<u8>, pos: int, p: Seq<u8>) -> bool {
    &&& 0 <= pos
    &&& pos + p.len() <= s.len()
    &&& s.subrange(pos, pos + p.len()) == p
}

/// The tails at `tb`, and the addresses the trie's code reaches.
pub(crate) open spec fn tpre(is: Seq<Insn>, tb: int, back: int, fin: int) -> bool {
    &&& at_code(is, tb, tails(tb, back, fin))
    &&& 0 <= tb
    &&& place(tb + 78)
    &&& place(back)
    &&& place(fin)
}

/// Where the trie's code ends from a node at depth `j` at `pos`: `fin`
/// where the walk accepts, else `back`.
pub(crate) open spec fn walk_pc(set: spec_fn(u32) -> bool, s: Seq<u8>, pos: int, j: int, back: int, fin: int) -> int {
    if walk(set, s, pos, j) is Some {
        fin
    } else {
        back
    }
}

/// The position after the walk: past the form where it accepts.
pub(crate) open spec fn walk_pos(set: spec_fn(u32) -> bool, s: Seq<u8>, pos: int, j: int) -> int {
    match walk(set, s, pos, j) {
        Some(n) => pos + n,
        None => pos,
    }
}

/// Along a run from `r` to `b`, every unit goes where `b` goes.
proof fn lemma_chain(set: spec_fn(u32) -> bool, p: Seq<u8>, r: int, b: int, x: int)
    requires
        r <= x <= b,
        forall|y: int| r <= y < b ==> #[trigger] runs_on(set, p, y),
    ensures
        cls(set, p.push(x as u8)) == cls(set, p.push(b as u8)),
        qn(p, x) == qn(p, b),
        x < b ==> !mix(set, p, x),
    decreases b - x,
{
    if x < b {
        assert(runs_on(set, p, x));
        lemma_chain(set, p, r, b, x + 1);
    }
}

/// The prefix `p` and then `u` is a form's prefix: the node's child.
proof fn lemma_push_ok(set: spec_fn(u32) -> bool, s: Seq<u8>, pos: int, p: Seq<u8>, u: u8)
    requires
        pok(p),
        p.len() <= 3,
        at_pre(s, pos, p),
        pos + p.len() < s.len(),
        s[pos + p.len()] == u,
        nlo(p) <= u <= nhi(p),
    ensures
        qok(p.push(u)),
        at_pre(s, pos, p.push(u)),
        s.subrange(pos, pos + p.len() + 1) == p.push(u),
        p.push(u)[0] == s[pos],
        cls(set, p.push(u)) == 2 ==> pok(p.push(u)),
        qn(p, u as int) == lead_n(s[pos]),
{
    let q = p.push(u);
    let j = p.len() as int;
    assert(s.subrange(pos, pos + j + 1) =~= q) by {
        assert forall|i: int| 0 <= i < j + 1 implies s.subrange(pos, pos + j + 1)[i] == q[i] by {
            if i < j {
                assert(s.subrange(pos, pos + j)[i] == p[i]);
            }
        }
    }
    if j == 0 {
        assert(q[0] == u);
    } else {
        assert(q[0] == p[0]);
        assert(p[0] == s.subrange(pos, pos + j)[0]);
    }
    assert forall|i: int| 1 <= i < q.len() implies ulo(q[0], i) <= #[trigger] q[i] <= uhi(q[0], i) by {
        if i < j {
            assert(q[i] == p[i]);
        }
    }
    assert(qok(q));
    if cls(set, q) == 2 && q.len() == lead_n(q[0]) {
        lemma_cls_whole(set, q);
    }
}

/// The node for `p` at `a` ([`ncode`]), the position `pos` with `p` there
/// (and at the root, the lead in x9): to `fin` past the form where the
/// walk accepts, else to `back`.
pub(crate) proof fn lemma_ncode_run(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    set: spec_fn(u32) -> bool,
    p: Seq<u8>,
    a: int,
    tb: int,
    back: int,
    fin: int,
) -> (r: (nat, Bm))
    requires
        at_code(is, a, ncode(set, p, a, tb, back)),
        place(a + ncode(set, p, a, tb, back).len()),
        tpre(is, tb, back, fin),
        c.m.pc == a,
        mok(c, mem),
        pok(p),
        p.len() <= 3,
        at_pre(mem.subj, c.m.x[2], p),
        p.len() == 0 ==> c.m.x[9] == mem.subj[c.m.x[2]],
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept2915(r.1, c),
        r.1.m.pc == walk_pc(set, mem.subj, c.m.x[2], p.len() as int, back, fin),
        r.1.m.x[2] == walk_pos(set, mem.subj, c.m.x[2], p.len() as int),
    decreases 4 - p.len(), 0x101int, 0int,
{
    let s = mem.subj;
    let x2 = c.m.x[2];
    let j = p.len() as int;
    let h = if j == 0 {
        Seq::<Insn>::empty()
    } else {
        hdr(a, j, back)
    };
    let a1 = a + h.len();
    let lw = seq![Insn::CmpImm { n: 9, imm: nlo(p) as u32 }, bc(a1 + 1, Cond::Lo, back)];
    let iv = ivs(set, p, nlo(p) as int, a1 + 2, tb, back);
    assert(ncode(set, p, a, tb, back) == h + lw + iv);
    lemma_at_code_split(is, a, h + lw, iv);
    lemma_at_code_split(is, a, h, lw);
    let (k1, c1) = if j == 0 {
        assert(exec_b(is, c, mem, 0) == Some(c)) by {
            reveal_with_fuel(exec_b, 1);
        }
        (0nat, c)
    } else {
        lemma_hdr_run(is, c, mem, a, j, back)
    };
    assert(kept2915(c1, c));
    if x2 + j >= s.len() {
        assert(walk(set, s, x2, j) is None);
        return (k1, c1);
    }
    assert(c1.m.pc == a1);
    assert(c1.m.x[9] == s[x2 + j]);
    let u = s[x2 + j];
    let (k2, c2) = lemma_cb9(is, c1, mem, a1, nlo(p) as u32, Cond::Lo, back);
    lemma_then(is, c, c1, c2, mem, k1, k2);
    assert(kept2915(c2, c));
    if j >= 1 {
        assert(p[0] == s.subrange(x2, x2 + j)[0]);
    }
    if u < nlo(p) {
        assert(walk(set, s, x2, j) is None);
        return ((k1 + k2) as nat, c2);
    }
    let (k3, c3) = lemma_ivs_run(is, c2, mem, set, p, nlo(p) as int, nlo(p) as int, a1 + 2, tb, back, fin);
    lemma_then(is, c, c2, c3, mem, (k1 + k2) as nat, k3);
    ((k1 + k2 + k3) as nat, c3)
}

/// The node's compares from `b` at `a` ([`ivs`]), x9 the unit at depth
/// `p.len()`, at least `r`, where the run from `r` reaches `b`.
pub(crate) proof fn lemma_ivs_run(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    set: spec_fn(u32) -> bool,
    p: Seq<u8>,
    b: int,
    r: int,
    a: int,
    tb: int,
    back: int,
    fin: int,
) -> (res: (nat, Bm))
    requires
        at_code(is, a, ivs(set, p, b, a, tb, back)),
        place(a + ivs(set, p, b, a, tb, back).len()),
        0 <= a,
        tpre(is, tb, back, fin),
        c.m.pc == a,
        mok(c, mem),
        pok(p),
        p.len() <= 3,
        at_pre(mem.subj, c.m.x[2], p),
        c.m.x[2] + p.len() < mem.subj.len(),
        c.m.x[9] == mem.subj[c.m.x[2] + p.len()],
        nlo(p) <= r <= b <= nhi(p) + 1,
        r <= c.m.x[9],
        forall|y: int| r <= y < b ==> #[trigger] runs_on(set, p, y),
    ensures
        exec_b(is, c, mem, res.0) == Some(res.1),
        res.0 >= 1,
        kept2915(res.1, c),
        res.1.m.pc == walk_pc(set, mem.subj, c.m.x[2], p.len() as int, back, fin),
        res.1.m.x[2] == walk_pos(set, mem.subj, c.m.x[2], p.len() as int),
    decreases 4 - p.len(), 0x100 - b, 1int,
{
    let s = mem.subj;
    let x2 = c.m.x[2];
    let j = p.len() as int;
    let u = s[x2 + j];
    if j >= 1 {
        assert(p[0] == s.subrange(x2, x2 + j)[0]);
    }
    assert(s.subrange(x2, x2 + j) == p);
    if b > nhi(p) {
        if r < b {
            assert(runs_on(set, p, b - 1));
        }
        assert(walk(set, s, x2, j) is None);
        assert(ivs(set, p, b, a, tb, back) == seq![b_to(a, back)]);
        lemma_at(is, a, seq![b_to(a, back)], 0);
        lemma_s_b(is, c, mem, back);
        let c1 = exec_b(is, c, mem, 1)->0;
        return (1, c1);
    }
    if mix(set, p, b) {
        return lemma_ivs_mix(is, c, mem, set, p, b, r, a, tb, back, fin);
    }
    if runs_on(set, p, b) {
        assert(ivs(set, p, b, a, tb, back) == ivs(set, p, b + 1, a, tb, back));
        assert forall|y: int| r <= y < b + 1 implies #[trigger] runs_on(set, p, y) by {}
        return lemma_ivs_run(is, c, mem, set, p, b + 1, r, a, tb, back, fin);
    }
    lemma_ivs_leaf(is, c, mem, set, p, b, r, a, tb, back, fin)
}

/// What [`lemma_ivs_run`] needs at `b`.
pub(crate) open spec fn ivpre(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    set: spec_fn(u32) -> bool,
    p: Seq<u8>,
    b: int,
    r: int,
    a: int,
    tb: int,
    back: int,
    fin: int,
) -> bool {
    &&& at_code(is, a, ivs(set, p, b, a, tb, back))
    &&& place(a + ivs(set, p, b, a, tb, back).len())
    &&& 0 <= a
    &&& tpre(is, tb, back, fin)
    &&& c.m.pc == a
    &&& mok(c, mem)
    &&& pok(p)
    &&& p.len() <= 3
    &&& at_pre(mem.subj, c.m.x[2], p)
    &&& c.m.x[2] + p.len() < mem.subj.len()
    &&& c.m.x[9] == mem.subj[c.m.x[2] + p.len()]
    &&& nlo(p) <= r <= b <= nhi(p)
    &&& r <= c.m.x[9]
    &&& forall|y: int| r <= y < b ==> #[trigger] runs_on(set, p, y)
}

/// [`lemma_ivs_run`] at a unit with a child.
proof fn lemma_ivs_mix(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    set: spec_fn(u32) -> bool,
    p: Seq<u8>,
    b: int,
    r: int,
    a: int,
    tb: int,
    back: int,
    fin: int,
) -> (res: (nat, Bm))
    requires
        ivpre(is, c, mem, set, p, b, r, a, tb, back, fin),
        mix(set, p, b),
    ensures
        exec_b(is, c, mem, res.0) == Some(res.1),
        res.0 >= 1,
        kept2915(res.1, c),
        res.1.m.pc == walk_pc(set, mem.subj, c.m.x[2], p.len() as int, back, fin),
        res.1.m.x[2] == walk_pos(set, mem.subj, c.m.x[2], p.len() as int),
    decreases 4 - p.len(), 0x100 - b, 0int,
{
    let s = mem.subj;
    let x2 = c.m.x[2];
    let j = p.len() as int;
    let u = s[x2 + j];
    {
        if r < b {
            assert(runs_on(set, p, b - 1));
        }
        assert(r == b);
        let q = p.push(b as u8);
        let ch = ncode(set, q, a + 2, tb, back);
        let rest = ivs(set, p, b + 1, a + 2 + ch.len(), tb, back);
        let cb = seq![Insn::CmpImm { n: 9, imm: b as u32 }, bc(a + 1, Cond::Hi, a + 2 + ch.len())];
        assert(ivs(set, p, b, a, tb, back) == cb + ch + rest);
        lemma_at_code_split(is, a, cb + ch, rest);
        lemma_at_code_split(is, a, cb, ch);
        let (k1, c1) = lemma_cb9(is, c, mem, a, b as u32, Cond::Hi, a + 2 + ch.len());
        assert(kept2915(c1, c));
        if u > b {
            let (k2, c2) = lemma_ivs_run(is, c1, mem, set, p, b + 1, b + 1, a + 2 + ch.len(), tb, back, fin);
            lemma_then(is, c, c1, c2, mem, k1, k2);
            return ((k1 + k2) as nat, c2);
        }
        assert(u == b);
        lemma_push_ok(set, s, x2, p, u);
        assert(q == p.push(u));
        let (k2, c2) = lemma_ncode_run(is, c1, mem, set, q, a + 2, tb, back, fin);
        lemma_then(is, c, c1, c2, mem, k1, k2);
        assert(walk(set, s, x2, j) == walk(set, s, x2, j + 1));
        return ((k1 + k2) as nat, c2);
    }
}

/// [`lemma_ivs_run`] at the last unit of a run.
proof fn lemma_ivs_leaf(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    set: spec_fn(u32) -> bool,
    p: Seq<u8>,
    b: int,
    r: int,
    a: int,
    tb: int,
    back: int,
    fin: int,
) -> (res: (nat, Bm))
    requires
        ivpre(is, c, mem, set, p, b, r, a, tb, back, fin),
        !mix(set, p, b),
        !runs_on(set, p, b),
    ensures
        exec_b(is, c, mem, res.0) == Some(res.1),
        res.0 >= 1,
        kept2915(res.1, c),
        res.1.m.pc == walk_pc(set, mem.subj, c.m.x[2], p.len() as int, back, fin),
        res.1.m.x[2] == walk_pos(set, mem.subj, c.m.x[2], p.len() as int),
    decreases 4 - p.len(), 0x100 - b, 0int,
{
    let s = mem.subj;
    let x2 = c.m.x[2];
    let j = p.len() as int;
    let u = s[x2 + j];
    if j >= 1 {
        assert(p[0] == s.subrange(x2, x2 + j)[0]);
    }
    let to = run_to(set, p, b, tb, back);
    let cb = seq![Insn::CmpImm { n: 9, imm: b as u32 }, bc(a + 1, Cond::Ls, to)];
    let rest = ivs(set, p, b + 1, a + 2, tb, back);
    assert(ivs(set, p, b, a, tb, back) == cb + rest);
    lemma_at_code_split(is, a, cb, rest);
    let n = lead_n(s[x2]);
    assert(place(to)) by {
        if cls(set, p.push(b as u8)) == 1 {
            assert(tail_base(qn(p, b)) <= 41);
        }
    }
    let (k1, c1) = lemma_cb9(is, c, mem, a, b as u32, Cond::Ls, to);
    assert(kept2915(c1, c));
    if u > b {
        let (k2, c2) = lemma_ivs_run(is, c1, mem, set, p, b + 1, b + 1, a + 2, tb, back, fin);
        lemma_then(is, c, c1, c2, mem, k1, k2);
        return ((k1 + k2) as nat, c2);
    }
    // The unit is in the run that ends at `b`.
    lemma_chain(set, p, r, b, u as int);
    lemma_push_ok(set, s, x2, p, u);
    let q = p.push(u);
    let k = cls(set, q);
    assert(k == cls(set, p.push(b as u8)));
    assert(!mix(set, p, u as int));
    if k == 1 {
        assert(to == tail_at(tb, n, j + 1));
        assert(2 <= n <= 4 && j + 1 <= n);
        lemma_tails_at(is, tb, n, j + 1, back, fin);
        let (k2, c2) = lemma_tblock_run(is, c1, mem, to, n, j + 1, back, fin);
        lemma_then(is, c, c1, c2, mem, k1, k2);
        return ((k1 + k2) as nat, c2);
    } else {
        assert(to == back);
        if k == 2 {
            assert(j == 3);
            assert(walk(set, s, x2, j + 1) is None);
        }
        assert(walk(set, s, x2, j) is None);
        return (k1, c1);
    }
}

// ---- JS1 and JS2: the facts ----

/// The facts of [`tchk`] (as `btwany::cont_f`).
pub(crate) open spec fn tchk_f() -> Seq<Facts> {
    seq![bd(), bd(), f151f(), l15f(), cb(), bd(), bd(), bd()]
}

/// The facts of [`tblock`].
pub(crate) open spec fn tblock_f(n: int, d: int) -> Seq<Facts>
    decreases n - d,
{
    if d >= n {
        adv_f(n, bd()) + seq![bd()]
    } else {
        tchk_f() + tblock_f(n, d + 1)
    }
}

/// The facts of [`tails`].
pub(crate) open spec fn tails_f() -> Seq<Facts> {
    tblock_f(2, 1) + tblock_f(3, 1) + tblock_f(4, 1)
}

/// The facts of [`ncode`]: a node's head as [`tchk`]'s.
pub(crate) open spec fn nf(set: spec_fn(u32) -> bool, p: Seq<u8>) -> Seq<Facts>
    decreases 4 - p.len(), 0x101int,
{
    if p.len() > 3 {
        Seq::empty()
    } else {
        let h = if p.len() == 0 {
            seq![bd(), bd()]
        } else {
            seq![bd(), bd(), f151f(), l15f(), cb(), bd()]
        };
        h + ivf(set, p, nlo(p) as int)
    }
}

/// The facts of [`ivs`]: [`bd`] but in a child.
pub(crate) open spec fn ivf(set: spec_fn(u32) -> bool, p: Seq<u8>, b: int) -> Seq<Facts>
    decreases 4 - p.len(), 0x100 - b,
{
    if p.len() > 3 || b < 0 || b > nhi(p) {
        seq![bd()]
    } else if mix(set, p, b) {
        seq![bd(), bd()] + nf(set, p.push(b as u8)) + ivf(set, p, b + 1)
    } else if runs_on(set, p, b) {
        ivf(set, p, b + 1)
    } else {
        seq![bd(), bd()] + ivf(set, p, b + 1)
    }
}

/// [`adv_f`]'s length.
proof fn lemma_advf_len(n: int, s: Facts)
    requires
        0 <= n,
    ensures
        adv_f(n, s).len() == 3 * n,
    decreases n,
{
    if n > 0 {
        lemma_advf_len(n - 1, ut_out(bd()));
    }
}

/// [`tblock_f`]'s length and first facts.
proof fn lemma_tblock_f(n: int, d: int)
    requires
        1 <= d <= n,
    ensures
        tblock_f(n, d).len() == 8 * (n - d) + 3 * n + 1,
        tblock_f(n, d)[0] == bd(),
    decreases n - d,
{
    if d < n {
        lemma_tblock_f(n, d + 1);
    } else {
        lemma_advf_len(n, bd());
    }
}

/// [`tblock_f`] from `d` holds, `8 * (e - d)` on, the facts from `e`.
proof fn lemma_tblock_f_from(fs: Seq<Facts>, a: int, n: int, d: int, e: int)
    requires
        at_f(fs, a, tblock_f(n, d)),
        1 <= d <= e <= n,
    ensures
        at_f(fs, a + 8 * (e - d), tblock_f(n, e)),
    decreases e - d,
{
    if d < e {
        lemma_at_f_split(fs, a, tchk_f(), tblock_f(n, d + 1));
        lemma_tblock_f_from(fs, a + 8, n, d + 1, e);
    }
}

/// The tails' facts hold [`tblock_f`] at [`tail_at`], and [`bd`] there.
proof fn lemma_tails_f_at(fs: Seq<Facts>, tb: int, n: int, d: int)
    requires
        at_f(fs, tb, tails_f()),
        2 <= n <= 4,
        1 <= d <= n,
    ensures
        at_f(fs, tail_at(tb, n, d), tblock_f(n, d)),
        fs[tail_at(tb, n, d)] == bd(),
        tails_f().len() == tails_len(),
{
    let (t2, t3, t4) = (tblock_f(2, 1), tblock_f(3, 1), tblock_f(4, 1));
    lemma_tblock_f(2, 1);
    lemma_tblock_f(3, 1);
    lemma_tblock_f(4, 1);
    lemma_at_f_split(fs, tb, t2 + t3, t4);
    lemma_at_f_split(fs, tb, t2, t3);
    if n == 2 {
        lemma_tblock_f_from(fs, tb, 2, 1, d);
    } else if n == 3 {
        lemma_tblock_f_from(fs, tb + 15, 3, 1, d);
    } else {
        lemma_tblock_f_from(fs, tb + 41, 4, 1, d);
    }
    lemma_tblock_f(n, d);
    assert(fs[tail_at(tb, n, d) + 0] == tblock_f(n, d)[0]);
}

/// [`nf`] is as long as [`ncode`], from [`bd`].
proof fn lemma_nf_len(set: spec_fn(u32) -> bool, p: Seq<u8>, a: int, tb: int, back: int)
    requires
        p.len() <= 3,
    ensures
        nf(set, p).len() == ncode(set, p, a, tb, back).len(),
        nf(set, p).len() >= 1,
        nf(set, p)[0] == bd(),
    decreases 4 - p.len(), 0x101int,
{
    let a1 = if p.len() == 0 {
        a
    } else {
        a + 4
    };
    lemma_ivf_len(set, p, nlo(p) as int, a1 + 2, tb, back);
}

/// [`ivf`] is as long as [`ivs`], from [`bd`].
proof fn lemma_ivf_len(set: spec_fn(u32) -> bool, p: Seq<u8>, b: int, a: int, tb: int, back: int)
    requires
        p.len() <= 3,
        0 <= b,
    ensures
        ivf(set, p, b).len() == ivs(set, p, b, a, tb, back).len(),
        ivf(set, p, b).len() >= 1,
        ivf(set, p, b)[0] == bd(),
    decreases 4 - p.len(), 0x100 - b,
{
    if b > nhi(p) {
    } else if mix(set, p, b) {
        let ch = ncode(set, p.push(b as u8), a + 2, tb, back);
        lemma_nf_len(set, p.push(b as u8), a + 2, tb, back);
        lemma_ivf_len(set, p, b + 1, a + 2 + ch.len(), tb, back);
    } else if runs_on(set, p, b) {
        lemma_ivf_len(set, p, b + 1, a, tb, back);
    } else {
        lemma_ivf_len(set, p, b + 1, a + 2, tb, back);
    }
}

/// The tail of forms of `n` units from `d` at `a` is certified.
proof fn lemma_tblock_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, a: int, n: int, d: int, fin: int)
    requires
        lctx(is, fs, sh, l),
        2 <= n <= 4,
        1 <= d <= n,
        0 <= a,
        at_code(is, a, tblock(a, n, d, l.back, fin)),
        at_f(fs, a, tblock_f(n, d)),
        a + 8 * (n - d) + 3 * n + 1 <= fin <= l.back,
        sub(fs[fin], bd()),
    ensures
        forall|x: int| a <= x < a + 8 * (n - d) + 3 * n + 1 ==> #[trigger] lok(is, fs, sh, x),
    decreases n - d,
{
    if d >= n {
        let ad = adv_insns(a, n, l.back);
        lemma_adv_len(a, n, l.back);
        lemma_advf_len(n, bd());
        lemma_at_code_split(is, a, ad, seq![b_to(a + 3 * n, fin)]);
        lemma_at_f_split(fs, a, adv_f(n, bd()), seq![bd()]);
        assert(fs[a + 3 * n + 0] == bd());
        lemma_adv_cert(is, fs, sh, l, a, n, bd());
        lemma_at(is, a + 3 * n, seq![b_to(a + 3 * n, fin)], 0);
        lemma_br(a + 3 * n, fin);
        assert(lok(is, fs, sh, a + 3 * n));
        return;
    }
    let h = tchk(a, d, l.back);
    let t = tblock(a + 8, n, d + 1, l.back, fin);
    lemma_at_code_split(is, a, h, t);
    lemma_at_f_split(fs, a, tchk_f(), tblock_f(n, d + 1));
    lemma_tblock_f(n, d + 1);
    assert(fs[a + 8 + 0] == bd());
    lemma_tblock_cert(is, fs, sh, l, a + 8, n, d + 1, fin);
    let hf = tchk_f();
    lemma_at(is, a, h, 0);
    lemma_at(is, a, h, 1);
    lemma_at(is, a, h, 2);
    lemma_at(is, a, h, 3);
    lemma_at(is, a, h, 4);
    lemma_at(is, a, h, 5);
    lemma_at(is, a, h, 6);
    lemma_at(is, a, h, 7);
    assert(fs[a + 0] == hf[0] && fs[a + 1] == hf[1] && fs[a + 2] == hf[2] && fs[a + 3] == hf[3]);
    assert(fs[a + 4] == hf[4] && fs[a + 5] == hf[5] && fs[a + 6] == hf[6] && fs[a + 7] == hf[7]);
    lemma_br(a + 2, l.back);
    lemma_br(a + 5, l.back);
    lemma_br(a + 7, l.back);
    assert(lok(is, fs, sh, a));
    assert(lok(is, fs, sh, a + 1));
    assert(lok(is, fs, sh, a + 2));
    assert(lok(is, fs, sh, a + 3));
    assert(lok(is, fs, sh, a + 4));
    assert(lok(is, fs, sh, a + 5));
    assert(lok(is, fs, sh, a + 6));
    assert(lok(is, fs, sh, a + 7));
    assert forall|x: int| a <= x < a + 8 * (n - d) + 3 * n + 1 implies #[trigger] lok(is, fs, sh, x) by {
        if x < a + 8 {
            assert(x == a || x == a + 1 || x == a + 2 || x == a + 3 || x == a + 4 || x == a + 5 || x == a + 6 || x
                == a + 7);
        }
    }
}

/// The tails at `tb` are certified, `fin` right after them.
pub(crate) proof fn lemma_tails_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, tb: int, fin: int)
    requires
        lctx(is, fs, sh, l),
        0 <= tb,
        at_code(is, tb, tails(tb, l.back, fin)),
        at_f(fs, tb, tails_f()),
        tb + 78 <= fin <= l.back,
        sub(fs[fin], bd()),
    ensures
        forall|x: int| tb <= x < tb + 78 ==> #[trigger] lok(is, fs, sh, x),
{
    let (t2, t3, t4) = (tblock(tb, 2, 1, l.back, fin), tblock(tb + 15, 3, 1, l.back, fin), tblock(tb + 41, 4, 1, l.back, fin));
    lemma_tblock_len(tb, 2, 1, l.back, fin);
    lemma_tblock_len(tb + 15, 3, 1, l.back, fin);
    lemma_tblock_len(tb + 41, 4, 1, l.back, fin);
    lemma_at_code_split(is, tb, t2 + t3, t4);
    lemma_at_code_split(is, tb, t2, t3);
    let (f2, f3, f4) = (tblock_f(2, 1), tblock_f(3, 1), tblock_f(4, 1));
    lemma_tblock_f(2, 1);
    lemma_tblock_f(3, 1);
    lemma_tblock_f(4, 1);
    lemma_at_f_split(fs, tb, f2 + f3, f4);
    lemma_at_f_split(fs, tb, f2, f3);
    lemma_tblock_cert(is, fs, sh, l, tb, 2, 1, fin);
    lemma_tblock_cert(is, fs, sh, l, tb + 15, 3, 1, fin);
    lemma_tblock_cert(is, fs, sh, l, tb + 41, 4, 1, fin);
}

/// The unit `u` after a node's prefix `p` makes a form's prefix.
proof fn lemma_qok_push(set: spec_fn(u32) -> bool, p: Seq<u8>, u: int)
    requires
        pok(p),
        p.len() <= 3,
        nlo(p) <= u <= nhi(p),
    ensures
        qok(p.push(u as u8)),
        2 <= qn(p, u) <= 4,
        p.len() + 1 <= qn(p, u),
        cls(set, p.push(u as u8)) == 2 ==> pok(p.push(u as u8)),
{
    let q = p.push(u as u8);
    if p.len() == 0 {
        assert(q[0] == u as u8);
    } else {
        assert(q[0] == p[0]);
    }
    assert forall|i: int| 1 <= i < q.len() implies ulo(q[0], i) <= #[trigger] q[i] <= uhi(q[0], i) by {
        if i < p.len() {
            assert(q[i] == p[i]);
        }
    }
    if cls(set, q) == 2 && q.len() == lead_n(q[0]) {
        lemma_cls_whole(set, q);
    }
}

/// What the trie's certificate takes of the code around a node.
pub(crate) open spec fn ncpre(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, tb: int, fin: int) -> bool {
    &&& lctx(is, fs, sh, l)
    &&& 0 <= tb
    &&& at_f(fs, tb, tails_f())
    &&& tb + 78 <= fin <= l.back
    &&& sub(fs[fin], bd())
}

/// The node for `p` at `a` is certified (JS1, JS2).
pub(crate) proof fn lemma_ncode_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    set: spec_fn(u32) -> bool,
    p: Seq<u8>,
    a: int,
    tb: int,
    fin: int,
)
    requires
        ncpre(is, fs, sh, l, tb, fin),
        pok(p),
        p.len() <= 3,
        0 <= a,
        at_code(is, a, ncode(set, p, a, tb, l.back)),
        at_f(fs, a, nf(set, p)),
        a + ncode(set, p, a, tb, l.back).len() <= tb,
    ensures
        forall|x: int| a <= x < a + ncode(set, p, a, tb, l.back).len() ==> #[trigger] lok(is, fs, sh, x),
    decreases 4 - p.len(), 0x101int, 0int,
{
    let j = p.len() as int;
    let h = if j == 0 {
        Seq::<Insn>::empty()
    } else {
        hdr(a, j, l.back)
    };
    let a1 = a + h.len();
    let lw = seq![Insn::CmpImm { n: 9, imm: nlo(p) as u32 }, bc(a1 + 1, Cond::Lo, l.back)];
    let iv = ivs(set, p, nlo(p) as int, a1 + 2, tb, l.back);
    assert(ncode(set, p, a, tb, l.back) == h + lw + iv);
    lemma_at_code_split(is, a, h + lw, iv);
    lemma_at_code_split(is, a, h, lw);
    let hf = if j == 0 {
        seq![bd(), bd()]
    } else {
        seq![bd(), bd(), f151f(), l15f(), cb(), bd()]
    };
    let ivff = ivf(set, p, nlo(p) as int);
    assert(nf(set, p) == hf + ivff);
    lemma_at_f_split(fs, a, hf, ivff);
    lemma_ivf_len(set, p, nlo(p) as int, a1 + 2, tb, l.back);
    assert(a + hf.len() == a1 + 2);
    assert(fs[a + hf.len() + 0] == ivff[0]);
    lemma_ivs_cert(is, fs, sh, l, set, p, nlo(p) as int, a1 + 2, tb, fin);
    lemma_at(is, a1, lw, 0);
    lemma_at(is, a1, lw, 1);
    lemma_br(a1 + 1, l.back);
    if j > 0 {
        lemma_at(is, a, h, 0);
        lemma_at(is, a, h, 1);
        lemma_at(is, a, h, 2);
        lemma_at(is, a, h, 3);
        lemma_br(a + 2, l.back);
        assert(fs[a + 0] == hf[0] && fs[a + 1] == hf[1] && fs[a + 2] == hf[2] && fs[a + 3] == hf[3]);
        assert(fs[a + 4] == hf[4] && fs[a + 5] == hf[5]);
        assert(lok(is, fs, sh, a));
        assert(lok(is, fs, sh, a + 1));
        assert(lok(is, fs, sh, a + 2));
        assert(lok(is, fs, sh, a + 3));
    } else {
        assert(fs[a + 0] == hf[0] && fs[a + 1] == hf[1]);
    }
    assert(lok(is, fs, sh, a1));
    assert(lok(is, fs, sh, a1 + 1));
    assert forall|x: int| a <= x < a + ncode(set, p, a, tb, l.back).len() implies #[trigger] lok(is, fs, sh, x) by {
        if x < a1 + 2 {
            assert(x == a || x == a + 1 || x == a + 2 || x == a + 3 || x == a1 || x == a1 + 1);
        }
    }
}

/// The node's compares from `b` at `a` are certified.
pub(crate) proof fn lemma_ivs_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    set: spec_fn(u32) -> bool,
    p: Seq<u8>,
    b: int,
    a: int,
    tb: int,
    fin: int,
)
    requires
        ncpre(is, fs, sh, l, tb, fin),
        pok(p),
        p.len() <= 3,
        0 <= a,
        nlo(p) <= b <= nhi(p) + 1,
        at_code(is, a, ivs(set, p, b, a, tb, l.back)),
        at_f(fs, a, ivf(set, p, b)),
        a + ivs(set, p, b, a, tb, l.back).len() <= tb,
    ensures
        forall|x: int| a <= x < a + ivs(set, p, b, a, tb, l.back).len() ==> #[trigger] lok(is, fs, sh, x),
    decreases 4 - p.len(), 0x100 - b, 1int,
{
    if b > nhi(p) {
        assert(ivs(set, p, b, a, tb, l.back) == seq![b_to(a, l.back)]);
        lemma_at(is, a, seq![b_to(a, l.back)], 0);
        assert(fs[a + 0] == ivf(set, p, b)[0]);
        lemma_br(a, l.back);
        assert(lok(is, fs, sh, a));
        return;
    }
    if mix(set, p, b) {
        lemma_ivs_cert_mix(is, fs, sh, l, set, p, b, a, tb, fin);
        return;
    }
    if runs_on(set, p, b) {
        assert(ivs(set, p, b, a, tb, l.back) == ivs(set, p, b + 1, a, tb, l.back));
        lemma_ivs_cert(is, fs, sh, l, set, p, b + 1, a, tb, fin);
        return;
    }
    let to = run_to(set, p, b, tb, l.back);
    let cbs = seq![Insn::CmpImm { n: 9, imm: b as u32 }, bc(a + 1, Cond::Ls, to)];
    let rest = ivs(set, p, b + 1, a + 2, tb, l.back);
    assert(ivs(set, p, b, a, tb, l.back) == cbs + rest);
    lemma_at_code_split(is, a, cbs, rest);
    let rf = ivf(set, p, b + 1);
    assert(ivf(set, p, b) == seq![bd(), bd()] + rf);
    lemma_at_f_split(fs, a, seq![bd(), bd()], rf);
    lemma_ivf_len(set, p, b + 1, a + 2, tb, l.back);
    assert(seq![bd(), bd()].len() == 2);
    assert(fs[a + seq![bd(), bd()].len() + 0] == rf[0]);
    lemma_ivs_cert(is, fs, sh, l, set, p, b + 1, a + 2, tb, fin);
    lemma_qok_push(set, p, b);
    if cls(set, p.push(b as u8)) == 1 {
        lemma_tails_f_at(fs, tb, qn(p, b), p.len() as int + 1);
    }
    lemma_at(is, a, cbs, 0);
    lemma_at(is, a, cbs, 1);
    assert(fs[a + 0] == bd() && fs[a + 1] == bd());
    lemma_br(a + 1, to);
    assert(lok(is, fs, sh, a));
    assert(lok(is, fs, sh, a + 1));
}

/// [`lemma_ivs_cert`] at a unit with a child.
proof fn lemma_ivs_cert_mix(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    set: spec_fn(u32) -> bool,
    p: Seq<u8>,
    b: int,
    a: int,
    tb: int,
    fin: int,
)
    requires
        ncpre(is, fs, sh, l, tb, fin),
        pok(p),
        p.len() <= 3,
        0 <= a,
        nlo(p) <= b <= nhi(p),
        mix(set, p, b),
        at_code(is, a, ivs(set, p, b, a, tb, l.back)),
        at_f(fs, a, ivf(set, p, b)),
        a + ivs(set, p, b, a, tb, l.back).len() <= tb,
    ensures
        forall|x: int| a <= x < a + ivs(set, p, b, a, tb, l.back).len() ==> #[trigger] lok(is, fs, sh, x),
    decreases 4 - p.len(), 0x100 - b, 0int,
{
    let q = p.push(b as u8);
    let ch = ncode(set, q, a + 2, tb, l.back);
    let e = a + 2 + ch.len();
    let cbs = seq![Insn::CmpImm { n: 9, imm: b as u32 }, bc(a + 1, Cond::Hi, e)];
    let rest = ivs(set, p, b + 1, e, tb, l.back);
    assert(ivs(set, p, b, a, tb, l.back) == cbs + ch + rest);
    lemma_at_code_split(is, a, cbs + ch, rest);
    lemma_at_code_split(is, a, cbs, ch);
    let cf = nf(set, q);
    let rf = ivf(set, p, b + 1);
    assert(ivf(set, p, b) == seq![bd(), bd()] + cf + rf);
    lemma_at_f_split(fs, a, seq![bd(), bd()] + cf, rf);
    lemma_at_f_split(fs, a, seq![bd(), bd()], cf);
    lemma_qok_push(set, p, b);
    lemma_nf_len(set, q, a + 2, tb, l.back);
    lemma_ivf_len(set, p, b + 1, e, tb, l.back);
    assert(seq![bd(), bd()].len() == 2);
    assert((seq![bd(), bd()] + cf).len() == e - a);
    assert(fs[a + seq![bd(), bd()].len() + 0] == cf[0]);
    assert(fs[a + (seq![bd(), bd()] + cf).len() + 0] == rf[0]);
    lemma_ncode_cert(is, fs, sh, l, set, q, a + 2, tb, fin);
    lemma_ivs_cert(is, fs, sh, l, set, p, b + 1, e, tb, fin);
    lemma_at(is, a, cbs, 0);
    lemma_at(is, a, cbs, 1);
    assert(fs[a + 0] == bd() && fs[a + 1] == bd());
    lemma_br(a + 1, e);
    assert(lok(is, fs, sh, a));
    assert(lok(is, fs, sh, a + 1));
}

// ---- JS7 ----

/// The tails' immediates are 0x80 and 0xBF (`templates::wide_unit`) and
/// the cursor's offsets.
proof fn lemma_tblock_lowered(a: int, n: int, d: int, back: int, fin: int, c: super::btenc::Ctx)
    ensures
        super::btlowered::lowered(tblock(a, n, d, back, fin), c),
    decreases n - d,
{
    if d >= n {
        super::btwide::lemma_adv_lowered(a, n, back, c);
        assert(super::btlowered::lowered(seq![b_to(a + 3 * n, fin)], c));
        super::btlowered::lemma_cat(adv_insns(a, n, back), seq![b_to(a + 3 * n, fin)], c);
    } else {
        assert(super::templates::wide_unit(0x80) && super::templates::wide_unit(0xbf));
        assert(super::btlowered::lowered(tchk(a, d, back), c));
        lemma_tblock_lowered(a + 8, n, d + 1, back, fin, c);
        super::btlowered::lemma_cat(tchk(a, d, back), tblock(a + 8, n, d + 1, back, fin), c);
    }
}

/// JS7 of the tails.
pub(crate) proof fn lemma_tails_lowered(tb: int, back: int, fin: int, c: super::btenc::Ctx)
    ensures
        super::btlowered::lowered(tails(tb, back, fin), c),
{
    lemma_tblock_lowered(tb, 2, 1, back, fin, c);
    lemma_tblock_lowered(tb + 15, 3, 1, back, fin, c);
    lemma_tblock_lowered(tb + 41, 4, 1, back, fin, c);
    super::btlowered::lemma_cat(tblock(tb, 2, 1, back, fin), tblock(tb + 15, 3, 1, back, fin), c);
    super::btlowered::lemma_cat(
        tblock(tb, 2, 1, back, fin) + tblock(tb + 15, 3, 1, back, fin),
        tblock(tb + 41, 4, 1, back, fin),
        c,
    );
}

/// JS7 of a node: its compares' immediates are units from 0x80 to 0xF4,
/// one of the node's range (`templates::wide_unit`), and the cursor's
/// offsets.
pub(crate) proof fn lemma_ncode_lowered(set: spec_fn(u32) -> bool, p: Seq<u8>, a: int, tb: int, back: int, c: super::btenc::Ctx)
    ensures
        super::btlowered::lowered(ncode(set, p, a, tb, back), c),
    decreases 4 - p.len(), 0x101int,
{
    if p.len() > 3 {
        return;
    }
    let j = p.len() as int;
    let h = if j == 0 {
        Seq::<Insn>::empty()
    } else {
        hdr(a, j, back)
    };
    let a1 = a + h.len();
    let lw = seq![Insn::CmpImm { n: 9, imm: nlo(p) as u32 }, bc(a1 + 1, Cond::Lo, back)];
    assert(0x80 <= nlo(p) <= 0xff);
    assert(super::btlowered::lowered(h, c));
    assert(super::btlowered::lowered(lw, c));
    lemma_ivs_lowered(set, p, nlo(p) as int, a1 + 2, tb, back, c);
    super::btlowered::lemma_cat(h, lw, c);
    super::btlowered::lemma_cat(h + lw, ivs(set, p, nlo(p) as int, a1 + 2, tb, back), c);
}

/// JS7 of a node's compares from `b`.
proof fn lemma_ivs_lowered(set: spec_fn(u32) -> bool, p: Seq<u8>, b: int, a: int, tb: int, back: int, c: super::btenc::Ctx)
    requires
        p.len() <= 3,
        nlo(p) <= b,
    ensures
        super::btlowered::lowered(ivs(set, p, b, a, tb, back), c),
    decreases 4 - p.len(), 0x100 - b,
{
    if b > nhi(p) {
        assert(super::btlowered::lowered(seq![b_to(a, back)], c));
        return;
    }
    assert(0x80 <= b <= 0xff);
    if mix(set, p, b) {
        let ch = ncode(set, p.push(b as u8), a + 2, tb, back);
        let cbs = seq![Insn::CmpImm { n: 9, imm: b as u32 }, bc(a + 1, Cond::Hi, a + 2 + ch.len())];
        assert(super::btlowered::lowered(cbs, c));
        lemma_ncode_lowered(set, p.push(b as u8), a + 2, tb, back, c);
        lemma_ivs_lowered(set, p, b + 1, a + 2 + ch.len(), tb, back, c);
        super::btlowered::lemma_cat(cbs, ch, c);
        super::btlowered::lemma_cat(cbs + ch, ivs(set, p, b + 1, a + 2 + ch.len(), tb, back), c);
    } else if runs_on(set, p, b) {
        lemma_ivs_lowered(set, p, b + 1, a, tb, back, c);
    } else {
        let cbs = seq![Insn::CmpImm { n: 9, imm: b as u32 }, bc(a + 1, Cond::Ls, run_to(set, p, b, tb, back))];
        assert(super::btlowered::lowered(cbs, c));
        lemma_ivs_lowered(set, p, b + 1, a + 2, tb, back, c);
        super::btlowered::lemma_cat(cbs, ivs(set, p, b + 1, a + 2, tb, back), c);
    }
}

// ---- The flags rule ----

/// The tail at `a` keeps the flags rule, its first word a landing.
proof fn lemma_tblock_flags(is: Seq<Insn>, a: int, n: int, d: int, back: int, fin: int)
    requires
        2 <= n <= 4,
        1 <= d <= n,
        0 <= a,
        at_code(is, a, tblock(a, n, d, back, fin)),
        a + 8 * (n - d) + 3 * n + 1 < 0x4_0000,
        0 <= back < 0x4_0000,
        0 <= fin < 0x4_0000,
        super::emit::flags::lab(is, back),
        super::emit::flags::lab(is, fin),
    ensures
        super::op::aflags_in(is, a, a + 8 * (n - d) + 3 * n + 1),
        super::emit::flags::lab(is, a),
    decreases n - d,
{
    if d >= n {
        let ad = adv_insns(a, n, back);
        lemma_adv_len(a, n, back);
        lemma_at_code_split(is, a, ad, seq![b_to(a + 3 * n, fin)]);
        super::btwide::lemma_adv_flags(is, a, n, back);
        lemma_at(is, a + 3 * n, seq![b_to(a + 3 * n, fin)], 0);
        lemma_at(is, a, ad, 0);
        lemma_br(a + 3 * n, fin);
        assert(super::op::aflag_at(is, a + 3 * n));
        super::emit::flags::lemma_in_cat(is, a, a + 3 * n, a + 3 * n + 1);
        return;
    }
    let h = tchk(a, d, back);
    let t = tblock(a + 8, n, d + 1, back, fin);
    lemma_at_code_split(is, a, h, t);
    lemma_tblock_len(a + 8, n, d + 1, back, fin);
    lemma_tblock_flags(is, a + 8, n, d + 1, back, fin);
    lemma_at(is, a, h, 0);
    lemma_at(is, a, h, 1);
    lemma_at(is, a, h, 2);
    lemma_at(is, a, h, 3);
    lemma_at(is, a, h, 4);
    lemma_at(is, a, h, 5);
    lemma_at(is, a, h, 6);
    lemma_at(is, a, h, 7);
    lemma_br(a + 2, back);
    lemma_br(a + 5, back);
    lemma_br(a + 7, back);
    assert forall|pc: int| a <= pc < a + 8 implies #[trigger] super::op::aflag_at(is, pc) by {
        assert(pc == a || pc == a + 1 || pc == a + 2 || pc == a + 3 || pc == a + 4 || pc == a + 5 || pc == a + 6
            || pc == a + 7);
    }
    super::emit::flags::lemma_in_cat(is, a, a + 8, a + 8 * (n - d) + 3 * n + 1);
}

/// The tails keep the flags rule, and each tail's first word is a
/// landing.
pub(crate) proof fn lemma_tails_flags(is: Seq<Insn>, tb: int, back: int, fin: int)
    requires
        0 <= tb,
        at_code(is, tb, tails(tb, back, fin)),
        tb + 78 < 0x4_0000,
        0 <= back < 0x4_0000,
        0 <= fin < 0x4_0000,
        super::emit::flags::lab(is, back),
        super::emit::flags::lab(is, fin),
    ensures
        super::op::aflags_in(is, tb, tb + 78),
        forall|n: int, d: int| 2 <= n <= 4 && 1 <= d <= n ==> super::emit::flags::lab(is, #[trigger] tail_at(tb, n, d)),
{
    let (t2, t3, t4) = (tblock(tb, 2, 1, back, fin), tblock(tb + 15, 3, 1, back, fin), tblock(tb + 41, 4, 1, back, fin));
    lemma_tblock_len(tb, 2, 1, back, fin);
    lemma_tblock_len(tb + 15, 3, 1, back, fin);
    lemma_tblock_len(tb + 41, 4, 1, back, fin);
    lemma_at_code_split(is, tb, t2 + t3, t4);
    lemma_at_code_split(is, tb, t2, t3);
    lemma_tblock_flags(is, tb, 2, 1, back, fin);
    lemma_tblock_flags(is, tb + 15, 3, 1, back, fin);
    lemma_tblock_flags(is, tb + 41, 4, 1, back, fin);
    super::emit::flags::lemma_in_cat(is, tb, tb + 15, tb + 41);
    super::emit::flags::lemma_in_cat(is, tb, tb + 41, tb + 78);
    assert forall|n: int, d: int| 2 <= n <= 4 && 1 <= d <= n implies super::emit::flags::lab(
        is,
        #[trigger] tail_at(tb, n, d),
    ) by {
        lemma_tails_at(is, tb, n, d, back, fin);
        lemma_tblock_len(tail_at(tb, n, d), n, d, back, fin);
        lemma_tblock_flags(is, tail_at(tb, n, d), n, d, back, fin);
    }
}

/// What the trie's flags proof takes of the code around a node.
pub(crate) open spec fn nflpre(is: Seq<Insn>, tb: int, back: int, fin: int) -> bool {
    &&& 0 <= tb
    &&& tb + 78 < 0x4_0000
    &&& 0 <= back < 0x4_0000
    &&& forall|n: int, d: int| 2 <= n <= 4 && 1 <= d <= n ==> super::emit::flags::lab(is, #[trigger] tail_at(tb, n, d))
    &&& super::emit::flags::lab(is, back)
}

/// The node for `p` at `a` keeps the flags rule, its first word a
/// landing.
pub(crate) proof fn lemma_ncode_flags(is: Seq<Insn>, set: spec_fn(u32) -> bool, p: Seq<u8>, a: int, tb: int, back: int, fin: int)
    requires
        nflpre(is, tb, back, fin),
        pok(p),
        p.len() <= 3,
        0 <= a,
        at_code(is, a, ncode(set, p, a, tb, back)),
        a + ncode(set, p, a, tb, back).len() <= tb,
    ensures
        super::op::aflags_in(is, a, a + ncode(set, p, a, tb, back).len()),
        super::emit::flags::lab(is, a),
    decreases 4 - p.len(), 0x101int, 0int,
{
    let j = p.len() as int;
    let h = if j == 0 {
        Seq::<Insn>::empty()
    } else {
        hdr(a, j, back)
    };
    let a1 = a + h.len();
    let lw = seq![Insn::CmpImm { n: 9, imm: nlo(p) as u32 }, bc(a1 + 1, Cond::Lo, back)];
    let iv = ivs(set, p, nlo(p) as int, a1 + 2, tb, back);
    assert(ncode(set, p, a, tb, back) == h + lw + iv);
    lemma_at_code_split(is, a, h + lw, iv);
    lemma_at_code_split(is, a, h, lw);
    lemma_ivs_flags(is, set, p, nlo(p) as int, a1 + 2, tb, back, fin);
    lemma_at(is, a1, lw, 0);
    lemma_at(is, a1, lw, 1);
    lemma_br(a1 + 1, back);
    if j > 0 {
        lemma_at(is, a, h, 0);
        lemma_at(is, a, h, 1);
        lemma_at(is, a, h, 2);
        lemma_at(is, a, h, 3);
        lemma_br(a + 2, back);
    }
    assert forall|pc: int| a <= pc < a1 + 2 implies #[trigger] super::op::aflag_at(is, pc) by {
        assert(pc == a || pc == a + 1 || pc == a + 2 || pc == a + 3 || pc == a1 || pc == a1 + 1);
    }
    super::emit::flags::lemma_in_cat(is, a, a1 + 2, a + ncode(set, p, a, tb, back).len());
}

/// The node's compares from `b` at `a` keep the flags rule, the first a
/// landing.
pub(crate) proof fn lemma_ivs_flags(
    is: Seq<Insn>,
    set: spec_fn(u32) -> bool,
    p: Seq<u8>,
    b: int,
    a: int,
    tb: int,
    back: int,
    fin: int,
)
    requires
        nflpre(is, tb, back, fin),
        pok(p),
        p.len() <= 3,
        0 <= a,
        nlo(p) <= b <= nhi(p) + 1,
        at_code(is, a, ivs(set, p, b, a, tb, back)),
        a + ivs(set, p, b, a, tb, back).len() <= tb,
    ensures
        super::op::aflags_in(is, a, a + ivs(set, p, b, a, tb, back).len()),
        super::emit::flags::lab(is, a),
    decreases 4 - p.len(), 0x100 - b, 1int,
{
    if b > nhi(p) {
        assert(ivs(set, p, b, a, tb, back) == seq![b_to(a, back)]);
        lemma_at(is, a, seq![b_to(a, back)], 0);
        lemma_br(a, back);
        assert(super::op::aflag_at(is, a));
        return;
    }
    if mix(set, p, b) {
        lemma_ivs_flags_mix(is, set, p, b, a, tb, back, fin);
        return;
    }
    if runs_on(set, p, b) {
        assert(ivs(set, p, b, a, tb, back) == ivs(set, p, b + 1, a, tb, back));
        lemma_ivs_flags(is, set, p, b + 1, a, tb, back, fin);
        return;
    }
    let to = run_to(set, p, b, tb, back);
    let cbs = seq![Insn::CmpImm { n: 9, imm: b as u32 }, bc(a + 1, Cond::Ls, to)];
    let rest = ivs(set, p, b + 1, a + 2, tb, back);
    assert(ivs(set, p, b, a, tb, back) == cbs + rest);
    lemma_at_code_split(is, a, cbs, rest);
    lemma_ivs_flags(is, set, p, b + 1, a + 2, tb, back, fin);
    lemma_qok_push(set, p, b);
    lemma_at(is, a, cbs, 0);
    lemma_at(is, a, cbs, 1);
    lemma_br(a + 1, to);
    assert(super::emit::flags::lab(is, to));
    assert forall|pc: int| a <= pc < a + 2 implies #[trigger] super::op::aflag_at(is, pc) by {
        assert(pc == a || pc == a + 1);
    }
    super::emit::flags::lemma_in_cat(is, a, a + 2, a + ivs(set, p, b, a, tb, back).len());
}

/// [`lemma_ivs_flags`] at a unit with a child.
proof fn lemma_ivs_flags_mix(
    is: Seq<Insn>,
    set: spec_fn(u32) -> bool,
    p: Seq<u8>,
    b: int,
    a: int,
    tb: int,
    back: int,
    fin: int,
)
    requires
        nflpre(is, tb, back, fin),
        pok(p),
        p.len() <= 3,
        0 <= a,
        nlo(p) <= b <= nhi(p),
        mix(set, p, b),
        at_code(is, a, ivs(set, p, b, a, tb, back)),
        a + ivs(set, p, b, a, tb, back).len() <= tb,
    ensures
        super::op::aflags_in(is, a, a + ivs(set, p, b, a, tb, back).len()),
        super::emit::flags::lab(is, a),
    decreases 4 - p.len(), 0x100 - b, 0int,
{
    let q = p.push(b as u8);
    let ch = ncode(set, q, a + 2, tb, back);
    let e = a + 2 + ch.len();
    let cbs = seq![Insn::CmpImm { n: 9, imm: b as u32 }, bc(a + 1, Cond::Hi, e)];
    let rest = ivs(set, p, b + 1, e, tb, back);
    assert(ivs(set, p, b, a, tb, back) == cbs + ch + rest);
    lemma_at_code_split(is, a, cbs + ch, rest);
    lemma_at_code_split(is, a, cbs, ch);
    lemma_qok_push(set, p, b);
    lemma_ncode_flags(is, set, q, a + 2, tb, back, fin);
    lemma_ivs_flags(is, set, p, b + 1, e, tb, back, fin);
    lemma_at(is, a, cbs, 0);
    lemma_at(is, a, cbs, 1);
    lemma_br(a + 1, e);
    assert forall|pc: int| a <= pc < a + 2 implies #[trigger] super::op::aflag_at(is, pc) by {
        assert(pc == a || pc == a + 1);
    }
    super::emit::flags::lemma_in_cat(is, a, a + 2, e);
    super::emit::flags::lemma_in_cat(is, a, e, a + ivs(set, p, b, a, tb, back).len());
}

// ---- The wide test: the root, then the tails ----

/// The greatest length of a node at depth `j` (35 words at depth 3, each
/// level up 64 units' compares and children, 51 leads at the root).
pub(crate) open spec fn nb(j: int) -> int {
    if j >= 3 {
        135
    } else if j == 2 {
        8775
    } else if j == 1 {
        561735
    } else {
        28648590
    }
}

/// A node's code is as long wherever it is and wherever it branches.
pub(crate) proof fn lemma_ncode_len_eq(
    set: spec_fn(u32) -> bool,
    p: Seq<u8>,
    a1: int,
    tb1: int,
    bk1: int,
    a2: int,
    tb2: int,
    bk2: int,
)
    ensures
        ncode(set, p, a1, tb1, bk1).len() == ncode(set, p, a2, tb2, bk2).len(),
    decreases 4 - p.len(), 0x101int,
{
    if p.len() <= 3 {
        let h = if p.len() == 0 {
            0int
        } else {
            4int
        };
        lemma_ivs_len_eq(set, p, nlo(p) as int, a1 + h + 2, tb1, bk1, a2 + h + 2, tb2, bk2);
    }
}

/// [`lemma_ncode_len_eq`] for a node's compares from `b`.
proof fn lemma_ivs_len_eq(
    set: spec_fn(u32) -> bool,
    p: Seq<u8>,
    b: int,
    a1: int,
    tb1: int,
    bk1: int,
    a2: int,
    tb2: int,
    bk2: int,
)
    ensures
        ivs(set, p, b, a1, tb1, bk1).len() == ivs(set, p, b, a2, tb2, bk2).len(),
    decreases 4 - p.len(), 0x100 - b,
{
    if p.len() > 3 || b < 0 || b > nhi(p) {
    } else if mix(set, p, b) {
        let q = p.push(b as u8);
        lemma_ncode_len_eq(set, q, a1 + 2, tb1, bk1, a2 + 2, tb2, bk2);
        let l = ncode(set, q, a1 + 2, tb1, bk1).len();
        lemma_ivs_len_eq(set, p, b + 1, a1 + 2 + l, tb1, bk1, a2 + 2 + l, tb2, bk2);
    } else if runs_on(set, p, b) {
        lemma_ivs_len_eq(set, p, b + 1, a1, tb1, bk1, a2, tb2, bk2);
    } else {
        lemma_ivs_len_eq(set, p, b + 1, a1 + 2, tb1, bk1, a2 + 2, tb2, bk2);
    }
}

/// A node at depth `p.len()` is at most [`nb`] words.
pub(crate) proof fn lemma_ncode_bound(set: spec_fn(u32) -> bool, p: Seq<u8>, a: int, tb: int, back: int)
    requires
        pok(p),
        p.len() <= 3,
    ensures
        ncode(set, p, a, tb, back).len() <= nb(p.len() as int),
    decreases 4 - p.len(), 0x101int,
{
    let j = p.len() as int;
    let h = if j == 0 {
        0int
    } else {
        4int
    };
    lemma_ivs_bound(set, p, nlo(p) as int, a + h + 2, tb, back);
    let k = if j < 3 {
        2 + nb(j + 1)
    } else {
        2
    };
    let m = nhi(p) + 1 - nlo(p);
    if j == 0 {
        assert(m == 51);
    } else {
        assert(m <= 64);
    }
    let w: int = if j == 0 {
        51
    } else {
        64
    };
    assert(m * k <= w * k) by (nonlinear_arith)
        requires
            m <= w,
            k >= 0,
    ;
    let hs = if j == 0 {
        Seq::<Insn>::empty()
    } else {
        hdr(a, j, back)
    };
    assert(hs.len() == h);
    assert(ncode(set, p, a, tb, back) == hs + seq![
        Insn::CmpImm { n: 9, imm: nlo(p) as u32 },
        bc(a + h + 1, Cond::Lo, back),
    ] + ivs(set, p, nlo(p) as int, a + h + 2, tb, back));
    if j == 0 {
        assert(w * k == 51 * 561737);
    } else if j == 1 {
        assert(w * k == 64 * 8777);
    } else if j == 2 {
        assert(w * k == 64 * 137);
    } else {
        assert(w * k == 64 * 2);
    }
}

/// A node's compares from `b` are at most `(nhi + 1 - b) * (2 + nb(j + 1)) + 1`
/// words.
proof fn lemma_ivs_bound(set: spec_fn(u32) -> bool, p: Seq<u8>, b: int, a: int, tb: int, back: int)
    requires
        pok(p),
        p.len() <= 3,
        nlo(p) <= b <= nhi(p) + 1,
    ensures
        ivs(set, p, b, a, tb, back).len() <= (nhi(p) + 1 - b) * (if p.len() < 3 {
            2 + nb(p.len() as int + 1)
        } else {
            2
        }) + 1,
    decreases 4 - p.len(), 0x100 - b,
{
    let k = if p.len() < 3 {
        2 + nb(p.len() as int + 1)
    } else {
        2
    };
    let m = nhi(p) + 1 - b;
    if b > nhi(p) {
        return;
    }
    assert(m * k == (m - 1) * k + k) by (nonlinear_arith);
    if mix(set, p, b) {
        let q = p.push(b as u8);
        lemma_qok_push(set, p, b);
        lemma_ncode_bound(set, q, a + 2, tb, back);
        let l = ncode(set, q, a + 2, tb, back).len();
        lemma_ivs_bound(set, p, b + 1, a + 2 + l, tb, back);
    } else if runs_on(set, p, b) {
        lemma_ivs_bound(set, p, b + 1, a, tb, back);
    } else {
        lemma_ivs_bound(set, p, b + 1, a + 2, tb, back);
    }
}

/// The root's words.
pub(crate) open spec fn root_len(set: spec_fn(u32) -> bool) -> int {
    ncode(set, Seq::empty(), 0, 0, 0).len() as int
}

/// The wide test's words: the root's, then the tails'.
pub(crate) open spec fn wide_len(set: spec_fn(u32) -> bool) -> int {
    root_len(set) + 78
}

/// The wide test at `q` for the unit at the position, at or above 0x80
/// and in w9: the root, then the tails, to the test's end where the
/// character there is in `set`, else to `back`.
pub(crate) open spec fn wide_insns(set: spec_fn(u32) -> bool, q: int, back: int) -> Seq<Insn> {
    let tb = q + root_len(set);
    ncode(set, Seq::empty(), q, tb, back) + tails(tb, back, tb + 78)
}

/// [`wide_insns`]' parts and length.
pub(crate) proof fn lemma_wide_parts(set: spec_fn(u32) -> bool, q: int, back: int)
    ensures
        ncode(set, Seq::empty(), q, q + root_len(set), back).len() == root_len(set),
        tails(q + root_len(set), back, q + wide_len(set)).len() == 78,
        wide_insns(set, q, back).len() == wide_len(set),
        0 < root_len(set) <= nb(0),
{
    lemma_ncode_len_eq(set, Seq::empty(), q, q + root_len(set), back, 0, 0, 0);
    lemma_ncode_bound(set, Seq::empty(), 0, 0, 0);
    lemma_nf_len(set, Seq::empty(), 0, 0, 0);
    let tb = q + root_len(set);
    lemma_tblock_len(tb, 2, 1, back, tb + 78);
    lemma_tblock_len(tb + 15, 3, 1, back, tb + 78);
    lemma_tblock_len(tb + 41, 4, 1, back, tb + 78);
}

/// What the wide test reads: the character UTF mode reads at `pos`, its
/// end where it is in `set`, else nothing.
pub(crate) open spec fn wide_at(set: spec_fn(u32) -> bool, s: Seq<u8>, pos: int) -> Option<int> {
    match char_at_spec(s, true, pos) {
        Some((v, n)) => if set(v) {
            Some(pos + n)
        } else {
            None
        },
        None => None,
    }
}

/// JS3' of the wide test: from `q` with the unit at the position, at or
/// above 0x80, in w9, to the test's end with the position where
/// [`wide_at`] ends, else to `back` with the position kept; writing only
/// the position, x9, x15 and the flags.
pub(crate) proof fn lemma_wide_run(is: Seq<Insn>, c: Bm, mem: BMem, set: spec_fn(u32) -> bool, q: int, back: int) -> (r: (
    nat,
    Bm,
))
    requires
        at_code(is, q, wide_insns(set, q, back)),
        0 <= q,
        place(q + wide_len(set)),
        place(back),
        c.m.pc == q,
        mok(c, mem),
        c.m.x[9] == mem.subj[c.m.x[2]],
        mem.subj[c.m.x[2]] >= 0x80,
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept2915(r.1, c),
        r.1.m.pc == if wide_at(set, mem.subj, c.m.x[2]) is Some {
            q + wide_len(set)
        } else {
            back
        },
        r.1.m.x[2] == match wide_at(set, mem.subj, c.m.x[2]) {
            Some(e) => e,
            None => c.m.x[2],
        },
{
    let s = mem.subj;
    let pos = c.m.x[2];
    let tb = q + root_len(set);
    let fin = tb + 78;
    lemma_wide_parts(set, q, back);
    let root = ncode(set, Seq::empty(), q, tb, back);
    lemma_at_code_split(is, q, root, tails(tb, back, fin));
    assert(s.subrange(pos, pos) =~= Seq::<u8>::empty());
    let (k, d) = lemma_ncode_run(is, c, mem, set, Seq::empty(), q, tb, back, fin);
    lemma_walk(set, s, pos, 0);
    lemma_gdec(s, pos);
    (k, d)
}

// ---- The wide test's builder ----

/// Appends [`tblock`] at `a` from `d` to `out`.
fn tblock_b(out: &mut Ops, a: usize, n: usize, d: usize, back: usize, fin: usize)
    requires
        2 <= n <= 4,
        1 <= d <= n,
        a + 8 * (n - d) + 3 * n + 1 < 0x4000_0000,
        back < 0x4000_0000,
        fin < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + tblock(a as int, n as int, d as int, back as int, fin as int),
{
    let ghost start = old(out)@;
    let mut i: usize = d;
    let mut at: usize = a;
    while i < n
        invariant
            d <= i <= n <= 4,
            at == a + 8 * (i - d),
            a + 8 * (n - d) + 3 * n + 1 < 0x4000_0000,
            back < 0x4000_0000,
            out.low(),
            start + tblock(a as int, n as int, d as int, back as int, fin as int) == out@ + tblock(
                at as int,
                n as int,
                i as int,
                back as int,
                fin as int,
            ),
        decreases n - i,
    {
        let ghost pre = out@;
        out.push(Op::AddImm { d: 15, n: 2, imm: i as u32 });
        out.push(Op::CmpReg { n: 15, m: 1 });
        out.push(bc_x(at + 2, Cond::Hs, back));
        out.push(Op::LoadUnit { t: 9, m: 15 });
        out.push(Op::CmpWImm { n: 9, imm: 0x80 });
        out.push(bc_x(at + 5, Cond::Lo, back));
        out.push(Op::CmpWImm { n: 9, imm: 0xbf });
        out.push(bc_x(at + 7, Cond::Hi, back));
        proof {
            let h = tchk(at as int, i as int, back as int);
            assert(out@ =~= pre + h);
            assert(tblock(at as int, n as int, i as int, back as int, fin as int) == h + tblock(
                at + 8,
                n as int,
                i + 1,
                back as int,
                fin as int,
            ));
            assert(pre + tblock(at as int, n as int, i as int, back as int, fin as int) =~= out@ + tblock(
                at + 8,
                n as int,
                i + 1,
                back as int,
                fin as int,
            ));
        }
        i += 1;
        at += 8;
    }
    let ghost pre = out@;
    super::btwide::adv_b(out, at, n, back);
    out.push(b_to_x(at + 3 * n, fin));
    proof {
        assert(tblock(at as int, n as int, i as int, back as int, fin as int) == adv_insns(at as int, n as int, back as int)
            + seq![b_to(at + 3 * n, fin as int)]);
        assert(out@ =~= pre + tblock(at as int, n as int, i as int, back as int, fin as int));
    }
}

/// Appends [`tails`] at `tb` to `out`.
fn tails_b(out: &mut Ops, tb: usize, back: usize, fin: usize)
    requires
        tb + 78 < 0x4000_0000,
        back < 0x4000_0000,
        fin < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + tails(tb as int, back as int, fin as int),
{
    let ghost start = old(out)@;
    tblock_b(out, tb, 2, 1, back, fin);
    tblock_b(out, tb + 15, 3, 1, back, fin);
    tblock_b(out, tb + 41, 4, 1, back, fin);
    assert(out@ =~= start + tails(tb as int, back as int, fin as int));
}

/// Appends the wide test at `q` ([`wide_insns`]) to `out`, from the
/// normalized ranges `v` that `set` is ([`exact`]), given the root's
/// length `rl` ([`wide_len_x`]'s, less the tails'), where the tails go:
/// the root is built once more, in place.
pub(crate) fn wide_b(
    out: &mut Ops,
    v: &[(u32, u32)],
    neg: bool,
    q: usize,
    back: usize,
    rl: usize,
    Ghost(set): Ghost<spec_fn(u32) -> bool>,
)
    requires
        q + 28648590 + 78 < 0x4000_0000,
        back < 0x4000_0000,
        wf(v@),
        exact(set, v@, neg),
        rl as int == root_len(set),
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + wide_insns(set, q as int, back as int),
{
    let ghost start = old(out)@;
    proof {
        lemma_wide_parts(set, q as int, back as int);
        lemma_ncode_bound(set, Seq::empty(), 0, 0, 0);
    }
    let mut p: Vec<u8> = Vec::new();
    assert(p@ =~= Seq::<u8>::empty());
    let tb = q + rl;
    let mut t = Ops::new();
    node_b(&mut t, v, neg, &mut p, q, tb, back, Ghost(set));
    out.append(t);
    tails_b(out, tb, back, tb + 78);
    assert(out@ =~= start + wide_insns(set, q as int, back as int));
}

/// [`wide_len`].
pub(crate) fn wide_len_x(v: &[(u32, u32)], neg: bool, Ghost(set): Ghost<spec_fn(u32) -> bool>) -> (r: usize)
    requires
        wf(v@),
        exact(set, v@, neg),
    ensures
        r as int == wide_len(set),
        r <= 28648590 + 78,
{
    proof {
        lemma_wide_parts(set, 0, 0);
    }
    let mut p: Vec<u8> = Vec::new();
    assert(p@ =~= Seq::<u8>::empty());
    let mut t0 = Ops::new();
    node_b(&mut t0, v, neg, &mut p, 0, 0, 0, Ghost(set));
    assert(t0@ =~= ncode(set, Seq::empty(), 0, 0, 0));
    t0.len() + 78
}

/// Appends [`pw_insns`] at `q` to `out`: the class set `ins` of the
/// map's `n` classes, and the wide test of the set `v` (with `neg`,
/// its complement) stands for.
pub(crate) fn pw_b(
    out: &mut Ops,
    ins: &Vec<bool>,
    n: u32,
    v: &[(u32, u32)],
    neg: bool,
    q: usize,
    back: usize,
    Ghost(set): Ghost<spec_fn(u32) -> bool>,
)
    requires
        n <= ins@.len(),
        1 <= n <= 256,
        q < 0x2000_0000,
        back < 0x4000_0000,
        wf(v@),
        exact(set, v@, neg),
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + pw_insns(q as int, ins@, n as int, set, back as int),
{
    let ghost start = old(out)@;
    let ul = super::btvalidate::ut_len_x(ins, n, false);
    let wl = wide_len_x(v, neg, Ghost(set));
    let e = q + 5 + ul;
    let w = e + 1;
    out.push(Op::CmpPosLen);
    out.push(bc_x(q + 1, Cond::Hs, back));
    out.push(Op::LoadUnit { t: 9, m: 2 });
    out.push(Op::CmpWImm { n: 9, imm: 0x80 });
    out.push(bc_x(q + 4, Cond::Hs, w));
    assert(out@ =~= start + pw_head(q as int, back as int, w as int));
    super::btvalidate::ut_b(out, q + 5, ins, n, false, back);
    out.push(b_to_x(e, w + wl));
    wide_b(out, v, neg, w, back, wl - 78, Ghost(set));
    assert(out@ =~= start + pw_insns(q as int, ins@, n as int, set, back as int));
}

// ---- The item's step ----

/// Where the template moves the position ([`pw_at`], with [`pw_set`]) is
/// where the VM's `PropWide` step does (`vm::spec::local_item_spec`: the
/// character UTF mode reads, whatever the mode), given a class map whose
/// set `ins` decides each unit below 0x80 as the property does.
pub(crate) proof fn lemma_pw_at_step(
    p: crate::vm::prog::Program<u8>,
    ins: Seq<bool>,
    mem: BMem,
    pos: int,
    prop: crate::vm::prog::Property,
    negated: bool,
)
    requires
        forall|u: int| 0 <= u < 0x80 ==> #[trigger] ins[mem.cls[u] as int] == crate::vm::spec_prop::prop_char(prop, negated, u as u32),
    ensures
        pw_at(ins, pw_set(prop, negated), mem, pos) == crate::vm::spec::local_item_spec(
            p,
            mem.subj,
            pos,
            crate::vm::prog::Inst::PropWide { prop, negated },
        ),
{
    reveal(char_at_spec);
    let s = mem.subj;
    if 0 <= pos < s.len() && s[pos] < 0x80 {
        let u = s[pos] as int;
        assert(ins[mem.cls[u] as int] == crate::vm::spec_prop::prop_char(prop, negated, u as u32));
        assert(char_at_spec(s, true, pos) == Some((s[pos] as u32, 1int)));
    }
}

// ---- What layer 1's arms take ----

/// The class set `ins` decides each unit below 0x80 as the property does.
pub(crate) open spec fn pw_ins_ok(l: BtLay, ins: Seq<bool>, prop: crate::vm::prog::Property, negated: bool) -> bool {
    &&& ins.len() == l.ncl
    &&& l.cls.len() >= 0x80
    &&& forall|u: int| 0 <= u < 0x80 ==> (#[trigger] l.cls[u] as int) < l.ncl
    &&& forall|u: int| 0 <= u < 0x80 ==> #[trigger] ins[l.cls[u] as int] == crate::vm::spec_prop::prop_char(prop, negated, u as u32)
}

/// What layer 1 asks of a `PropWide` at `k` (`btsim::inst_ok`'s arm):
/// one class set deciding the units below 0x80, a template within
/// `tmpl_len`'s bound with its charge, and no site.
pub(crate) open spec fn pw_ok(p: crate::vm::prog::Program<u8>, l: BtLay, k: int) -> bool {
    &&& p.insts@[k] matches crate::vm::prog::Inst::PropWide { prop, negated }
    &&& crate::vm::unicode::operand_ok(p.insts@[k]->PropWide_prop)
    &&& 1 <= l.ncl <= 256
    &&& l.ins[k].len() == 1
    &&& pw_big(p, l, k)
    &&& l.site[k] == -1
}

/// [`pw_ok`]'s class set and size conjuncts. Opaque (headroom): a proof
/// that reveals `btsim::inst_ok` (`btvalidate::tmpl_b`'s local-item arm
/// among them) need not see their quantifiers and the trie's length.
#[verifier::opaque]
pub(crate) open spec fn pw_big(p: crate::vm::prog::Program<u8>, l: BtLay, k: int) -> bool {
    &&& pw_ins_ok(l, l.ins[k][0], p.insts@[k]->PropWide_prop, p.insts@[k]->PropWide_negated)
    &&& pw_len(l.ins[k][0], l.ncl, pw_set(p.insts@[k]->PropWide_prop, p.insts@[k]->PropWide_negated)) + 2 <= 0x10000
}

/// [`pw_big`]'s definition, for exec code.
pub(crate) proof fn lemma_pw_big(p: crate::vm::prog::Program<u8>, l: BtLay, k: int)
    ensures
        pw_big(p, l, k) == (pw_ins_ok(l, l.ins[k][0], p.insts@[k]->PropWide_prop, p.insts@[k]->PropWide_negated)
            && pw_len(l.ins[k][0], l.ncl, pw_set(p.insts@[k]->PropWide_prop, p.insts@[k]->PropWide_negated)) + 2
            <= 0x10000),
{
    reveal(pw_big);
}

/// The template of the `PropWide` at `k` at `q` (`btsim::body_insns`'
/// arm).
pub(crate) closed spec fn pw_body(p: crate::vm::prog::Program<u8>, l: BtLay, k: int, q: int) -> Seq<Insn> {
    pw_insns(q, l.ins[k][0], l.ncl, pw_set(p.insts@[k]->PropWide_prop, p.insts@[k]->PropWide_negated), l.back)
}

/// The facts of [`pw_body`] (`btcert::body_f`'s arm).
pub(crate) closed spec fn pw_body_f(p: crate::vm::prog::Program<u8>, l: BtLay, k: int) -> Seq<Facts> {
    pw_f(l.ins[k][0], l.ncl, pw_set(p.insts@[k]->PropWide_prop, p.insts@[k]->PropWide_negated))
}

/// [`pw_body`] and its facts: as many, the first [`bd`].
pub(crate) proof fn lemma_pw_body_len(p: crate::vm::prog::Program<u8>, l: BtLay, k: int, q: int)
    requires
        pw_ok(p, l, k),
    ensures
        pw_body(p, l, k, q).len() == pw_body_f(p, l, k).len() == pw_len(
            l.ins[k][0],
            l.ncl,
            pw_set(p.insts@[k]->PropWide_prop, p.insts@[k]->PropWide_negated),
        ),
        pw_body_f(p, l, k)[0] == bd(),
        pw_body(p, l, k, q).len() + 2 <= 0x10000,
{
    reveal(pw_big);
    let set = pw_set(p.insts@[k]->PropWide_prop, p.insts@[k]->PropWide_negated);
    lemma_pw_parts(q, l.ins[k][0], l.ncl, set, l.back);
    lemma_pw_f(l.ins[k][0], l.ncl, set);
}

/// The body at `q` is certified (`btcert::lemma_body`'s arm).
pub(crate) proof fn lemma_pw_body_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    p: crate::vm::prog::Program<u8>,
    k: int,
    q: int,
)
    requires
        pw_ok(p, l, k),
        lctx(is, fs, sh, l),
        0 <= q,
        at_code(is, q, pw_body(p, l, k, q)),
        at_f(fs, q, pw_body_f(p, l, k)),
        q + pw_body(p, l, k, q).len() <= l.back,
        sub(fs[q + pw_body(p, l, k, q).len()], bd()),
    ensures
        forall|x: int| q <= x < q + pw_body(p, l, k, q).len() ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(pw_big);
    lemma_pw_body_len(p, l, k, q);
    let set = pw_set(p.insts@[k]->PropWide_prop, p.insts@[k]->PropWide_negated);
    lemma_pw_cert(is, fs, sh, l, q, l.ins[k][0], l.ncl, set);
}

/// JS7 of the body (`btlowered::lemma_tmpl`'s arm).
pub(crate) proof fn lemma_pw_body_lowered(p: crate::vm::prog::Program<u8>, l: BtLay, k: int, q: int, c: super::btenc::Ctx)
    requires
        pw_ok(p, l, k),
        l.ncl <= c.classes,
    ensures
        super::btlowered::lowered(pw_body(p, l, k, q), c),
{
    reveal(pw_big);
    let set = pw_set(p.insts@[k]->PropWide_prop, p.insts@[k]->PropWide_negated);
    lemma_pw_lowered(q, l.ins[k][0], l.ncl, set, l.back, c);
}

/// The flags rule of the body (`btemit::flags::lemma_body`'s arm, to
/// come).
pub(crate) proof fn lemma_pw_body_flags(is: Seq<Insn>, p: crate::vm::prog::Program<u8>, l: BtLay, k: int, q: int)
    requires
        pw_ok(p, l, k),
        super::btemit::flags::bx(is),
        0 <= q,
        0 <= l.back,
        super::emit::flags::lab(is, l.back),
        at_code(is, q, pw_body(p, l, k, q)),
        super::emit::flags::lab(is, q + pw_body(p, l, k, q).len()),
    ensures
        super::op::aflags_in(is, q, q + pw_body(p, l, k, q).len()),
        super::emit::flags::lab(is, q),
{
    reveal(pw_big);
    lemma_pw_body_len(p, l, k, q);
    let set = pw_set(p.insts@[k]->PropWide_prop, p.insts@[k]->PropWide_negated);
    lemma_pw_flags(is, q, l.ins[k][0], l.ncl, set, l.back);
}

/// JS3' of the body from its head: to its end with the position where the
/// VM's `PropWide` step moves it, else to the backtrack routine with the
/// position kept (`btnative`'s head step, `lemma_body_pw`).
pub(crate) proof fn lemma_pw_body_run(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: crate::vm::prog::Program<u8>,
    l: BtLay,
    k: int,
    q: int,
)
    requires
        pw_ok(p, l, k),
        mem.cls == l.cls,
        at_code(is, q, pw_body(p, l, k, q)),
        c.m.pc == q,
        super::btrun::ut_mem(c, mem, l.ncl),
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= q,
        place(q + pw_body(p, l, k, q).len()),
        place(l.back),
    ensures
        match crate::vm::spec::local_item_spec(p, mem.subj, c.m.x[2], p.insts@[k]) {
            Some(e) => reach2915(is, c, mem, q + pw_body(p, l, k, q).len(), e),
            None => reach2915(is, c, mem, l.back, c.m.x[2]),
        },
{
    reveal(pw_big);
    let prop = p.insts@[k]->PropWide_prop;
    let negated = p.insts@[k]->PropWide_negated;
    let ins = l.ins[k][0];
    lemma_pw_body_len(p, l, k, q);
    assert(0 <= c.m.x[2]) by {
        assert(super::btrun::regs_ok(c.m));
        assert(0 <= c.m.x[2]);
    }
    lemma_pw_run(is, c, mem, q, ins, l.ncl, pw_set(prop, negated), l.back);
    lemma_pw_at_step(p, ins, mem, c.m.x[2], prop, negated);
}

/// A `PropWide`'s body and its facts (`btsim::body_insns`',
/// `btcert::body_f`'s arms): [`pw_body`]'s, as many, from [`bd`].
pub(crate) proof fn lemma_body_pw_eq(p: crate::vm::prog::Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is PropWide,
        0 <= l.ncl,
    ensures
        super::btsim::body_insns(p, l, k, q) == pw_body(p, l, k, q),
        super::btcert::body_f(p, l, k) == pw_body_f(p, l, k),
        super::btcert::body_f(p, l, k).len() == super::btsim::body_insns(p, l, k, q).len(),
        super::btcert::body_f(p, l, k).len() > 0 && super::btcert::body_f(p, l, k)[0] == bd(),
{
    reveal(super::btcert::body_f);
    let set = pw_set(p.insts@[k]->PropWide_prop, p.insts@[k]->PropWide_negated);
    lemma_pw_parts(q, l.ins[k][0], l.ncl, set, l.back);
    lemma_pw_f(l.ins[k][0], l.ncl, set);
}

/// A `PropWide`'s body at `q` is certified (`btcert`'s body arm).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_pw_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    p: crate::vm::prog::Program<u8>,
    k: int,
    q: int,
    e: int,
)
    requires
        super::btcert::body_pre(is, fs, sh, l, p, k, q, e),
        p.insts@[k] is PropWide,
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_body_pw_eq(p, l, k, q);
    reveal(super::btsim::inst_ok);
    lemma_pw_body_cert(is, fs, sh, l, p, k, q);
}

/// The body reads only the instructions of the program (so not its
/// mode).
pub(crate) proof fn lemma_pw_body_same(p: crate::vm::prog::Program<u8>, q: crate::vm::prog::Program<u8>, l: BtLay, k: int)
    requires
        p.insts == q.insts,
    ensures
        forall|a: int| #[trigger] pw_body(p, l, k, a) == pw_body(q, l, k, a),
        pw_body_f(p, l, k) == pw_body_f(q, l, k),
        pw_ok(p, l, k) == pw_ok(q, l, k),
{
    reveal(pw_big);
}

/// The body's words (`btvalidate::tmpl_len`'s arm).
pub(crate) open spec fn pw_blen(p: crate::vm::prog::Program<u8>, l: BtLay, k: int) -> int {
    pw_len(l.ins[k][0], l.ncl, pw_set(p.insts@[k]->PropWide_prop, p.insts@[k]->PropWide_negated))
}

/// `btvalidate::lemma_tmpl_len` for a `PropWide`.
pub(crate) proof fn lemma_tmpl_len_pw(p: crate::vm::prog::Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is PropWide,
        super::btsim::inst_ok(p, l, k),
    ensures
        super::btsim::tmpl(p, l, k).len() == super::btvalidate::tmpl_len(p, l, k),
{
    reveal(pw_big);
    reveal(super::btsim::tmpl);
    assert(pw_ok(p, l, k)) by {
        reveal(super::btsim::inst_ok);
    }
    let q = l.heads[k] + super::btsim::chg_len(l.chg[k]);
    lemma_body_pw_eq(p, l, k, q);
    lemma_pw_body_len(p, l, k, q);
}

/// `run_t`'s step (`vm_run_csm`'s) at a `PropWide`.
proof fn lemma_vm_pw(
    p: crate::vm::prog::Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    mem: BMem,
    cfg: crate::vm::spec::Config,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is PropWide,
        crate::vm::unicode::operand_ok(p.insts@[cfg.pc]->PropWide_prop),
    ensures
        super::btnative::run_t(p, l, v, mem, cfg, st, f) == match crate::vm::spec::local_item_spec(
            p,
            v.s,
            cfg.pos,
            p.insts@[cfg.pc],
        ) {
            Some(e) => super::btnative::run_t(
                p,
                l,
                v,
                mem,
                crate::vm::spec::moved(cfg, cfg.pc + 1, e),
                st,
                (f - 1) as nat,
            ),
            None => super::btnative::back_t(p, l, v, mem, st, (f - 1) as nat),
        },
{
    reveal(crate::vm::spec_propw::propw_local);
    reveal(crate::vm::spec_prop::prop_ok);
    assert(crate::vm::spec::local_item(p.insts@[cfg.pc]));
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_back_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_rep_csm, 1);
}

/// `btutf::reads_ascii`'s step at a `PropWide`: it asks nothing of the
/// unit (`btutf::item_reads_n`), so the reads of where it goes.
proof fn lemma_reads_pw(
    p: crate::vm::prog::Program<u8>,
    v: crate::vm::spec::AttemptView<u8>,
    cfg: crate::vm::spec::Config,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is PropWide,
        crate::vm::unicode::operand_ok(p.insts@[cfg.pc]->PropWide_prop),
    ensures
        super::btutf::reads_ascii(p, v, cfg, st, f) == match crate::vm::spec::local_item_spec(
            p,
            v.s,
            cfg.pos,
            p.insts@[cfg.pc],
        ) {
            Some(e) => super::btutf::reads_ascii(p, v, crate::vm::spec::moved(cfg, cfg.pc + 1, e), st, (f - 1) as nat),
            None => super::btutf::reads_back(p, v, st, (f - 1) as nat),
        },
{
    reveal(crate::vm::spec_propw::propw_local);
    reveal(crate::vm::spec_prop::prop_ok);
    assert(crate::vm::spec::local_item(p.insts@[cfg.pc]));
    super::btutf::lemma_reads_item(p, v, cfg, st, f);
}

/// A `PropWide`'s body: to the next head at the position past the
/// character, else to the backtrack routine, one `run_t` step either way
/// (`btnative`'s head step's arm). It never bails and reads no unit the
/// read set asks of it (`btutf::item_reads_n`), so with the bail class
/// its read set is the next term's.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_pw(
    is: Seq<Insn>,
    mem: BMem,
    p: crate::vm::prog::Program<u8>,
    l: BtLay,
    v: crate::vm::spec::AttemptView<u8>,
    c: Bm,
    cfg: crate::vm::spec::Config,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
) -> (w: super::btnative::Way)
    requires
        super::btsim::bt_code(is, p, l),
        super::btnative::at_body(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] is PropWide,
    ensures
        super::btnative::way_ok(is, mem, p, l, v, c, w, super::btnative::run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    hide(super::btsim::body_insns);
    reveal(pw_big);
    let k = cfg.pc;
    let q = c.m.pc;
    let x2 = c.m.x[2];
    assert(super::btsim::inst_ok(p, l, k));
    lemma_body_pw_eq(p, l, k, q);
    assert(pw_ok(p, l, k)) by {
        reveal(super::btsim::inst_ok);
    }
    assert(super::btsim::falls(p, k));
    super::btnative::lemma_body_code(is, p, l, k);
    super::btnative::lemma_charges(p, l, k);
    assert(k + 1 < p.insts@.len());
    super::btnative::lemma_charges(p, l, k + 1);
    lemma_pw_body_len(p, l, k, q);
    let e0 = q + pw_body(p, l, k, q).len();
    assert(l.heads[k + 1] == e0);
    assert(super::btenc::MAX_WORDS < 0x4_0000);
    lemma_pw_body_run(is, c, mem, p, l, k, q);
    let f1 = (f - 1) as nat;
    lemma_vm_pw(p, l, v, mem, cfg, st, f);
    lemma_reads_pw(p, v, cfg, st, f);
    match crate::vm::spec::local_item_spec(p, v.s, x2, p.insts@[k]) {
        Some(e) => {
            let j = choose|j: nat|
                #[trigger] exec_b(is, c, mem, j) matches Some(d) && j >= 1 && d.m.pc == e0 && d.m.x[2] == e && kept2915(d, c);
            let d = exec_b(is, c, mem, j)->0;
            super::btnative::lemma_core_vars(c, d, mem, p, l, v, st);
            let n2 = crate::vm::spec::moved(cfg, k + 1, e);
            super::btnative::lemma_moved_vars(c.blk, l, cfg, k + 1, e);
            crate::vm::spec_propw::lemma_propw_moves(p, v.s, x2, p.insts@[k]);
            assert(d.m.x[8] == c.m.x[8]);
            assert(super::btnative::at_head(d, mem, p, l, v, n2, st, f1));
            super::btnative::Way { j, e: d, nx: super::btnative::Nx::Head(n2, st, f1) }
        },
        None => {
            let j = choose|j: nat|
                #[trigger] exec_b(is, c, mem, j) matches Some(d) && j >= 1 && d.m.pc == l.back && d.m.x[2] == x2 && kept2915(d, c);
            let d = exec_b(is, c, mem, j)->0;
            super::btnative::lemma_core_vars(c, d, mem, p, l, v, st);
            assert(super::btnative::at_back(d, mem, p, l, v, st, f1));
            super::btnative::Way { j, e: d, nx: super::btnative::Nx::Back(st, f1) }
        },
    }
}

// ---- The property's code points ----

/// The characters a `PropWide { prop, negated }` passes: as UTF mode's
/// `Prop` (`spec_prop::prop_char`).
pub(crate) open spec fn pw_set(prop: crate::vm::prog::Property, negated: bool) -> spec_fn(u32) -> bool {
    |c: u32| crate::vm::spec_prop::prop_char(prop, negated, c)
}

/// The ranges of the code points with `u`, by asking each code point: the
/// slow way, where `class::build_prop` ran out of memory.
fn scan_ranges(u: cg_pcre2_unicode::Property) -> (r: Vec<(u32, u32)>)
    ensures
        wf(r@),
        forall|x: int| 0 <= x <= 0x10ffff ==> #[trigger] covers(r@, x) == cg_pcre2_unicode::props::spec_has_property(x as u32, u),
{
    let mut v: Vec<(u32, u32)> = Vec::new();
    let mut c: u32 = 0;
    while c <= 0x10ffff
        invariant
            c <= 0x11_0000,
            wf(v@),
            forall|i: int| 0 <= i < v@.len() ==> (#[trigger] v@[i]).1 < c,
            forall|x: int| 0 <= x < c ==> #[trigger] covers(v@, x) == cg_pcre2_unicode::props::spec_has_property(x as u32, u),
            forall|x: int| c <= x ==> !#[trigger] covers(v@, x),
        decreases 0x11_0000 - c,
    {
        let h = cg_pcre2_unicode::has_property(c, u);
        let n = v.len();
        let ghost v0 = v@;
        if h && n > 0 && v[n - 1].1 + 1 == c {
            let lo = v[n - 1].0;
            v.set(n - 1, (lo, c));
            proof {
                assert forall|i: int, j: int| 0 <= i < j < v@.len() implies (#[trigger] v@[i]).1 + 1 < (
                #[trigger] v@[j]).0 by {
                    assert(v@[i] == v0[i]);
                    assert(v@[j].0 == v0[j].0);
                }
                assert forall|x: int| 0 <= x < c + 1 implies #[trigger] covers(v@, x)
                    == cg_pcre2_unicode::props::spec_has_property(x as u32, u) by {
                    if x == c {
                        assert(in_range(v@[n - 1], x));
                    } else if covers(v@, x) {
                        let k = choose|k: int| 0 <= k < v@.len() && #[trigger] in_range(v@[k], x);
                        if k == n - 1 {
                            assert(in_range(v0[k], x));
                        } else {
                            assert(v@[k] == v0[k]);
                            assert(in_range(v0[k], x));
                        }
                        assert(covers(v0, x));
                    } else if covers(v0, x) {
                        let k = choose|k: int| 0 <= k < v0.len() && #[trigger] in_range(v0[k], x);
                        if k == n - 1 {
                            assert(in_range(v@[k], x));
                        } else {
                            assert(v@[k] == v0[k]);
                            assert(in_range(v@[k], x));
                        }
                        assert(covers(v@, x));
                    }
                }
                assert forall|x: int| c + 1 <= x implies !#[trigger] covers(v@, x) by {
                    if covers(v@, x) {
                        let k = choose|k: int| 0 <= k < v@.len() && #[trigger] in_range(v@[k], x);
                        if k != n - 1 {
                            assert(v@[k] == v0[k]);
                        }
                    }
                }
            }
        } else if h {
            v.push((c, c));
            proof {
                assert forall|i: int, j: int| 0 <= i < j < v@.len() implies (#[trigger] v@[i]).1 + 1 < (
                #[trigger] v@[j]).0 by {
                    assert(v@[i] == v0[i]);
                    if j < n {
                        assert(v@[j] == v0[j]);
                    } else {
                        assert(v0[i].1 < c);
                        if i == n - 1 {
                            assert(v0[i].1 + 1 != c);
                        } else {
                            assert(v0[i].1 + 1 < v0[n - 1].0);
                            assert(v0[n - 1].0 <= v0[n - 1].1);
                        }
                    }
                }
                assert forall|x: int| 0 <= x < c + 1 implies #[trigger] covers(v@, x)
                    == cg_pcre2_unicode::props::spec_has_property(x as u32, u) by {
                    if x == c {
                        assert(in_range(v@[n as int], x));
                    } else if covers(v@, x) {
                        let k = choose|k: int| 0 <= k < v@.len() && #[trigger] in_range(v@[k], x);
                        if k < n {
                            assert(v@[k] == v0[k]);
                            assert(in_range(v0[k], x));
                        }
                        assert(covers(v0, x));
                    } else if covers(v0, x) {
                        let k = choose|k: int| 0 <= k < v0.len() && #[trigger] in_range(v0[k], x);
                        assert(v@[k] == v0[k]);
                        assert(in_range(v@[k], x));
                        assert(covers(v@, x));
                    }
                }
                assert forall|x: int| c + 1 <= x implies !#[trigger] covers(v@, x) by {
                    if covers(v@, x) {
                        let k = choose|k: int| 0 <= k < v@.len() && #[trigger] in_range(v@[k], x);
                        if k < n {
                            assert(v@[k] == v0[k]);
                        }
                    }
                }
            }
        } else {
            proof {
                assert(!covers(v@, c as int));
                assert forall|x: int| c + 1 <= x implies !#[trigger] covers(v@, x) by {
                    assert(c <= x);
                }
            }
        }
        c += 1;
    }
    v
}

/// The normalized ranges of `prop`'s code points, [`pw_set`] with
/// `negated` ([`exact`]), never `None` for a property whose operand
/// converts: the process's cached ranges (`class::cached_ranges`) for
/// a property whose cache states them exactly, else `class::build_prop`'s,
/// else (memory ran out) [`scan_ranges`]'.
pub(crate) fn pw_ranges_total(prop: crate::vm::prog::Property, _negated: bool) -> (r: Option<Vec<(u32, u32)>>)
    ensures
        r matches Some(v) ==> wf(v@) && exact(pw_set(prop, _negated), v@, _negated),
        r is None ==> !crate::vm::unicode::operand_ok(prop),
{
    let u = match crate::vm::unicode::operand_of(prop) {
        Ok(u) => u,
        Err(_) => {
            return None;
        },
    };
    // The process's cached ranges where their contract is exact
    // (`class::cached_ranges`, S-s4-24: all but a union of categories,
    // whose cache states only the ASCII code points), else built here.
    let cached = match u {
        cg_pcre2_unicode::Property::Group(_)
        | cg_pcre2_unicode::Property::LAmp
        | cg_pcre2_unicode::Property::Xan
        | cg_pcre2_unicode::Property::Xwd => None,
        _ => crate::linear::class::cached_ranges(u),
    };
    assert(cached matches Some(s) ==> cg_pcre2_syntax::ir::normal(s@, crate::linear::class::MAX_UNICODE)
        && crate::linear::class::exact_for(s@, u));
    let v: Vec<(u32, u32)> = match cached {
        Some(s) => vstd::slice::slice_to_vec(s),
        None => match crate::linear::class::build_prop(u) {
            Some(b) => b.into_vec(),
            None => scan_ranges(u),
        },
    };
    proof {
        reveal(crate::vm::spec_prop::prop_char);
        assert forall|c: u32| c <= 0x10ffff implies #[trigger] pw_set(prop, _negated)(c) == (covers(v@, c as int)
            != _negated) by {
            assert(covers(v@, c as int) == cg_pcre2_unicode::props::spec_has_property((c as int) as u32, u));
        }
    }
    Some(v)
}

// ---- Layer 1's exec arms (`btvalidate`'s dispatch) ----

/// [`pw_ok`] of the `PropWide` at `k`, computed (`inst_ok_x`'s arm).
pub(crate) fn pw_inst_ok_x(p: &crate::vm::prog::Program<u8>, l: &super::btvalidate::BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is PropWide,
    ensures
        r == super::btsim::inst_ok(*p, l.lay(), k as int),
{
    let r = pw_ok_x(p, l, k);
    proof {
        reveal(super::btsim::inst_ok);
    }
    r
}

/// [`pw_ok`], computed.
pub(crate) fn pw_ok_x(p: &crate::vm::prog::Program<u8>, l: &super::btvalidate::BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is PropWide,
    ensures
        r == pw_ok(*p, l.lay(), k as int),
{
    proof {
        lemma_pw_big(*p, l.lay(), k as int);
    }
    let ghost lay = l.lay();
    let (prop, negated) = match p.insts[k] {
        crate::vm::prog::Inst::PropWide { prop, negated } => (prop, negated),
        _ => {
            return false;
        },
    };
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    if site != u32::MAX {
        return false;
    }
    if !crate::vm::unicode::operand_known(prop) {
        return false;
    }
    let _pi = super::btprop::prop_item_x(crate::vm::prog::Inst::Prop { prop, negated });
    proof {
        reveal(crate::vm::spec_prop::prop_local);
        reveal(crate::vm::spec_prop::prop_ok);
    }
    assert(_pi);
    if l.ins[k].len() != 1 {
        assert(lay.ins[k as int].len() == l.ins@[k as int]@.len());
        return false;
    }
    let ins = &l.ins[k][0];
    assert(lay.ins[k as int][0] == ins@);
    assert(ins@.len() == l.ncl);
    assert(lay.cls == l.cls@);
    if l.cls.len() < 0x80 {
        return false;
    }
    let mut u: usize = 0;
    while u < 0x80
        invariant
            u <= 0x80,
            l.cls@.len() >= 0x80,
            ins@.len() == l.ncl,
            lay == l.lay(),
            l.sized(*p),
            k < p.insts@.len(),
            k < lay.ins.len(),
            p.insts@[k as int] == (crate::vm::prog::Inst::PropWide { prop, negated }),
            crate::vm::unicode::operand_ok(prop),
            lay.site[k as int] == -1,
            lay.ins[k as int].len() == 1,
            lay.ins[k as int][0] == ins@,
            lay.cls == l.cls@,
            super::btprop::prop_item(crate::vm::prog::Inst::Prop { prop, negated }),
            forall|x: int| 0 <= x < u ==> (#[trigger] l.cls@[x] as int) < l.ncl,
            forall|x: int|
                0 <= x < u ==> #[trigger] ins@[l.cls@[x] as int] == crate::vm::spec_prop::prop_char(prop, negated, x as u32),
        decreases 0x80 - u,
    {
        proof {
            lemma_pw_big(*p, lay, k as int);
        }
        let c = l.cls[u] as u32;
        if c >= l.ncl {
            return false;
        }
        let want = super::btprop::prop_unit_x(prop, negated, u as u32);
        if ins[c as usize] != want {
            proof {
                let x = u as int;
                assert((x as u32) == u as u32);
                assert(ins@[l.cls@[x] as int] != crate::vm::spec_prop::prop_char(prop, negated, x as u32));
                assert(lay.ins[k as int][0][lay.cls[x] as int] != crate::vm::spec_prop::prop_char(prop, negated, x as u32));
            }
            return false;
        }
        u += 1;
    }
    let v = match pw_ranges_total(prop, negated) {
        Some(v) => v,
        None => {
            return false;
        },
    };
    let ul = super::btvalidate::ut_len_x(ins, l.ncl, false);
    let wl = wide_len_x(v.as_slice(), negated, Ghost(pw_set(prop, negated)));
    ul + wl + 8 <= 0x10000
}

/// A `PropWide` whose operand the tables take: the class map separates
/// its units below 0x80 as the property does (`btsim::tests_ok`'s arm,
/// its one unit test `btsim::unit_ok`'s `u < 0x80 && prop_char(..)`), so
/// that the layout's class set for it is the generic one
/// (`btvalidate::item_sets_x`) and decides those units ([`pw_ins_ok`]).
pub(crate) open spec fn pw_tested(inst: crate::vm::prog::Inst) -> bool {
    &&& inst is PropWide
    &&& super::btprop::prop_item(
        crate::vm::prog::Inst::Prop { prop: inst->PropWide_prop, negated: inst->PropWide_negated },
    )
}

/// [`pw_tested`], computed (the class map's and the layout builder's
/// arms).
pub(crate) fn pw_tested_x(inst: crate::vm::prog::Inst) -> (r: bool)
    ensures
        r == pw_tested(inst),
{
    match inst {
        crate::vm::prog::Inst::PropWide { prop, negated } => super::btprop::prop_item_x(
            crate::vm::prog::Inst::Prop { prop, negated },
        ),
        _ => false,
    }
}

/// The `PropWide` at `k`'s template length with its charge
/// (`tmpl_len_x`'s arm).
pub(crate) fn pw_tmpl_len_x(p: &crate::vm::prog::Program<u8>, l: &super::btvalidate::BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is PropWide,
        super::btsim::inst_ok(*p, l.lay(), k as int),
    ensures
        r as int == super::btvalidate::tmpl_len(*p, l.lay(), k as int),
        r <= 0x10000,
{
    proof {
        lemma_pw_big(*p, l.lay(), k as int);
    }
    let ghost lay = l.lay();
    assert(lay.chg[k as int] == l.chg@[k as int] as int);
    proof {
        reveal(super::btsim::inst_ok);
        assert(pw_ok(*p, lay, k as int));
        lemma_pw_body_len(*p, lay, k as int, 0);
    }
    let (prop, negated) = match p.insts[k] {
        crate::vm::prog::Inst::PropWide { prop, negated } => (prop, negated),
        _ => {
            return 0;
        },
    };
    let ins = &l.ins[k][0];
    assert(lay.ins[k as int][0] == ins@);
    let v = match pw_ranges_total(prop, negated) {
        Some(v) => v,
        None => {
            return 0;
        },
    };
    let ul = super::btvalidate::ut_len_x(ins, l.ncl, false);
    let wl = wide_len_x(v.as_slice(), negated, Ghost(pw_set(prop, negated)));
    let c: usize = if l.chg[k] > 0 {
        2
    } else {
        0
    };
    c + 6 + ul + wl
}

/// Appends the body of the `PropWide` at `k` at `q` to `out`
/// (`tmpl_b`'s arm).
pub(crate) fn pw_body_b(
    out: &mut Ops,
    p: &crate::vm::prog::Program<u8>,
    l: &super::btvalidate::BtLayout,
    k: usize,
    q: usize,
)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is PropWide,
        super::btsim::inst_ok(*p, l.lay(), k as int),
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::body_insns(*p, l.lay(), k as int, q as int),
{
    proof {
        lemma_pw_big(*p, l.lay(), k as int);
    }
    let ghost lay = l.lay();
    proof {
        lemma_body_pw_eq(*p, lay, k as int, q as int);
        reveal(super::btsim::inst_ok);
        assert(pw_ok(*p, lay, k as int));
    }
    let (prop, negated) = match p.insts[k] {
        crate::vm::prog::Inst::PropWide { prop, negated } => (prop, negated),
        _ => {
            return;
        },
    };
    let ins = &l.ins[k][0];
    assert(lay.ins[k as int][0] == ins@);
    let v = match pw_ranges_total(prop, negated) {
        Some(v) => v,
        None => {
            return;
        },
    };
    pw_b(out, ins, l.ncl, v.as_slice(), negated, q, l.back, Ghost(pw_set(prop, negated)));
}

// ---- The item's template: a unit below 0x80 through the class map, a
// wider one through the wide test ----

/// The item's head at `q`: to `back` at the window's end, the unit, to
/// the wide test at `w` where it is at or above 0x80.
pub(crate) open spec fn pw_head(q: int, back: int, w: int) -> Seq<Insn> {
    seq![
        Insn::CmpX2X1,
        bc(q + 1, Cond::Hs, back),
        Insn::LdrbSubject { t: 9, m: 2 },
        Insn::CmpImm { n: 9, imm: 0x80 },
        bc(q + 4, Cond::Hs, w),
    ]
}

/// The item's words.
pub(crate) open spec fn pw_len(ins: Seq<bool>, n: int, set: spec_fn(u32) -> bool) -> int {
    6 + super::btsim::ut_len(ins, n, false) + wide_len(set)
}

/// The template of `PropWide` at `q` (BT-propw): the head; the class
/// map's unit test of the class set `ins` (of the map's `n`, no bail
/// compare: the unit is below 0x80), then `b` to the end; the wide test.
pub(crate) open spec fn pw_insns(q: int, ins: Seq<bool>, n: int, set: spec_fn(u32) -> bool, back: int) -> Seq<Insn> {
    let e = q + 5 + super::btsim::ut_len(ins, n, false);
    let w = e + 1;
    pw_head(q, back, w) + super::btsim::ut_insns(q + 5, ins, n, false, back) + seq![b_to(e, w + wide_len(set))]
        + wide_insns(set, w, back)
}

/// [`pw_insns`]' parts.
pub(crate) proof fn lemma_pw_parts(q: int, ins: Seq<bool>, n: int, set: spec_fn(u32) -> bool, back: int)
    requires
        0 <= n,
    ensures
        pw_insns(q, ins, n, set, back).len() == pw_len(ins, n, set),
        super::btsim::ut_insns(q + 5, ins, n, false, back).len() == super::btsim::ut_len(ins, n, false),
{
    super::btrep::lemma_ut_len(q + 5, ins, n, false, back);
    lemma_wide_parts(set, q + 6 + super::btsim::ut_len(ins, n, false), back);
}

/// From `c` the code reaches `to` with the position at `pos`, writing
/// only the position, x9, x15 and the flags.
pub(crate) open spec fn reach2915(is: Seq<Insn>, c: Bm, mem: BMem, to: int, pos: int) -> bool {
    exists|k: nat|
        #[trigger] exec_b(is, c, mem, k) matches Some(d) && k >= 1 && d.m.pc == to && d.m.x[2] == pos && kept2915(d, c)
}

/// Where the item moves the position from `pos`: past a unit below 0x80
/// whose class is in `ins`; past the character UTF mode reads at a wider
/// one, where it is in `set` ([`wide_at`]); else nowhere.
pub(crate) open spec fn pw_at(ins: Seq<bool>, set: spec_fn(u32) -> bool, mem: BMem, pos: int) -> Option<int> {
    let s = mem.subj;
    if !(0 <= pos < s.len()) {
        None
    } else if s[pos] < 0x80 {
        if ins[mem.cls[s[pos] as int] as int] {
            Some(pos + 1)
        } else {
            None
        }
    } else {
        wide_at(set, s, pos)
    }
}

/// JS3' of the item's template at `q`: to its end with the position where
/// [`pw_at`] moves it, else to `back` with the position kept.
pub(crate) proof fn lemma_pw_run(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    q: int,
    ins: Seq<bool>,
    n: int,
    set: spec_fn(u32) -> bool,
    back: int,
)
    requires
        at_code(is, q, pw_insns(q, ins, n, set, back)),
        c.m.pc == q,
        super::btrun::ut_mem(c, mem, n),
        0 <= c.m.x[2],
        c.m.x[1] < 0x8000_0000_0000_0000,
        1 <= n <= 256,
        ins.len() == n,
        0 <= q,
        place(q + pw_len(ins, n, set)),
        place(back),
    ensures
        match pw_at(ins, set, mem, c.m.x[2]) {
            Some(e) => reach2915(is, c, mem, q + pw_len(ins, n, set), e),
            None => reach2915(is, c, mem, back, c.m.x[2]),
        },
{
    let s = mem.subj;
    let x2 = c.m.x[2];
    let ul = super::btsim::ut_len(ins, n, false);
    let e = q + 5 + ul;
    let w = e + 1;
    let fin = w + wide_len(set);
    lemma_pw_parts(q, ins, n, set, back);
    let hd = pw_head(q, back, w);
    let ut = super::btsim::ut_insns(q + 5, ins, n, false, back);
    let bj = seq![b_to(e, fin)];
    let wd = wide_insns(set, w, back);
    lemma_wide_parts(set, w, back);
    assert(pw_insns(q, ins, n, set, back) == hd + ut + bj + wd);
    lemma_at_code_split(is, q, hd + ut + bj, wd);
    lemma_at_code_split(is, q, hd + ut, bj);
    lemma_at_code_split(is, q, hd, ut);
    lemma_at(is, q, hd, 0);
    lemma_at(is, q, hd, 1);
    super::btrun::lemma_s_cmp21(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Hs, back);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    assert(kept2915(c2, c));
    if x2 >= s.len() {
        assert(exec_b(is, c, mem, 2) matches Some(d) && d.m.pc == back && d.m.x[2] == x2 && kept2915(d, c));
        return;
    }
    lemma_at(is, q, hd, 2);
    lemma_at(is, q, hd, 3);
    lemma_at(is, q, hd, 4);
    assert(c2.m.pc == q + 2);
    lemma_s_ldrb(is, c2, mem, 9, 2);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    let u = s[x2];
    assert(c3.m.x[9] == u && c3.m.pc == q + 3);
    assert(at_code(is, q + 3, seq![Insn::CmpImm { n: 9, imm: 0x80 }, bc(q + 4, Cond::Hs, w)])) by {
        lemma_at(is, q, hd, 3);
        lemma_at(is, q, hd, 4);
    }
    let r5 = lemma_cb9(is, c3, mem, q + 3, 0x80, Cond::Hs, w);
    let c5 = r5.1;
    lemma_then(is, c, c3, c5, mem, 3, 2);
    assert(kept2915(c5, c));
    if u >= 0x80 {
        assert(c5.m.pc == w);
        let r6 = lemma_wide_run(is, c5, mem, set, w, back);
        let c6 = r6.1;
        lemma_then(is, c, c5, c6, mem, 5, r6.0);
        assert(kept2915(c6, c));
        assert(exec_b(is, c, mem, (5 + r6.0) as nat) matches Some(d) && d.m.pc == c6.m.pc && d.m.x[2] == c6.m.x[2]
            && kept2915(d, c));
        return;
    }
    assert(c5.m.pc == q + 5);
    super::btrun::lemma_ut(is, c5, mem, q + 5, ins, n, false, back);
    assert(!super::btrun::ut_bail(c5, mem, n, false));
    assert(super::btrun::ut_pass(c5, mem, ins) == (pw_at(ins, set, mem, x2) is Some));
    if super::btrun::ut_pass(c5, mem, ins) {
        let k = choose|k: nat|
            #[trigger] exec_b(is, c5, mem, k) matches Some(d) && d.m.pc == e && d.m.x[2] == x2 + 1
                && super::btrun::kept29(d, c5);
        let d = exec_b(is, c5, mem, k)->0;
        lemma_at(is, e, bj, 0);
        lemma_s_b(is, d, mem, fin);
        let d2 = exec_b(is, d, mem, 1)->0;
        lemma_then(is, c5, d, d2, mem, k, 1);
        lemma_then(is, c, c5, d2, mem, 5, (k + 1) as nat);
        assert(exec_b(is, c, mem, (5 + k + 1) as nat) matches Some(dd) && dd.m.pc == fin && dd.m.x[2] == x2 + 1
            && kept2915(dd, c));
    } else {
        let k = choose|k: nat|
            #[trigger] exec_b(is, c5, mem, k) matches Some(d) && d.m.pc == back && d.m.x[2] == x2
                && super::btrun::kept29(d, c5);
        let d = exec_b(is, c5, mem, k)->0;
        lemma_then(is, c, c5, d, mem, 5, k);
        assert(exec_b(is, c, mem, (5 + k) as nat) matches Some(dd) && dd.m.pc == back && dd.m.x[2] == x2 && kept2915(
            dd,
            c,
        ));
    }
}

// ---- The item's JS1 and JS2 ----

/// The facts of [`wide_insns`]: the root's, then the tails'.
pub(crate) open spec fn wide_f(set: spec_fn(u32) -> bool) -> Seq<Facts> {
    nf(set, Seq::empty()) + tails_f()
}

/// [`wide_f`]'s length and first facts.
pub(crate) proof fn lemma_wide_f(set: spec_fn(u32) -> bool)
    ensures
        wide_f(set).len() == wide_len(set),
        nf(set, Seq::empty()).len() == root_len(set),
        wide_f(set)[0] == bd(),
{
    lemma_nf_len(set, Seq::empty(), 0, 0, 0);
    lemma_tblock_f(2, 1);
    lemma_tblock_f(3, 1);
    lemma_tblock_f(4, 1);
    lemma_wide_parts(set, 0, 0);
}

/// The wide test at `w` is certified (JS1, JS2), given the facts after it.
pub(crate) proof fn lemma_wide_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, set: spec_fn(u32) -> bool, w: int)
    requires
        lctx(is, fs, sh, l),
        0 <= w,
        at_code(is, w, wide_insns(set, w, l.back)),
        at_f(fs, w, wide_f(set)),
        w + wide_len(set) <= l.back,
        sub(fs[w + wide_len(set)], bd()),
    ensures
        forall|x: int| w <= x < w + wide_len(set) ==> #[trigger] lok(is, fs, sh, x),
{
    let tb = w + root_len(set);
    let fin = tb + 78;
    lemma_wide_parts(set, w, l.back);
    lemma_wide_f(set);
    let rt = ncode(set, Seq::empty(), w, tb, l.back);
    lemma_at_code_split(is, w, rt, tails(tb, l.back, fin));
    lemma_at_f_split(fs, w, nf(set, Seq::empty()), tails_f());
    lemma_tails_cert(is, fs, sh, l, tb, fin);
    lemma_ncode_cert(is, fs, sh, l, set, Seq::empty(), w, tb, fin);
}

/// The facts of [`pw_insns`] (`btcert::body_f`'s arm): the head's as
/// `btwany::lead_f`'s, the unit test's from [`bd`], `bd` at the jump, the
/// wide test's.
pub(crate) open spec fn pw_f(ins: Seq<bool>, n: int, set: spec_fn(u32) -> bool) -> Seq<Facts> {
    seq![bd(), fcf(bd()), ltf(bd()), bd(), bd()] + super::btcert::ut_f(ins, n, false, bd()) + seq![bd()] + wide_f(set)
}

/// [`pw_f`]'s length and first facts.
pub(crate) proof fn lemma_pw_f(ins: Seq<bool>, n: int, set: spec_fn(u32) -> bool)
    requires
        0 <= n,
    ensures
        pw_f(ins, n, set).len() == pw_len(ins, n, set),
        pw_f(ins, n, set)[0] == bd(),
{
    super::btcert::lemma_ut_f(ins, n, false, bd());
    lemma_wide_f(set);
}

/// What [`lemma_pw_cert`] takes of its context.
pub(crate) open spec fn pw_cpre(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    q: int,
    ins: Seq<bool>,
    n: int,
    set: spec_fn(u32) -> bool,
) -> bool {
    &&& lctx(is, fs, sh, l)
    &&& 1 <= n <= 256
    &&& 0 <= q
    &&& at_code(is, q, pw_insns(q, ins, n, set, l.back))
    &&& at_f(fs, q, pw_f(ins, n, set))
    &&& q + pw_len(ins, n, set) <= l.back
    &&& sub(fs[q + pw_len(ins, n, set)], bd())
}

/// The template at `q` is certified (JS1, JS2): every word in the
/// profile, in bounds under its facts, keeping them along each edge, and
/// every branch forward but to the backtrack routine.
pub(crate) proof fn lemma_pw_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    q: int,
    ins: Seq<bool>,
    n: int,
    set: spec_fn(u32) -> bool,
)
    requires
        pw_cpre(is, fs, sh, l, q, ins, n, set),
    ensures
        forall|x: int| q <= x < q + pw_len(ins, n, set) ==> #[trigger] lok(is, fs, sh, x),
{
    let back = l.back;
    let ul = super::btsim::ut_len(ins, n, false);
    let e = q + 5 + ul;
    let w = e + 1;
    let fin = w + wide_len(set);
    lemma_pw_parts(q, ins, n, set, back);
    super::btcert::lemma_ut_f(ins, n, false, bd());
    lemma_wide_f(set);
    lemma_wide_parts(set, w, back);
    let hd = pw_head(q, back, w);
    let ut = super::btsim::ut_insns(q + 5, ins, n, false, back);
    let bj = seq![b_to(e, fin)];
    let wd = wide_insns(set, w, back);
    assert(pw_insns(q, ins, n, set, back) == hd + ut + bj + wd);
    lemma_at_code_split(is, q, hd + ut + bj, wd);
    lemma_at_code_split(is, q, hd + ut, bj);
    lemma_at_code_split(is, q, hd, ut);
    let hf = seq![bd(), fcf(bd()), ltf(bd()), bd(), bd()];
    let uf = super::btcert::ut_f(ins, n, false, bd());
    let jf = seq![bd()];
    lemma_at_f_split(fs, q, hf + uf + jf, wide_f(set));
    lemma_at_f_split(fs, q, hf + uf, jf);
    lemma_at_f_split(fs, q, hf, uf);
    // The wide test.
    assert(fs[w + 0] == wide_f(set)[0]);
    lemma_wide_cert(is, fs, sh, l, set, w);
    // The jump to the end.
    lemma_at(is, e, bj, 0);
    assert(fs[e + 0] == jf[0]);
    lemma_br(e, fin);
    assert(lok(is, fs, sh, e));
    // The unit test.
    assert(fs[e] == bd());
    super::btcert::lemma_ut(is, fs, sh, l, q + 5, ins, n, false, back, bd());
    // The head.
    assert(fs[q + 5] == uf[0]);
    assert forall|j: int| 0 <= j < hf.len() implies #[trigger] fs[q + j] == hf[j] by {
        assert(fs[q + j] == (hf + uf)[j]);
    }
    lemma_pw_head_cert(is, fs, sh, l, q, w);
    assert forall|x: int| q <= x < q + pw_len(ins, n, set) implies #[trigger] lok(is, fs, sh, x) by {
        if x < q + 5 {
        } else if x < e {
        } else if x == e {
        } else {
        }
    }
}

/// The head ([`pw_head`]) at `q` is certified, given [`bd`] after it and
/// at the wide test `w`.
#[verifier::spinoff_prover]
proof fn lemma_pw_head_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, w: int)
    requires
        lctx(is, fs, sh, l),
        0 <= q,
        q + 5 <= w < l.back,
        at_code(is, q, pw_head(q, l.back, w)),
        at_f(fs, q, seq![bd(), fcf(bd()), ltf(bd()), bd(), bd()]),
        fs[q + 5] == bd(),
        fs[w] == bd(),
    ensures
        forall|x: int| q <= x < q + 5 ==> #[trigger] lok(is, fs, sh, x),
{
    let hd = pw_head(q, l.back, w);
    let hf = seq![bd(), fcf(bd()), ltf(bd()), bd(), bd()];
    lemma_at(is, q, hd, 0);
    lemma_at(is, q, hd, 1);
    lemma_at(is, q, hd, 2);
    lemma_at(is, q, hd, 3);
    lemma_at(is, q, hd, 4);
    assert(fs[q + 0] == hf[0] && fs[q + 1] == hf[1] && fs[q + 2] == hf[2] && fs[q + 3] == hf[3] && fs[q + 4] == hf[4]);
    lemma_br(q + 1, l.back);
    lemma_br(q + 4, w);
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 3));
    assert(lok(is, fs, sh, q + 4));
    assert forall|x: int| q <= x < q + 5 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == q || x == q + 1 || x == q + 2 || x == q + 3 || x == q + 4);
    }
}

// ---- The item's JS7 and flags rule ----

/// JS7 of the wide test: its immediates are units from 0x80 to 0xF4
/// (`templates::wide_unit`) and the cursor's offsets.
pub(crate) proof fn lemma_wide_lowered(set: spec_fn(u32) -> bool, w: int, back: int, c: super::btenc::Ctx)
    ensures
        super::btlowered::lowered(wide_insns(set, w, back), c),
{
    let tb = w + root_len(set);
    lemma_ncode_lowered(set, Seq::empty(), w, tb, back, c);
    lemma_tails_lowered(tb, back, tb + 78, c);
    super::btlowered::lemma_cat(ncode(set, Seq::empty(), w, tb, back), tails(tb, back, tb + 78), c);
}

/// JS7 of the template: the class map's compares (`btlowered`'s unit
/// test), 0x80 and the wide test's.
pub(crate) proof fn lemma_pw_lowered(q: int, ins: Seq<bool>, n: int, set: spec_fn(u32) -> bool, back: int, c: super::btenc::Ctx)
    requires
        1 <= n <= c.classes,
        n <= 256,
    ensures
        super::btlowered::lowered(pw_insns(q, ins, n, set, back), c),
{
    let ul = super::btsim::ut_len(ins, n, false);
    let e = q + 5 + ul;
    let w = e + 1;
    let hd = pw_head(q, back, w);
    let ut = super::btsim::ut_insns(q + 5, ins, n, false, back);
    let bj = seq![b_to(e, w + wide_len(set))];
    let wd = wide_insns(set, w, back);
    assert(super::templates::wide_unit(0x80));
    assert(super::btlowered::lowered(hd, c));
    assert(super::btlowered::lowered(bj, c));
    super::btlowered::lemma_ut(q + 5, ins, n, false, back, c);
    lemma_wide_lowered(set, w, back, c);
    super::btlowered::lemma_cat(hd, ut, c);
    super::btlowered::lemma_cat(hd + ut, bj, c);
    super::btlowered::lemma_cat(hd + ut + bj, wd, c);
}

/// The wide test at `w` keeps the flags rule, its first word a landing.
pub(crate) proof fn lemma_wide_flags(is: Seq<Insn>, set: spec_fn(u32) -> bool, w: int, back: int)
    requires
        0 <= w,
        at_code(is, w, wide_insns(set, w, back)),
        w + wide_len(set) < 0x4_0000,
        0 <= back < 0x4_0000,
        super::emit::flags::lab(is, back),
        super::emit::flags::lab(is, w + wide_len(set)),
    ensures
        super::op::aflags_in(is, w, w + wide_len(set)),
        super::emit::flags::lab(is, w),
{
    let tb = w + root_len(set);
    let fin = tb + 78;
    lemma_wide_parts(set, w, back);
    let rt = ncode(set, Seq::empty(), w, tb, back);
    lemma_at_code_split(is, w, rt, tails(tb, back, fin));
    lemma_tails_flags(is, tb, back, fin);
    lemma_ncode_flags(is, set, Seq::empty(), w, tb, back, fin);
    super::emit::flags::lemma_in_cat(is, w, tb, fin);
}

/// The template at `q` keeps the flags rule (`op::aflags_ok`), on to its
/// end: each `b.cond` follows its compare, and its branches go to the
/// wide test, the template's end and the backtrack routine.
pub(crate) proof fn lemma_pw_flags(is: Seq<Insn>, q: int, ins: Seq<bool>, n: int, set: spec_fn(u32) -> bool, back: int)
    requires
        super::btemit::flags::bx(is),
        0 <= n,
        0 <= q,
        at_code(is, q, pw_insns(q, ins, n, set, back)),
        0 <= back,
        super::emit::flags::lab(is, back),
        super::emit::flags::lab(is, q + pw_len(ins, n, set)),
    ensures
        super::op::aflags_in(is, q, q + pw_len(ins, n, set)),
        super::emit::flags::lab(is, q),
{
    assert(super::btenc::MAX_WORDS < 0x4_0000);
    let ul = super::btsim::ut_len(ins, n, false);
    let e = q + 5 + ul;
    let w = e + 1;
    let fin = w + wide_len(set);
    lemma_pw_parts(q, ins, n, set, back);
    lemma_wide_parts(set, w, back);
    let hd = pw_head(q, back, w);
    let ut = super::btsim::ut_insns(q + 5, ins, n, false, back);
    let bj = seq![b_to(e, fin)];
    let wd = wide_insns(set, w, back);
    assert(pw_insns(q, ins, n, set, back) == hd + ut + bj + wd);
    lemma_at_code_split(is, q, hd + ut + bj, wd);
    lemma_at_code_split(is, q, hd + ut, bj);
    lemma_at_code_split(is, q, hd, ut);
    if back > is.len() {
        assert(super::emit::flags::lab(is, back));
    }
    assert(back < 0x4_0000);
    lemma_wide_flags(is, set, w, back);
    super::btemit::flags::lemma_ut(is, q + 5, ins, n, false, back);
    lemma_at(is, e, bj, 0);
    lemma_br(e, fin);
    assert(super::op::aflag_at(is, e));
    lemma_at(is, q, hd, 0);
    lemma_at(is, q, hd, 1);
    lemma_at(is, q, hd, 2);
    lemma_at(is, q, hd, 3);
    lemma_at(is, q, hd, 4);
    lemma_br(q + 1, back);
    lemma_br(q + 4, w);
    assert forall|pc: int| q <= pc < q + 5 implies #[trigger] super::op::aflag_at(is, pc) by {
        assert(pc == q || pc == q + 1 || pc == q + 2 || pc == q + 3 || pc == q + 4);
    }
    super::emit::flags::lemma_in_cat(is, q, q + 5, e);
    assert(super::op::aflags_in(is, e, w)) by {
        assert forall|pc: int| e <= pc < w implies #[trigger] super::op::aflag_at(is, pc) by {
            assert(pc == e);
        }
    }
    super::emit::flags::lemma_in_cat(is, q, e, w);
    super::emit::flags::lemma_in_cat(is, q, w, fin);
}

} // verus!

#[cfg(test)]
// The test interpreter's pc is signed: the words' offsets are, and
// every program is far shorter than `i64::MAX` words.
#[allow(clippy::cast_possible_wrap, clippy::cast_sign_loss)]
mod tests {
    use super::super::check::{Cond, Insn};
    use super::super::op::{Ops, a64_exec};
    use super::{wide_b, wide_len_x};
    use cg_pcre2_unicode::props::{CategoryGroup, GeneralCategory, Property};
    use vstd::prelude::*;

    // Inside `verus!` so the ghost set is passed as `Ghost(..)` (the code
    // points `v` covers, or with `neg` those it does not, as `exact` asks),
    // not minted with `assume_new`, which ci/lint-unsafe.sh allows only in
    // a token seam.
    verus! {

    /// The wide test of `v` (`neg`: its complement) at word 0.
    fn wide_test(out: &mut Ops, v: &[(u32, u32)], neg: bool) {
        let rl = wide_len_x(v, neg, Ghost(|c: u32| cg_pcre2_syntax::ir::covers(v@, c as int) != neg)) - 78;
        wide_b(out, v, neg, 0, BACK, rl, Ghost(|c: u32| cg_pcre2_syntax::ir::covers(v@, c as int) != neg));
    }

    } // verus!

    /// The backtrack routine: past every test's words, within a branch's
    /// reach (`btrun::place`).
    const BACK: usize = 0x3_0000;

    /// The normalized ranges of `prop`, from `has_property` over every
    /// code point.
    fn ranges(prop: Property) -> Vec<(u32, u32)> {
        let mut v: Vec<(u32, u32)> = Vec::new();
        for c in 0..=0x10_ffffu32 {
            if cg_pcre2_unicode::has_property(c, prop) {
                match v.last_mut() {
                    Some(r) if r.1 + 1 == c => r.1 = c,
                    _ => v.push((c, c)),
                }
            }
        }
        v
    }

    fn simm(imm: u32, bits: u32) -> i64 {
        let v = imm as i64;
        if v >= 1 << (bits - 1) {
            v - (1 << bits)
        } else {
            v
        }
    }

    /// Runs the wide test's words from 0 on `s` at `pos`: the position at
    /// its end, or `None` at the backtrack routine.
    fn run(code: &[Insn], s: &[u8], pos: usize) -> Option<usize> {
        let mut x = [0u64; 32];
        x[1] = s.len() as u64;
        x[2] = pos as u64;
        x[9] = s[pos] as u64;
        let (mut fa, mut fb) = (0u64, 0u64);
        let mut pc: i64 = 0;
        let fin = code.len() as i64;
        for _ in 0..100_000 {
            if pc == fin {
                return Some(x[2] as usize);
            }
            if pc == BACK as i64 {
                return None;
            }
            assert!(0 <= pc && pc < fin, "pc {pc}");
            let mut next = pc + 1;
            match code[pc as usize] {
                Insn::AddImm { d, n, imm } => x[d as usize] = x[n as usize] + imm as u64,
                Insn::CmpReg { n, m } => (fa, fb) = (x[n as usize], x[m as usize]),
                Insn::CmpImm { n, imm } => (fa, fb) = (x[n as usize], imm as u64),
                Insn::CmpX2X1 => (fa, fb) = (x[2], x[1]),
                Insn::AddX2 => x[2] += 1,
                Insn::LdrbSubject { t, m } => x[t as usize] = s[x[m as usize] as usize] as u64,
                Insn::B { imm } => next = pc + simm(imm, 26),
                Insn::BCond { cond, imm } => {
                    let taken = match cond {
                        Cond::Eq => fa == fb,
                        Cond::Ne => fa != fb,
                        Cond::Hs => fa >= fb,
                        Cond::Lo => fa < fb,
                        Cond::Hi => fa > fb,
                        Cond::Ls => fa <= fb,
                    };
                    if taken {
                        next = pc + simm(imm, 19);
                    }
                }
                i => panic!("unexpected {i:?}"),
            }
            assert!(next > pc, "a back edge at {pc}");
            pc = next;
        }
        panic!("no end");
    }

    fn enc(c: u32) -> Vec<u8> {
        if c < 0x800 {
            vec![0xc0 | (c >> 6) as u8, 0x80 | (c & 0x3f) as u8]
        } else if c < 0x10000 {
            vec![
                0xe0 | (c >> 12) as u8,
                0x80 | ((c >> 6) & 0x3f) as u8,
                0x80 | (c & 0x3f) as u8,
            ]
        } else {
            vec![
                0xf0 | (c >> 18) as u8,
                0x80 | ((c >> 12) & 0x3f) as u8,
                0x80 | ((c >> 6) & 0x3f) as u8,
                0x80 | (c & 0x3f) as u8,
            ]
        }
    }

    /// The wide test of several properties, both ways: each code point
    /// from 0x80 (the surrogates in their unchecked form) passes exactly
    /// where it has the property; cut off by the window's end, none does;
    /// a lone continuation unit, C0, C1 and F5 to FF fail.
    #[test]
    fn wide_test_answers_as_the_property() {
        let props = [
            ("Nd", Property::Category(GeneralCategory::Nd)),
            ("N", Property::Group(CategoryGroup::N)),
            ("L", Property::Group(CategoryGroup::L)),
            ("Xwd", Property::Xwd),
            ("Any", Property::Any),
        ];
        for (name, prop) in props {
            let v = ranges(prop);
            for neg in [false, true] {
                let t0 = std::time::Instant::now();
                let mut out = Ops::new();
                wide_test(&mut out, &v, neg);
                let el = t0.elapsed();
                let code: Vec<Insn> = (0..out.len()).map(|q| a64_exec(out.get(q))).collect();
                eprintln!(
                    "{name} neg={neg}: {} ranges, {} words, built in {el:?}",
                    v.len(),
                    code.len()
                );
                for c in 0x80..=0x10_ffffu32 {
                    let s = enc(c);
                    let want = cg_pcre2_unicode::has_property(c, prop) != neg;
                    assert_eq!(
                        run(&code, &s, 0),
                        if want { Some(s.len()) } else { None },
                        "{name} {neg} {c:#x}"
                    );
                    // Cut off by the window's end.
                    for cut in 1..s.len() {
                        assert_eq!(
                            run(&code, &s[..cut], 0),
                            None,
                            "{name} {neg} {c:#x} cut {cut}"
                        );
                    }
                }
                for u in (0x80..=0xc1u8).chain(0xf5..=0xff) {
                    assert_eq!(
                        run(&code, &[u, 0x80, 0x80, 0x80], 0),
                        None,
                        "{name} {neg} {u:#x}"
                    );
                }
            }
        }
    }
}
