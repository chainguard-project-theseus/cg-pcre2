//! BT-X (#2019): native backtracking code for a lone `\X`
//! (`Inst::ExtGrapheme`, not a repeat's item), proved against the state
//! model's step (`vm::spec::xg_next`, VS-X; `vm_run_cs`'s and
//! `vm_run_csm`'s arm, VS-X-c; verus/theorems/JIT-UTF-xg.md).
//!
//! - Outside UTF mode a cluster is a CR LF pair or one unit: no Latin-1
//!   character is Extend, SpacingMark, ZWJ, Prepend, Hangul or a
//!   Regional_Indicator (`cg_pcre2_unicode::props::lemma_latin1_gb`), so
//!   only CR joins what follows it, and only an LF ([`lemma_xg_byte`]).
//! - The template ([`xg_insns`]): to the backtrack routine at the
//!   window's end; on over the unit, and over an LF after a CR inside the
//!   window. With the bail class (UTF mode, `u`), the bail exit at a unit
//!   at or above 0x80 at the position, or at the one after it inside the
//!   window, where a wide Extend, SpacingMark or ZWJ could join the
//!   cluster: the code then decides only where every unit it reads is
//!   below 0x80 ([`xg_reads`]).
//! - JS3' ([`lemma_xg_run`], [`lemma_body_xg`]): the template ends where
//!   [`xg_byte`] says, else at the backtrack routine or the bail exit;
//!   the step is one `run_t` step (`vm_run_csm`'s), paid by its block's
//!   charge as a local item's is.
//! - JS1 and JS2 ([`xg_f`], [`lemma_xg_cert`]), the flags rule
//!   ([`lemma_xg_flags`]) and JS7 ([`lemma_xg_lowered`]: the immediates
//!   CR, LF and 0x80).
//! - The emitter's builder ([`xg_b`]) and the layer-1 condition
//!   ([`xg_ok`]): no site, a layout with verbs (its answers are over
//!   `vm_run_cv`, `spec::plain` excludes `\X`).

use vstd::prelude::*;

use super::btvalidate::BtLayout;
use super::btvalidate::{b_to_x, bc_x};
use super::check::Cond;
use super::op::{Op, Ops};
use crate::vm::prog::{Inst, Program};

#[cfg(verus_keep_ghost)]
use super::btcert::{at_f, bd, fcf, fu, lctx, lemma_br, lok, ut_out};
#[cfg(verus_keep_ghost)]
use super::btcheck::{Facts, Shape, sub};
#[cfg(verus_keep_ghost)]
use super::btnative::{
    Nx, Way, at_back, at_body, at_head, back_t, lemma_body_code, lemma_charges, lemma_core_vars,
    lemma_moved_vars, run_t, way_ok,
};
#[cfg(verus_keep_ghost)]
use super::btnl::{lemma_cmpb, nl_lt};
#[cfg(verus_keep_ghost)]
use super::btrun::{
    kept29, lemma_at, lemma_s_add2, lemma_s_b, lemma_s_bc, lemma_s_cmp21, lemma_s_unit, lemma_then,
    place, regs_ok,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{BMem, Bm, BtLay, b_to, b3_pc, bc, body_insns, bt_code, exec_b, falls, inst_ok};
#[cfg(verus_keep_ghost)]
use super::check::Insn;
#[cfg(verus_keep_ghost)]
use super::sim::at_code;
#[cfg(verus_keep_ghost)]
use crate::vm::cluster::{
    Walk, carry, cluster_end, gb_bit, gb_esz, gb_of, gb_row, joins_spec, walk_last, walk_next,
};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{AttemptView, ChoiceC, Config, moved};
#[cfg(verus_keep_ghost)]
use cg_pcre2_unicode::props::GraphemeBreak;

verus! {

// ---- The template ----

/// The template's words: 12, 21 with the bail class.
pub(crate) open spec fn xg_len(u: bool) -> int {
    if u {
        21
    } else {
        12
    }
}

/// The template of `\X` at `q` (BT-X), `back` the backtrack routine, `u`
/// the bail class's (UTF mode's) tests.
#[verifier::opaque]
pub(crate) open spec fn xg_insns(q: int, back: int, u: bool) -> Seq<Insn> {
    if u {
        seq![
            Insn::CmpX2X1,
            bc(q + 1, Cond::Hs, back),
            Insn::LdrbSubject { t: 9, m: 2 },
            Insn::CmpImm { n: 9, imm: 0x80 },
            bc(q + 4, Cond::Hs, b3_pc()),
            Insn::CmpImm { n: 9, imm: 0x0d },
            bc(q + 6, Cond::Ne, q + 15),
            Insn::AddX2,
            Insn::CmpX2X1,
            bc(q + 9, Cond::Hs, q + 21),
            Insn::LdrbSubject { t: 9, m: 2 },
            Insn::CmpImm { n: 9, imm: 0x0a },
            bc(q + 12, Cond::Ne, q + 19),
            Insn::AddX2,
            b_to(q + 14, q + 21),
            Insn::AddX2,
            Insn::CmpX2X1,
            bc(q + 17, Cond::Hs, q + 21),
            Insn::LdrbSubject { t: 9, m: 2 },
            Insn::CmpImm { n: 9, imm: 0x80 },
            bc(q + 20, Cond::Hs, b3_pc()),
        ]
    } else {
        seq![
            Insn::CmpX2X1,
            bc(q + 1, Cond::Hs, back),
            Insn::LdrbSubject { t: 9, m: 2 },
            Insn::CmpImm { n: 9, imm: 0x0d },
            bc(q + 4, Cond::Ne, q + 11),
            Insn::AddX2,
            Insn::CmpX2X1,
            bc(q + 7, Cond::Hs, q + 12),
            Insn::LdrbSubject { t: 9, m: 2 },
            Insn::CmpImm { n: 9, imm: 0x0a },
            bc(q + 10, Cond::Ne, q + 12),
            Insn::AddX2,
        ]
    }
}

/// [`xg_insns`]'s length.
pub(crate) proof fn lemma_xg_len(q: int, back: int, u: bool)
    ensures
        xg_insns(q, back, u).len() == xg_len(u),
{
    reveal(xg_insns);
}

/// What layer 1 asks of a `\X` at `k`: no site and a layout with verbs
/// (its answers are over `vm_run_cv`). With the bail class (UTF mode) its
/// template bails at a unit at or above 0x80 it reads.
pub(crate) open spec fn xg_ok(l: BtLay, k: int) -> bool {
    l.site[k] == -1 && l.verbs
}

/// Whether `p` has no `\X` (`spec::no_xg`), checked: `vm::bt::bt_scan`
/// asks it past its loop of a program with recursion only, so that the
/// scan's arms keep no flag for a `\X`.
pub(crate) fn xg_free_x<U>(p: &Program<U>) -> (r: bool)
    ensures
        r == crate::vm::spec::no_xg(*p),
{
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            forall|j: int| 0 <= j < k ==> !#[trigger] crate::vm::spec::xg_at(*p, j),
        decreases p.insts@.len() - k,
    {
        if matches!(p.insts[k], Inst::ExtGrapheme) {
            proof {
                assert(crate::vm::spec::xg_at(*p, k as int));
            }
            return false;
        }
        k += 1;
    }
    true
}

/// Every lone `\X` of a program with no recursion is `spec::xg_inst`'s
/// (`vm::bt::bt_scan`'s admission, on a prover of its own for the scan's
/// rlimit share).
pub(crate) proof fn lemma_scan_xg_inst<U>(p: Program<U>)
    requires
        crate::vm::spec::no_recurse(p),
    ensures
        forall|k: int|
            0 <= k < p.insts@.len() && crate::vm::spec::xg_at(p, k) ==> #[trigger] crate::vm::spec::xg_inst(p, k),
{
    reveal(crate::vm::spec::xg_inst);
}

// ---- The step over bytes ----

/// Where `\X` at `pos` of the bytes `s` ends outside UTF mode: past a CR
/// LF pair, else past the unit; nothing at or past the end.
pub(crate) open spec fn xg_byte(s: Seq<u8>, pos: int) -> Option<int> {
    if !(0 <= pos < s.len()) {
        None
    } else if s[pos] == 0x0d && pos + 1 < s.len() && s[pos + 1] == 0x0a {
        Some(pos + 2)
    } else {
        Some(pos + 1)
    }
}

/// What the template reads at `pos` that UTF mode could decide otherwise:
/// the unit there and the one after it, each below 0x80 where it is in
/// the window (`btutf::ascii_at`).
pub(crate) open spec fn xg_reads(s: Seq<u8>, pos: int) -> bool {
    super::btutf::ascii_at(s, pos) && super::btutf::ascii_at(s, pos + 1)
}

/// Where the template with the bail class takes the bail exit: a unit it
/// reads at or above 0x80.
pub(crate) open spec fn xg_bails(s: Seq<u8>, pos: int, u: bool) -> bool {
    u && 0 <= pos < s.len() && !xg_reads(s, pos)
}

/// The grapheme break properties of Latin-1 characters.
pub(crate) open spec fn gb_lat(g: GraphemeBreak) -> bool {
    g == GraphemeBreak::Cr || g == GraphemeBreak::Lf || g == GraphemeBreak::Control || g == GraphemeBreak::Other || g
        == GraphemeBreak::ExtendedPictographic
}

/// Between two Latin-1 characters' properties only CR LF joins.
pub(crate) proof fn lemma_joins_lat(a: GraphemeBreak, b: GraphemeBreak)
    requires
        gb_lat(a),
        gb_lat(b),
    ensures
        joins_spec(a, b) == (a == GraphemeBreak::Cr && b == GraphemeBreak::Lf),
{
    assert(GraphemeBreak::Cr as u32 == 0);
    assert(GraphemeBreak::Lf as u32 == 1);
    assert(GraphemeBreak::Control as u32 == 2);
    assert(GraphemeBreak::Extend as u32 == 3);
    assert(GraphemeBreak::SpacingMark as u32 == 5);
    assert(GraphemeBreak::Other as u32 == 12);
    assert(GraphemeBreak::Zwj as u32 == 13);
    assert(GraphemeBreak::ExtendedPictographic as u32 == 14);
    let e = (1u32 << 3u32) | (1u32 << 5u32) | (1u32 << 13u32);
    assert(gb_esz() == e);
    assert(e & (1u32 << 0u32) == 0) by (bit_vector)
        requires e == (1u32 << 3u32) | (1u32 << 5u32) | (1u32 << 13u32);
    assert(e & (1u32 << 1u32) == 0) by (bit_vector)
        requires e == (1u32 << 3u32) | (1u32 << 5u32) | (1u32 << 13u32);
    assert(e & (1u32 << 2u32) == 0) by (bit_vector)
        requires e == (1u32 << 3u32) | (1u32 << 5u32) | (1u32 << 13u32);
    assert(e & (1u32 << 12u32) == 0) by (bit_vector)
        requires e == (1u32 << 3u32) | (1u32 << 5u32) | (1u32 << 13u32);
    assert(e & (1u32 << 14u32) == 0) by (bit_vector)
        requires e == (1u32 << 3u32) | (1u32 << 5u32) | (1u32 << 13u32);
    assert((1u32 << 1u32) & (1u32 << 0u32) == 0) by (bit_vector);
    assert((1u32 << 1u32) & (1u32 << 1u32) != 0) by (bit_vector);
    assert((1u32 << 1u32) & (1u32 << 2u32) == 0) by (bit_vector);
    assert((1u32 << 1u32) & (1u32 << 12u32) == 0) by (bit_vector);
    assert((1u32 << 1u32) & (1u32 << 14u32) == 0) by (bit_vector);
    assert(0u32 & gb_bit(b) == 0) by (bit_vector);
}

/// The property of a Latin-1 unit (`props::lemma_latin1_gb`).
pub(crate) proof fn lemma_gb_unit(c: u8)
    ensures
        gb_lat(gb_of(c as u32)),
        (gb_of(c as u32) == GraphemeBreak::Cr) == (c == 0x0d),
        (gb_of(c as u32) == GraphemeBreak::Lf) == (c == 0x0a),
{
    cg_pcre2_unicode::props::lemma_latin1_gb(c as u32);
}

/// `xg_next` outside UTF mode is [`xg_byte`]: a cluster is a CR LF pair
/// or one unit.
pub(crate) proof fn lemma_xg_byte(s: Seq<u8>, wf: int, pos: int)
    ensures
        cluster_end(s, wf, false, pos) == xg_byte(s, pos),
{
    reveal(crate::vm::spec::char_at_spec);
    if !(0 <= pos < s.len()) {
        return;
    }
    let g0 = gb_of(s[pos] as u32);
    lemma_gb_unit(s[pos]);
    let w = Walk { left: pos, end: pos + 1, lgb: g0, wez: false };
    assert(crate::vm::cluster::walk_start(s, false, pos) == Some(w));
    if pos + 1 >= s.len() {
        assert(walk_next(s, wf, false, w) is None);
        assert(walk_last(s, wf, false, w) == w);
        return;
    }
    let g1 = gb_of(s[pos + 1] as u32);
    lemma_gb_unit(s[pos + 1]);
    lemma_joins_lat(g0, g1);
    if s[pos] == 0x0d && s[pos + 1] == 0x0a {
        let w2 = Walk { left: pos + 1, end: pos + 2, lgb: carry(g0, g1), wez: false };
        assert(carry(g0, g1) == GraphemeBreak::Lf);
        assert(walk_next(s, wf, false, w) == Some(w2));
        // An LF joins nothing.
        assert(gb_row(GraphemeBreak::Lf) == 0);
        if pos + 2 < s.len() {
            let g2 = gb_of(s[pos + 2] as u32);
            assert(0u32 & gb_bit(g2) == 0) by (bit_vector);
            assert(!joins_spec(GraphemeBreak::Lf, g2));
        }
        assert(walk_next(s, wf, false, w2) is None);
        assert(walk_last(s, wf, false, w2) == w2);
        assert(walk_last(s, wf, false, w) == walk_last(s, wf, false, w2));
    } else {
        assert(!joins_spec(g0, g1));
        assert(walk_next(s, wf, false, w) is None);
        assert(walk_last(s, wf, false, w) == w);
    }
}

/// After an LF the walk takes nothing, in either mode: LF's row is empty.
proof fn lemma_walk_lf(s: Seq<u8>, wf: int, utf: bool, w: Walk)
    requires
        w.lgb == GraphemeBreak::Lf,
    ensures
        walk_next(s, wf, utf, w) is None,
        walk_last(s, wf, utf, w) == w,
{
    assert(gb_row(GraphemeBreak::Lf) == 0);
    if let Some((c, n)) = crate::vm::spec::char_at_spec(s, utf, w.end) {
        let g = gb_of(c);
        assert(0u32 & gb_bit(g) == 0) by (bit_vector);
        assert(!joins_spec(GraphemeBreak::Lf, g));
    }
}

/// The bridge (BT-X): where the units the template reads are below 0x80
/// ([`xg_reads`]), the cluster at `pos` ends in UTF mode where it ends
/// outside it.
pub(crate) proof fn lemma_xg_mode(s: Seq<u8>, wf: int, pos: int)
    requires
        xg_reads(s, pos),
    ensures
        cluster_end(s, wf, true, pos) == cluster_end(s, wf, false, pos),
{
    reveal(crate::vm::spec::char_at_spec);
    if !(0 <= pos < s.len()) {
        return;
    }
    let g0 = gb_of(s[pos] as u32);
    lemma_gb_unit(s[pos]);
    let w = Walk { left: pos, end: pos + 1, lgb: g0, wez: false };
    assert(crate::vm::cluster::walk_start(s, false, pos) == Some(w));
    assert(crate::vm::cluster::walk_start(s, true, pos) == Some(w));
    if pos + 1 >= s.len() {
        assert(walk_next(s, wf, false, w) is None);
        assert(walk_next(s, wf, true, w) is None);
        return;
    }
    let g1 = gb_of(s[pos + 1] as u32);
    lemma_gb_unit(s[pos + 1]);
    assert(crate::vm::spec::char_at_spec(s, true, pos + 1) == crate::vm::spec::char_at_spec(s, false, pos + 1));
    // No Latin-1 character is a Regional_Indicator or a ZWJ: the walk's
    // step reads no count back.
    assert(g0 != GraphemeBreak::RegionalIndicator && g0 != GraphemeBreak::Zwj);
    assert(walk_next(s, wf, true, w) == walk_next(s, wf, false, w));
    match walk_next(s, wf, false, w) {
        Some(w2) => {
            lemma_joins_lat(g0, g1);
            assert(w2.lgb == carry(g0, g1));
            assert(w2.lgb == GraphemeBreak::Lf);
            lemma_walk_lf(s, wf, true, w2);
            lemma_walk_lf(s, wf, false, w2);
            assert(w.end < w2.end <= s.len());
        },
        None => {},
    }
}

/// The cut at a fragment's end `f` (`btcut`, #835) keeps a `\X` whose
/// units read are below 0x80: the unit at `f`, if any, is not, so the
/// cluster at `pos` ends at most at `f` and ends there in the cut view
/// too, with the same reads.
pub(crate) proof fn lemma_xg_cut(q: Program<u8>, v: AttemptView<u8>, f: int, pos: int)
    requires
        !q.utf,
        super::btcut::cut_fits(v, f),
        pos <= f,
        xg_reads(v.s, pos),
    ensures
        crate::vm::spec::xg_next(q, crate::vm::spec::cut_view(v, f), pos) == crate::vm::spec::xg_next(q, v, pos),
        xg_reads(crate::vm::spec::cut_view(v, f).s, pos),
        crate::vm::spec::xg_next(q, v, pos) matches Some(e) ==> pos < e <= f,
{
    let w = crate::vm::spec::cut_view(v, f);
    lemma_xg_byte(v.s, v.floor, pos);
    lemma_xg_byte(w.s, w.floor, pos);
    assert(w.s == v.s.subrange(0, f));
    if 0 <= pos && pos < v.s.len() {
        assert(v.s[pos] < 0x80);
        if f < v.s.len() {
            assert(v.s[f] as u32 >= 0x80);
        }
        assert(pos < f);
        if pos + 1 < v.s.len() {
            assert(v.s[pos + 1] < 0x80);
            assert(pos + 1 < f || f == v.s.len());
        }
    }
}

// ---- JS3': the template's run ----

/// What the template's run needs of `c` at `q`.
pub(crate) open spec fn xg_pre(is: Seq<Insn>, c: Bm, mem: BMem, q: int, back: int, u: bool) -> bool {
    &&& at_code(is, q, xg_insns(q, back, u))
    &&& c.m.pc == q
    &&& regs_ok(c.m)
    &&& c.m.x[1] == mem.subj.len()
    &&& 0 <= c.m.x[2] <= c.m.x[1]
    &&& c.m.x[1] < 0x8000_0000_0000_0000
    &&& 0 <= q
    &&& place(q + xg_len(u))
    &&& place(back)
    &&& place(b3_pc())
}

/// Where the template's run ends.
pub(crate) open spec fn xg_to(s: Seq<u8>, pos: int, q: int, back: int, u: bool) -> int {
    if xg_bails(s, pos, u) {
        b3_pc()
    } else {
        match xg_byte(s, pos) {
            Some(_) => q + xg_len(u),
            None => back,
        }
    }
}

/// The template's run from `q` ([`xg_insns`]): to its end with the
/// position where [`xg_byte`] ends, else to `back`, or with the bail
/// class to the bail exit where [`xg_bails`]; writing only the position,
/// x9 and the flags.
pub(crate) proof fn lemma_xg_run(is: Seq<Insn>, c: Bm, mem: BMem, q: int, back: int, u: bool) -> (r: (nat, Bm))
    requires
        xg_pre(is, c, mem, q, back, u),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept29(r.1, c),
        r.1.m.pc == xg_to(mem.subj, c.m.x[2], q, back, u),
        !xg_bails(mem.subj, c.m.x[2], u) ==> (xg_byte(mem.subj, c.m.x[2]) matches Some(e) ==> r.1.m.x[2] == e),
{
    if u {
        lemma_xg_run_u(is, c, mem, q, back)
    } else {
        lemma_xg_run_n(is, c, mem, q, back)
    }
}

/// [`lemma_xg_run`] outside UTF mode.
#[verifier::spinoff_prover]
proof fn lemma_xg_run_n(is: Seq<Insn>, c: Bm, mem: BMem, q: int, back: int) -> (r: (nat, Bm))
    requires
        xg_pre(is, c, mem, q, back, false),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept29(r.1, c),
        r.1.m.pc == xg_to(mem.subj, c.m.x[2], q, back, false),
        xg_byte(mem.subj, c.m.x[2]) matches Some(e) ==> r.1.m.x[2] == e,
{
    let t = xg_insns(q, back, false);
    reveal(xg_insns);
    let x2 = c.m.x[2];
    let s = mem.subj;
    lemma_at(is, q, t, 0);
    lemma_at(is, q, t, 1);
    lemma_s_cmp21(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Hs, back);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    if x2 >= s.len() {
        return (2, c2);
    }
    lemma_at(is, q, t, 2);
    lemma_at(is, q, t, 3);
    lemma_at(is, q, t, 4);
    lemma_s_unit(is, c2, mem);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    let c5 = lemma_cmpb(is, c3, mem, 0x0d, Cond::Ne, q + 11);
    lemma_then(is, c, c3, c5, mem, 3, 2);
    if s[x2] != 0x0d {
        lemma_at(is, q, t, 11);
        lemma_s_add2(is, c5, mem);
        let d = exec_b(is, c5, mem, 1)->0;
        lemma_then(is, c, c5, d, mem, 5, 1);
        return (6, d);
    }
    lemma_at(is, q, t, 5);
    lemma_at(is, q, t, 6);
    lemma_at(is, q, t, 7);
    lemma_s_add2(is, c5, mem);
    let c6 = exec_b(is, c5, mem, 1)->0;
    lemma_then(is, c, c5, c6, mem, 5, 1);
    lemma_s_cmp21(is, c6, mem);
    let c7 = exec_b(is, c6, mem, 1)->0;
    lemma_then(is, c, c6, c7, mem, 6, 1);
    lemma_s_bc(is, c7, mem, Cond::Hs, q + 12);
    let c8 = exec_b(is, c7, mem, 1)->0;
    lemma_then(is, c, c7, c8, mem, 7, 1);
    if x2 + 1 >= s.len() {
        return (8, c8);
    }
    lemma_at(is, q, t, 8);
    lemma_at(is, q, t, 9);
    lemma_at(is, q, t, 10);
    lemma_s_unit(is, c8, mem);
    let c9 = exec_b(is, c8, mem, 1)->0;
    lemma_then(is, c, c8, c9, mem, 8, 1);
    let c11 = lemma_cmpb(is, c9, mem, 0x0a, Cond::Ne, q + 12);
    lemma_then(is, c, c9, c11, mem, 9, 2);
    if s[x2 + 1] != 0x0a {
        return (11, c11);
    }
    lemma_at(is, q, t, 11);
    lemma_s_add2(is, c11, mem);
    let d = exec_b(is, c11, mem, 1)->0;
    lemma_then(is, c, c11, d, mem, 11, 1);
    (12, d)
}

/// [`lemma_xg_run`] with the bail class: from the CR's LF test at
/// `q + 10` (the position past the CR, inside the window).
proof fn lemma_xg_run_cr(is: Seq<Insn>, c: Bm, mem: BMem, q: int, back: int) -> (r: (nat, Bm))
    requires
        at_code(is, q, xg_insns(q, back, true)),
        c.m.pc == q + 10,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        1 <= c.m.x[2] < c.m.x[1],
        c.m.x[1] < 0x8000_0000_0000_0000,
        0 <= q,
        place(q + 21),
        place(b3_pc()),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept29(r.1, c),
        r.1.m.pc == if mem.subj[c.m.x[2]] == 0x0a {
            q + 21
        } else if mem.subj[c.m.x[2]] >= 0x80 {
            b3_pc()
        } else {
            q + 21
        },
        r.1.m.x[2] == if mem.subj[c.m.x[2]] == 0x0a {
            c.m.x[2] + 1
        } else {
            c.m.x[2]
        },
{
    let t = xg_insns(q, back, true);
    reveal(xg_insns);
    let x2 = c.m.x[2];
    let s = mem.subj;
    lemma_at(is, q, t, 10);
    lemma_at(is, q, t, 11);
    lemma_at(is, q, t, 12);
    lemma_s_unit(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    let c3 = lemma_cmpb(is, c1, mem, 0x0a, Cond::Ne, q + 19);
    lemma_then(is, c, c1, c3, mem, 1, 2);
    if s[x2] == 0x0a {
        lemma_at(is, q, t, 13);
        lemma_at(is, q, t, 14);
        lemma_s_add2(is, c3, mem);
        let c4 = exec_b(is, c3, mem, 1)->0;
        lemma_then(is, c, c3, c4, mem, 3, 1);
        lemma_br(q + 14, q + 21);
        lemma_s_b(is, c4, mem, q + 21);
        let d = exec_b(is, c4, mem, 1)->0;
        lemma_then(is, c, c4, d, mem, 4, 1);
        return (5, d);
    }
    lemma_at(is, q, t, 19);
    lemma_at(is, q, t, 20);
    lemma_s_cmp9_80(is, c3, mem);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_s_bc(is, c4, mem, Cond::Hs, b3_pc());
    let d = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c4, d, mem, 4, 1);
    (5, d)
}

/// `cmp w9, #0x80` with x9 below 256.
pub(crate) proof fn lemma_s_cmp9_80(is: Seq<Insn>, c: Bm, mem: BMem)
    requires
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::CmpImm { n: 9, imm: 0x80 }),
        regs_ok(c.m),
        c.m.x[9] < 256,
    ensures
        exec_b(is, c, mem, 1) == Some(Bm { m: super::check::Mach { fa: c.m.x[9], fb: 0x80int, pc: c.m.pc + 1, ..c.m }, ..c }),
{
    super::btrun::lemma_s_cmp9(is, c, mem, 0x80);
}

/// [`lemma_xg_run`] with the bail class.
#[verifier::spinoff_prover]
proof fn lemma_xg_run_u(is: Seq<Insn>, c: Bm, mem: BMem, q: int, back: int) -> (r: (nat, Bm))
    requires
        xg_pre(is, c, mem, q, back, true),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 >= 1,
        kept29(r.1, c),
        r.1.m.pc == xg_to(mem.subj, c.m.x[2], q, back, true),
        !xg_bails(mem.subj, c.m.x[2], true) ==> (xg_byte(mem.subj, c.m.x[2]) matches Some(e) ==> r.1.m.x[2] == e),
{
    let t = xg_insns(q, back, true);
    reveal(xg_insns);
    let x2 = c.m.x[2];
    let s = mem.subj;
    lemma_at(is, q, t, 0);
    lemma_at(is, q, t, 1);
    lemma_s_cmp21(is, c, mem);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_s_bc(is, c1, mem, Cond::Hs, back);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    if x2 >= s.len() {
        return (2, c2);
    }
    lemma_at(is, q, t, 2);
    lemma_at(is, q, t, 3);
    lemma_at(is, q, t, 4);
    lemma_s_unit(is, c2, mem);
    let c3 = exec_b(is, c2, mem, 1)->0;
    lemma_then(is, c, c2, c3, mem, 2, 1);
    lemma_s_cmp9_80(is, c3, mem);
    let c4 = exec_b(is, c3, mem, 1)->0;
    lemma_then(is, c, c3, c4, mem, 3, 1);
    lemma_s_bc(is, c4, mem, Cond::Hs, b3_pc());
    let c5 = exec_b(is, c4, mem, 1)->0;
    lemma_then(is, c, c4, c5, mem, 4, 1);
    if s[x2] >= 0x80 {
        return (5, c5);
    }
    lemma_at(is, q, t, 5);
    lemma_at(is, q, t, 6);
    let c7 = lemma_cmpb(is, c5, mem, 0x0d, Cond::Ne, q + 15);
    lemma_then(is, c, c5, c7, mem, 5, 2);
    if s[x2] == 0x0d {
        lemma_at(is, q, t, 7);
        lemma_at(is, q, t, 8);
        lemma_at(is, q, t, 9);
        lemma_s_add2(is, c7, mem);
        let c8 = exec_b(is, c7, mem, 1)->0;
        lemma_then(is, c, c7, c8, mem, 7, 1);
        lemma_s_cmp21(is, c8, mem);
        let c9 = exec_b(is, c8, mem, 1)->0;
        lemma_then(is, c, c8, c9, mem, 8, 1);
        lemma_s_bc(is, c9, mem, Cond::Hs, q + 21);
        let c10 = exec_b(is, c9, mem, 1)->0;
        lemma_then(is, c, c9, c10, mem, 9, 1);
        if x2 + 1 >= s.len() {
            return (10, c10);
        }
        let (j, d) = lemma_xg_run_cr(is, c10, mem, q, back);
        lemma_then(is, c, c10, d, mem, 10, j);
        return ((10 + j) as nat, d);
    }
    lemma_at(is, q, t, 15);
    lemma_at(is, q, t, 16);
    lemma_at(is, q, t, 17);
    lemma_s_add2(is, c7, mem);
    let c8 = exec_b(is, c7, mem, 1)->0;
    lemma_then(is, c, c7, c8, mem, 7, 1);
    lemma_s_cmp21(is, c8, mem);
    let c9 = exec_b(is, c8, mem, 1)->0;
    lemma_then(is, c, c8, c9, mem, 8, 1);
    lemma_s_bc(is, c9, mem, Cond::Hs, q + 21);
    let c10 = exec_b(is, c9, mem, 1)->0;
    lemma_then(is, c, c9, c10, mem, 9, 1);
    if x2 + 1 >= s.len() {
        return (10, c10);
    }
    lemma_at(is, q, t, 18);
    lemma_at(is, q, t, 19);
    lemma_at(is, q, t, 20);
    lemma_s_unit(is, c10, mem);
    let c11 = exec_b(is, c10, mem, 1)->0;
    lemma_then(is, c, c10, c11, mem, 10, 1);
    lemma_s_cmp9_80(is, c11, mem);
    let c12 = exec_b(is, c11, mem, 1)->0;
    lemma_then(is, c, c11, c12, mem, 11, 1);
    lemma_s_bc(is, c12, mem, Cond::Hs, b3_pc());
    let d = exec_b(is, c12, mem, 1)->0;
    lemma_then(is, c, c12, d, mem, 12, 1);
    (13, d)
}

// ---- JS3': the step ----

/// `run_t`'s step (`vm_run_csm`'s, VS-X-c) at a `\X`.
proof fn lemma_vm_xg(p: Program<u8>, l: BtLay, v: AttemptView<u8>, mem: BMem, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is ExtGrapheme,
    ensures
        run_t(p, l, v, mem, cfg, st, f) == match crate::vm::spec::xg_next(p, v, cfg.pos) {
            Some(e) => run_t(p, l, v, mem, moved(cfg, cfg.pc + 1, e), st, (f - 1) as nat),
            None => back_t(p, l, v, mem, st, (f - 1) as nat),
        },
{
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
}

/// `reads_ascii`'s step at a `\X`: its unit and the one after it, and the
/// reads of where it goes.
proof fn lemma_reads_xg(p: Program<u8>, v: AttemptView<u8>, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is ExtGrapheme,
    ensures
        super::btutf::reads_ascii(p, v, cfg, st, f) == (xg_reads(v.s, cfg.pos) && match crate::vm::spec::xg_next(
            p,
            v,
            cfg.pos,
        ) {
            Some(e) => super::btutf::reads_ascii(p, v, moved(cfg, cfg.pc + 1, e), st, (f - 1) as nat),
            None => super::btutf::reads_back(p, v, st, (f - 1) as nat),
        }),
{
    reveal_with_fuel(super::btutf::reads_ascii, 1);
}

/// A `\X`'s body ([`xg_insns`]): to the next head at the cluster's end
/// where `xg_next` finds one, else to the backtrack routine, one `run_t`
/// step either way.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_xg(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        p.insts@[cfg.pc] is ExtGrapheme,
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> super::btnative::way_reads(p, v, w, super::btutf::reads_ascii(p, v, cfg, st, f)),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let x2 = c.m.x[2];
    assert(inst_ok(p, l, k));
    assert(xg_ok(l, k)) by {
        reveal(inst_ok);
    }
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    assert(falls(p, k));
    assert(k + 1 < p.insts@.len());
    lemma_charges(p, l, k + 1);
    assert(body_insns(p, l, k, q) == xg_insns(q, l.back, l.bail));
    lemma_xg_len(q, l.back, l.bail);
    assert(l.heads[k + 1] == q + xg_len(l.bail));
    let (j, d) = lemma_xg_run(is, c, mem, q, l.back, l.bail);
    let f1 = (f - 1) as nat;
    lemma_vm_xg(p, l, v, mem, cfg, st, f);
    lemma_reads_xg(p, v, cfg, st, f);
    lemma_xg_byte(v.s, v.floor, x2);
    lemma_core_vars(c, d, mem, p, l, v, st);
    if xg_bails(v.s, x2, l.bail) {
        return Way { j, e: d, nx: Nx::B3 };
    }
    match xg_byte(v.s, x2) {
        Some(e) => {
            let n2 = moved(cfg, k + 1, e);
            lemma_moved_vars(c.blk, l, cfg, k + 1, e);
            assert(d.m.x[8] == c.m.x[8]);
            assert(at_head(d, mem, p, l, v, n2, st, f1));
            Way { j, e: d, nx: Nx::Head(n2, st, f1) }
        },
        None => {
            assert(at_back(d, mem, p, l, v, st, f1));
            Way { j, e: d, nx: Nx::Back(st, f1) }
        },
    }
}

} // verus!

verus! {

// ---- JS1 and JS2: the facts ----

/// The facts of the template ([`xg_insns`]) from [`bd`], `s`: the bound's
/// compare and branch, the unit in w9 through its compares, then past the
/// unit (`ut_out`, `o`) the next unit's bound, load and compare; the last
/// `add` from `s`'s unit test. With the bail class the CR's LF test and
/// the other units' peek, each from `o`.
#[verifier::opaque]
pub(crate) open spec fn xg_f(u: bool) -> Seq<Facts> {
    let s = bd();
    let o = ut_out(s);
    if u {
        seq![
            s, fcf(s), nl_lt(s), fu(s), fu(s), fu(s), fu(s), fu(s),
            o, fcf(o), nl_lt(o), fu(o), fu(o), fu(o), o,
            fu(s), o, fcf(o), nl_lt(o), fu(o), fu(o),
        ]
    } else {
        seq![s, fcf(s), nl_lt(s), fu(s), fu(s), fu(s), o, fcf(o), nl_lt(o), fu(o), fu(o), fu(s)]
    }
}

/// [`xg_f`]'s length and its first word.
pub(crate) proof fn lemma_xg_f(u: bool)
    ensures
        xg_f(u).len() == xg_len(u),
        xg_f(u)[0] == bd(),
{
    reveal(xg_f);
}

/// What the template's certificate takes of the code around it at `q`:
/// the layout's facts, the words and their facts, its end's facts
/// [`bd`]'s at most, and the backtrack routine past it.
pub(crate) open spec fn xg_cpre(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, u: bool) -> bool {
    &&& lctx(is, fs, sh, l)
    &&& 8 <= q
    &&& at_code(is, q, xg_insns(q, l.back, u))
    &&& at_f(fs, q, xg_f(u))
    &&& q + xg_len(u) <= l.back
    &&& sub(fs[q + xg_len(u)], bd())
}

/// The template at `q` is certified (JS1, JS2): every word in the
/// profile, in bounds under its facts, keeping them along each edge, and
/// no back edge but to the bail exit.
pub(crate) proof fn lemma_xg_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, u: bool)
    requires
        xg_cpre(is, fs, sh, l, q, u),
    ensures
        forall|x: int| q <= x < q + xg_len(u) ==> #[trigger] lok(is, fs, sh, x),
{
    if u {
        lemma_xg_cert_u1(is, fs, sh, l, q);
        lemma_xg_cert_u2(is, fs, sh, l, q);
    } else {
        lemma_xg_cert_n(is, fs, sh, l, q);
    }
}

/// [`lemma_xg_cert`] outside UTF mode.
#[verifier::spinoff_prover]
proof fn lemma_xg_cert_n(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        xg_cpre(is, fs, sh, l, q, false),
    ensures
        forall|x: int| q <= x < q + 12 ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(xg_insns);
    reveal(xg_f);
    let t = xg_insns(q, l.back, false);
    let ft = xg_f(false);
    assert forall|j: int| 0 <= j < 12 implies #[trigger] is[q + j] == t[j] && fs[q + j] == ft[j] by {
        lemma_at(is, q, t, j);
    }
    lemma_br(q + 1, l.back);
    lemma_br(q + 4, q + 11);
    lemma_br(q + 7, q + 12);
    lemma_br(q + 10, q + 12);
    assert(is[q + 0] == t[0] && is[q + 1] == t[1] && is[q + 2] == t[2] && is[q + 3] == t[3]);
    assert(is[q + 4] == t[4] && is[q + 5] == t[5] && is[q + 6] == t[6] && is[q + 7] == t[7]);
    assert(is[q + 8] == t[8] && is[q + 9] == t[9] && is[q + 10] == t[10] && is[q + 11] == t[11]);
    assert(fs[q + 0] == ft[0] && fs[q + 1] == ft[1] && fs[q + 2] == ft[2] && fs[q + 3] == ft[3]);
    assert(fs[q + 4] == ft[4] && fs[q + 5] == ft[5] && fs[q + 6] == ft[6] && fs[q + 7] == ft[7]);
    assert(fs[q + 8] == ft[8] && fs[q + 9] == ft[9] && fs[q + 10] == ft[10] && fs[q + 11] == ft[11]);
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 3));
    assert(lok(is, fs, sh, q + 4));
    assert(lok(is, fs, sh, q + 5));
    assert(lok(is, fs, sh, q + 6));
    assert(lok(is, fs, sh, q + 7));
    assert(lok(is, fs, sh, q + 8));
    assert(lok(is, fs, sh, q + 9));
    assert(lok(is, fs, sh, q + 10));
    assert(lok(is, fs, sh, q + 11));
    assert forall|x: int| q <= x < q + 12 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == q || x == q + 1 || x == q + 2 || x == q + 3 || x == q + 4 || x == q + 5 || x == q + 6 || x == q + 7
            || x == q + 8 || x == q + 9 || x == q + 10 || x == q + 11);
    }
}

/// [`lemma_xg_cert`] with the bail class, its first eleven words.
#[verifier::spinoff_prover]
proof fn lemma_xg_cert_u1(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        xg_cpre(is, fs, sh, l, q, true),
    ensures
        forall|x: int| q <= x < q + 11 ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(xg_insns);
    reveal(xg_f);
    let t = xg_insns(q, l.back, true);
    let ft = xg_f(true);
    assert forall|j: int| 0 <= j < 21 implies #[trigger] is[q + j] == t[j] && fs[q + j] == ft[j] by {
        lemma_at(is, q, t, j);
    }
    lemma_br(q + 1, l.back);
    lemma_br(q + 4, b3_pc());
    lemma_br(q + 6, q + 15);
    lemma_br(q + 9, q + 21);
    assert(is[q + 0] == t[0] && is[q + 1] == t[1] && is[q + 2] == t[2] && is[q + 3] == t[3]);
    assert(is[q + 4] == t[4] && is[q + 5] == t[5] && is[q + 6] == t[6] && is[q + 7] == t[7]);
    assert(is[q + 8] == t[8] && is[q + 9] == t[9] && is[q + 10] == t[10]);
    assert(fs[q + 0] == ft[0] && fs[q + 1] == ft[1] && fs[q + 2] == ft[2] && fs[q + 3] == ft[3]);
    assert(fs[q + 4] == ft[4] && fs[q + 5] == ft[5] && fs[q + 6] == ft[6] && fs[q + 7] == ft[7]);
    assert(fs[q + 8] == ft[8] && fs[q + 9] == ft[9] && fs[q + 10] == ft[10] && fs[q + 11] == ft[11]);
    assert(fs[q + 15] == ft[15]);
    assert(lok(is, fs, sh, q));
    assert(lok(is, fs, sh, q + 1));
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 3));
    assert(lok(is, fs, sh, q + 4));
    assert(lok(is, fs, sh, q + 5));
    assert(lok(is, fs, sh, q + 6));
    assert(lok(is, fs, sh, q + 7));
    assert(lok(is, fs, sh, q + 8));
    assert(lok(is, fs, sh, q + 9));
    assert(lok(is, fs, sh, q + 10));
    assert forall|x: int| q <= x < q + 11 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == q || x == q + 1 || x == q + 2 || x == q + 3 || x == q + 4 || x == q + 5 || x == q + 6 || x == q + 7
            || x == q + 8 || x == q + 9 || x == q + 10);
    }
}

/// [`lemma_xg_cert`] with the bail class, its last ten words.
#[verifier::spinoff_prover]
proof fn lemma_xg_cert_u2(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        xg_cpre(is, fs, sh, l, q, true),
    ensures
        forall|x: int| q + 11 <= x < q + 21 ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(xg_insns);
    reveal(xg_f);
    let t = xg_insns(q, l.back, true);
    let ft = xg_f(true);
    assert forall|j: int| 0 <= j < 21 implies #[trigger] is[q + j] == t[j] && fs[q + j] == ft[j] by {
        lemma_at(is, q, t, j);
    }
    lemma_br(q + 12, q + 19);
    lemma_br(q + 14, q + 21);
    lemma_br(q + 17, q + 21);
    lemma_br(q + 20, b3_pc());
    assert(is[q + 11] == t[11] && is[q + 12] == t[12] && is[q + 13] == t[13] && is[q + 14] == t[14]);
    assert(is[q + 15] == t[15] && is[q + 16] == t[16] && is[q + 17] == t[17] && is[q + 18] == t[18]);
    assert(is[q + 19] == t[19] && is[q + 20] == t[20]);
    assert(fs[q + 11] == ft[11] && fs[q + 12] == ft[12] && fs[q + 13] == ft[13] && fs[q + 14] == ft[14]);
    assert(fs[q + 15] == ft[15] && fs[q + 16] == ft[16] && fs[q + 17] == ft[17] && fs[q + 18] == ft[18]);
    assert(fs[q + 19] == ft[19] && fs[q + 20] == ft[20]);
    assert(lok(is, fs, sh, q + 11));
    assert(lok(is, fs, sh, q + 12));
    assert(lok(is, fs, sh, q + 13));
    assert(lok(is, fs, sh, q + 14));
    assert(lok(is, fs, sh, q + 15));
    assert(lok(is, fs, sh, q + 16));
    assert(lok(is, fs, sh, q + 17));
    assert(lok(is, fs, sh, q + 18));
    assert(lok(is, fs, sh, q + 19));
    assert(lok(is, fs, sh, q + 20));
    assert forall|x: int| q + 11 <= x < q + 21 implies #[trigger] lok(is, fs, sh, x) by {
        assert(x == q + 11 || x == q + 12 || x == q + 13 || x == q + 14 || x == q + 15 || x == q + 16 || x == q + 17
            || x == q + 18 || x == q + 19 || x == q + 20);
    }
}

} // verus!

verus! {

// ---- JS7 ----

/// JS7 of the template: its immediates are CR and LF
/// (`templates::cmp_const`) and 0x80 (`templates::wide_unit`), no value
/// of the pattern's.
pub(crate) proof fn lemma_xg_lowered(q: int, back: int, u: bool, c: super::btenc::Ctx)
    ensures
        super::btlowered::lowered(xg_insns(q, back, u), c),
{
    reveal(xg_insns);
    assert(super::templates::cmp_const(0x0d) && super::templates::cmp_const(0x0a));
    assert(super::templates::wide_unit(0x80));
    assert(super::btlowered::lowered(xg_insns(q, back, u), c));
}

// ---- The flags rule ----

/// The template at `q` keeps the flags rule (`op::aflags_ok`), on to its
/// end: each `b.cond` follows its compare, and its branches go to the
/// backtrack routine, the bail exit, its own words that read no flags,
/// and its end.
pub(crate) proof fn lemma_xg_flags(is: Seq<Insn>, q: int, back: int, u: bool)
    requires
        is.len() <= super::btenc::MAX_WORDS,
        0 <= q,
        0 <= back,
        at_code(is, q, xg_insns(q, back, u)),
        super::emit::flags::lab(is, back),
        super::emit::flags::lab(is, b3_pc()),
        super::emit::flags::lab(is, q + xg_insns(q, back, u).len()),
    ensures
        super::op::aflags_in(is, q, q + xg_insns(q, back, u).len()),
        super::emit::flags::lab(is, q),
{
    lemma_xg_len(q, back, u);
    assert(super::btenc::MAX_WORDS < 0x4_0000);
    if back > is.len() {
        assert(super::emit::flags::lab(is, back));
    }
    let e = q + xg_len(u);
    assert forall|pc: int| q <= pc < e implies #[trigger] super::op::aflag_at(is, pc) by {
        lemma_xg_flag_at(is, q, back, u, pc);
    }
    let t = xg_insns(q, back, u);
    reveal(xg_insns);
    lemma_at(is, q, t, 0);
}

/// One instruction of [`lemma_xg_flags`].
#[verifier::spinoff_prover]
proof fn lemma_xg_flag_at(is: Seq<Insn>, q: int, back: int, u: bool, pc: int)
    requires
        is.len() <= super::btenc::MAX_WORDS,
        0 <= q,
        0 <= back < 0x4_0000,
        q <= pc < q + xg_len(u),
        at_code(is, q, xg_insns(q, back, u)),
        super::emit::flags::lab(is, back),
        super::emit::flags::lab(is, b3_pc()),
        super::emit::flags::lab(is, q + xg_len(u)),
    ensures
        super::op::aflag_at(is, pc),
{
    lemma_xg_len(q, back, u);
    reveal(xg_insns);
    let t = xg_insns(q, back, u);
    assert(super::btenc::MAX_WORDS < 0x4_0000);
    assert forall|j: int| 0 <= j < xg_len(u) implies #[trigger] is[q + j] == t[j] by {
        lemma_at(is, q, t, j);
    }
    lemma_br(pc, back);
    lemma_br(pc, b3_pc());
    lemma_br(pc, q + xg_len(u));
    if u {
        lemma_br(pc, q + 15);
        lemma_br(pc, q + 19);
        assert(is[q + 15] == t[15] && is[q + 19] == t[19]);
    } else {
        lemma_br(pc, q + 11);
        assert(is[q + 11] == t[11]);
    }
    assert(is[q + (pc - q)] == t[pc - q]);
    if pc > q {
        assert(is[q + (pc - 1 - q)] == t[pc - 1 - q]);
    }
}

} // verus!

verus! {

// ---- The certificate's dispatch ----

/// A `\X`'s body and its facts (`btcert::body_f`): the template's, as
/// many, from [`bd`].
pub(crate) proof fn lemma_body_xg_eq(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is ExtGrapheme,
    ensures
        body_insns(p, l, k, q) == xg_insns(q, l.back, l.bail),
        super::btcert::body_f(p, l, k) == xg_f(l.bail),
        super::btcert::body_f(p, l, k).len() == body_insns(p, l, k, q).len(),
        super::btcert::body_f(p, l, k).len() > 0 && super::btcert::body_f(p, l, k)[0] == bd(),
{
    reveal(super::btcert::body_f);
    lemma_xg_len(q, l.back, l.bail);
    lemma_xg_f(l.bail);
}

/// A `\X`'s body at `q` is certified.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_xg_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    p: Program<u8>,
    k: int,
    q: int,
    e: int,
)
    requires
        super::btcert::body_pre(is, fs, sh, l, p, k, q, e),
        p.insts@[k] is ExtGrapheme,
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    lemma_body_xg_eq(p, l, k, q);
    lemma_xg_f(l.bail);
    lemma_xg_len(q, l.back, l.bail);
    lemma_xg_cert(is, fs, sh, l, q, l.bail);
}

/// [`lemma_tmpl_len`](super::btvalidate::lemma_tmpl_len) for a `\X`.
pub(crate) proof fn lemma_tmpl_len_xg(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is ExtGrapheme,
    ensures
        super::btsim::tmpl(p, l, k).len() == super::btvalidate::tmpl_len(p, l, k),
{
    reveal(super::btsim::tmpl);
    lemma_xg_len(l.heads[k] + super::btsim::chg_len(l.chg[k]), l.back, l.bail);
}

/// The flags rule of a `\X`'s body (`btemit::flags::lemma_body`'s arm).
pub(crate) proof fn lemma_xg_body_flags(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        super::btemit::flags::bctx(is, l),
        0 <= k < p.insts@.len(),
        p.insts@[k] is ExtGrapheme,
        0 <= q,
        at_code(is, q, body_insns(p, l, k, q)),
        super::emit::flags::lab(is, q + body_insns(p, l, k, q).len()),
    ensures
        super::op::aflags_in(is, q, q + body_insns(p, l, k, q).len()),
        super::emit::flags::lab(is, q),
{
    assert(body_insns(p, l, k, q) == xg_insns(q, l.back, l.bail));
    lemma_xg_flags(is, q, l.back, l.bail);
}

} // verus!

verus! {

// ---- The emitter's builder ----

/// Appends the body of the `\X` at `k` at `q` to `out`
/// (`btvalidate::tmpl_b`'s arm), stated as `body_insns`.
pub(crate) fn xg_body_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is ExtGrapheme,
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + super::btsim::body_insns(*p, l.lay(), k as int, q as int),
{
    let _ = (p, k);  // named by the contract only
    xg_b(out, q, l.back, l.bail);
    assert(super::btsim::body_insns(*p, l.lay(), k as int, q as int) == xg_insns(q as int, l.lay().back, l.bail));
}

/// Appends [`xg_insns`] at `q` to `out` (BT-X): `u` with the bail class.
pub(crate) fn xg_b(out: &mut Ops, q: usize, back: usize, u: bool)
    requires
        q < 0x0800_1000,
        back < 0x4000_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + xg_insns(q as int, back as int, u),
{
    let ghost start = old(out)@;
    proof {
        reveal(xg_insns);
        assert(b3_pc() == 6);
    }
    out.push(Op::CmpPosLen);
    out.push(bc_x(q + 1, Cond::Hs, back));
    out.push(Op::LoadUnit { t: 9, m: 2 });
    if u {
        out.push(Op::CmpWImm { n: 9, imm: 0x80 });
        out.push(bc_x(q + 4, Cond::Hs, 6));
        out.push(Op::CmpWImm { n: 9, imm: 0x0d });
        out.push(bc_x(q + 6, Cond::Ne, q + 15));
        out.push(Op::IncPos);
        out.push(Op::CmpPosLen);
        out.push(bc_x(q + 9, Cond::Hs, q + 21));
        out.push(Op::LoadUnit { t: 9, m: 2 });
        out.push(Op::CmpWImm { n: 9, imm: 0x0a });
        out.push(bc_x(q + 12, Cond::Ne, q + 19));
        out.push(Op::IncPos);
        out.push(b_to_x(q + 14, q + 21));
        out.push(Op::IncPos);
        out.push(Op::CmpPosLen);
        out.push(bc_x(q + 17, Cond::Hs, q + 21));
        out.push(Op::LoadUnit { t: 9, m: 2 });
        out.push(Op::CmpWImm { n: 9, imm: 0x80 });
        out.push(bc_x(q + 20, Cond::Hs, 6));
    } else {
        out.push(Op::CmpWImm { n: 9, imm: 0x0d });
        out.push(bc_x(q + 4, Cond::Ne, q + 11));
        out.push(Op::IncPos);
        out.push(Op::CmpPosLen);
        out.push(bc_x(q + 7, Cond::Hs, q + 12));
        out.push(Op::LoadUnit { t: 9, m: 2 });
        out.push(Op::CmpWImm { n: 9, imm: 0x0a });
        out.push(bc_x(q + 10, Cond::Ne, q + 12));
        out.push(Op::IncPos);
    }
    assert(out@ =~= start + xg_insns(q as int, back as int, u));
}

// ---- The emitter's checks and lengths ----

/// [`inst_ok`] of the `\X` at `k`: [`xg_ok`], computed.
pub(crate) fn xg_inst_ok_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: bool)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is ExtGrapheme,
    ensures
        r == inst_ok(*p, l.lay(), k as int),
{
    proof {
        reveal(inst_ok);
    }
    let ghost lay = l.lay();
    let site = l.site[k];
    assert(lay.site[k as int] == if site == u32::MAX { -1int } else { site as int });
    matches!(p.insts[k], Inst::ExtGrapheme) && site == u32::MAX && l.verbs
}

/// [`tmpl_len`](super::btvalidate::tmpl_len) of the `\X` at `k`: its
/// charge, then its words ([`xg_len`]).
pub(crate) fn xg_tmpl_len_x(p: &Program<u8>, l: &BtLayout, k: usize) -> (r: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is ExtGrapheme,
    ensures
        r as int == super::btvalidate::tmpl_len(*p, l.lay(), k as int),
        r <= 0x10000,
{
    let _ = p;  // named by the contract only
    let ghost lay = l.lay();
    assert(lay.chg[k as int] == l.chg@[k as int] as int);
    let c: usize = if l.chg[k] > 0 {
        2
    } else {
        0
    };
    let w: usize = if l.bail {
        21
    } else {
        12
    };
    c + w
}

} // verus!
