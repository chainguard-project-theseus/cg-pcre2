//! The read-set bridge over programs with a scan_substring (BT-scs-u part
//! c, #2346; proof and spec only).
//!
//! `btutf_scsb` states each scan_substring and non-atomic lookaround step
//! of the bridge, and wires the non-atomic lookaround's arm into the
//! bridge for programs with no scan_substring. This module carries the
//! rest: the stack's structure in a program with one ([`scs_inv`]), which
//! makes every cut of the stack keep the view (`btutf_scsb::cuts_ok`,
//! [`lemma_inv_cut`]: the restore markers a cut takes away net out), and
//! the sibling recursion over such programs ([`lemma_run_view_cvs`] and its
//! siblings), over `btutf_scsb::frames_okv` and the view each step leaves
//! in force.
//!
//! The structure, read down the stack as `spec_napl::top_open` searches
//! it:
//!
//! - a closed marker over a span (`spec_napl::closes_c`) keeps the view:
//!   the view in force below the span (`btutf_scsb::view_at`) has the
//!   subject of the one in force above it, and the structure holds below
//!   the span and inside it;
//! - a restore marker on the search's path lies just above its own open
//!   scan_substring's mark ([`open_s`]), which every search stops at, and
//!   the structure holds below it under the view it puts back;
//! - any other choice point is passed.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btsim::{nl_unit, nonutf, reads_nl};
#[cfg(verus_keep_ghost)]
use super::btutf::{frame_ok, greedy_at, look1_utf_at, reads_ascii, reads_back};
#[cfg(verus_keep_ghost)]
use super::btutf_scs::{has_nsl, mark_ok};
#[cfg(verus_keep_ghost)]
use super::btutf_scsb::{
    anchors_okn, cuts_ok, cv_okn, frames_okv, lemma_frames_okv_cutv, lemma_frames_okv_push,
    lemma_gm_push, lemma_okn_back_mark, lemma_okn_cond_same, lemma_okn_group_same,
    lemma_okn_groups, lemma_okn_insts, lemma_okn_kinds, lemma_okn_vlb_stuck, lemma_places_bm,
    lemma_view_at_cong, lemma_view_at_push, lemma_view_at_split, lemma_view_at_step,
    lemma_view_at_whole, marker, places_bm, places_gm, pop_view, view_at, view_pre,
};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Inst, LookKind, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, ChoiceC, Config, GroupNext, MarkKind, look_c_at, look_g_at, look1_at, mark_neg,
    moved, passed, snap, top_mark,
};
#[cfg(verus_keep_ghost)]
use crate::vm::spec_napl::{
    closed_mark, closes_c, is_closed, look_n_at, napl_cost, napl_step, top_open,
};
#[cfg(verus_keep_ghost)]
use crate::vm::spec_scs::{
    ScsNext, cut_scs, is_restore, restore_mark, rs_view, scs_at, scs_cost, scs_step,
};
#[cfg(verus_keep_ghost)]
use crate::vm::spec_vlb::look_v_at;

verus! {

// ---- The stack's structure ----

/// An open scan_substring's mark: a lookaround's mark at a
/// `spec_scs::scs_at` lookaround, which every search for a group's mark
/// (`spec::top_mark`, `spec_napl::top_open`) stops at, and which is no
/// cut's mark.
pub(crate) open spec fn open_s(q: Program<u8>, ch: ChoiceC) -> bool {
    ch matches ChoiceC::Mark(x, k) && k is Look && scs_at(q, x.pc)
}

/// The stack's structure in a run of a program with a scan_substring,
/// under the view `v` in force (BT-scs-u part c), read down the stack as
/// `spec_napl::top_open` searches it (the module's doc).
pub(crate) open spec fn scs_inv(q: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>) -> bool
    decreases stack.len(),
{
    if stack.len() == 0 {
        true
    } else if closes_c(stack) {
        let t = snap(stack.last()).pos;
        let d = stack.drop_last();
        &&& view_at(v, stack, t).s == v.s
        &&& scs_inv(q, v, stack.subrange(0, t))
        &&& if is_restore(d.last()) {
            scs_inv(q, rs_view(v, snap(d.last())), d.drop_last())
        } else {
            scs_inv(q, v, d)
        }
    } else if is_restore(stack.last()) {
        &&& stack.len() >= 2
        &&& open_s(q, stack[stack.len() - 2])
        &&& scs_inv(q, rs_view(v, snap(stack.last())), stack.drop_last())
    } else {
        scs_inv(q, v, stack.drop_last())
    }
}

/// [`scs_inv`] where backtracking may meet a restore marker on top (the
/// one under a closed marker it has popped, or the one above an open
/// scan_substring's mark): the structure below it under the view it
/// puts back.
pub(crate) open spec fn scs_invb(q: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>) -> bool {
    if stack.len() > 0 && is_restore(stack.last()) {
        scs_inv(q, rs_view(v, snap(stack.last())), stack.drop_last())
    } else {
        scs_inv(q, v, stack)
    }
}

/// [`scs_inv`] reads the view through its subject and the whole subject
/// only.
pub(crate) proof fn lemma_inv_cong(q: Program<u8>, v: AttemptView<u8>, w: AttemptView<u8>, stack: Seq<ChoiceC>)
    requires
        v.s == w.s,
        v.whole == w.whole,
    ensures
        scs_inv(q, v, stack) == scs_inv(q, w, stack),
        scs_invb(q, v, stack) == scs_invb(q, w, stack),
    decreases stack.len(),
{
    if stack.len() > 0 {
        let top = stack.last();
        let d = stack.drop_last();
        if closes_c(stack) {
            let t = snap(top).pos;
            lemma_view_at_cong(v, w, stack, t);
            lemma_inv_cong(q, v, w, stack.subrange(0, t));
            if is_restore(d.last()) {
                lemma_inv_cong(q, rs_view(v, snap(d.last())), rs_view(w, snap(d.last())), d.drop_last());
            } else {
                lemma_inv_cong(q, v, w, d);
            }
        } else if is_restore(top) {
            lemma_inv_cong(q, rs_view(v, snap(top)), rs_view(w, snap(top)), d);
        } else {
            lemma_inv_cong(q, v, w, d);
        }
        if is_restore(top) {
            lemma_inv_cong(q, rs_view(v, snap(top)), rs_view(w, snap(top)), d);
        }
    }
}

/// A push of a choice point that is no restore and no closed marker keeps
/// [`scs_inv`].
pub(crate) proof fn lemma_inv_push(q: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, ch: ChoiceC)
    requires
        !is_restore(ch),
        !is_closed(ch),
    ensures
        scs_inv(q, v, stack.push(ch)) == scs_inv(q, v, stack),
{
    let s = stack.push(ch);
    assert(s.last() == ch);
    assert(s.drop_last() =~= stack);
    assert(!closes_c(s));
}

/// [`scs_inv`] is [`scs_invb`].
pub(crate) proof fn lemma_inv_b(q: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>)
    requires
        scs_inv(q, v, stack),
    ensures
        scs_invb(q, v, stack),
{
    if stack.len() > 0 && is_restore(stack.last()) {
        assert(!closes_c(stack));
    }
}

/// Backtracking's pop keeps [`scs_invb`] under the view it leaves in
/// force ([`pop_view`]), and below a choice point that is no restore and
/// no closed marker gives [`scs_inv`], from which the run goes on.
pub(crate) proof fn lemma_invb_pop(q: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>)
    requires
        scs_invb(q, v, stack),
        stack.len() > 0,
    ensures
        scs_invb(q, pop_view(v, stack.last()), stack.drop_last()),
        !is_restore(stack.last()) && !is_closed(stack.last()) ==> scs_inv(q, v, stack.drop_last()),
{
    let top = stack.last();
    let d = stack.drop_last();
    if is_restore(top) {
        lemma_inv_b(q, rs_view(v, snap(top)), d);
    } else if closes_c(stack) {
        assert(d.len() > 0);
    } else {
        lemma_inv_b(q, v, d);
    }
}

/// `spec_napl::top_open`'s search under [`scs_inv`]: the structure holds
/// of the stack up to the mark it finds, under the view in force there,
/// which has the subject of `v` unless the mark is an open
/// scan_substring's with its restore marker just above it.
pub(crate) proof fn lemma_inv_walk(q: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, look: bool)
    requires
        scs_inv(q, v, stack),
        top_open(stack, look) >= 0,
    ensures
        ({
            let t = top_open(stack, look);
            let w = view_at(v, stack, t + 1);
            &&& t + 1 <= stack.len()
            &&& scs_inv(q, w, stack.subrange(0, t + 1))
            &&& w.s == v.s || (open_s(q, stack[t]) && t + 1 < stack.len() && is_restore(stack[t + 1]))
        }),
    decreases stack.len(),
{
    crate::vm::spec_napl::lemma_top_open(stack, look);
    let t = top_open(stack, look);
    let top = stack.last();
    let d = stack.drop_last();
    assert(top == stack[stack.len() - 1]);
    if closes_c(stack) {
        let u = snap(top).pos;
        let s1 = stack.subrange(0, u);
        assert(t == top_open(s1, look));
        crate::vm::spec_napl::lemma_top_open(s1, look);
        lemma_inv_walk(q, v, s1, look);
        let vu = view_at(v, stack, u);
        lemma_view_at_split(v, stack, t + 1, u);
        lemma_view_at_whole(v, stack, u);
        lemma_view_at_cong(vu, v, s1, t + 1);
        lemma_view_at_whole(vu, s1, t + 1);
        lemma_view_at_whole(v, s1, t + 1);
        assert(s1.subrange(0, t + 1) =~= stack.subrange(0, t + 1));
        lemma_inv_cong(q, view_at(v, stack, t + 1), view_at(v, s1, t + 1), stack.subrange(0, t + 1));
        assert(s1[t] == stack[t]);
        if t + 1 < u {
            assert(s1[t + 1] == stack[t + 1]);
        }
    } else if passed(top, look) || is_closed(top) {
        assert(t == top_open(d, look));
        if is_restore(top) {
            let sm = stack[stack.len() - 2];
            assert(d.last() == sm);
            assert(!is_closed(sm));
            assert(!closes_c(d));
            assert(!passed(sm, look));
            assert(t == d.len() - 1);
            let w = rs_view(v, snap(top));
            assert(view_at(w, d, t + 1) == w);
            assert(view_at(v, stack, t + 1) == view_at(w, d, t + 1));
            assert(stack.subrange(0, t + 1) =~= d);
        } else {
            lemma_inv_walk(q, v, d, look);
            crate::vm::spec_napl::lemma_top_open(d, look);
            assert(view_at(v, stack, t + 1) == view_at(v, d, t + 1));
            assert(d.subrange(0, t + 1) =~= stack.subrange(0, t + 1));
            assert(d[t] == stack[t]);
            if t + 1 < d.len() {
                assert(d[t + 1] == stack[t + 1]);
            }
        }
    } else {
        assert(t == stack.len() - 1);
        assert(stack.subrange(0, t + 1) =~= stack);
    }
}

/// A cut below the mark `spec_napl::top_open` finds, which is no open
/// scan_substring's, keeps the view (the view in force below it has
/// `v`'s subject) and [`scs_inv`].
pub(crate) proof fn lemma_inv_cut(q: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, look: bool)
    requires
        scs_inv(q, v, stack),
        top_open(stack, look) >= 0,
        !open_s(q, stack[top_open(stack, look)]),
    ensures
        ({
            let t = top_open(stack, look);
            &&& view_at(v, stack, t).s == v.s
            &&& view_at(v, stack, t).whole == v.whole
            &&& scs_inv(q, v, stack.subrange(0, t))
        }),
{
    let t = top_open(stack, look);
    crate::vm::spec_napl::lemma_top_open(stack, look);
    lemma_inv_walk(q, v, stack, look);
    let w = view_at(v, stack, t + 1);
    assert(!is_restore(stack[t]));
    lemma_view_at_step(v, stack, t);
    lemma_view_at_whole(v, stack, t + 1);
    let s1 = stack.subrange(0, t + 1);
    assert(s1.last() == stack[t]);
    assert(s1.drop_last() =~= stack.subrange(0, t));
    assert(!closes_c(s1));
    lemma_inv_cong(q, w, v, stack.subrange(0, t));
}

/// A cut below the mark `spec_napl::top_open` finds, which is no open
/// scan_substring's, keeps the frames, the places and the structure.
pub(crate) proof fn lemma_cut_s(p: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, look: bool, m: int)
    requires
        scs_inv(nonutf(p), v, stack),
        frames_okv(nonutf(p), v, stack),
        places_bm(p, stack, m),
        top_open(stack, look) >= 0,
        !open_s(nonutf(p), stack[top_open(stack, look)]),
    ensures
        ({
            let st = stack.subrange(0, top_open(stack, look));
            &&& scs_inv(nonutf(p), v, st)
            &&& scs_invb(nonutf(p), v, st)
            &&& frames_okv(nonutf(p), v, st)
            &&& places_bm(p, st, m)
        }),
{
    let q = nonutf(p);
    let t = top_open(stack, look);
    crate::vm::spec_napl::lemma_top_open(stack, look);
    lemma_inv_cut(q, v, stack, look);
    lemma_frames_okv_cutv(q, v, stack, t);
    lemma_places_bm(p, stack, m);
    lemma_inv_b(q, v, stack.subrange(0, t));
}

/// [`scs_inv`] gives `btutf_scsb::cuts_ok`: the marks a non-atomic
/// lookaround's cuts are below are no open scan_substring's.
pub(crate) proof fn lemma_inv_cuts_ok(p: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>)
    requires
        scs_inv(nonutf(p), v, stack),
    ensures
        cuts_ok(nonutf(p), v, stack),
{
    let q = nonutf(p);
    let t0 = top_open(stack, false);
    let t1 = top_open(stack, true);
    crate::vm::spec_napl::lemma_top_open(stack, false);
    crate::vm::spec_napl::lemma_top_open(stack, true);
    if 0 <= t0 {
        if let ChoiceC::Mark(m, k) = stack[t0] {
            if look_g_at(q, m.pc) && scs_at(q, m.pc) {
                crate::vm::spec_scs::lemma_scs_apart(q, m.pc);
            }
            if k is Atomic || look_g_at(q, m.pc) {
                lemma_inv_cut(q, v, stack, false);
            }
        }
    }
    if 0 <= t1 {
        if let ChoiceC::Mark(m, k) = stack[t1] {
            if look_g_at(q, m.pc) && scs_at(q, m.pc) {
                crate::vm::spec_scs::lemma_scs_apart(q, m.pc);
            }
            if k is Atomic || look_g_at(q, m.pc) {
                lemma_inv_cut(q, v, stack, true);
            }
        }
    }
}

// ---- The steps keep the structure ----

/// A non-atomic lookaround's step and a scan_substring's keep
/// [`scs_inv`] under the view they leave in force: a mark pushed; a cut
/// below an atomic group's or a lookaround group's mark
/// ([`lemma_inv_cut`]); a closed marker over a non-atomic lookaround's
/// span, whose view it keeps; into a scan_substring's body its mark with
/// its restore marker just above; past its `LookEnd` the restore marker
/// of the body's view and the closed marker over the span, under the view
/// the `LookStart`'s restore marker puts back, which is the one in force
/// below the span.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nsl_inv_s(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    requires
        anchors_okn(p),
        0 <= c.pc < p.insts@.len(),
        scs_inv(nonutf(p), v, stack),
        view_pre(v),
    ensures
        napl_step(nonutf(p), v, c, stack) matches GroupNext::Go(_, st) ==> scs_inv(nonutf(p), v, st),
        napl_step(nonutf(p), v, c, stack) matches GroupNext::Back(st) ==> scs_invb(nonutf(p), v, st),
        scs_step(nonutf(p), v, c, stack) matches ScsNext::Go(w, _, st) ==> scs_inv(nonutf(p), w, st),
        scs_step(nonutf(p), v, c, stack) matches ScsNext::Back(st) ==> scs_invb(nonutf(p), v, st),
        cuts_ok(nonutf(p), v, stack),
{
    reveal(napl_step);
    reveal(scs_step);
    reveal(crate::vm::spec_scs::back_view);
    let q = nonutf(p);
    assert(q.insts == p.insts);
    lemma_inv_cuts_ok(p, v, stack);
    lemma_inv_b(q, v, stack);
    let len = v.s.len() as int;
    match q.insts@[c.pc] {
        Inst::LookStart { .. } => {
            let mk = ChoiceC::Mark(c, MarkKind::Look);
            assert(!is_restore(mk) && !is_closed(mk));
            if look_n_at(q, c.pc) {
                lemma_inv_push(q, v, stack, mk);
            }
            if scs_at(q, c.pc) {
                if let Some(Some((from, to))) = crate::vm::spec_scs::scs_span_at(q, c) {
                    if v.floor <= from <= to <= v.end && to <= v.whole.len() {
                        let w = cut_scs(v, to);
                        let r = restore_mark(c, len, v.noteol, v.in_scs);
                        let s1 = stack.push(mk);
                        let s2 = s1.push(r);
                        assert(s2.last() == r);
                        assert(s2.drop_last() =~= s1);
                        assert(s2[s2.len() - 2] == mk);
                        assert(is_restore(r) && !is_closed(r));
                        assert(!closes_c(s2));
                        assert(open_s(q, mk));
                        lemma_inv_push(q, rs_view(w, snap(r)), stack, mk);
                        assert(rs_view(w, snap(r)).s == v.s);
                        lemma_inv_cong(q, rs_view(w, snap(r)), v, stack);
                    }
                }
            }
        },
        Inst::AtomicEnd => {
            let t = top_open(stack, false);
            crate::vm::spec_napl::lemma_top_open(stack, false);
            if 0 <= t < stack.len() && (stack[t] matches ChoiceC::Mark(_, k) && k is Atomic) {
                lemma_inv_cut(q, v, stack, false);
            }
        },
        Inst::LookEnd => {
            let t = top_open(stack, true);
            crate::vm::spec_napl::lemma_top_open(stack, true);
            if 0 <= t < stack.len() {
                if let ChoiceC::Mark(m, _) = stack[t] {
                    if look_n_at(q, m.pc) && q.insts@[m.pc]->end as int == c.pc {
                        if scs_at(q, m.pc) {
                            crate::vm::spec_scs::lemma_scs_apart(q, m.pc);
                        }
                        lemma_inv_cut(q, v, stack, true);
                        let cl = closed_mark(c, t);
                        let s1 = stack.push(cl);
                        assert(s1.last() == cl);
                        assert(s1.drop_last() =~= stack);
                        assert(closes_c(s1));
                        lemma_view_at_push(v, stack, cl, t);
                        assert(s1.subrange(0, t) =~= stack.subrange(0, t));
                        if is_restore(stack.last()) {
                            assert(!closes_c(stack));
                        }
                    } else if look_g_at(q, m.pc) && q.insts@[m.pc]->end as int == c.pc {
                        if scs_at(q, m.pc) {
                            crate::vm::spec_scs::lemma_scs_apart(q, m.pc);
                        }
                        lemma_inv_cut(q, v, stack, true);
                        lemma_inv_b(q, v, stack.subrange(0, t));
                    }
                    if t + 1 < stack.len() && is_restore(stack[t + 1]) && scs_at(q, m.pc) && q.insts@[m.pc]->end as int
                        == c.pc {
                        lemma_nsl_inv_end(q, v, c, stack, t);
                    }
                }
            }
        },
        _ => {},
    }
}

/// [`lemma_nsl_inv_s`] at a scan_substring's `LookEnd`, over the mark at
/// `t` that `spec_napl::top_open` finds, with its restore marker just
/// above.
proof fn lemma_nsl_inv_end(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, t: int)
    requires
        scs_inv(q, v, stack),
        view_pre(v),
        t == top_open(stack, true),
        0 <= t,
        t + 1 < stack.len(),
        is_restore(stack[t + 1]),
    ensures
        ({
            let rr = stack[t + 1];
            let w2 = AttemptView { noteol: false, ..rs_view(v, snap(rr)) };
            let st = stack.push(restore_mark(c, v.s.len() as int, false, true)).push(closed_mark(c, t));
            scs_inv(q, w2, st)
        }),
{
    crate::vm::spec_napl::lemma_top_open(stack, true);
    let rr = stack[t + 1];
    let x = snap(rr);
    let w2 = AttemptView { noteol: false, ..rs_view(v, x) };
    let r2 = restore_mark(c, v.s.len() as int, false, true);
    let cl = closed_mark(c, t);
    let s1 = stack.push(r2);
    let s2 = s1.push(cl);
    lemma_inv_walk(q, v, stack, true);
    assert(!is_restore(stack[t]));
    assert(!is_closed(stack[t]));
    lemma_view_at_step(v, stack, t + 1);
    lemma_view_at_whole(v, stack, t + 2);
    lemma_view_at_step(v, stack, t);
    let wt = view_at(v, stack, t + 1);
    assert(wt.s == w2.s);
    assert(wt.whole == w2.whole);
    // Below the span: the structure under the view the `LookStart`'s
    // restore marker puts back.
    let sa = stack.subrange(0, t + 1);
    assert(sa.last() == stack[t]);
    assert(sa.drop_last() =~= stack.subrange(0, t));
    assert(!closes_c(sa));
    lemma_inv_cong(q, wt, w2, stack.subrange(0, t));
    assert(s2.subrange(0, t) =~= stack.subrange(0, t));
    // The span keeps the view.
    lemma_view_at_push(w2, s1, cl, t);
    lemma_view_at_push(w2, stack, r2, t);
    let wr = rs_view(w2, snap(r2));
    assert(wr.s == v.s);
    lemma_view_at_cong(wr, v, stack, t);
    assert(view_at(w2, s2, t).s == w2.s);
    // Inside the span: the structure under the body's view.
    lemma_inv_cong(q, wr, v, stack);
    assert(s2.last() == cl);
    assert(s2.drop_last() =~= s1);
    assert(s1.last() == r2);
    assert(s1.drop_last() =~= stack);
    assert(closes_c(s2));
}

/// A group's step keeps [`places_gm`], `btutf_scsb::frames_okv` and
/// [`scs_inv`] (`btutf_scsb::lemma_group_gm` over a stack that may hold
/// restore markers): it pushes its mark at its own instruction, or cuts
/// the stack below an atomic group's or a lookaround group's mark, which
/// `spec::top_mark` finds with no closed marker above, so
/// `spec_napl::top_open` finds it too ([`lemma_cut_s`]).
pub(crate) proof fn lemma_group_gmv(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    requires
        anchors_okn(p),
        0 <= c.pc < p.insts@.len(),
        0 <= v.floor,
        places_gm(p, c, stack, v.floor),
        frames_okv(nonutf(p), v, stack),
        scs_inv(nonutf(p), v, stack),
    ensures
        crate::vm::spec::group_step(p, v, c, stack) matches GroupNext::Go(n, st) ==> places_gm(p, n, st, v.floor)
            && frames_okv(nonutf(p), v, st) && scs_inv(nonutf(p), v, st),
        crate::vm::spec::group_step(p, v, c, stack) matches GroupNext::Back(st) ==> places_bm(p, st, v.floor)
            && frames_okv(nonutf(p), v, st) && scs_invb(nonutf(p), v, st),
{
    let q = nonutf(p);
    let m = v.floor;
    lemma_places_bm(p, stack, m);
    lemma_inv_b(q, v, stack);
    match p.insts@[c.pc] {
        Inst::LookStart { look, end, .. } => if let LookKind::Behind { max, .. } = look.kind {
            crate::vm::spec_lbu::lemma_behind_u_places(p, v, c, stack, max, look.negated, end as int);
        },
        _ => {},
    }
    match p.insts@[c.pc] {
        Inst::AtomicStart | Inst::LookStart { .. } => {
            let kind = if p.insts@[c.pc] is AtomicStart {
                MarkKind::Atomic
            } else {
                MarkKind::Look
            };
            let mk = ChoiceC::Mark(c, kind);
            assert(frame_ok(q, v.s, mk) && !is_restore(mk) && !is_closed(mk));
            lemma_frames_okv_push(q, v, stack, mk);
            lemma_inv_push(q, v, stack, mk);
            lemma_inv_b(q, v, stack.push(mk));
        },
        Inst::AtomicEnd => {
            let i = top_mark(stack, false);
            crate::vm::spec::lemma_top_mark(stack, false);
            if 0 <= i && (stack[i] matches ChoiceC::Mark(_, k) && k is Atomic) {
                crate::vm::spec_napl::lemma_top_open_mark(stack, false);
                lemma_cut_s(p, v, stack, false, m);
            }
        },
        Inst::LookEnd => {
            let i = top_mark(stack, true);
            crate::vm::spec::lemma_top_mark(stack, true);
            if 0 <= i < stack.len() {
                if let ChoiceC::Mark(x, _) = stack[i] {
                    if look_g_at(p, x.pc) {
                        lemma_okn_kinds(p, x.pc);
                        if scs_at(q, x.pc) {
                            crate::vm::spec_scs::lemma_scs_apart(q, x.pc);
                        }
                        crate::vm::spec_napl::lemma_top_open_mark(stack, true);
                        lemma_cut_s(p, v, stack, true, m);
                        assert(!marker(stack[i]));
                        assert(x.pos >= m);
                    }
                }
            }
        },
        _ => {},
    }
}

/// An assertion condition's step keeps [`places_gm`],
/// `btutf_scsb::frames_okv` and [`scs_inv`] (`btutf_scsb::lemma_cond_gm`
/// over a stack that may hold restore markers); it never backtracks.
pub(crate) proof fn lemma_cond_gmv(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    requires
        anchors_okn(p),
        0 <= c.pc < p.insts@.len(),
        places_gm(p, c, stack, v.floor),
        frames_okv(nonutf(p), v, stack),
        scs_inv(nonutf(p), v, stack),
    ensures
        crate::vm::spec::cond_step(p, v, c, stack) matches GroupNext::Go(n, st) ==> places_gm(p, n, st, v.floor)
            && frames_okv(nonutf(p), v, st) && scs_inv(nonutf(p), v, st),
        !(crate::vm::spec::cond_step(p, v, c, stack) is Back),
{
    let q = nonutf(p);
    let m = v.floor;
    lemma_places_bm(p, stack, m);
    match p.insts@[c.pc] {
        Inst::LookStart { .. } => {
            let mk = ChoiceC::Mark(c, MarkKind::Look);
            assert(frame_ok(q, v.s, mk) && !is_restore(mk) && !is_closed(mk));
            lemma_frames_okv_push(q, v, stack, mk);
            lemma_inv_push(q, v, stack, mk);
        },
        Inst::LookEnd => {
            let i = top_mark(stack, true);
            crate::vm::spec::lemma_top_mark(stack, true);
            if 0 <= i < stack.len() {
                if let ChoiceC::Mark(x, _) = stack[i] {
                    if look_c_at(p, x.pc) {
                        lemma_okn_kinds(p, x.pc);
                        if scs_at(q, x.pc) {
                            crate::vm::spec_scs::lemma_scs_apart(q, x.pc);
                        }
                        crate::vm::spec_napl::lemma_top_open_mark(stack, true);
                        lemma_cut_s(p, v, stack, true, m);
                        assert(!marker(stack[i]));
                        assert(x.pos >= m);
                    }
                }
            }
        },
        _ => {},
    }
}

// ---- The bridge over a program with a scan_substring ----

/// What `btutf::lemma_run_view_cv` (and `lemma_rep_view_cv`) asks of a
/// program with a scan_substring or a non-atomic lookaround (BT-scs-u
/// part c): one of `btutf_scsb::cv_okn`, [`places_gm`], the frames over
/// the view in force at each (`btutf_scsb::frames_okv`), a view whose
/// subject is a prefix of the whole (`btutf_scsb::view_pre`) and the
/// stack's structure ([`scs_inv`]).
pub(crate) open spec fn scs_ok(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>) -> bool {
    &&& cv_okn(p)
    &&& has_nsl(nonutf(p))
    &&& places_gm(p, c, stack, v.floor)
    &&& frames_okv(nonutf(p), v, stack)
    &&& view_pre(v)
    &&& scs_inv(nonutf(p), v, stack)
}

/// [`scs_ok`] for backtracking (`btutf::lemma_back_view_cv`): with
/// [`places_bm`] and [`scs_invb`].
pub(crate) open spec fn scs_okb(p: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>) -> bool {
    &&& cv_okn(p)
    &&& has_nsl(nonutf(p))
    &&& places_bm(p, stack, v.floor)
    &&& frames_okv(nonutf(p), v, stack)
    &&& view_pre(v)
    &&& scs_invb(nonutf(p), v, stack)
}

/// `btutf::lemma_run_view_cv` for a program of `btutf_scsb::cv_okn` with
/// a scan_substring or a non-atomic lookaround (BT-scs-u part c): the run
/// of `nonutf(p)` whose reads are below 0x80 (`btutf::reads_ascii`) is the
/// run of `p` itself, from a configuration of [`scs_ok`]. Each
/// instruction steps as in `btutf_scsb::lemma_run_view_cvn`; a group's in
/// [`lemma_grp_view_cvs`].
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_view_cvs(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        scs_ok(p, v, c, stack),
        0 <= v.floor,
        reads_ascii(nonutf(p), v, c, stack, fuel),
    ensures
        crate::vm::spec::vm_run_cv(nonutf(p), v, c, stack, fuel) == crate::vm::spec::vm_run_cv(p, v, c, stack, fuel),
    decreases fuel, 0nat,
{
    reveal_with_fuel(crate::vm::spec::vm_run_cv, 1);
    reveal_with_fuel(reads_ascii, 1);
    let q = nonutf(p);
    if fuel == 0 || !(0 <= c.pc < p.insts@.len()) {
        return;
    }
    let f = (fuel - 1) as nat;
    let inst = p.insts@[c.pc];
    let pos = c.pos;
    let m = v.floor;
    assert(q.insts == p.insts);
    lemma_okn_insts(p, c.pc);
    lemma_okn_kinds(p, c.pc);
    if inst is AtomicStart || inst is AtomicEnd || inst is LookEnd || inst is LookStart && !look1_at(p, c.pc) {
        assert(!crate::vm::spec::local_item(inst) && !crate::vm::spec::state_inst(inst));
        assert(super::btutf::reads_grp(q, v, c, stack, f));
        lemma_grp_view_cvs(p, v, c, stack, f);
        return;
    }
    lemma_inv_b(q, v, stack);
    match inst {
        Inst::Jump(t) => {
            lemma_run_view_cvs(p, v, moved(c, t as int, pos), stack, f);
        },
        Inst::Callout(_) => {
            lemma_run_view_cvs(p, v, moved(c, c.pc + 1, pos), stack, f);
        },
        Inst::Split { first, second } => {
            let ch = ChoiceC::At(moved(c, second as int, pos));
            lemma_frames_okv_push(q, v, stack, ch);
            lemma_inv_push(q, v, stack, ch);
            lemma_gm_push(p, c, stack, ch, moved(c, first as int, pos), m);
            lemma_run_view_cvs(p, v, moved(c, first as int, pos), stack.push(ch), f);
        },
        Inst::Fail => lemma_back_view_cvs(p, v, stack, f),
        Inst::Match => if !crate::vm::spec::match_ok(crate::vm::spec::state_view(v, c), pos) {
            lemma_back_view_cvs(p, v, stack, f);
        },
        Inst::Assert(a) => {
            assert(reads_nl(a) ==> nl_unit(p.newline) < 256);
            super::btutf::lemma_anchor_ascii(
                a,
                v.s,
                v.whole,
                v.true_end,
                v.notbol,
                v.noteol,
                v.start_offset,
                p.newline,
                pos,
            );
            if crate::vm::spec::anchor_spec(
                a,
                v.s,
                v.whole,
                v.true_end,
                v.notbol,
                v.noteol,
                v.start_offset,
                q.newline,
                false,
                pos,
            ) {
                lemma_run_view_cvs(p, v, moved(c, c.pc + 1, pos), stack, f);
            } else {
                lemma_back_view_cvs(p, v, stack, f);
            }
        },
        Inst::WordBoundary { negated } => {
            super::btutf::lemma_step_wb(p.tables, v.s, v.floor, pos, negated);
            if crate::vm::spec::boundary_spec(q.tables, v.s, v.floor, false, pos, negated) {
                lemma_run_view_cvs(p, v, moved(c, c.pc + 1, pos), stack, f);
            } else {
                lemma_back_view_cvs(p, v, stack, f);
            }
        },
        Inst::UcpWordBoundary { negated } => {
            super::btutf::lemma_step_ucp_wb(v.s, v.floor, pos, negated);
            if crate::vm::spec::ucp_boundary_spec(v.s, v.floor, false, pos, negated) {
                lemma_run_view_cvs(p, v, moved(c, c.pc + 1, pos), stack, f);
            } else {
                lemma_back_view_cvs(p, v, stack, f);
            }
        },
        Inst::LookStart { .. } => {
            // A one-step lookaround (`btutf::look1_utf_at`): every other
            // kind `anchors_okn` admits is none.
            crate::vm::spec::lemma_look_g_not_c(p, c.pc);
            if scs_at(p, c.pc) {
                crate::vm::spec_scs::lemma_scs_apart(p, c.pc);
            }
            if look_n_at(p, c.pc) {
                crate::vm::spec_napl::lemma_look_n_apart(p, c.pc);
            }
            assert(look1_utf_at(p, c.pc));
            assert(look1_at(q, c.pc));
            super::btutf::lemma_look1_view(p, v, c.pc, pos);
            if crate::vm::spec::look1_holds(q, v, c.pc, pos) {
                lemma_run_view_cvs(p, v, moved(c, c.pc + 3, pos), stack, f);
            } else {
                lemma_back_view_cvs(p, v, stack, f);
            }
        },
        Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } => {
            super::btutf::lemma_step_ref(p, v, c, inst);
            crate::vm::spec::lemma_ref_next_ge(q, v, c, inst);
            match crate::vm::spec::ref_next_c(q, v, c, inst) {
                Some(Some(e)) => {
                    assert(e >= pos);
                    lemma_run_view_cvs(p, v, moved(c, c.pc + 1, e), stack, f);
                },
                Some(None) => lemma_back_view_cvs(p, v, stack, f),
                None => {},
            }
        },
        Inst::Cond { .. } => {
            super::btutf_rec::lemma_cond_next_r_mode(p, c, stack, inst);
            if let Some(t) = crate::vm::spec::cond_next_r(q, c, stack, inst) {
                lemma_run_view_cvs(p, v, moved(c, t, pos), stack, f);
            }
        },
        Inst::Repeat { .. } | Inst::NullCheck { .. } => {
            if let Some((t, x)) = crate::vm::spec::count_next_c(c, inst) {
                if let Some(y) = x {
                    let ch = ChoiceC::At(y);
                    assert(y.pos == pos);
                    lemma_frames_okv_push(q, v, stack, ch);
                    lemma_inv_push(q, v, stack, ch);
                    lemma_gm_push(p, c, stack, ch, moved(c, t, pos), m);
                }
                lemma_run_view_cvs(p, v, moved(c, t, pos), crate::vm::spec::count_stack(stack, x), f);
            }
        },
        Inst::RepeatOne { min, max, mode } => if crate::vm::nlrep::nlw_rep(q, c.pc) {
            crate::vm::nlrep::lemma_nlw_rep_mode(q, p, v.s, c.pc, pos, 0, min, max, mode);
            super::btnlu2::lemma_nlw_rep_start_ge(q, v.s, c.pc, pos, min, max, mode, m);
            let r = crate::vm::nlrep::nrep_start(q, v.s, c.pc, pos, min, max, mode);
            assert(super::btutf::rep_ge(p, r, m));
            lemma_rep_view_cvs(p, v, c, r, stack, f);
        } else if crate::vm::xrep::xg_rep(q, c.pc) {
            super::btutf::lemma_reads_xrep(q, v, c, stack, fuel, min, max, mode);
            crate::vm::xrep::lemma_xg_rep_not_local(q, c.pc);
            super::btxgrep::lemma_xrep_start_mode(p, v.s, v.floor, c.pc, pos, min, max, mode);
            super::btxgrep::lemma_xrep_ge(p, v.s, v.floor, c.pc, pos, 0, min, max, mode, m);
            crate::vm::spec_xrep_cs::lemma_xrep_at(q, v.s, v.floor, c.pc, pos, 0, min, max, mode);
            lemma_rep_view_cvs(
                p,
                v,
                c,
                crate::vm::xrep::xrep_start(q, v.s, v.floor, c.pc, pos, min, max, mode),
                stack,
                f,
            );
        } else {
            super::btutf::lemma_step_rep_start(p, v.s, m, c.pc, pos, min, max, mode);
            super::btutf::lemma_rep_start_ge(p, v.s, c.pc, pos, min, max, mode, m);
            crate::vm::spec::lemma_rep_at(q, v.s, c.pc, pos, 0, min, max, mode);
            lemma_rep_view_cvs(p, v, c, crate::vm::spec::rep_start(q, v.s, c.pc, pos, min, max, mode), stack, f);
        },
        Inst::LiteralAlt { first, count } => {
            crate::vm::spec_lalt::lemma_lalt_moves(q.literals@, v.s, pos, first, count);
            match crate::vm::spec_lalt::lalt_spec(q.literals@, v.s, pos, first, count) {
                Some(e) => lemma_run_view_cvs(p, v, moved(c, c.pc + 1, e), stack, f),
                None => lemma_back_view_cvs(p, v, stack, f),
            }
        },
        Inst::AnyWide { nl } => {
            crate::vm::spec::lemma_wany_mode(q, p, v.s, pos, nl);
            crate::vm::spec::lemma_wany_moves(q, v.s, pos, nl);
            match crate::vm::spec::wany_spec(q, v.s, pos, nl) {
                Some(e) => lemma_run_view_cvs(p, v, moved(c, c.pc + 1, e), stack, f),
                None => lemma_back_view_cvs(p, v, stack, f),
            }
        },
        Inst::NlWide => {
            crate::vm::spec::lemma_nlw_mode(q, p, v, pos);
            crate::vm::spec::lemma_nlw_moves(q, v, pos);
            match crate::vm::spec::nlw_next(q, v, pos) {
                Some(e) => lemma_run_view_cvs(p, v, moved(c, c.pc + 1, e), stack, f),
                None => lemma_back_view_cvs(p, v, stack, f),
            }
        },
        Inst::ScriptRun { reg } => {
            super::btsru::lemma_sru_mode(p, v, c, reg, fuel);
            if fuel >= crate::vm::spec::sr_cost(c, reg) && crate::vm::spec::sr_next(q, v, c, reg) is Some {
                lemma_run_view_cvs(p, v, moved(c, c.pc + 1, pos), stack, (fuel - crate::vm::spec::sr_cost(c, reg)) as nat);
            }
        },
        Inst::ExtGrapheme => {
            super::btxg::lemma_xg_mode(v.s, v.floor, pos);
            match crate::vm::spec::xg_next(q, v, pos) {
                Some(e) => {
                    crate::vm::spec::lemma_xg_next_within(q, v, pos);
                    lemma_run_view_cvs(p, v, moved(c, c.pc + 1, e), stack, f);
                },
                None => lemma_back_view_cvs(p, v, stack, f),
            }
        },
        // An unnamed cutting verb (BT-look-verb-u): its choice point
        // pushed in both.
        Inst::Verb { .. } => {
            super::btutf_verbn::lemma_verb_run_s(p, v, c, stack);
            lemma_run_view_cvs(p, v, moved(c, c.pc + 1, pos), stack.push(ChoiceC::Verb(c)), f);
        },
        _ => {
            if crate::vm::spec::local_item(inst) {
                super::btnarrow::lemma_step_item_n(p, v.s, m, pos, inst);
                super::btutf::lemma_item_fwd(q, v.s, pos, inst);
                match crate::vm::spec::local_item_spec(q, v.s, pos, inst) {
                    Some(e) => lemma_run_view_cvs(p, v, moved(c, c.pc + 1, e), stack, f),
                    None => lemma_back_view_cvs(p, v, stack, f),
                }
            } else if crate::vm::spec::state_inst(inst) {
                if let Some(n) = crate::vm::spec::state_step(inst, c) {
                    assert(n.pos == c.pos);
                    lemma_run_view_cvs(p, v, n, stack, f);
                }
            } else {
                // No other instruction is a group's: every step of the
                // fall-through is `Stuck` in both programs.
                reveal(napl_step);
                reveal(scs_step);
                lemma_okn_vlb_stuck(p, v, c, stack);
            }
        },
    }
}

/// [`lemma_run_view_cvs`] at a group's start or end: the group's step and
/// the assertion condition's are the same in both programs and keep the
/// places, the frames and the structure ([`lemma_group_gmv`],
/// [`lemma_cond_gmv`]); where both are `Stuck`, the non-atomic
/// lookaround's step and the scan_substring's are the same in both and
/// keep them over the view they leave in force
/// (`btutf_scsb::lemma_nsl_arm`, [`lemma_nsl_inv_s`]).
#[verifier::spinoff_prover]
proof fn lemma_grp_view_cvs(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, f: nat)
    requires
        scs_ok(p, v, c, stack),
        0 <= v.floor,
        0 <= c.pc < p.insts@.len(),
        p.insts@[c.pc] is AtomicStart || p.insts@[c.pc] is AtomicEnd || p.insts@[c.pc] is LookEnd || p.insts@[c.pc] is LookStart
            && !look1_at(p, c.pc),
        super::btutf::reads_grp(nonutf(p), v, c, stack, f),
    ensures
        crate::vm::spec::vm_run_cv(nonutf(p), v, c, stack, f + 1) == crate::vm::spec::vm_run_cv(p, v, c, stack, f + 1),
    decreases f, 3nat,
{
    reveal_with_fuel(crate::vm::spec::vm_run_cv, 1);
    reveal(super::btutf::reads_grp);
    let q = nonutf(p);
    assert(q.insts == p.insts);
    let inst = p.insts@[c.pc];
    lemma_okn_insts(p, c.pc);
    lemma_okn_kinds(p, c.pc);
    assert(!crate::vm::spec::local_item(inst) && !crate::vm::spec::state_inst(inst) && !look1_at(q, c.pc));
    lemma_okn_group_same(p, v, c, stack);
    lemma_okn_groups(p);
    lemma_group_gmv(p, v, c, stack);
    match crate::vm::spec::group_step(q, v, c, stack) {
        GroupNext::Go(n, st) => {
            lemma_run_view_cvs(p, v, n, st, f);
        },
        GroupNext::Back(st) => {
            lemma_back_view_cvs(p, v, st, f);
        },
        GroupNext::Stuck => {
            lemma_okn_cond_same(p, v, c, stack);
            lemma_cond_gmv(p, v, c, stack);
            match crate::vm::spec::cond_step(q, v, c, stack) {
                GroupNext::Go(n, st) => {
                    lemma_run_view_cvs(p, v, n, st, f);
                },
                GroupNext::Back(_) => {},
                GroupNext::Stuck => {
                    lemma_grp_nsl_cvs(p, v, c, stack, f);
                },
            }
        },
    }
}

/// [`lemma_grp_view_cvs`] where the group's and the assertion
/// condition's steps are `Stuck`: the fall-through's steps.
#[verifier::spinoff_prover]
proof fn lemma_grp_nsl_cvs(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, f: nat)
    requires
        scs_ok(p, v, c, stack),
        0 <= v.floor,
        0 <= c.pc < p.insts@.len(),
        crate::vm::spec::group_step(nonutf(p), v, c, stack) is Stuck,
        crate::vm::spec::cond_step(nonutf(p), v, c, stack) is Stuck,
        crate::vm::spec::group_step(nonutf(p), v, c, stack) == crate::vm::spec::group_step(p, v, c, stack),
        crate::vm::spec::cond_step(nonutf(p), v, c, stack) == crate::vm::spec::cond_step(p, v, c, stack),
        p.insts@[c.pc] is AtomicStart || p.insts@[c.pc] is AtomicEnd || p.insts@[c.pc] is LookEnd || p.insts@[c.pc] is LookStart
            && !look1_at(p, c.pc),
        super::btutf_scs::reads_nsv(nonutf(p), v, c, stack, f),
        // N-lb-w (#2402): a lookbehind's walk back (`btutf::reads_grp`'s).
        crate::vm::spec_napl::look_n_at(p, c.pc) ==> super::btutfg::grp_back(nonutf(p), v, c),
    ensures
        crate::vm::spec::vm_run_cv(nonutf(p), v, c, stack, f + 1) == crate::vm::spec::vm_run_cv(p, v, c, stack, f + 1),
    decreases f, 2nat,
{
    reveal_with_fuel(crate::vm::spec::vm_run_cv, 1);
    let q = nonutf(p);
    assert(q.insts == p.insts);
    let inst = p.insts@[c.pc];
    lemma_okn_insts(p, c.pc);
    lemma_okn_kinds(p, c.pc);
    assert(!crate::vm::spec::local_item(inst) && !crate::vm::spec::state_inst(inst) && !look1_at(q, c.pc));
    lemma_nsl_inv_s(p, v, c, stack);
    super::btutf_scsb::lemma_nsl_arm(p, v, c, stack, f);
    if f + 1 >= napl_cost(p, c) {
        match napl_step(p, v, c, stack) {
            GroupNext::Go(n, st) => {
                lemma_run_view_cvs(p, v, n, st, (f + 1 - napl_cost(p, c)) as nat);
            },
            GroupNext::Back(st) => {
                lemma_back_view_cvs(p, v, st, (f + 1 - napl_cost(p, c)) as nat);
            },
            GroupNext::Stuck => {
                if f + 1 >= scs_cost(p, c) {
                    match scs_step(p, v, c, stack) {
                        ScsNext::Go(w, n, st) => {
                            lemma_run_view_cvs(p, w, n, st, (f + 1 - scs_cost(p, c)) as nat);
                        },
                        ScsNext::Back(st) => {
                            lemma_back_view_cvs(p, v, st, (f + 1 - scs_cost(p, c)) as nat);
                        },
                        ScsNext::Stuck => {},
                    }
                }
            },
        }
    }
}

/// [`lemma_run_view_cvs`] for backtracking: onto a place, as at it; onto
/// a repeat's choice point, its next try in both modes; onto a mark that
/// is no restore marker, as `btutf_scsb::lemma_back_view_cvn`; onto a
/// restore marker, its pop over the view it puts back
/// (`btutf_scsb::lemma_okn_back_mark`), the structure below it under
/// that view ([`lemma_invb_pop`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_back_view_cvs(p: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, fuel: nat)
    requires
        scs_okb(p, v, stack),
        0 <= v.floor,
        reads_back(nonutf(p), v, stack, fuel),
    ensures
        crate::vm::spec::vm_back_cv(nonutf(p), v, stack, fuel) == crate::vm::spec::vm_back_cv(p, v, stack, fuel),
    decreases fuel, 1nat,
{
    reveal_with_fuel(crate::vm::spec::vm_back_cv, 1);
    reveal_with_fuel(reads_back, 1);
    let q = nonutf(p);
    assert(q.insts == p.insts);
    if stack.len() == 0 {
        return;
    }
    let rest = stack.drop_last();
    let top = stack.last();
    lemma_okn_groups(p);
    lemma_places_bm(p, stack, v.floor);
    assert(stack.subrange(0, rest.len() as int) =~= rest);
    assert(stack =~= rest.push(top));
    assert(top == stack[stack.len() - 1]);
    assert(marker(top) || snap(top).pos >= v.floor);
    lemma_frames_okv_push(q, v, rest, top);
    lemma_invb_pop(q, v, stack);
    match top {
        ChoiceC::At(x) => {
            assert(places_gm(p, x, rest, v.floor));
            lemma_run_view_cvs(p, v, x, rest, fuel);
        },
        ChoiceC::Rep(x, aux) => if fuel > 0 {
            // No variable-length lookbehind's retry in either mode.
            if 0 <= -2 - x.pc < p.insts@.len() {
                assert(!look_v_at(p, -2 - x.pc));
                assert(!look_v_at(q, -2 - x.pc));
            }
            assert(!crate::vm::spec_vlb::retry_x(q, x) && !crate::vm::spec_vlb::retry_x(p, x));
            assert(frame_ok(q, v.s, top));
            if crate::vm::nlrep::nlw_rep(q, x.pc) {
                crate::vm::nlrep::lemma_nlw_rep_mode(q, p, v.s, x.pc, x.pos, aux, 0, 0, crate::vm::prog::RepeatMode::Greedy);
                assert(greedy_at(q, x.pc) == greedy_at(p, x.pc));
                super::btnlu2::lemma_nlw_rep_back_ge(q, v.s, x.pc, x.pos, aux, v.floor);
                let r = crate::vm::nlrep::nrep_back(q, v.s, x.pc, x.pos, aux);
                assert(super::btutf::rep_ge(p, r, v.floor));
                lemma_rep_view_cvs(p, v, x, r, rest, (fuel - 1) as nat);
            } else if crate::vm::xrep::xg_rep(q, x.pc) {
                super::btutf::lemma_reads_xback(q, v, stack, fuel, x, aux);
                crate::vm::xrep::lemma_xg_rep_not_local(q, x.pc);
                super::btxgrep::lemma_xrep_back_mode(p, v.s, v.floor, x.pc, x.pos, aux);
                if let Inst::RepeatOne { min, max, mode } = q.insts@[x.pc] {
                    super::btxgrep::lemma_xrep_ge(p, v.s, v.floor, x.pc, x.pos, aux, min, max, mode, v.floor);
                    crate::vm::spec_xrep_cs::lemma_xrep_at(q, v.s, v.floor, x.pc, x.pos, aux, min, max, mode);
                }
                let r = crate::vm::xrep::xrep_back(q, v.s, v.floor, x.pc, x.pos, aux);
                assert(super::btutf::rep_ge(p, r, v.floor));
                lemma_rep_view_cvs(p, v, x, r, rest, (fuel - 1) as nat);
            } else {
                super::btutf::lemma_step_rep_back(p, v.s, v.floor, x.pc, x.pos, aux);
                super::btutf::lemma_rep_back_ge(p, v.s, x.pc, x.pos, aux, v.floor);
                crate::vm::spec::lemma_rep_at(q, v.s, x.pc, x.pos, aux, 0, 0, crate::vm::prog::RepeatMode::Greedy);
                lemma_rep_view_cvs(p, v, x, crate::vm::spec::rep_back(q, v.s, x.pc, x.pos, aux), rest, (fuel - 1) as nat);
            }
        },
        ChoiceC::Mark(x, k) => {
            lemma_okn_kinds(p, x.pc);
            assert(mark_neg(p, x, k) == mark_neg(q, x, k));
            assert(crate::vm::spec::mark_cond(p, x, k) == crate::vm::spec::mark_cond(q, x, k));
            assert(crate::vm::spec::cond_target(q, x.pc, false) == crate::vm::spec::cond_target(p, x.pc, false));
            if is_restore(top) {
                // A restore marker: its view put back in both programs.
                assert(mark_ok(q, x, k));
                if fuel > 0 {
                    lemma_okn_back_mark(p, v, rest, x, k, fuel);
                    reveal(crate::vm::spec_scs::back_view);
                    let w = crate::vm::spec_scs::back_view(v, top);
                    assert(w == pop_view(v, top));
                    lemma_back_view_cvs(p, w, rest, (fuel - 1) as nat);
                } else {
                    super::btutf_scs::lemma_mark_ok(q, x, k, v);
                }
            } else {
                crate::vm::spec_scs::lemma_back_view(v, top);
                if mark_neg(q, x, k) {
                    let n = moved(x, q.insts@[x.pc]->end as int + 1, x.pos);
                    assert(!marker(top) && !is_closed(top));
                    assert(places_gm(p, n, rest, v.floor));
                    lemma_run_view_cvs(p, v, n, rest, fuel);
                } else if crate::vm::spec::mark_cond(q, x, k) {
                    let n = moved(x, crate::vm::spec::cond_target(q, x.pc, false), x.pos);
                    assert(!marker(top) && !is_closed(top));
                    assert(places_gm(p, n, rest, v.floor));
                    lemma_run_view_cvs(p, v, n, rest, fuel);
                } else if fuel > 0 {
                    assert(reads_back(q, v, rest, (fuel - 1) as nat));
                    lemma_back_view_cvs(p, v, rest, (fuel - 1) as nat);
                }
            }
        },
        ChoiceC::Rec(y) => if fuel > 0 {
            super::btutf_rec::lemma_reads_rec_back(q, v, rest, y, fuel);
            lemma_back_view_cvs(p, v, rest, (fuel - 1) as nat);
        },
        // A verb's choice point: an unnamed cutting verb with no boundary
        // ends the attempt alike in both (BT-look-verb-u).
        ChoiceC::Verb(x) => super::btutf_verbn::lemma_verb_back_n(p, v, stack, fuel),
    }
}

/// [`lemma_run_view_cvs`] after a repeat answered `r`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rep_view_cvs(
    p: Program<u8>,
    v: AttemptView<u8>,
    c: Config,
    r: crate::vm::spec::RepNext,
    stack: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        scs_ok(p, v, c, stack),
        0 <= v.floor,
        super::btutf::rep_ge(p, r, v.floor),
        super::btutf::rep_frame_ok(nonutf(p), v.s, r),
        super::btutf::reads_rep(nonutf(p), v, c, r, stack, fuel),
        crate::vm::spec::rep_at(nonutf(p), r, c.pc),
    ensures
        crate::vm::spec::vm_rep_cv(nonutf(p), v, c, r, stack, fuel) == crate::vm::spec::vm_rep_cv(p, v, c, r, stack, fuel),
    decreases fuel, 2nat,
{
    reveal_with_fuel(crate::vm::spec::vm_rep_cv, 1);
    reveal_with_fuel(super::btutf::reads_rep, 1);
    let q = nonutf(p);
    match r {
        crate::vm::spec::RepNext::Go(e, ch) => {
            let n = moved(c, c.pc + 2, e);
            if let Some(x) = ch {
                let lx = crate::vm::spec::lift(x, c);
                assert(!is_restore(lx) && !is_closed(lx));
                lemma_frames_okv_push(q, v, stack, lx);
                lemma_inv_push(q, v, stack, lx);
                lemma_gm_push(p, c, stack, lx, n, v.floor);
            }
            lemma_run_view_cvs(p, v, n, crate::vm::spec::push_lift(stack, ch, c), fuel);
        },
        crate::vm::spec::RepNext::Fail => {
            lemma_inv_b(nonutf(p), v, stack);
            lemma_back_view_cvs(p, v, stack, fuel);
        },
        crate::vm::spec::RepNext::Stuck => {},
    }
}

} // verus!
