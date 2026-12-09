//! The read-set bridge over scan_substring and non-atomic lookaround steps
//! (BT-scs-u part b, #2346; proof and spec only).
//!
//! `btutf::lemma_run_view_cv` carries a run of `btsim::nonutf(p)` whose
//! reads are below 0x80 (`btutf::reads_ascii`) to the run of `p` itself.
//! Part a (`btutf_scs`) gave the read set over a non-atomic lookaround's
//! step (`spec_napl::napl_step`) and a scan_substring's
//! (`spec_scs::scs_step`), and the read facts the bridge consumes. This
//! module states the bridge's side of those steps, for a program of
//! [`cv_okn`] (the programs whose lookarounds may also be
//! `spec_napl::look_n_at` and `spec_scs::scs_at` ones):
//!
//! - each step is the same in both programs ([`lemma_okn_napl_same`],
//!   [`lemma_okn_scs_same`]; no variable-length lookbehind steps,
//!   [`lemma_okn_vlb_stuck`]), as are the group's and the assertion
//!   condition's ([`lemma_okn_group_same`], [`lemma_okn_cond_same`]);
//! - each keeps the places at or past the floor, the closed and restore
//!   markers aside ([`places_gm`]: a closed marker's place is a stack
//!   index, a restore marker's a subject length);
//! - each keeps the frames ([`frames_okv`]): a frame is
//!   `btutf::frame_ok` over the subject of the view in force where it
//!   was pushed, which is the subject of the nearest restore marker above
//!   it ([`sview`]; `spec_scs::rs_view`'s subject reads only the marker),
//!   or the view in force's own;
//! - backtracking onto a restore marker puts its view back in both
//!   programs, as `spec::vm_back_cv` pops over `spec_scs::back_view`, and
//!   the frames below it are over that view's subject ([`lemma_okn_back_mark`]).
//!
//! [`lemma_nsl_arm`] puts them together: where the group's and the
//! condition's steps are `Stuck`, the fall-through steps alike in both
//! programs, and where it goes on or backtracks, the read set, the places
//! and the frames hold there, over the view it leaves in force (the cut
//! view into a scan_substring's body, `spec_scs::cut_scs`; the view the
//! restore marker puts back past its `LookEnd`). A cut of the stack (an
//! atomic group's end, or a lookaround group's, found past a closed span,
//! `spec_napl::top_open`) keeps the frames where no restore marker is cut
//! away ([`no_rs_from`]): always in a program with no scan_substring.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btsim::{nl_unit, nonutf, reads_nl};
#[cfg(verus_keep_ghost)]
use super::btutf::{frame_ok, greedy_at, look1_utf_at, reads_ascii, reads_back, ref_ok_u};
#[cfg(verus_keep_ghost)]
use super::btutf_scs::{has_nsl, mark_ok, reads_nsv};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Inst, LookKind, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, ChoiceC, Config, GroupNext, MarkKind, look_c_at, look_g_at, look1_at, mark_neg,
    moved, recurse_inst, snap,
};
#[cfg(verus_keep_ghost)]
use crate::vm::spec_napl::{closed_mark, look_n_at, napl_cost, napl_step, top_open};
#[cfg(verus_keep_ghost)]
use crate::vm::spec_scs::{
    ScsNext, cut_scs, is_restore, restore_mark, rs_view, scs_at, scs_cost, scs_step,
};
#[cfg(verus_keep_ghost)]
use crate::vm::spec_vlb::{look_v_at, vlb_step};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::units::CodeUnit;

verus! {

// ---- The programs ----

/// `btutf::anchors_okc` with non-atomic lookarounds and scan_substrings
/// (BT-scs-u): a `LookStart` may also be a `spec_napl::look_n_at`
/// lookaround (in UTF mode, a lookahead or a lookbehind of at most
/// `btlookn::LOOKN_MAX` characters, N-lb-w #2402: a longer one of that
/// shape is one outside UTF mode only) or a `spec_scs::scs_at` one.
pub(crate) open spec fn anchors_okn<U: CodeUnit>(p: Program<U>) -> bool {
    forall|k: int|
        0 <= k < p.insts@.len() ==> (#[trigger] p.insts@[k] matches Inst::Assert(a) ==> (reads_nl(a) ==> nl_unit(
            p.newline,
        ) < 256)) && (p.insts@[k] is LookStart ==> look1_utf_at(p, k) || look_g_at(p, k) || look_c_at(p, k) || scs_at(
            p,
            k,
        ) || look_n_at(p, k)) && ref_ok_u(p, p.insts@[k])
}

/// What the bridge asks of a UTF program with a scan_substring or a
/// non-atomic lookaround (BT-scs-u): [`anchors_okn`], no verb but an
/// unnamed `(*COMMIT)`, `(*PRUNE)` or `(*SKIP)` outside every negative
/// lookaround and assertion condition (`spec_scs::cps_inst`,
/// `spec::rv_free`; BT-look-verb-u, #2426), no recursion's instruction
/// and no `\R`, as `btutf::cv_okl` asks. The verbs' contexts
/// (`btutf_ctx`) do not matter: with no recursion such a verb's boundary
/// is -1 over every stack (`spec::lemma_rv_vb`), so backtracking onto it
/// ends the attempt in both modes whatever the stack holds.
pub(crate) open spec fn cv_okn<U: CodeUnit>(p: Program<U>) -> bool {
    &&& anchors_okn(p)
    &&& forall|k: int|
        0 <= k < p.insts@.len() ==> (#[trigger] p.insts@[k] is Verb ==> crate::vm::spec_scs::cps_inst(p.insts@[k])
            && crate::vm::spec::rv_free(p, k)) && !recurse_inst(p.insts@[k]) && !(p.insts@[k] is AnyNewline)
}

/// In a program of [`anchors_okn`], each kind of lookaround is one in `p`
/// just when it is one in `nonutf(p)` (the mode narrows only a
/// lookbehind's arms, and a lookaround that is one in `nonutf(p)` alone
/// is none [`anchors_okn`] admits), and none is a variable-length
/// lookbehind.
pub(crate) proof fn lemma_okn_kinds(p: Program<u8>, k: int)
    requires
        anchors_okn(p),
    ensures
        look_g_at(p, k) == look_g_at(nonutf(p), k),
        look_c_at(p, k) == look_c_at(nonutf(p), k),
        look_n_at(p, k) == look_n_at(nonutf(p), k),
        scs_at(p, k) == scs_at(nonutf(p), k),
        look1_at(p, k) == look1_at(nonutf(p), k),
        !look_v_at(p, k),
        !look_v_at(nonutf(p), k),
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    if 0 <= k < p.insts@.len() {
        assert(q.insts@[k] == p.insts@[k]);
        if p.insts@[k] is LookStart {
            assert(look1_at(q, k) == look1_at(p, k));
            crate::vm::spec::lemma_look_g_not_c(p, k);
            crate::vm::spec::lemma_look_g_not_c(q, k);
            if look1_utf_at(p, k) {
                assert(look1_at(q, k));
            } else if scs_at(p, k) {
                crate::vm::spec_scs::lemma_scs_apart(p, k);
                crate::vm::spec_scs::lemma_scs_apart(q, k);
            } else if look_n_at(p, k) {
                // N-lb-w (#2402): a UTF one of at most `LOOKN_MAX`
                // characters is one outside UTF mode too.
                reveal(crate::vm::spec_lbu::behind_ok);
                crate::vm::spec_napl::lemma_look_n_apart(p, k);
                crate::vm::spec_napl::lemma_look_n_apart(q, k);
            } else if look_n_at(q, k) {
                // N-lb-w: and one in `nonutf(p)` alone (a UTF lookbehind of
                // more) is none of the others in `p` either.
                reveal(crate::vm::spec_lbu::behind_ok);
                crate::vm::spec_napl::lemma_look_n_apart(q, k);
            }
            if look_v_at(q, k) {
                crate::vm::spec_vlb::lemma_look_v_apart(q, k);
            }
            if look_v_at(p, k) {
                crate::vm::spec_vlb::lemma_look_v_apart(p, k);
            }
        }
    }
}

/// A program of [`anchors_okn`], and `nonutf(p)`, has no variable-length
/// lookbehind, and has a scan_substring or a non-atomic lookaround just
/// when the other does.
pub(crate) proof fn lemma_okn_groups(p: Program<u8>)
    requires
        anchors_okn(p),
    ensures
        crate::vm::spec_vlb::no_vlb(p),
        crate::vm::spec_vlb::no_vlb(nonutf(p)),
        has_nsl(p) == has_nsl(nonutf(p)),
        crate::vm::spec_scs::no_scs(p) == crate::vm::spec_scs::no_scs(nonutf(p)),
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    assert forall|k: int| 0 <= k < p.insts@.len() implies !#[trigger] look_v_at(p, k) by {
        lemma_okn_kinds(p, k);
    }
    assert forall|k: int| 0 <= k < q.insts@.len() implies !#[trigger] look_v_at(q, k) by {
        lemma_okn_kinds(p, k);
    }
    assert forall|k: int| #![trigger scs_at(p, k)] #![trigger scs_at(q, k)] scs_at(p, k) == scs_at(q, k) by {
        lemma_okn_kinds(p, k);
    }
    assert forall|k: int| #![trigger look_n_at(p, k)] #![trigger look_n_at(q, k)] look_n_at(p, k) == look_n_at(q, k) by {
        lemma_okn_kinds(p, k);
    }
}

/// A program of [`cv_okn`] holds no verb but an unnamed `(*COMMIT)`,
/// `(*PRUNE)` or `(*SKIP)`, no recursion's instruction and no `\R`, in
/// either mode.
pub(crate) proof fn lemma_okn_insts(p: Program<u8>, k: int)
    requires
        cv_okn(p),
        0 <= k < p.insts@.len(),
    ensures
        (p.insts@[k] is Verb ==> crate::vm::spec_scs::cps_inst(p.insts@[k]) && crate::vm::spec::rv_free(p, k)) && !recurse_inst(
            p.insts@[k],
        ) && !(p.insts@[k] is AnyNewline),
        nonutf(p).insts@[k] == p.insts@[k],
        !(p.insts@[k] is Verb) ==> crate::vm::spec::verb_kind(p, k) is None,
        crate::vm::spec::verb_kind(nonutf(p), k) == crate::vm::spec::verb_kind(p, k),
        crate::vm::spec::verb_kind(p, k) is None || crate::vm::spec::verb_kind(p, k) == Some(
            crate::vm::spec::VerbKind::Commit,
        ) || crate::vm::spec::verb_kind(p, k) == Some(crate::vm::spec::VerbKind::Prune) || crate::vm::spec::verb_kind(p, k)
            == Some(crate::vm::spec::VerbKind::Skip),
        !crate::vm::spec::accept_at(p, k),
        !crate::vm::spec::accept_at(nonutf(p), k),
{
    assert(nonutf(p).insts == p.insts);
}

// ---- The steps are the same in both programs ----

/// A non-atomic lookaround's step of a program of [`anchors_okn`] and of
/// `nonutf(p)` are the same, as are its costs: `spec_napl::napl_step`
/// reads the program through its instructions, `spec_napl::look_n_at`
/// and `spec::look_g_at` (at the step's instruction and at the mark
/// `spec_napl::top_open` finds), the same in both ([`lemma_okn_kinds`]).
pub(crate) proof fn lemma_okn_napl_same(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    requires
        anchors_okn(p),
        0 <= c.pc < p.insts@.len(),
        // N-lb-w (#2402): a UTF lookbehind's walk back, over units below
        // 0x80 (`btutfg::grp_back`), as in `lemma_okn_group_same`.
        0 <= v.floor <= c.pos,
        crate::vm::spec_napl::look_n_at(p, c.pc) ==> super::btutfg::grp_back(nonutf(p), v, c),
    ensures
        napl_step(nonutf(p), v, c, stack) == napl_step(p, v, c, stack),
        napl_cost(nonutf(p), c) == napl_cost(p, c),
{
    reveal(napl_step);
    let q = nonutf(p);
    assert(q.insts == p.insts);
    assert(q.insts@[c.pc] == p.insts@[c.pc]);
    lemma_okn_kinds(p, c.pc);
    if let Inst::LookStart { look, end, .. } = p.insts@[c.pc] {
        if let LookKind::Behind { max, .. } = look.kind {
            if p.utf && max > 0 && crate::vm::spec_napl::look_n_at(p, c.pc) {
                // A copy of `lemma_okn_group_same`'s `behind_u` arm with
                // `negated = false`: change the two together.
                let m = max as int;
                if c.pos - v.floor >= m {
                    assert(super::btutfg::units_ascii(v.s, c.pos - m, c.pos));
                    assert forall|j: int| c.pos - m <= j < c.pos implies (#[trigger] v.s[j]).spec_value() < 0x80 by {
                        assert(v.s[j] < 0x80);
                    }
                    crate::vm::spec_lbu::lemma_behind_u_ascii(p, v, c, stack, max, false, end as int);
                } else {
                    crate::vm::spec_lbu::lemma_behind_u_short(p, v, c, stack, max, false, end as int);
                }
            }
        }
    }
    let t = top_open(stack, true);
    crate::vm::spec_napl::lemma_top_open(stack, true);
    if 0 <= t < stack.len() {
        if let ChoiceC::Mark(m, _) = stack[t] {
            lemma_okn_kinds(p, m.pc);
            assert(mark_neg(q, m, MarkKind::Look) == mark_neg(p, m, MarkKind::Look));
        }
    }
}

/// A scan_substring's step of a program and of `nonutf(p)` are the same,
/// as are its costs: `spec_scs::scs_step` reads the program through its
/// instructions, its lists and `spec_scs::scs_at`, none of which reads the
/// mode.
pub(crate) proof fn lemma_okn_scs_same(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    ensures
        scs_step(nonutf(p), v, c, stack) == scs_step(p, v, c, stack),
        scs_cost(nonutf(p), c) == scs_cost(p, c),
{
    reveal(scs_step);
    let q = nonutf(p);
    assert(q.insts == p.insts && q.lists == p.lists);
    assert(crate::vm::spec_scs::scs_span_at(q, c) == crate::vm::spec_scs::scs_span_at(p, c));
}

/// No variable-length lookbehind steps in a program of [`anchors_okn`], in
/// either mode.
pub(crate) proof fn lemma_okn_vlb_stuck(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    requires
        anchors_okn(p),
        0 <= c.pc < p.insts@.len(),
    ensures
        vlb_step(p, v, c, stack) is Stuck,
        vlb_step(nonutf(p), v, c, stack) is Stuck,
{
    lemma_okn_groups(p);
    crate::vm::spec_vlb::lemma_no_vlb(p, v, c, stack);
    crate::vm::spec_vlb::lemma_no_vlb(nonutf(p), v, c, stack);
}

/// The group steps of a program of [`anchors_okn`] and of `nonutf(p)` are
/// the same: `btutf::lemma_group_same_c`'s argument over [`anchors_okn`],
/// whose groups are the same in both modes ([`lemma_okn_kinds`]).
pub(crate) proof fn lemma_okn_group_same(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    requires
        anchors_okn(p),
        0 <= c.pc < p.insts@.len(),
        0 <= v.floor <= c.pos,
        look_g_at(p, c.pc) ==> super::btutfg::grp_back(nonutf(p), v, c),
    ensures
        crate::vm::spec::group_step(nonutf(p), v, c, stack) == crate::vm::spec::group_step(p, v, c, stack),
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    lemma_okn_kinds(p, c.pc);
    let i = crate::vm::spec::top_mark(stack, true);
    if 0 <= i < stack.len() {
        if let ChoiceC::Mark(m, _) = stack[i] {
            lemma_okn_kinds(p, m.pc);
            assert(mark_neg(q, m, MarkKind::Look) == mark_neg(p, m, MarkKind::Look));
        }
    }
    if let Inst::LookStart { look, end, .. } = p.insts@[c.pc] {
        if let LookKind::Behind { max, .. } = look.kind {
            if p.utf && max > 0 && look_g_at(p, c.pc) {
                // BT-lbu-c: the walk back by characters.
                let m = max as int;
                if c.pos - v.floor >= m {
                    assert(super::btutfg::units_ascii(v.s, c.pos - m, c.pos));
                    assert(v.s[c.pos - 1] < 0x80);
                    assert forall|j: int| c.pos - m <= j < c.pos implies (#[trigger] v.s[j]).spec_value() < 0x80 by {
                        assert(v.s[j] < 0x80);
                    }
                    crate::vm::spec_lbu::lemma_behind_u_ascii(p, v, c, stack, max, look.negated, end as int);
                } else {
                    crate::vm::spec_lbu::lemma_behind_u_short(p, v, c, stack, max, look.negated, end as int);
                }
            }
        }
    }
}

/// The assertion condition steps of a program of [`anchors_okn`] and of
/// `nonutf(p)` are the same: `btutf::lemma_cond_same`'s argument over
/// [`anchors_okn`].
pub(crate) proof fn lemma_okn_cond_same(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    requires
        anchors_okn(p),
        0 <= c.pc < p.insts@.len(),
    ensures
        crate::vm::spec::cond_step(nonutf(p), v, c, stack) == crate::vm::spec::cond_step(p, v, c, stack),
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    lemma_okn_kinds(p, c.pc);
    assert(crate::vm::spec::cond_target(q, c.pc, true) == crate::vm::spec::cond_target(p, c.pc, true));
    assert(crate::vm::spec::cond_target(q, c.pc, false) == crate::vm::spec::cond_target(p, c.pc, false));
    let i = crate::vm::spec::top_mark(stack, true);
    if 0 <= i < stack.len() {
        if let ChoiceC::Mark(m, _) = stack[i] {
            lemma_okn_kinds(p, m.pc);
            assert(mark_neg(q, m, MarkKind::Look) == mark_neg(p, m, MarkKind::Look));
            assert(crate::vm::spec::cond_target(q, m.pc, true) == crate::vm::spec::cond_target(p, m.pc, true));
            assert(crate::vm::spec::cond_target(q, m.pc, false) == crate::vm::spec::cond_target(p, m.pc, false));
        }
    }
}

// ---- The places and the frames ----

/// A closed or restore marker: a lookaround's mark at an instruction
/// below 0 (`spec_napl::closed_mark`, `spec_scs::restore_mark`), whose
/// position is a stack index or a subject length, no place.
pub(crate) open spec fn marker(ch: ChoiceC) -> bool {
    ch matches ChoiceC::Mark(x, _) && x.pc < 0
}

/// `btutf::places_ge` with the markers aside ([`marker`]): the position
/// and every other choice point's place at least `m`, and a greedy
/// repeat's floor too.
pub(crate) open spec fn places_gm<U>(p: Program<U>, c: Config, stack: Seq<ChoiceC>, m: int) -> bool {
    &&& c.pos >= m
    &&& places_bm(p, stack, m)
}

/// [`places_gm`]'s half over the stack: what backtracking over it asks.
pub(crate) open spec fn places_bm<U>(p: Program<U>, stack: Seq<ChoiceC>, m: int) -> bool {
    forall|i: int|
        0 <= i < stack.len() ==> (marker(#[trigger] stack[i]) || snap(stack[i]).pos >= m) && (stack[i] matches ChoiceC::Rep(
            x,
            aux,
        ) ==> (greedy_at(p, x.pc) ==> aux >= m))
}

/// `btutf::places_ge` is [`places_gm`].
pub(crate) proof fn lemma_places_gm<U>(p: Program<U>, c: Config, stack: Seq<ChoiceC>, m: int)
    requires
        super::btutf::places_ge(p, c, stack, m),
    ensures
        places_gm(p, c, stack, m),
{
}

/// [`places_bm`] of a stack with a choice point pushed, and of a prefix.
pub(crate) proof fn lemma_places_bm(p: Program<u8>, stack: Seq<ChoiceC>, m: int)
    requires
        places_bm(p, stack, m),
    ensures
        forall|ch: ChoiceC|
            (marker(ch) || snap(ch).pos >= m) && !(ch is Rep) ==> #[trigger] places_bm(p, stack.push(ch), m),
        forall|t: int| 0 <= t <= stack.len() ==> #[trigger] places_bm(p, stack.subrange(0, t), m),
{
    assert forall|ch: ChoiceC| (marker(ch) || snap(ch).pos >= m) && !(ch is Rep) implies #[trigger] places_bm(
        p,
        stack.push(ch),
        m,
    ) by {
        let st = stack.push(ch);
        assert forall|i: int| 0 <= i < st.len() implies (marker(#[trigger] st[i]) || snap(st[i]).pos >= m) && (
        st[i] matches ChoiceC::Rep(x, aux) ==> (greedy_at(p, x.pc) ==> aux >= m)) by {
            if i < stack.len() {
                assert(st[i] == stack[i]);
            }
        }
    }
    assert forall|t: int| 0 <= t <= stack.len() implies #[trigger] places_bm(p, stack.subrange(0, t), m) by {
        let st = stack.subrange(0, t);
        assert forall|i: int| 0 <= i < st.len() implies (marker(#[trigger] st[i]) || snap(st[i]).pos >= m) && (
        st[i] matches ChoiceC::Rep(x, aux) ==> (greedy_at(p, x.pc) ==> aux >= m)) by {
            assert(st[i] == stack[i]);
        }
    }
}

/// The subject of `v` is a prefix of the whole subject, as every view of
/// an attempt's run is (`spec_scs::cut_scs`, `spec_scs::rs_view`).
pub(crate) open spec fn view_pre(v: AttemptView<u8>) -> bool {
    &&& v.s.len() <= v.whole.len()
    &&& v.s == v.whole.subrange(0, v.s.len() as int)
}

/// `btutf::frames_ok` over the view in force where each choice point was
/// pushed (BT-scs-u): the view `v` above the topmost restore marker, and
/// below a restore marker the view it puts back (`spec_scs::rs_view`, as
/// `spec::vm_back_cv` pops over `spec_scs::back_view`), each restore
/// marker's length inside the whole subject. With no restore marker on
/// the stack, `btutf::frames_ok` over `v`'s subject ([`lemma_frames_okv_rs`]).
pub(crate) open spec fn frames_okv(q: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>) -> bool
    decreases stack.len(),
{
    if stack.len() == 0 {
        true
    } else {
        let top = stack.last();
        &&& frame_ok(q, v.s, top)
        &&& if is_restore(top) {
            &&& 0 <= snap(top).pos <= v.whole.len()
            &&& frames_okv(q, rs_view(v, snap(top)), stack.drop_last())
        } else {
            frames_okv(q, v, stack.drop_last())
        }
    }
}

/// [`frames_okv`] reads the view through its subject and the whole
/// subject only.
pub(crate) proof fn lemma_frames_okv_view(q: Program<u8>, v: AttemptView<u8>, w: AttemptView<u8>, stack: Seq<ChoiceC>)
    requires
        v.s == w.s,
        v.whole == w.whole,
    ensures
        frames_okv(q, v, stack) == frames_okv(q, w, stack),
    decreases stack.len(),
{
    if stack.len() > 0 {
        let top = stack.last();
        if is_restore(top) {
            lemma_frames_okv_view(q, rs_view(v, snap(top)), rs_view(w, snap(top)), stack.drop_last());
        } else {
            lemma_frames_okv_view(q, v, w, stack.drop_last());
        }
    }
}

/// [`frames_okv`] of a stack with a choice point pushed, unfolded.
pub(crate) proof fn lemma_frames_okv_push(q: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, ch: ChoiceC)
    ensures
        frames_okv(q, v, stack.push(ch)) == (frame_ok(q, v.s, ch) && if is_restore(ch) {
            0 <= snap(ch).pos <= v.whole.len() && frames_okv(q, rs_view(v, snap(ch)), stack)
        } else {
            frames_okv(q, v, stack)
        }),
{
    assert(stack.push(ch).drop_last() =~= stack);
    assert(stack.push(ch).last() == ch);
}

/// With no restore marker on the stack, [`frames_okv`] is
/// `btutf::frames_ok` over the view's subject.
pub(crate) proof fn lemma_frames_okv_rs(q: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>)
    requires
        crate::vm::spec_scs::no_rs(stack),
    ensures
        frames_okv(q, v, stack) == super::btutf::frames_ok(q, v.s, stack),
    decreases stack.len(),
{
    if stack.len() > 0 {
        let d = stack.drop_last();
        crate::vm::spec_scs::lemma_no_rs(stack);
        lemma_frames_okv_rs(q, v, d);
        assert(stack.last() == stack[stack.len() - 1]);
        if super::btutf::frames_ok(q, v.s, stack) {
            assert forall|i: int| 0 <= i < d.len() implies frame_ok(q, v.s, #[trigger] d[i]) by {
                assert(d[i] == stack[i]);
            }
        }
        if frame_ok(q, v.s, stack.last()) && super::btutf::frames_ok(q, v.s, d) {
            assert forall|i: int| 0 <= i < stack.len() implies frame_ok(q, v.s, #[trigger] stack[i]) by {
                if i < d.len() {
                    assert(d[i] == stack[i]);
                }
            }
        }
    }
}

/// No restore marker at or above index `t` of `stack`.
pub(crate) open spec fn no_rs_from(stack: Seq<ChoiceC>, t: int) -> bool {
    forall|j: int| t <= j < stack.len() && 0 <= j ==> !#[trigger] is_restore(stack[j])
}

/// A cut of the stack below index `t` keeps [`frames_okv`] where no
/// restore marker is cut away: the view in force below it is the same.
pub(crate) proof fn lemma_frames_okv_cut(q: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, t: int)
    requires
        frames_okv(q, v, stack),
        0 <= t <= stack.len(),
        no_rs_from(stack, t),
    ensures
        frames_okv(q, v, stack.subrange(0, t)),
    decreases stack.len(),
{
    if t < stack.len() {
        let d = stack.drop_last();
        assert(stack.last() == stack[stack.len() - 1]);
        assert(!is_restore(stack.last()));
        assert forall|j: int| t <= j < d.len() && 0 <= j implies !#[trigger] is_restore(d[j]) by {
            assert(d[j] == stack[j]);
        }
        lemma_frames_okv_cut(q, v, d, t);
        assert(d.subrange(0, t) =~= stack.subrange(0, t));
    } else {
        assert(stack.subrange(0, t) =~= stack);
    }
}

/// Each restore marker under [`frames_okv`] has its length inside the
/// whole subject.
pub(crate) proof fn lemma_frames_okv_rs_len(q: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, j: int)
    requires
        frames_okv(q, v, stack),
        0 <= j < stack.len(),
        is_restore(stack[j]),
    ensures
        0 <= snap(stack[j]).pos <= v.whole.len(),
    decreases stack.len(),
{
    let d = stack.drop_last();
    assert(stack.last() == stack[stack.len() - 1]);
    if j < stack.len() - 1 {
        assert(d[j] == stack[j]);
        if is_restore(stack.last()) {
            lemma_frames_okv_rs_len(q, rs_view(v, snap(stack.last())), d, j);
        } else {
            lemma_frames_okv_rs_len(q, v, d, j);
        }
    }
}

/// The view popping the choice point `ch` leaves in force over `v`
/// (BT-scs-u part c): a restore marker's `spec_scs::rs_view`, else `v`,
/// as `spec_scs::back_view` (which is opaque) and [`frames_okv`] read it.
pub(crate) open spec fn pop_view(v: AttemptView<u8>, ch: ChoiceC) -> AttemptView<u8> {
    if is_restore(ch) {
        rs_view(v, snap(ch))
    } else {
        v
    }
}

/// The view in force over `stack` popped down to height `t` from `v`
/// (BT-scs-u part c): each restore marker at or above `t` popped puts
/// its view back ([`pop_view`]).
pub(crate) open spec fn view_at(v: AttemptView<u8>, stack: Seq<ChoiceC>, t: int) -> AttemptView<u8>
    decreases stack.len(),
{
    if stack.len() == 0 || stack.len() <= t {
        v
    } else {
        view_at(pop_view(v, stack.last()), stack.drop_last(), t)
    }
}

/// [`view_at`] keeps the whole subject and the floor.
pub(crate) proof fn lemma_view_at_whole(v: AttemptView<u8>, stack: Seq<ChoiceC>, t: int)
    ensures
        view_at(v, stack, t).whole == v.whole,
        view_at(v, stack, t).floor == v.floor,
    decreases stack.len(),
{
    if !(stack.len() == 0 || stack.len() <= t) {
        lemma_view_at_whole(pop_view(v, stack.last()), stack.drop_last(), t);
    }
}

/// [`view_at`]'s subject reads `v` through its subject and the whole
/// subject only.
pub(crate) proof fn lemma_view_at_cong(v: AttemptView<u8>, w: AttemptView<u8>, stack: Seq<ChoiceC>, t: int)
    requires
        v.s == w.s,
        v.whole == w.whole,
    ensures
        view_at(v, stack, t).s == view_at(w, stack, t).s,
        view_at(v, stack, t).whole == view_at(w, stack, t).whole,
    decreases stack.len(),
{
    if !(stack.len() == 0 || stack.len() <= t) {
        lemma_view_at_cong(pop_view(v, stack.last()), pop_view(w, stack.last()), stack.drop_last(), t);
    }
}

/// Popping down to `t` is popping down to `u` and then from `u` to `t`.
pub(crate) proof fn lemma_view_at_split(v: AttemptView<u8>, stack: Seq<ChoiceC>, t: int, u: int)
    requires
        0 <= t <= u <= stack.len(),
    ensures
        view_at(v, stack, t) == view_at(view_at(v, stack, u), stack.subrange(0, u), t),
    decreases stack.len(),
{
    if u == stack.len() {
        assert(stack.subrange(0, u) =~= stack);
    } else {
        let d = stack.drop_last();
        lemma_view_at_split(pop_view(v, stack.last()), d, t, u);
        assert(d.subrange(0, u) =~= stack.subrange(0, u));
    }
}

/// One step down: the view at `j` is the view at `j + 1` with `stack[j]`
/// popped.
pub(crate) proof fn lemma_view_at_step(v: AttemptView<u8>, stack: Seq<ChoiceC>, j: int)
    requires
        0 <= j < stack.len(),
    ensures
        view_at(v, stack, j) == pop_view(view_at(v, stack, j + 1), stack[j]),
{
    lemma_view_at_split(v, stack, j, j + 1);
    let w = view_at(v, stack, j + 1);
    let s1 = stack.subrange(0, j + 1);
    assert(s1.last() == stack[j]);
    assert(s1.drop_last() =~= stack.subrange(0, j));
    assert(view_at(pop_view(w, stack[j]), stack.subrange(0, j), j) == pop_view(w, stack[j]));
    assert(view_at(w, s1, j) == view_at(pop_view(w, stack[j]), stack.subrange(0, j), j));
}

/// [`view_at`] of a stack with a choice point pushed, below its top.
pub(crate) proof fn lemma_view_at_push(v: AttemptView<u8>, stack: Seq<ChoiceC>, ch: ChoiceC, t: int)
    requires
        t <= stack.len(),
    ensures
        view_at(v, stack.push(ch), t) == view_at(pop_view(v, ch), stack, t),
{
    assert(stack.push(ch).last() == ch);
    assert(stack.push(ch).drop_last() =~= stack);
}

/// With no restore marker at or above `t`, [`view_at`] is `v`.
pub(crate) proof fn lemma_view_at_rs(v: AttemptView<u8>, stack: Seq<ChoiceC>, t: int)
    requires
        no_rs_from(stack, t),
    ensures
        view_at(v, stack, t) == v,
    decreases stack.len(),
{
    if !(stack.len() == 0 || stack.len() <= t) {
        let d = stack.drop_last();
        assert(stack.last() == stack[stack.len() - 1]);
        assert forall|j: int| t <= j < d.len() && 0 <= j implies !#[trigger] is_restore(d[j]) by {
            assert(d[j] == stack[j]);
        }
        lemma_view_at_rs(v, d, t);
    }
}

/// The prefix lemma: [`frames_okv`] over the stack popped down to `t`,
/// under the view in force there ([`view_at`]).
pub(crate) proof fn lemma_frames_okv_pre(q: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, t: int)
    requires
        frames_okv(q, v, stack),
        0 <= t <= stack.len(),
    ensures
        frames_okv(q, view_at(v, stack, t), stack.subrange(0, t)),
    decreases stack.len(),
{
    if t == stack.len() {
        assert(stack.subrange(0, t) =~= stack);
    } else {
        let d = stack.drop_last();
        assert(frames_okv(q, pop_view(v, stack.last()), d));
        lemma_frames_okv_pre(q, pop_view(v, stack.last()), d, t);
        assert(d.subrange(0, t) =~= stack.subrange(0, t));
    }
}

/// A cut of the stack below index `t` keeps [`frames_okv`] where the
/// view in force at `t` has `v`'s subject: the restore markers it cuts
/// away net out.
pub(crate) proof fn lemma_frames_okv_cutv(q: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, t: int)
    requires
        frames_okv(q, v, stack),
        0 <= t <= stack.len(),
        view_at(v, stack, t).s == v.s,
    ensures
        frames_okv(q, v, stack.subrange(0, t)),
{
    lemma_frames_okv_pre(q, v, stack, t);
    lemma_view_at_whole(v, stack, t);
    lemma_frames_okv_view(q, view_at(v, stack, t), v, stack.subrange(0, t));
}

/// The cuts of the stack a non-atomic lookaround's step may make (an
/// atomic group's end, or a lookaround group's, below the mark
/// `spec_napl::top_open` finds past the closed spans) keep the view: where
/// the mark `spec_napl::top_open` finds is an atomic group's, or a
/// `spec::look_g_at` lookaround's, the view in force below it
/// ([`view_at`]) has `v`'s subject, the restore markers above it netting
/// out. Over a stack with none (a program with no scan_substring,
/// [`lemma_cuts_ok_rs`]) it holds outright; in a program with one, the
/// stack's structure gives it (`btutf_scsc::lemma_inv_cuts_ok`).
pub(crate) open spec fn cuts_ok(q: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>) -> bool {
    &&& cut_at_ok(q, v, stack, top_open(stack, false))
    &&& cut_at_ok(q, v, stack, top_open(stack, true))
}

/// [`cuts_ok`] at the index `t`.
pub(crate) open spec fn cut_at_ok(q: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, t: int) -> bool {
    0 <= t < stack.len() && (stack[t] matches ChoiceC::Mark(m, k) && (k is Atomic || look_g_at(q, m.pc))) ==> view_at(
        v,
        stack,
        t,
    ).s == v.s
}

/// Over a stack with no restore marker, [`cuts_ok`] holds.
pub(crate) proof fn lemma_cuts_ok_rs(q: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>)
    requires
        crate::vm::spec_scs::no_rs(stack),
    ensures
        cuts_ok(q, v, stack),
{
    lemma_view_at_rs(v, stack, top_open(stack, false));
    lemma_view_at_rs(v, stack, top_open(stack, true));
}

// ---- The steps keep the places and the frames ----

/// A non-atomic lookaround's step keeps the places ([`places_gm`]: the
/// mark it pushes at its `LookStart` snapshots the position, a
/// lookbehind's body starts at or past the floor, a closed marker is no
/// place, and an end goes on at its mark's place) and the frames
/// ([`frames_okv`]: it pushes no restore marker, and its cuts cut none
/// away, [`cuts_ok`]).
pub(crate) proof fn lemma_okn_napl_inv(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    requires
        anchors_okn(p),
        0 <= c.pc < p.insts@.len(),
        places_gm(p, c, stack, v.floor),
        frames_okv(nonutf(p), v, stack),
        cuts_ok(nonutf(p), v, stack),
    ensures
        napl_step(nonutf(p), v, c, stack) matches GroupNext::Go(n, st) ==> places_gm(p, n, st, v.floor) && frames_okv(
            nonutf(p),
            v,
            st,
        ),
        napl_step(nonutf(p), v, c, stack) matches GroupNext::Back(st) ==> places_bm(p, st, v.floor) && frames_okv(
            nonutf(p),
            v,
            st,
        ),
{
    reveal(napl_step);
    let q = nonutf(p);
    assert(q.insts == p.insts);
    lemma_places_bm(p, stack, v.floor);
    match q.insts@[c.pc] {
        Inst::LookStart { look, .. } => if look_n_at(q, c.pc) {
            let mk = ChoiceC::Mark(c, MarkKind::Look);
            assert(!is_restore(mk) && frame_ok(q, v.s, mk));
            lemma_frames_okv_push(q, v, stack, mk);
            assert(places_bm(p, stack.push(mk), v.floor));
        },
        Inst::AtomicEnd => {
            let t = top_open(stack, false);
            crate::vm::spec_napl::lemma_top_open(stack, false);
            if 0 <= t < stack.len() && (stack[t] matches ChoiceC::Mark(_, k) && k is Atomic) {
                lemma_frames_okv_cutv(q, v, stack, t);
            }
        },
        Inst::LookEnd => {
            let t = top_open(stack, true);
            crate::vm::spec_napl::lemma_top_open(stack, true);
            if 0 <= t < stack.len() {
                if let ChoiceC::Mark(m, _) = stack[t] {
                    assert(!marker(stack[t]) ==> m.pos >= v.floor);
                    if look_n_at(q, m.pc) && q.insts@[m.pc]->end as int == c.pc {
                        let cl = closed_mark(c, t);
                        assert(!is_restore(cl) && frame_ok(q, v.s, cl) && marker(cl));
                        lemma_frames_okv_push(q, v, stack, cl);
                        assert(places_bm(p, stack.push(cl), v.floor));
                    } else if look_g_at(q, m.pc) && q.insts@[m.pc]->end as int == c.pc {
                        lemma_frames_okv_cutv(q, v, stack, t);
                    }
                }
            }
        },
        _ => {},
    }
}

/// A scan_substring's step keeps the places ([`places_gm`]: the floor is
/// the view's own in every view, the markers it pushes are no places, its
/// body starts at or past the floor and its end goes on at its mark's
/// place), the frames ([`frames_okv`]: the restore marker it pushes puts
/// back the subject the frames below were pushed over, a prefix of the
/// whole subject, [`view_pre`]) and [`view_pre`] of the view it leaves in
/// force (the cut view into its body, or the view the restore marker its
/// `LookStart` pushed puts back past its `LookEnd`).
pub(crate) proof fn lemma_okn_scs_inv(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    requires
        0 <= c.pc < p.insts@.len(),
        0 <= v.floor,
        places_gm(p, c, stack, v.floor),
        frames_okv(nonutf(p), v, stack),
        view_pre(v),
    ensures
        scs_step(nonutf(p), v, c, stack) matches ScsNext::Go(w, n, st) ==> w.floor == v.floor && w.whole == v.whole
            && places_gm(p, n, st, w.floor) && frames_okv(nonutf(p), w, st) && view_pre(w),
        scs_step(nonutf(p), v, c, stack) matches ScsNext::Back(st) ==> st == stack,
{
    reveal(scs_step);
    reveal(crate::vm::spec_scs::back_view);
    let q = nonutf(p);
    assert(q.insts == p.insts);
    lemma_places_bm(p, stack, v.floor);
    let len = v.s.len() as int;
    match q.insts@[c.pc] {
        Inst::LookStart { .. } => if scs_at(q, c.pc) {
            if let Some(Some((from, to))) = crate::vm::spec_scs::scs_span_at(q, c) {
                if v.floor <= from <= to <= v.end && to <= v.whole.len() {
                    let w = cut_scs(v, to);
                    let mk = ChoiceC::Mark(c, MarkKind::Look);
                    let r = restore_mark(c, len, v.noteol, v.in_scs);
                    let s1 = stack.push(mk);
                    assert(!is_restore(mk) && frame_ok(q, v.s, mk));
                    lemma_frames_okv_push(q, v, stack, mk);
                    assert(is_restore(r) && frame_ok(q, w.s, r) && marker(r));
                    lemma_frames_okv_push(q, w, s1, r);
                    assert(rs_view(w, snap(r)).s == v.s);
                    lemma_frames_okv_view(q, rs_view(w, snap(r)), v, s1);
                    assert(places_bm(p, s1, v.floor));
                    lemma_places_bm(p, s1, v.floor);
                    assert(places_bm(p, s1.push(r), v.floor));
                    assert(w.s.len() == to);
                }
            }
        },
        Inst::LookEnd => {
            let t = top_open(stack, true);
            crate::vm::spec_napl::lemma_top_open(stack, true);
            if 0 <= t && t + 1 < stack.len() && is_restore(stack[t + 1]) {
                if let ChoiceC::Mark(m, _) = stack[t] {
                    if scs_at(q, m.pc) && q.insts@[m.pc]->end as int == c.pc {
                        let x = snap(stack[t + 1]);
                        lemma_frames_okv_rs_len(q, v, stack, t + 1);
                        let w = AttemptView { noteol: false, ..rs_view(v, x) };
                        let r2 = restore_mark(c, len, false, true);
                        let cl = closed_mark(c, t);
                        let s1 = stack.push(r2);
                        assert(is_restore(r2) && frame_ok(q, w.s, r2) && marker(r2));
                        lemma_frames_okv_push(q, w, stack, r2);
                        assert(rs_view(w, snap(r2)).s == v.s);
                        lemma_frames_okv_view(q, rs_view(w, snap(r2)), v, stack);
                        assert(!is_restore(cl) && frame_ok(q, w.s, cl) && marker(cl));
                        lemma_frames_okv_push(q, w, s1, cl);
                        assert(places_bm(p, s1, v.floor));
                        lemma_places_bm(p, s1, v.floor);
                        assert(places_bm(p, s1.push(cl), v.floor));
                        assert(m.pos >= v.floor);
                        assert(w.s.len() == x.pos);
                    }
                }
            }
        },
        _ => {},
    }
}

/// Backtracking onto a [`mark_ok`] mark pops it in both programs, over
/// the view it leaves in force (`spec_scs::back_view`: a restore marker's
/// `spec_scs::rs_view`, else the view as it is), and the read set, the
/// places and the frames ([`frames_okv`]) hold below it over that view.
pub(crate) proof fn lemma_okn_back_mark(
    p: Program<u8>,
    v: AttemptView<u8>,
    rest: Seq<ChoiceC>,
    x: Config,
    k: MarkKind,
    fuel: nat,
)
    requires
        anchors_okn(p),
        mark_ok(nonutf(p), x, k),
        fuel > 0,
        places_bm(p, rest.push(ChoiceC::Mark(x, k)), v.floor),
        frames_okv(nonutf(p), v, rest.push(ChoiceC::Mark(x, k))),
        view_pre(v),
    ensures
        ({
            let st = rest.push(ChoiceC::Mark(x, k));
            let w = crate::vm::spec_scs::back_view(v, ChoiceC::Mark(x, k));
            &&& !mark_neg(nonutf(p), x, k) && !crate::vm::spec::mark_cond(nonutf(p), x, k)
            &&& crate::vm::spec::vm_back_cv(nonutf(p), v, st, fuel) == crate::vm::spec::vm_back_cv(
                nonutf(p),
                w,
                rest,
                (fuel - 1) as nat,
            )
            &&& crate::vm::spec::vm_back_cv(p, v, st, fuel) == crate::vm::spec::vm_back_cv(p, w, rest, (fuel - 1) as nat)
            &&& reads_back(nonutf(p), v, st, fuel) ==> reads_back(nonutf(p), w, rest, (fuel - 1) as nat)
            &&& w.floor == v.floor && w.whole == v.whole
            &&& places_bm(p, rest, v.floor)
            &&& frames_okv(nonutf(p), w, rest)
            &&& view_pre(w)
        }),
{
    reveal_with_fuel(crate::vm::spec::vm_back_cv, 1);
    reveal_with_fuel(reads_back, 1);
    reveal(crate::vm::spec_scs::back_view);
    let q = nonutf(p);
    let mk = ChoiceC::Mark(x, k);
    let st = rest.push(mk);
    assert(st.last() == mk);
    assert(st.drop_last() =~= rest);
    assert(q.insts == p.insts);
    super::btutf_scs::lemma_mark_ok(q, x, k, v);
    lemma_okn_kinds(p, x.pc);
    assert(mark_neg(p, x, k) == mark_neg(q, x, k));
    assert(crate::vm::spec::mark_cond(p, x, k) == crate::vm::spec::mark_cond(q, x, k));
    lemma_frames_okv_push(q, v, rest, mk);
    lemma_places_bm(p, st, v.floor);
    assert(st.subrange(0, rest.len() as int) =~= rest);
}

// ---- The fall-through ----

/// The bridge's fall-through (BT-scs-u): in a program of [`anchors_okn`]
/// with a scan_substring or a non-atomic lookaround, where the group's
/// and the assertion condition's steps are `Stuck`, `spec::vm_run_cv`'s
/// next steps (a non-atomic lookaround's, then, no variable-length
/// lookbehind stepping, a scan_substring's) are the same in both
/// programs, for the same fuel; and where they go on or backtrack, the
/// read set ([`reads_nsv`], `btutf_scs`'s read facts), the places
/// ([`places_gm`]) and the frames ([`frames_okv`]) hold there, over the
/// view the step leaves in force (into a scan_substring's body the cut
/// view, `spec_scs::cut_scs`; past its `LookEnd` the view its restore
/// marker puts back), with [`view_pre`] of it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_nsl_arm(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, f: nat)
    requires
        anchors_okn(p),
        has_nsl(nonutf(p)),
        0 <= c.pc < p.insts@.len(),
        0 <= v.floor,
        places_gm(p, c, stack, v.floor),
        frames_okv(nonutf(p), v, stack),
        view_pre(v),
        cuts_ok(nonutf(p), v, stack),
        reads_nsv(nonutf(p), v, c, stack, f),
        // N-lb-w (#2402): a lookbehind's walk back (`btutf::reads_grp`'s).
        look_n_at(p, c.pc) ==> super::btutfg::grp_back(nonutf(p), v, c),
    ensures
        napl_step(nonutf(p), v, c, stack) == napl_step(p, v, c, stack),
        napl_cost(nonutf(p), c) == napl_cost(p, c),
        vlb_step(p, v, c, stack) is Stuck && vlb_step(nonutf(p), v, c, stack) is Stuck,
        scs_step(nonutf(p), v, c, stack) == scs_step(p, v, c, stack),
        scs_cost(nonutf(p), c) == scs_cost(p, c),
        f + 1 >= napl_cost(p, c) ==> (napl_step(p, v, c, stack) matches GroupNext::Go(n, st) ==> reads_ascii(
            nonutf(p),
            v,
            n,
            st,
            (f + 1 - napl_cost(p, c)) as nat,
        ) && places_gm(p, n, st, v.floor) && frames_okv(nonutf(p), v, st)),
        f + 1 >= napl_cost(p, c) ==> (napl_step(p, v, c, stack) matches GroupNext::Back(st) ==> reads_back(
            nonutf(p),
            v,
            st,
            (f + 1 - napl_cost(p, c)) as nat,
        ) && places_bm(p, st, v.floor) && frames_okv(nonutf(p), v, st)),
        napl_step(p, v, c, stack) is Stuck && f + 1 >= scs_cost(p, c) ==> (scs_step(p, v, c, stack) matches ScsNext::Go(
            w,
            n,
            st,
        ) ==> reads_ascii(nonutf(p), w, n, st, (f + 1 - scs_cost(p, c)) as nat) && w.floor == v.floor && places_gm(
            p,
            n,
            st,
            w.floor,
        ) && frames_okv(nonutf(p), w, st) && view_pre(w)),
        napl_step(p, v, c, stack) is Stuck && f + 1 >= scs_cost(p, c) ==> (scs_step(p, v, c, stack) matches ScsNext::Back(
            st,
        ) ==> reads_back(nonutf(p), v, st, (f + 1 - scs_cost(p, c)) as nat) && places_bm(p, st, v.floor) && frames_okv(
            nonutf(p),
            v,
            st,
        )),
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    lemma_okn_napl_same(p, v, c, stack);
    lemma_okn_scs_same(p, v, c, stack);
    lemma_okn_vlb_stuck(p, v, c, stack);
    lemma_okn_kinds(p, c.pc);
    lemma_okn_napl_inv(p, v, c, stack);
    lemma_okn_scs_inv(p, v, c, stack);
    lemma_places_bm(p, stack, v.floor);
    if f + 1 >= napl_cost(p, c) {
        // The non-atomic lookaround's arm (`btutf_scs::lemma_nsl_napl`).
        super::btutf_scs::lemma_nsl_napl(q, v, c, stack, f);
    }
    if napl_step(p, v, c, stack) is Stuck && f + 1 >= scs_cost(p, c) {
        // The scan_substring's arm: `btutf_scs::reads_nsl` over the view
        // the step leaves in force.
        super::btutf_scs::lemma_reads_nsv(q, v, c, stack, f);
        assert(super::btutf_scs::reads_nsl(q, v, c, stack, f));
        // `btutf::reads_back` is opaque and in `reads_nsl`'s recursion:
        // its fuel ties the call in the unfolded body to this one.
        reveal_with_fuel(reads_back, 1);
        let se = (scs_cost(q, c) - 1) as nat;
        match scs_step(q, v, c, stack) {
            ScsNext::Go(w, n, st) => {
                assert(reads_ascii(q, w, n, st, (f - se) as nat));
            },
            ScsNext::Back(st) => {
                assert(reads_back(q, v, st, (f - se) as nat));
            },
            ScsNext::Stuck => {},
        }
    }
}

/// [`lemma_nsl_arm`] in a program with no scan_substring: the view never
/// changes, so the frames are `btutf::frames_ok` over its subject, which
/// a cut keeps with no premise; and no scan_substring steps.
pub(crate) proof fn lemma_nsl_arm_n(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, f: nat)
    requires
        anchors_okn(p),
        has_nsl(nonutf(p)),
        crate::vm::spec_scs::no_scs(nonutf(p)),
        0 <= c.pc < p.insts@.len(),
        places_gm(p, c, stack, v.floor),
        super::btutf::frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_scs::no_rs(stack),
        reads_nsv(nonutf(p), v, c, stack, f),
        // N-lb-w (#2402): a lookbehind's walk back (`btutf::reads_grp`'s).
        0 <= v.floor,
        look_n_at(p, c.pc) ==> super::btutfg::grp_back(nonutf(p), v, c),
    ensures
        napl_step(nonutf(p), v, c, stack) == napl_step(p, v, c, stack),
        napl_cost(nonutf(p), c) == napl_cost(p, c),
        vlb_step(p, v, c, stack) is Stuck && vlb_step(nonutf(p), v, c, stack) is Stuck,
        scs_step(p, v, c, stack) is Stuck && scs_step(nonutf(p), v, c, stack) is Stuck,
        napl_step(p, v, c, stack) matches GroupNext::Go(_, st) ==> crate::vm::spec_scs::no_rs(st),
        napl_step(p, v, c, stack) matches GroupNext::Back(st) ==> crate::vm::spec_scs::no_rs(st),
        f + 1 >= napl_cost(p, c) ==> (napl_step(p, v, c, stack) matches GroupNext::Go(n, st) ==> reads_ascii(
            nonutf(p),
            v,
            n,
            st,
            (f + 1 - napl_cost(p, c)) as nat,
        ) && places_gm(p, n, st, v.floor) && super::btutf::frames_ok(nonutf(p), v.s, st)),
        f + 1 >= napl_cost(p, c) ==> (napl_step(p, v, c, stack) matches GroupNext::Back(st) ==> reads_back(
            nonutf(p),
            v,
            st,
            (f + 1 - napl_cost(p, c)) as nat,
        ) && places_bm(p, st, v.floor) && super::btutf::frames_ok(nonutf(p), v.s, st)),
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    lemma_okn_groups(p);
    lemma_okn_napl_same(p, v, c, stack);
    lemma_okn_scs_same(p, v, c, stack);
    lemma_okn_vlb_stuck(p, v, c, stack);
    crate::vm::spec_scs::lemma_scs_stuck(q, v, c, stack);
    lemma_places_bm(p, stack, v.floor);
    crate::vm::spec_scs::lemma_no_rs(stack);
    if f + 1 >= napl_cost(p, c) {
        super::btutf_scs::lemma_nsl_napl(q, v, c, stack, f);
    }
    // The places and the frames: a mark or a closed marker pushed (no
    // frame `btutf::frame_ok` constrains, no restore marker), or the stack
    // cut.
    reveal(napl_step);
    match q.insts@[c.pc] {
        Inst::LookStart { .. } => if look_n_at(q, c.pc) {
            let mk = ChoiceC::Mark(c, MarkKind::Look);
            assert(frame_ok(q, v.s, mk) && !is_restore(mk));
            super::btutf::lemma_frames_push(q, v.s, stack, mk);
            assert(places_bm(p, stack.push(mk), v.floor));
            assert(crate::vm::spec_scs::no_rs(stack.push(mk)));
        },
        Inst::AtomicEnd => {
            let t = top_open(stack, false);
            crate::vm::spec_napl::lemma_top_open(stack, false);
            if 0 <= t < stack.len() {
                let st = stack.subrange(0, t);
                assert(crate::vm::spec_scs::no_rs(st));
                assert forall|i: int| 0 <= i < st.len() implies frame_ok(q, v.s, #[trigger] st[i]) by {
                    assert(st[i] == stack[i]);
                }
            }
        },
        Inst::LookEnd => {
            let t = top_open(stack, true);
            crate::vm::spec_napl::lemma_top_open(stack, true);
            if 0 <= t < stack.len() {
                if let ChoiceC::Mark(m, _) = stack[t] {
                    assert(!marker(stack[t]) ==> m.pos >= v.floor);
                    let cl = closed_mark(c, t);
                    assert(frame_ok(q, v.s, cl) && marker(cl) && !is_restore(cl));
                    super::btutf::lemma_frames_push(q, v.s, stack, cl);
                    assert(places_bm(p, stack.push(cl), v.floor));
                    assert(crate::vm::spec_scs::no_rs(stack.push(cl)));
                    let st = stack.subrange(0, t);
                    assert(crate::vm::spec_scs::no_rs(st));
                    assert forall|i: int| 0 <= i < st.len() implies frame_ok(q, v.s, #[trigger] st[i]) by {
                        assert(st[i] == stack[i]);
                    }
                }
            }
        },
        _ => {},
    }
}

// ---- The bridge over a program with non-atomic lookarounds ----

/// What the bridge with non-atomic lookarounds asks of a UTF program
/// (BT-scs-u part b): [`cv_okn`] and no scan_substring, so that the view
/// never changes and no run pushes a restore marker.
pub(crate) open spec fn cv_okn_n<U: CodeUnit>(p: Program<U>) -> bool {
    &&& cv_okn(p)
    &&& crate::vm::spec_scs::no_scs(p)
}

/// What `btutf::lemma_run_view_cv` (and `lemma_rep_view_cv`) asks of a
/// program that is no `btutf::cv_okv` one (BT-scs-u part b): one of
/// [`cv_okn_n`] with a non-atomic lookaround, [`places_gm`] and no
/// restore marker on the stack ([`lemma_run_view_cvn`]'s premises).
pub(crate) open spec fn nsl_ok(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>) -> bool {
    &&& cv_okn_n(p)
    &&& has_nsl(nonutf(p))
    &&& places_gm(p, c, stack, v.floor)
    &&& crate::vm::spec_scs::no_rs(stack)
}

/// [`nsl_ok`] for backtracking (`btutf::lemma_back_view_cv`): with
/// [`places_bm`].
pub(crate) open spec fn nsl_okb(p: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>) -> bool {
    &&& cv_okn_n(p)
    &&& has_nsl(nonutf(p))
    &&& places_bm(p, stack, v.floor)
    &&& crate::vm::spec_scs::no_rs(stack)
}

/// [`places_gm`] of a stack with a choice point pushed.
pub(crate) proof fn lemma_gm_push(p: Program<u8>, c: Config, stack: Seq<ChoiceC>, ch: ChoiceC, n: Config, m: int)
    requires
        places_gm(p, c, stack, m),
        n.pos >= m,
        marker(ch) || snap(ch).pos >= m,
        ch matches ChoiceC::Rep(x, aux) ==> (greedy_at(p, x.pc) ==> aux >= m),
    ensures
        places_gm(p, n, stack.push(ch), m),
{
    let st = stack.push(ch);
    assert forall|i: int| 0 <= i < st.len() implies (marker(#[trigger] st[i]) || snap(st[i]).pos >= m) && (
    st[i] matches ChoiceC::Rep(x, aux) ==> (greedy_at(p, x.pc) ==> aux >= m)) by {
        if i < stack.len() {
            assert(st[i] == stack[i]);
        }
    }
}

/// A prefix keeps `btutf::frames_ok`, [`places_bm`] and the absence of
/// restore markers.
proof fn lemma_cut_n(p: Program<u8>, q: Program<u8>, s: Seq<u8>, stack: Seq<ChoiceC>, i: int, m: int)
    requires
        places_bm(p, stack, m),
        super::btutf::frames_ok(q, s, stack),
        crate::vm::spec_scs::no_rs(stack),
        0 <= i <= stack.len(),
    ensures
        places_bm(p, stack.subrange(0, i), m),
        super::btutf::frames_ok(q, s, stack.subrange(0, i)),
        crate::vm::spec_scs::no_rs(stack.subrange(0, i)),
{
    let st = stack.subrange(0, i);
    lemma_places_bm(p, stack, m);
    crate::vm::spec_scs::lemma_no_rs(stack);
    assert forall|j: int| 0 <= j < st.len() implies frame_ok(q, s, #[trigger] st[j]) by {
        assert(st[j] == stack[j]);
    }
}

/// A group's step keeps [`places_gm`], `btutf::frames_ok` and the absence
/// of restore markers (`btutfg::lemma_group_ge` with the markers aside): it
/// pushes its mark at its own instruction, or cuts the stack below a mark
/// at an instruction and goes on at that mark's place.
pub(crate) proof fn lemma_group_gm(p: Program<u8>, q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    requires
        0 <= c.pc < p.insts@.len(),
        0 <= v.floor,
        places_gm(p, c, stack, v.floor),
        super::btutf::frames_ok(q, v.s, stack),
        crate::vm::spec_scs::no_rs(stack),
    ensures
        crate::vm::spec::group_step(p, v, c, stack) matches GroupNext::Go(n, st) ==> places_gm(p, n, st, v.floor)
            && super::btutf::frames_ok(q, v.s, st) && crate::vm::spec_scs::no_rs(st),
        crate::vm::spec::group_step(p, v, c, stack) matches GroupNext::Back(st) ==> places_bm(p, st, v.floor)
            && super::btutf::frames_ok(q, v.s, st) && crate::vm::spec_scs::no_rs(st),
{
    let m = v.floor;
    crate::vm::spec_scs::lemma_no_rs(stack);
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
            assert(frame_ok(q, v.s, mk) && !is_restore(mk));
            super::btutf::lemma_frames_push(q, v.s, stack, mk);
            lemma_places_bm(p, stack, m);
            assert(crate::vm::spec_scs::no_rs(stack.push(mk)));
        },
        Inst::AtomicEnd => {
            let i = crate::vm::spec::top_mark(stack, false);
            crate::vm::spec::lemma_top_mark(stack, false);
            if 0 <= i {
                lemma_cut_n(p, q, v.s, stack, i, m);
            }
        },
        Inst::LookEnd => {
            let i = crate::vm::spec::top_mark(stack, true);
            crate::vm::spec::lemma_top_mark(stack, true);
            if 0 <= i < stack.len() {
                lemma_cut_n(p, q, v.s, stack, i, m);
                if let ChoiceC::Mark(x, _) = stack[i] {
                    if look_g_at(p, x.pc) {
                        assert(!marker(stack[i]));
                        assert(x.pos >= m);
                    }
                }
            }
        },
        _ => {},
    }
}

/// An assertion condition's step keeps [`places_gm`], `btutf::frames_ok`
/// and the absence of restore markers (`btutf::lemma_cond_ge` with the
/// markers aside); it never backtracks.
pub(crate) proof fn lemma_cond_gm(p: Program<u8>, q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    requires
        0 <= c.pc < p.insts@.len(),
        places_gm(p, c, stack, v.floor),
        super::btutf::frames_ok(q, v.s, stack),
        crate::vm::spec_scs::no_rs(stack),
    ensures
        crate::vm::spec::cond_step(p, v, c, stack) matches GroupNext::Go(n, st) ==> places_gm(p, n, st, v.floor)
            && super::btutf::frames_ok(q, v.s, st) && crate::vm::spec_scs::no_rs(st),
        !(crate::vm::spec::cond_step(p, v, c, stack) is Back),
{
    let m = v.floor;
    crate::vm::spec_scs::lemma_no_rs(stack);
    match p.insts@[c.pc] {
        Inst::LookStart { .. } => {
            let mk = ChoiceC::Mark(c, MarkKind::Look);
            assert(frame_ok(q, v.s, mk) && !is_restore(mk));
            super::btutf::lemma_frames_push(q, v.s, stack, mk);
            lemma_places_bm(p, stack, m);
            assert(crate::vm::spec_scs::no_rs(stack.push(mk)));
        },
        Inst::LookEnd => {
            let i = crate::vm::spec::top_mark(stack, true);
            crate::vm::spec::lemma_top_mark(stack, true);
            if 0 <= i < stack.len() {
                lemma_cut_n(p, q, v.s, stack, i, m);
                if let ChoiceC::Mark(x, _) = stack[i] {
                    if look_c_at(p, x.pc) {
                        assert(!marker(stack[i]));
                        assert(x.pos >= m);
                    }
                }
            }
        },
        _ => {},
    }
}

/// `btutf::lemma_run_view_cv` for a program of [`cv_okn_n`] with a
/// non-atomic lookaround (BT-scs-u part b): the run of `nonutf(p)` whose
/// reads are below 0x80 (`btutf::reads_ascii`) is the run of `p` itself,
/// from a configuration whose places but the markers are at or past the
/// floor ([`places_gm`]), whose greedy choice points are
/// `btutf::frame_ok`, and over a stack with no restore marker (no run of
/// such a program pushes one). The program has no verb but an unnamed
/// `(*COMMIT)`, `(*PRUNE)` or `(*SKIP)` at which `spec::rv_free` holds,
/// whose step pushes its choice point alike in both modes
/// (`btutf_verbn::lemma_verb_run_n`, BT-look-verb-u, #2426), so the
/// verbs' contexts are not asked; closed markers may be on the stack. Each
/// instruction steps as in `btutf::lemma_run_view_cv`; a group's in
/// [`lemma_grp_view_cvn`].
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_view_cvn(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        cv_okn_n(p),
        has_nsl(nonutf(p)),
        0 <= v.floor,
        places_gm(p, c, stack, v.floor),
        super::btutf::frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_scs::no_rs(stack),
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
    crate::vm::spec_scs::lemma_no_rs(stack);
    if inst is AtomicStart || inst is AtomicEnd || inst is LookEnd || inst is LookStart && !look1_at(p, c.pc) {
        assert(!crate::vm::spec::local_item(inst) && !crate::vm::spec::state_inst(inst));
        assert(super::btutf::reads_grp(q, v, c, stack, f));
        lemma_grp_view_cvn(p, v, c, stack, f);
        return;
    }
    match inst {
        Inst::Jump(t) => {
            lemma_run_view_cvn(p, v, moved(c, t as int, pos), stack, f);
        },
        Inst::Callout(_) => {
            lemma_run_view_cvn(p, v, moved(c, c.pc + 1, pos), stack, f);
        },
        Inst::Split { first, second } => {
            let ch = ChoiceC::At(moved(c, second as int, pos));
            super::btutf::lemma_frames_push(q, v.s, stack, ch);
            lemma_gm_push(p, c, stack, ch, moved(c, first as int, pos), m);
            assert(crate::vm::spec_scs::no_rs(stack.push(ch)));
            lemma_run_view_cvn(p, v, moved(c, first as int, pos), stack.push(ch), f);
        },
        Inst::Fail => lemma_back_view_cvn(p, v, stack, f),
        Inst::Match => if !crate::vm::spec::match_ok(crate::vm::spec::state_view(v, c), pos) {
            lemma_back_view_cvn(p, v, stack, f);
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
                lemma_run_view_cvn(p, v, moved(c, c.pc + 1, pos), stack, f);
            } else {
                lemma_back_view_cvn(p, v, stack, f);
            }
        },
        Inst::WordBoundary { negated } => {
            super::btutf::lemma_step_wb(p.tables, v.s, v.floor, pos, negated);
            if crate::vm::spec::boundary_spec(q.tables, v.s, v.floor, false, pos, negated) {
                lemma_run_view_cvn(p, v, moved(c, c.pc + 1, pos), stack, f);
            } else {
                lemma_back_view_cvn(p, v, stack, f);
            }
        },
        Inst::UcpWordBoundary { negated } => {
            super::btutf::lemma_step_ucp_wb(v.s, v.floor, pos, negated);
            if crate::vm::spec::ucp_boundary_spec(v.s, v.floor, false, pos, negated) {
                lemma_run_view_cvn(p, v, moved(c, c.pc + 1, pos), stack, f);
            } else {
                lemma_back_view_cvn(p, v, stack, f);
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
                lemma_run_view_cvn(p, v, moved(c, c.pc + 3, pos), stack, f);
            } else {
                lemma_back_view_cvn(p, v, stack, f);
            }
        },
        Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } => {
            super::btutf::lemma_step_ref(p, v, c, inst);
            crate::vm::spec::lemma_ref_next_ge(q, v, c, inst);
            match crate::vm::spec::ref_next_c(q, v, c, inst) {
                Some(Some(e)) => {
                    assert(e >= pos);
                    lemma_run_view_cvn(p, v, moved(c, c.pc + 1, e), stack, f);
                },
                Some(None) => lemma_back_view_cvn(p, v, stack, f),
                None => {},
            }
        },
        Inst::Cond { .. } => {
            super::btutf_rec::lemma_cond_next_r_mode(p, c, stack, inst);
            if let Some(t) = crate::vm::spec::cond_next_r(q, c, stack, inst) {
                lemma_run_view_cvn(p, v, moved(c, t, pos), stack, f);
            }
        },
        Inst::Repeat { .. } | Inst::NullCheck { .. } => {
            if let Some((t, x)) = crate::vm::spec::count_next_c(c, inst) {
                if let Some(y) = x {
                    let ch = ChoiceC::At(y);
                    assert(y.pos == pos);
                    super::btutf::lemma_frames_push(q, v.s, stack, ch);
                    lemma_gm_push(p, c, stack, ch, moved(c, t, pos), m);
                    assert(crate::vm::spec_scs::no_rs(stack.push(ch)));
                }
                lemma_run_view_cvn(p, v, moved(c, t, pos), crate::vm::spec::count_stack(stack, x), f);
            }
        },
        Inst::RepeatOne { min, max, mode } => if crate::vm::nlrep::nlw_rep(q, c.pc) {
            crate::vm::nlrep::lemma_nlw_rep_mode(q, p, v.s, c.pc, pos, 0, min, max, mode);
            super::btnlu2::lemma_nlw_rep_start_ge(q, v.s, c.pc, pos, min, max, mode, m);
            let r = crate::vm::nlrep::nrep_start(q, v.s, c.pc, pos, min, max, mode);
            assert(super::btutf::rep_ge(p, r, m));
            lemma_rep_view_cvn(p, v, c, r, stack, f);
        } else if crate::vm::xrep::xg_rep(q, c.pc) {
            super::btutf::lemma_reads_xrep(q, v, c, stack, fuel, min, max, mode);
            crate::vm::xrep::lemma_xg_rep_not_local(q, c.pc);
            super::btxgrep::lemma_xrep_start_mode(p, v.s, v.floor, c.pc, pos, min, max, mode);
            super::btxgrep::lemma_xrep_ge(p, v.s, v.floor, c.pc, pos, 0, min, max, mode, m);
            crate::vm::spec_xrep_cs::lemma_xrep_at(q, v.s, v.floor, c.pc, pos, 0, min, max, mode);
            lemma_rep_view_cvn(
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
            lemma_rep_view_cvn(p, v, c, crate::vm::spec::rep_start(q, v.s, c.pc, pos, min, max, mode), stack, f);
        },
        Inst::LiteralAlt { first, count } => {
            crate::vm::spec_lalt::lemma_lalt_moves(q.literals@, v.s, pos, first, count);
            match crate::vm::spec_lalt::lalt_spec(q.literals@, v.s, pos, first, count) {
                Some(e) => lemma_run_view_cvn(p, v, moved(c, c.pc + 1, e), stack, f),
                None => lemma_back_view_cvn(p, v, stack, f),
            }
        },
        Inst::AnyWide { nl } => {
            crate::vm::spec::lemma_wany_mode(q, p, v.s, pos, nl);
            crate::vm::spec::lemma_wany_moves(q, v.s, pos, nl);
            match crate::vm::spec::wany_spec(q, v.s, pos, nl) {
                Some(e) => lemma_run_view_cvn(p, v, moved(c, c.pc + 1, e), stack, f),
                None => lemma_back_view_cvn(p, v, stack, f),
            }
        },
        Inst::NlWide => {
            crate::vm::spec::lemma_nlw_mode(q, p, v, pos);
            crate::vm::spec::lemma_nlw_moves(q, v, pos);
            match crate::vm::spec::nlw_next(q, v, pos) {
                Some(e) => lemma_run_view_cvn(p, v, moved(c, c.pc + 1, e), stack, f),
                None => lemma_back_view_cvn(p, v, stack, f),
            }
        },
        Inst::ScriptRun { reg } => {
            super::btsru::lemma_sru_mode(p, v, c, reg, fuel);
            if fuel >= crate::vm::spec::sr_cost(c, reg) && crate::vm::spec::sr_next(q, v, c, reg) is Some {
                lemma_run_view_cvn(p, v, moved(c, c.pc + 1, pos), stack, (fuel - crate::vm::spec::sr_cost(c, reg)) as nat);
            }
        },
        Inst::ExtGrapheme => {
            super::btxg::lemma_xg_mode(v.s, v.floor, pos);
            match crate::vm::spec::xg_next(q, v, pos) {
                Some(e) => {
                    crate::vm::spec::lemma_xg_next_within(q, v, pos);
                    lemma_run_view_cvn(p, v, moved(c, c.pc + 1, e), stack, f);
                },
                None => lemma_back_view_cvn(p, v, stack, f),
            }
        },
        // An unnamed cutting verb (BT-look-verb-u): its choice point
        // pushed in both.
        Inst::Verb { .. } => {
            super::btutf_verbn::lemma_verb_run_n(p, v.s, c, stack, m);
            lemma_run_view_cvn(p, v, moved(c, c.pc + 1, pos), stack.push(ChoiceC::Verb(c)), f);
        },
        _ => {
            if crate::vm::spec::local_item(inst) {
                super::btnarrow::lemma_step_item_n(p, v.s, m, pos, inst);
                super::btutf::lemma_item_fwd(q, v.s, pos, inst);
                match crate::vm::spec::local_item_spec(q, v.s, pos, inst) {
                    Some(e) => lemma_run_view_cvn(p, v, moved(c, c.pc + 1, e), stack, f),
                    None => lemma_back_view_cvn(p, v, stack, f),
                }
            } else if crate::vm::spec::state_inst(inst) {
                if let Some(n) = crate::vm::spec::state_step(inst, c) {
                    assert(n.pos == c.pos);
                    lemma_run_view_cvn(p, v, n, stack, f);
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

/// [`lemma_run_view_cvn`] at a group's start or end: the group's step and
/// the assertion condition's are the same in both programs
/// ([`lemma_okn_group_same`], [`lemma_okn_cond_same`]) and keep the
/// places and the frames ([`lemma_group_gm`], [`lemma_cond_gm`]); where
/// both are `Stuck`, the non-atomic lookaround's step is the same in both
/// and the rest of `vm_run_cv`'s fall-through ends the run in both
/// ([`lemma_nsl_arm_n`]).
#[verifier::spinoff_prover]
proof fn lemma_grp_view_cvn(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, f: nat)
    requires
        cv_okn_n(p),
        has_nsl(nonutf(p)),
        0 <= v.floor,
        0 <= c.pc < p.insts@.len(),
        p.insts@[c.pc] is AtomicStart || p.insts@[c.pc] is AtomicEnd || p.insts@[c.pc] is LookEnd || p.insts@[c.pc] is LookStart
            && !look1_at(p, c.pc),
        places_gm(p, c, stack, v.floor),
        super::btutf::frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_scs::no_rs(stack),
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
    lemma_group_gm(p, q, v, c, stack);
    match crate::vm::spec::group_step(q, v, c, stack) {
        GroupNext::Go(n, st) => {
            lemma_run_view_cvn(p, v, n, st, f);
        },
        GroupNext::Back(st) => {
            lemma_back_view_cvn(p, v, st, f);
        },
        GroupNext::Stuck => {
            lemma_okn_cond_same(p, v, c, stack);
            lemma_cond_gm(p, q, v, c, stack);
            match crate::vm::spec::cond_step(q, v, c, stack) {
                GroupNext::Go(n, st) => {
                    lemma_run_view_cvn(p, v, n, st, f);
                },
                GroupNext::Back(_) => {},
                GroupNext::Stuck => {
                    lemma_nsl_arm_n(p, v, c, stack, f);
                    if f + 1 >= napl_cost(p, c) {
                        match napl_step(p, v, c, stack) {
                            GroupNext::Go(n, st) => {
                                lemma_run_view_cvn(p, v, n, st, (f + 1 - napl_cost(p, c)) as nat);
                            },
                            GroupNext::Back(st) => {
                                lemma_back_view_cvn(p, v, st, (f + 1 - napl_cost(p, c)) as nat);
                            },
                            GroupNext::Stuck => {},
                        }
                    }
                },
            }
        },
    }
}

/// [`lemma_run_view_cvn`] for backtracking: onto a place, as at it; onto a
/// repeat's choice point, its next try in both modes
/// (`btutf::lemma_back_view_cv`'s; no variable-length lookbehind's retry);
/// onto a mark (an atomic group's, a lookaround group's, an assertion
/// condition's, a non-atomic lookaround's or a closed marker, no restore
/// marker), as `spec::vm_back_cv` steps, the same in both; onto a
/// recursion's mark, below it; onto a verb's choice point (an unnamed
/// `(*COMMIT)`, `(*PRUNE)` or `(*SKIP)` at which `spec::rv_free` holds),
/// the end of the attempt in both, its boundary being -1 with no
/// recursion (`btutf_verbn::lemma_verb_back_n`, BT-look-verb-u, #2426).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_back_view_cvn(p: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, fuel: nat)
    requires
        cv_okn_n(p),
        has_nsl(nonutf(p)),
        0 <= v.floor,
        places_bm(p, stack, v.floor),
        super::btutf::frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_scs::no_rs(stack),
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
    crate::vm::spec_scs::lemma_no_rs(stack);
    lemma_cut_n(p, q, v.s, stack, rest.len() as int, v.floor);
    assert(stack.subrange(0, rest.len() as int) =~= rest);
    assert(top == stack[stack.len() - 1]);
    assert(frame_ok(q, v.s, top));
    assert(marker(top) || snap(top).pos >= v.floor);
    match top {
        ChoiceC::At(x) => {
            assert(places_gm(p, x, rest, v.floor));
            lemma_run_view_cvn(p, v, x, rest, fuel);
        },
        ChoiceC::Rep(x, aux) => if fuel > 0 {
            // No variable-length lookbehind's retry in either mode.
            if 0 <= -2 - x.pc < p.insts@.len() {
                assert(!look_v_at(p, -2 - x.pc));
                assert(!look_v_at(q, -2 - x.pc));
            }
            assert(!crate::vm::spec_vlb::retry_x(q, x) && !crate::vm::spec_vlb::retry_x(p, x));
            if crate::vm::nlrep::nlw_rep(q, x.pc) {
                crate::vm::nlrep::lemma_nlw_rep_mode(q, p, v.s, x.pc, x.pos, aux, 0, 0, crate::vm::prog::RepeatMode::Greedy);
                assert(greedy_at(q, x.pc) == greedy_at(p, x.pc));
                super::btnlu2::lemma_nlw_rep_back_ge(q, v.s, x.pc, x.pos, aux, v.floor);
                let r = crate::vm::nlrep::nrep_back(q, v.s, x.pc, x.pos, aux);
                assert(super::btutf::rep_ge(p, r, v.floor));
                lemma_rep_view_cvn(p, v, x, r, rest, (fuel - 1) as nat);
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
                lemma_rep_view_cvn(p, v, x, r, rest, (fuel - 1) as nat);
            } else {
                super::btutf::lemma_step_rep_back(p, v.s, v.floor, x.pc, x.pos, aux);
                super::btutf::lemma_rep_back_ge(p, v.s, x.pc, x.pos, aux, v.floor);
                crate::vm::spec::lemma_rep_at(q, v.s, x.pc, x.pos, aux, 0, 0, crate::vm::prog::RepeatMode::Greedy);
                lemma_rep_view_cvn(p, v, x, crate::vm::spec::rep_back(q, v.s, x.pc, x.pos, aux), rest, (fuel - 1) as nat);
            }
        },
        ChoiceC::Mark(x, k) => {
            lemma_okn_kinds(p, x.pc);
            assert(mark_neg(p, x, k) == mark_neg(q, x, k));
            assert(crate::vm::spec::mark_cond(p, x, k) == crate::vm::spec::mark_cond(q, x, k));
            assert(crate::vm::spec::cond_target(q, x.pc, false) == crate::vm::spec::cond_target(p, x.pc, false));
            assert(!is_restore(top));
            crate::vm::spec_scs::lemma_back_view(v, top);
            if mark_neg(q, x, k) {
                let n = moved(x, q.insts@[x.pc]->end as int + 1, x.pos);
                assert(!marker(top));
                assert(places_gm(p, n, rest, v.floor));
                lemma_run_view_cvn(p, v, n, rest, fuel);
            } else if crate::vm::spec::mark_cond(q, x, k) {
                let n = moved(x, crate::vm::spec::cond_target(q, x.pc, false), x.pos);
                assert(!marker(top));
                assert(places_gm(p, n, rest, v.floor));
                lemma_run_view_cvn(p, v, n, rest, fuel);
            } else if fuel > 0 {
                assert(reads_back(q, v, rest, (fuel - 1) as nat));
                lemma_back_view_cvn(p, v, rest, (fuel - 1) as nat);
            }
        },
        ChoiceC::Rec(y) => if fuel > 0 {
            assert(stack =~= rest.push(ChoiceC::Rec(y)));
            super::btutf_rec::lemma_reads_rec_back(q, v, rest, y, fuel);
            lemma_back_view_cvn(p, v, rest, (fuel - 1) as nat);
        },
        // A verb's choice point: an unnamed cutting verb with no boundary
        // ends the attempt alike in both (BT-look-verb-u).
        ChoiceC::Verb(x) => super::btutf_verbn::lemma_verb_back_n(p, v, stack, fuel),
    }
}

/// [`lemma_run_view_cvn`] after a repeat answered `r`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rep_view_cvn(
    p: Program<u8>,
    v: AttemptView<u8>,
    c: Config,
    r: crate::vm::spec::RepNext,
    stack: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        cv_okn_n(p),
        has_nsl(nonutf(p)),
        0 <= v.floor,
        places_gm(p, c, stack, v.floor),
        super::btutf::rep_ge(p, r, v.floor),
        super::btutf::frames_ok(nonutf(p), v.s, stack),
        super::btutf::rep_frame_ok(nonutf(p), v.s, r),
        crate::vm::spec_scs::no_rs(stack),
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
                super::btutf::lemma_frames_push(q, v.s, stack, lx);
                lemma_gm_push(p, c, stack, lx, n, v.floor);
                crate::vm::spec_scs::lemma_no_rs(stack);
                assert(!is_restore(lx));
                assert(crate::vm::spec_scs::no_rs(stack.push(lx)));
            }
            lemma_run_view_cvn(p, v, n, crate::vm::spec::push_lift(stack, ch, c), fuel);
        },
        crate::vm::spec::RepNext::Fail => {
            lemma_back_view_cvn(p, v, stack, fuel);
        },
        crate::vm::spec::RepNext::Stuck => {},
    }
}

} // verus!
