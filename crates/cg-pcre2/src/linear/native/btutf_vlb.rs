//! The read-set bridge for variable-length UTF lookbehinds (BT-vlb-u part
//! c, #2005; proof and spec only).
//!
//! `btutf::lemma_run_view_cv` carries a run of `btsim::nonutf(p)` whose
//! reads are below 0x80 (`btutf::reads_ascii`) to the run of `p` itself.
//! A `spec_vlb::look_v_at` lookbehind steps by characters in UTF mode
//! (`spec_vlbu::vlb_walk`, `vlb_next`); over units below 0x80 a
//! character is a unit, so its steps are those outside UTF mode
//! (`spec_vlbu::lemma_vlb_step_ascii`, `lemma_retry_step_same`):
//!
//! - its `LookStart` reads the units its longest try walks back over and,
//!   with an empty length, the unit at the position
//!   (`spec_vlbu::vlb_window`), [`reads_vlb`], which `btutf::reads_grp`
//!   falls through to as `vm_run_cv` does;
//! - each retry choice point it pushes carries the units its later tries
//!   start at (`spec_vlbu::retry_ok`, `btutf::frame_ok`), so a retry
//!   reads no unit (`btutf::reads_back`'s retry arm);
//! - its mark steps as a group's (`btutf::reads_back`'s mark arm).
//!
//! [`lemma_vlb_view_cv`] and [`lemma_retry_view_cv`] are the bridge's
//! arms, for a program of `btutf::cv_okv`. The contexts the bridge
//! carries for verbs (`btutf_ctx`) are asked of programs with no
//! variable-length lookbehind only ([`ctx_v`], [`ctx_vb`]): a program
//! with one has no verb (`btutf::cv_okw`).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btsim::nonutf;
#[cfg(verus_keep_ghost)]
use super::btutf::{cv_okl, frame_ok, frames_ok, greedy_at, places_ge, reads_ascii, reads_back};
#[cfg(verus_keep_ghost)]
use super::btutf_ctx::{ctx_all, ctx_back};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Inst, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, ChoiceC, Config, GroupNext, moved, snap, vm_back_cv, vm_run_cv,
};

verus! {

/// The contexts the read-set bridge over `vm_run_cv` carries
/// (`btutf_ctx::ctx_all`), asked of a program with no variable-length
/// lookbehind only (BT-vlb-u): such a lookbehind's mark is no
/// `spec_napl::mark_gc` one, so no stack holding it is
/// `spec::stack_ctx`; a program with one has no verb
/// (`spec_vlb::vlb_prog`), and the contexts are asked for at verbs only.
pub(crate) open spec fn ctx_v(q: Program<u8>, pc: int, stack: Seq<ChoiceC>) -> bool {
    crate::vm::spec_vlb::no_vlb(q) ==> ctx_all(q, pc, stack)
}

/// [`ctx_v`] for backtracking: `btutf_ctx::ctx_back`, asked of a program
/// with no variable-length lookbehind only.
pub(crate) open spec fn ctx_vb(q: Program<u8>, stack: Seq<ChoiceC>) -> bool {
    crate::vm::spec_vlb::no_vlb(q) ==> ctx_back(q, stack)
}

/// A program of `btutf::cv_okl`, and `nonutf(p)`, has no variable-length
/// lookbehind (`btutf::lemma_okc_groups`), so [`ctx_v`] and [`ctx_vb`]
/// are the contexts themselves.
pub(crate) proof fn lemma_cv_no_vlb(p: Program<u8>)
    requires
        cv_okl(p),
    ensures
        crate::vm::spec_vlb::no_vlb(p),
        crate::vm::spec_vlb::no_vlb(nonutf(p)),
{
    super::btutf::lemma_okc_groups(p);
    let q = nonutf(p);
    assert forall|k: int| 0 <= k < p.insts@.len() implies !#[trigger] crate::vm::spec_vlb::look_v_at(p, k) by {
        assert(crate::vm::spec_napl::no_napl(p));
    }
    assert forall|k: int| 0 <= k < q.insts@.len() implies !#[trigger] crate::vm::spec_vlb::look_v_at(q, k) by {
        assert(crate::vm::spec_napl::no_napl(q));
    }
}

/// A program of `btutf::cv_okw` with a verb at `k` has no
/// variable-length lookbehind, in either mode, so [`ctx_v`] and [`ctx_vb`]
/// are the contexts themselves there.
pub(crate) proof fn lemma_verb_no_vlb(p: Program<u8>, k: int)
    requires
        super::btutf::cv_okw(p),
        0 <= k < p.insts@.len(),
        p.insts@[k] is Verb,
    ensures
        crate::vm::spec_vlb::no_vlb(p),
        crate::vm::spec_vlb::no_vlb(nonutf(p)),
{
    super::btutf::lemma_okw_groups(p);
}

/// `btutf_ctx::lemma_ca_fail` over [`ctx_v`].
pub(crate) proof fn lemma_cv_fail(q: Program<u8>, pc: int, stack: Seq<ChoiceC>)
    requires
        ctx_v(q, pc, stack),
        0 <= pc < q.insts@.len(),
    ensures
        ctx_vb(q, stack),
{
    if crate::vm::spec_vlb::no_vlb(q) {
        super::btutf_ctx::lemma_ca_fail(q, pc, stack);
    }
}

/// `btutf_ctx::lemma_ca_go` over [`ctx_v`].
pub(crate) proof fn lemma_cv_go(q: Program<u8>, stack: Seq<ChoiceC>, pc: int, t: int)
    requires
        ctx_v(q, pc, stack),
        super::btutf_ctx::keeps(q, pc, t),
    ensures
        ctx_v(q, t, stack),
{
    if crate::vm::spec_vlb::no_vlb(q) {
        super::btutf_ctx::lemma_ca_go(q, stack, pc, t);
    }
}

/// `btutf_ctx::lemma_ca_push` over [`ctx_v`].
pub(crate) proof fn lemma_cv_push(q: Program<u8>, stack: Seq<ChoiceC>, pc: int, ch: ChoiceC, t: int)
    requires
        ctx_v(q, pc, stack),
        super::btutf_ctx::keeps(q, pc, t),
        ch is At || ch is Rep && snap(ch).pc == pc,
        snap(ch).pc == pc || super::btutf_ctx::keeps(q, pc, snap(ch).pc),
    ensures
        ctx_v(q, t, stack.push(ch)),
{
    if crate::vm::spec_vlb::no_vlb(q) {
        super::btutf_ctx::lemma_ca_push(q, stack, pc, ch, t);
    }
}

/// `btutf_ctx::lemma_ca_pop` over [`ctx_vb`].
pub(crate) proof fn lemma_cv_pop(q: Program<u8>, stack: Seq<ChoiceC>)
    requires
        ctx_vb(q, stack),
        stack.len() > 0,
    ensures
        ctx_vb(q, stack.drop_last()),
        ctx_v(q, snap(stack.last()).pc, stack.drop_last()),
{
    if crate::vm::spec_vlb::no_vlb(q) {
        super::btutf_ctx::lemma_ca_pop(q, stack);
    }
}

/// `btutf_ctx::lemma_ca_rep` over [`ctx_v`].
pub(crate) proof fn lemma_cv_rep(q: Program<u8>, stack: Seq<ChoiceC>, c: Config, rn: crate::vm::spec::RepNext)
    requires
        ctx_v(q, c.pc, stack),
        crate::vm::spec::rep_at(q, rn, c.pc),
    ensures
        rn matches crate::vm::spec::RepNext::Go(_, ch) ==> ctx_v(q, c.pc + 2, crate::vm::spec::push_lift(stack, ch, c)),
{
    if crate::vm::spec_vlb::no_vlb(q) {
        super::btutf_ctx::lemma_ca_rep(q, stack, c, rn);
    }
}

/// `btutf_ctx::lemma_ca_look_past` over [`ctx_v`].
pub(crate) proof fn lemma_cv_look_past(q: Program<u8>, stack: Seq<ChoiceC>, pc: int)
    requires
        ctx_v(q, pc, stack),
        crate::vm::spec::look_g_at(q, pc),
    ensures
        ctx_v(q, q.insts@[pc]->end as int + 1, stack),
{
    if crate::vm::spec_vlb::no_vlb(q) {
        super::btutf_ctx::lemma_ca_look_past(q, stack, pc);
    }
}

/// `btutf_ctx::lemma_ca_cond_past` over [`ctx_v`].
pub(crate) proof fn lemma_cv_cond_past(q: Program<u8>, stack: Seq<ChoiceC>, pc: int, h: bool)
    requires
        ctx_v(q, pc, stack),
        crate::vm::spec::look_c_at(q, pc),
    ensures
        ctx_v(q, crate::vm::spec::cond_target(q, pc, h), stack),
{
    if crate::vm::spec_vlb::no_vlb(q) {
        super::btutf_ctx::lemma_ca_cond_past(q, stack, pc, h);
    }
}

/// Off a `LookEnd` and a `spec_vlb::look_v_at` lookbehind's `LookStart`,
/// in a program with no `spec_napl::look_n_at` lookaround and no
/// scan_substring, over a stack with no closed marker: where the group's
/// step is `Stuck`, so are a non-atomic lookaround's, a variable-length
/// lookbehind's and a scan_substring's (`btutf::lemma_cv_stuck` for a
/// program that may have variable-length lookbehinds elsewhere).
pub(crate) proof fn lemma_cv_stuck_w(prog: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    requires
        crate::vm::spec_napl::no_look_n(prog),
        crate::vm::spec_scs::no_scs(prog),
        crate::vm::spec_napl::no_closed(stack),
        0 <= c.pc < prog.insts@.len(),
        !(prog.insts@[c.pc] is LookEnd),
        !crate::vm::spec_vlb::look_v_at(prog, c.pc),
    ensures
        crate::vm::spec::group_step(prog, v, c, stack) is Stuck ==> crate::vm::spec_napl::napl_step(prog, v, c, stack) is Stuck
            && crate::vm::spec_vlb::vlb_step(prog, v, c, stack) is Stuck && crate::vm::spec_scs::scs_step(
            prog,
            v,
            c,
            stack,
        ) is Stuck,
{
    if crate::vm::spec::group_step(prog, v, c, stack) is Stuck {
        lemma_napl_stuck_n(prog, v, c, stack);
    }
    reveal(crate::vm::spec_vlb::vlb_step);
    crate::vm::spec_scs::lemma_scs_stuck(prog, v, c, stack);
}

/// A group's step pushes no closed marker (`btutf::lemma_grp_ctx_cv`'s
/// closed-marker half, which asks no context): it pushes an atomic
/// group's or a lookaround's mark, or keeps or cuts the stack.
pub(crate) proof fn lemma_grp_closed(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    requires
        !q.utf,
        0 <= c.pc < q.insts@.len(),
        crate::vm::spec_napl::no_closed(stack),
    ensures
        crate::vm::spec::group_step(q, v, c, stack) matches GroupNext::Go(n, st) ==> crate::vm::spec_napl::no_closed(st),
        crate::vm::spec::group_step(q, v, c, stack) matches GroupNext::Back(st) ==> crate::vm::spec_napl::no_closed(st),
{
    crate::vm::spec_napl::lemma_no_closed(stack);
    match q.insts@[c.pc] {
        Inst::AtomicStart => {
            assert(!crate::vm::spec_napl::is_closed(ChoiceC::Mark(c, crate::vm::spec::MarkKind::Atomic)));
        },
        Inst::AtomicEnd => {
            crate::vm::spec::lemma_top_mark(stack, false);
        },
        Inst::LookStart { .. } => {
            assert(!crate::vm::spec_napl::is_closed(ChoiceC::Mark(c, crate::vm::spec::MarkKind::Look)));
        },
        Inst::LookEnd => {
            crate::vm::spec::lemma_top_mark(stack, true);
        },
        _ => {},
    }
}

/// What a variable-length lookbehind's step reads (BT-vlb-u), from `c`
/// over `stack` with `fuel` past the step's one unit, as `vm_run_cv`
/// takes it (`spec_vlb::vlb_cost`, one and `spec_vlb::vlb_extra` more):
/// at its `LookStart`, its window (`spec_vlbu::vlb_window`); and the
/// reads of where it goes. Where the step is `Stuck` (no such
/// lookbehind), none. Opaque, so that the proofs that unfold
/// `btutf::reads_grp` do not carry `spec_vlb::vlb_step` ([`lemma_reads_vlb`]
/// states it).
#[verifier::opaque]
pub(crate) open spec fn reads_vlb(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat) -> bool
    decreases fuel, 2nat,
{
    let extra = crate::vm::spec_vlb::vlb_extra(q, c, stack);
    &&& crate::vm::spec_vlb::look_v_at(q, c.pc) ==> crate::vm::spec_vlbu::vlb_window(q, v, c)
    &&& fuel >= extra ==> match crate::vm::spec_vlb::vlb_step(q, v, c, stack) {
        GroupNext::Go(n, st) => reads_ascii(q, v, n, st, (fuel - extra) as nat),
        GroupNext::Back(st) => reads_back(q, v, st, (fuel - extra) as nat),
        GroupNext::Stuck => true,
    }
}

/// [`reads_vlb`], unfolded once.
pub(crate) proof fn lemma_reads_vlb(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    ensures
        reads_vlb(q, v, c, stack, fuel) == ({
            let extra = crate::vm::spec_vlb::vlb_extra(q, c, stack);
            &&& crate::vm::spec_vlb::look_v_at(q, c.pc) ==> crate::vm::spec_vlbu::vlb_window(q, v, c)
            &&& fuel >= extra ==> match crate::vm::spec_vlb::vlb_step(q, v, c, stack) {
                GroupNext::Go(n, st) => reads_ascii(q, v, n, st, (fuel - extra) as nat),
                GroupNext::Back(st) => reads_back(q, v, st, (fuel - extra) as nat),
                GroupNext::Stuck => true,
            }
        }),
{
    reveal_with_fuel(reads_vlb, 1);
}

/// [`reads_vlb`] holds where no variable-length lookbehind steps (what
/// the code's group templates, which take none, keep).
pub(crate) proof fn lemma_reads_vlb_stuck(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        !crate::vm::spec_vlb::look_v_at(q, c.pc),
        crate::vm::spec_vlb::vlb_step(q, v, c, stack) is Stuck,
    ensures
        reads_vlb(q, v, c, stack, fuel),
{
    reveal_with_fuel(reads_vlb, 1);
}

/// A program of `btutfg::anchors_okg` has no retry choice point, in
/// either mode: its `LookStart`s are one-step lookarounds and groups,
/// none of which is a `spec_vlb::look_v_at` lookbehind
/// (`spec_vlb::lemma_look_v_apart`).
pub(crate) proof fn lemma_okg_no_retry(p: Program<u8>, x: Config)
    requires
        super::btutfg::anchors_okg(p),
    ensures
        !crate::vm::spec_vlb::retry_x(p, x),
        !crate::vm::spec_vlb::retry_x(nonutf(p), x),
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    if x.pc < -1 {
        let k = -2 - x.pc;
        if crate::vm::spec_vlb::look_v_at(p, k) {
            crate::vm::spec_vlb::lemma_look_v_apart(p, k);
            assert(super::btutf::look1_utf_at(p, k) || crate::vm::spec::look_g_at(p, k));
        }
        if crate::vm::spec_vlb::look_v_at(q, k) {
            crate::vm::spec_vlb::lemma_look_v_apart(q, k);
            assert(p.insts@[k] is LookStart);
            super::btutfg::lemma_look_g_same(p, k);
            assert(crate::vm::spec::look1_at(q, k) == crate::vm::spec::look1_at(p, k));
            assert(super::btutf::look1_utf_at(p, k) || crate::vm::spec::look_g_at(p, k));
        }
    }
}

/// A program of `btutfg::anchors_okg` has no `spec_vlb::look_v_at`
/// lookbehind (`spec_vlb::no_vlb`): its variable-length lookbehind's step
/// is `Stuck` everywhere, no choice point is a retry, and [`reads_vlb`]
/// holds (the plain route's programs, `btcut`'s).
pub(crate) proof fn lemma_okg_no_vlb(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        super::btutfg::anchors_okg(q),
    ensures
        crate::vm::spec_vlb::no_vlb(q),
        forall|ch: ChoiceC| !#[trigger] crate::vm::spec_vlb::is_retry(q, ch),
        !crate::vm::spec_vlb::look_v_at(q, c.pc),
        0 <= c.pc < q.insts@.len() ==> crate::vm::spec_vlb::vlb_step(q, v, c, stack) is Stuck,
        0 <= c.pc < q.insts@.len() ==> reads_vlb(q, v, c, stack, fuel),
{
    assert forall|k: int| 0 <= k < q.insts@.len() implies !#[trigger] crate::vm::spec_vlb::look_v_at(q, k) by {
        if crate::vm::spec_vlb::look_v_at(q, k) {
            crate::vm::spec_vlb::lemma_look_v_apart(q, k);
            assert(q.insts@[k] is LookStart);
            assert(super::btutf::look1_utf_at(q, k) || crate::vm::spec::look_g_at(q, k));
        }
    }
    if 0 <= c.pc < q.insts@.len() {
        crate::vm::spec_vlb::lemma_no_vlb(q, v, c, stack);
        lemma_reads_vlb_stuck(q, v, c, stack, fuel);
    } else {
        assert forall|ch: ChoiceC| !#[trigger] crate::vm::spec_vlb::is_retry(q, ch) by {
            if let ChoiceC::Rep(x, _) = ch {
                if crate::vm::spec_vlb::retry_x(q, x) {
                    assert(crate::vm::spec_vlb::look_v_at(q, -2 - x.pc));
                }
            }
        }
    }
}

/// `spec_napl::napl_step` is `Stuck` where the group's step is, in a
/// program with no `spec_napl::look_n_at` lookaround (`spec_napl::no_look_n`,
/// which a program with a variable-length lookbehind may be, unlike
/// `spec_napl::no_napl`) over a stack with no closed marker:
/// `spec_napl::lemma_napl_stuck`'s proof, which reads only that half.
pub(crate) proof fn lemma_napl_stuck_n(prog: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    requires
        crate::vm::spec_napl::no_look_n(prog),
        crate::vm::spec_napl::no_closed(stack),
        0 <= c.pc < prog.insts@.len(),
        crate::vm::spec::group_step(prog, v, c, stack) is Stuck,
    ensures
        crate::vm::spec_napl::napl_step(prog, v, c, stack) is Stuck,
{
    reveal(crate::vm::spec_napl::napl_step);
    assert(!crate::vm::spec_napl::look_n_at(prog, c.pc));
    match prog.insts@[c.pc] {
        Inst::AtomicEnd => {
            crate::vm::spec_napl::lemma_top_open_none(stack, false);
        },
        Inst::LookEnd => {
            crate::vm::spec_napl::lemma_top_open_none(stack, true);
            let t = crate::vm::spec_napl::top_open(stack, true);
            crate::vm::spec::lemma_top_mark(stack, true);
            if 0 <= t < stack.len() {
                if let ChoiceC::Mark(m, _) = stack[t] {
                    if crate::vm::spec_napl::look_n_at(prog, m.pc) {
                        assert(!crate::vm::spec_napl::look_n_at(prog, m.pc));
                    }
                }
            }
        },
        _ => {},
    }
}

/// `spec_vlb::walked_c` counts the same choice points in both modes of a
/// `spec_vlbu::vlbu_prog` program: a retry is one in both or in neither.
proof fn lemma_walked_same(p: Program<u8>, stack: Seq<ChoiceC>, i: int)
    requires
        crate::vm::spec_vlbu::vlbu_prog(p),
    ensures
        crate::vm::spec_vlb::walked_c(p, stack, i) == crate::vm::spec_vlb::walked_c(nonutf(p), stack, i),
    decreases stack.len(),
{
    if !(stack.len() <= i + 1 || stack.len() == 0) {
        lemma_walked_same(p, stack.drop_last(), i);
        if let ChoiceC::Rep(x, _) = stack.last() {
            crate::vm::spec_vlbu::lemma_vlbu_prog(p, -2 - x.pc);
        }
    }
}

/// A retry choice point is one in both modes of a
/// `spec_vlbu::vlbu_prog` program.
pub(crate) proof fn lemma_retry_x_same(p: Program<u8>, x: Config)
    requires
        crate::vm::spec_vlbu::vlbu_prog(p),
    ensures
        crate::vm::spec_vlb::retry_x(p, x) == crate::vm::spec_vlb::retry_x(nonutf(p), x),
{
    crate::vm::spec_vlbu::lemma_vlbu_prog(p, -2 - x.pc);
}

/// A variable-length lookbehind's step, its cost and what it adds to the
/// fuel are the same in both modes of a `spec_vlbu::vlbu_prog` program
/// where its `LookStart` reads its window below 0x80.
pub(crate) proof fn lemma_vlb_same(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    requires
        crate::vm::spec_vlbu::vlbu_prog(p),
        0 <= v.floor,
        crate::vm::spec_vlb::look_v_at(nonutf(p), c.pc) ==> crate::vm::spec_vlbu::vlb_window(nonutf(p), v, c),
    ensures
        crate::vm::spec_vlb::vlb_step(p, v, c, stack) == crate::vm::spec_vlb::vlb_step(nonutf(p), v, c, stack),
        crate::vm::spec_vlb::vlb_extra(p, c, stack) == crate::vm::spec_vlb::vlb_extra(nonutf(p), c, stack),
        crate::vm::spec_vlb::vlb_cost(p, c, stack) == crate::vm::spec_vlb::vlb_cost(nonutf(p), c, stack),
        crate::vm::spec_vlb::look_v_at(p, c.pc) == crate::vm::spec_vlb::look_v_at(nonutf(p), c.pc),
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    crate::vm::spec_vlbu::lemma_vlbu_prog(p, c.pc);
    crate::vm::spec_vlbu::lemma_vlb_step_window(p, v, c, stack);
    reveal(crate::vm::spec_vlb::vlb_extra);
    let i = crate::vm::spec::top_mark(stack, true);
    if 0 <= i < stack.len() {
        if let ChoiceC::Mark(m, _) = stack[i] {
            crate::vm::spec_vlbu::lemma_vlbu_prog(p, m.pc);
            lemma_walked_same(p, stack, i);
        }
    }
}

/// Where a variable-length lookbehind's step (of a program outside UTF
/// mode) at anything but its `LookStart` goes, at a `LookEnd` that ends
/// it: on past it at the position, or backtracking, over a prefix of the
/// stack.
pub(crate) proof fn lemma_vlb_end_prefix(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    requires
        0 <= c.pc < q.insts@.len(),
        !crate::vm::spec_vlb::look_v_at(q, c.pc),
    ensures
        crate::vm::spec_vlb::vlb_step(q, v, c, stack) matches GroupNext::Go(n, st) ==> n == moved(c, c.pc + 1, c.pos)
            && st.len() <= stack.len() && st =~= stack.subrange(0, st.len() as int),
        crate::vm::spec_vlb::vlb_step(q, v, c, stack) matches GroupNext::Back(st) ==> st.len() <= stack.len() && st
            =~= stack.subrange(0, st.len() as int),
{
    reveal(crate::vm::spec_vlb::vlb_step);
    crate::vm::spec::lemma_top_mark(stack, true);
    let i = crate::vm::spec::top_mark(stack, true);
    if q.insts@[c.pc] is LookEnd && 0 <= i < stack.len() {
        assert(stack =~= stack.subrange(0, stack.len() as int));
    }
}

/// A prefix of a stack keeps its places, frames and closed markers.
proof fn lemma_prefix_ok(p: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, st: Seq<ChoiceC>)
    requires
        st.len() <= stack.len(),
        st =~= stack.subrange(0, st.len() as int),
        forall|i: int|
            0 <= i < stack.len() ==> snap(#[trigger] stack[i]).pos >= v.floor && (stack[i] matches ChoiceC::Rep(x, aux) ==> (
            greedy_at(p, x.pc) ==> aux >= v.floor)),
        frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_napl::no_closed(stack),
    ensures
        forall|i: int|
            0 <= i < st.len() ==> snap(#[trigger] st[i]).pos >= v.floor && (st[i] matches ChoiceC::Rep(x, aux) ==> (greedy_at(
                p,
                x.pc,
            ) ==> aux >= v.floor)),
        frames_ok(nonutf(p), v.s, st),
        crate::vm::spec_napl::no_closed(st),
{
    assert forall|i: int| 0 <= i < st.len() implies #[trigger] st[i] == stack[i] by {}
    assert forall|i: int| 0 <= i < st.len() implies frame_ok(nonutf(p), v.s, #[trigger] st[i]) by {
        assert(st[i] == stack[i]);
    }
    assert forall|i: int| 0 <= i < st.len() implies !#[trigger] crate::vm::spec_napl::is_closed(st[i]) by {
        assert(st[i] == stack[i]);
    }
}

/// The read-set bridge's arm for a variable-length lookbehind's step
/// (BT-vlb-u), `vm_run_cv`'s fall-through past the group's, the
/// condition's and the non-atomic lookaround's steps: the step and its
/// cost are the same in both modes ([`lemma_vlb_same`]), its window read
/// below 0x80; where it goes, the places stay at or past the floor, the
/// frames [`frame_ok`] (a retry's `spec_vlbu::retry_ok`,
/// `spec_vlbu::lemma_vlb_push_ok`) and the stack free of closed markers,
/// so the runs on are the same (`btutf::lemma_run_view_cv`,
/// `btutf::lemma_back_view_cv`). No context is asked of where it goes: a
/// program with such a lookbehind has none to carry ([`ctx_v`]).
pub(crate) proof fn lemma_vlb_view_cv(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, f: nat)
    requires
        super::btutf::cv_okv(p),
        crate::vm::spec_vlbu::vlbu_prog(p),
        0 <= v.floor,
        0 <= c.pc < p.insts@.len(),
        places_ge(p, c, stack, v.floor),
        frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_napl::no_closed(stack),
        reads_vlb(nonutf(p), v, c, stack, f),
    ensures
        crate::vm::spec_vlb::vlb_step(p, v, c, stack) == crate::vm::spec_vlb::vlb_step(nonutf(p), v, c, stack),
        crate::vm::spec_vlb::vlb_cost(p, c, stack) == crate::vm::spec_vlb::vlb_cost(nonutf(p), c, stack),
        ({
            let extra = crate::vm::spec_vlb::vlb_extra(nonutf(p), c, stack);
            f >= extra ==> match crate::vm::spec_vlb::vlb_step(nonutf(p), v, c, stack) {
                GroupNext::Go(n, st) => vm_run_cv(nonutf(p), v, n, st, (f - extra) as nat) == vm_run_cv(
                    p,
                    v,
                    n,
                    st,
                    (f - extra) as nat,
                ),
                GroupNext::Back(st) => vm_back_cv(nonutf(p), v, st, (f - extra) as nat) == vm_back_cv(
                    p,
                    v,
                    st,
                    (f - extra) as nat,
                ),
                GroupNext::Stuck => true,
            }
        }),
    decreases f, 2nat,
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    lemma_reads_vlb(q, v, c, stack, f);
    let extra = crate::vm::spec_vlb::vlb_extra(q, c, stack);
    // The window is read whatever the fuel, so the step is the same.
    lemma_vlb_same(p, v, c, stack);
    if f < extra {
        return;
    }
    let g = (f - extra) as nat;
    if crate::vm::spec_vlb::look_v_at(q, c.pc) {
        // A program with a variable-length lookbehind: the contexts are
        // not asked for ([`ctx_v`]).
        assert(!crate::vm::spec_vlb::no_vlb(q));
        assert(crate::vm::spec_vlbu::vlb_window(q, v, c));
        crate::vm::spec_vlbu::lemma_vlb_push_ok(q, v, c, stack);
        let max = crate::vm::spec_vlb::behind_max(q, c.pc);
        let min = crate::vm::spec_vlb::behind_min(q, c.pc);
        let chars = crate::vm::spec_vlb::vlb_chars(v, c, max);
        let start = c.pos - chars;
        let mk = stack.push(ChoiceC::Mark(c, crate::vm::spec::MarkKind::Look));
        match crate::vm::spec_vlb::vlb_step(q, v, c, stack) {
            GroupNext::Go(n, st) => {
                if st == stack {
                    super::btutf::lemma_run_view_cv(p, v, n, st, g);
                } else {
                    let top = ChoiceC::Mark(c, crate::vm::spec::MarkKind::Look);
                    assert(frame_ok(q, v.s, top));
                    assert(!crate::vm::spec_napl::is_closed(top));
                    super::btutf::lemma_frames_push(q, v.s, stack, top);
                    if st != mk {
                        let r = crate::vm::spec_vlb::retry_c(c, start, chars - min);
                        let x = moved(c, -2 - c.pc, start);
                        assert(r == ChoiceC::Rep(x, chars - min));
                        assert(crate::vm::spec_vlb::retry_x(q, x));
                        assert(!greedy_at(p, x.pc));
                        assert(!greedy_at(q, x.pc));
                        assert(frame_ok(q, v.s, r));
                        super::btutf::lemma_frames_push(q, v.s, mk, r);
                        assert(!crate::vm::spec_napl::is_closed(r));
                    }
                    assert forall|i: int| 0 <= i < st.len() implies !#[trigger] crate::vm::spec_napl::is_closed(st[i]) by {
                        if i < stack.len() {
                            assert(st[i] == stack[i]);
                        }
                    }
                    assert forall|i: int|
                        0 <= i < st.len() implies snap(#[trigger] st[i]).pos >= v.floor && (st[i] matches ChoiceC::Rep(
                        x,
                        aux,
                    ) ==> (greedy_at(p, x.pc) ==> aux >= v.floor)) by {
                        if i < stack.len() {
                            assert(st[i] == stack[i]);
                        }
                    }
                    assert(places_ge(p, n, st, v.floor));
                    super::btutf::lemma_run_view_cv(p, v, n, st, g);
                }
            },
            GroupNext::Back(st) => {
                assert(st == stack);
                super::btutf::lemma_back_view_cv(p, v, st, g);
            },
            GroupNext::Stuck => {},
        }
    } else {
        // With no variable-length lookbehind the step is `Stuck`; with
        // one, the contexts are not asked for ([`ctx_v`]).
        if crate::vm::spec_vlb::no_vlb(q) {
            crate::vm::spec_vlb::lemma_no_vlb(q, v, c, stack);
        }
        lemma_vlb_end_prefix(q, v, c, stack);
        match crate::vm::spec_vlb::vlb_step(q, v, c, stack) {
            GroupNext::Go(n, st) => {
                lemma_prefix_ok(p, v, stack, st);
                assert(places_ge(p, n, st, v.floor));
                super::btutf::lemma_run_view_cv(p, v, n, st, g);
            },
            GroupNext::Back(st) => {
                lemma_prefix_ok(p, v, stack, st);
                super::btutf::lemma_back_view_cv(p, v, st, g);
            },
            GroupNext::Stuck => {},
        }
    }
}

/// The read-set bridge's arm for a variable-length lookbehind's retry
/// (BT-vlb-u), `vm_back_cv`'s: a retry in both modes
/// ([`lemma_retry_x_same`]), whose step is the same in both
/// (`spec_vlbu::lemma_retry_step_same`, from its frame's
/// `spec_vlbu::retry_ok`); where it goes on, into the body a unit on,
/// the next retry is `retry_ok` too (`spec_vlbu::lemma_retry_push_ok`).
/// No context is asked of where it goes ([`ctx_v`]).
pub(crate) proof fn lemma_retry_view_cv(p: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, fuel: nat)
    requires
        super::btutf::cv_okv(p),
        crate::vm::spec_vlbu::vlbu_prog(p),
        0 <= v.floor,
        fuel > 0,
        stack.len() > 0,
        stack.last() matches ChoiceC::Rep(x, _) && crate::vm::spec_vlb::retry_x(nonutf(p), x),
        forall|i: int|
            0 <= i < stack.len() ==> snap(#[trigger] stack[i]).pos >= v.floor && (stack[i] matches ChoiceC::Rep(x, aux) ==> (
            greedy_at(p, x.pc) ==> aux >= v.floor)),
        frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_napl::no_closed(stack),
        reads_back(nonutf(p), v, stack, fuel),
    ensures
        vm_back_cv(nonutf(p), v, stack, fuel) == vm_back_cv(p, v, stack, fuel),
    decreases fuel, 0nat,
{
    reveal_with_fuel(vm_back_cv, 1);
    let q = nonutf(p);
    let rest = stack.drop_last();
    let top = stack.last();
    let x = top->Rep_0;
    let aux = top->Rep_1;
    super::btutf::lemma_reads_back(q, v, stack, fuel);
    lemma_retry_x_same(p, x);
    // A retry's lookbehind: the contexts are not asked for ([`ctx_v`]).
    assert(crate::vm::spec_vlb::look_v_at(q, -2 - x.pc));
    assert(!crate::vm::spec_vlb::no_vlb(q));
    assert(frame_ok(q, v.s, stack[stack.len() - 1]));
    assert(crate::vm::spec_vlbu::retry_ok(v.s, x.pos, aux as int));
    assert(snap(top).pos >= v.floor);
    crate::vm::spec_vlbu::lemma_retry_step_same(p, v, x, aux, rest);
    crate::vm::spec_vlbu::lemma_retry_push_ok(q, v, x, aux, rest);
    lemma_prefix_ok(p, v, stack, rest);
    match crate::vm::spec_vlb::retry_step(q, v, x, aux, rest) {
        GroupNext::Go(n, st) => {
            if st != rest {
                let y = moved(x, x.pc, x.pos + 1);
                let r = ChoiceC::Rep(y, aux - 1);
                assert(crate::vm::spec_vlb::retry_x(q, y));
                assert(!greedy_at(p, y.pc) && !greedy_at(q, y.pc));
                assert(frame_ok(q, v.s, r));
                super::btutf::lemma_frames_push(q, v.s, rest, r);
                assert(!crate::vm::spec_napl::is_closed(r));
                assert forall|i: int| 0 <= i < st.len() implies !#[trigger] crate::vm::spec_napl::is_closed(st[i]) by {
                    if i < rest.len() {
                        assert(st[i] == rest[i]);
                    }
                }
                assert forall|i: int|
                    0 <= i < st.len() implies snap(#[trigger] st[i]).pos >= v.floor && (st[i] matches ChoiceC::Rep(
                    z,
                    a,
                ) ==> (greedy_at(p, z.pc) ==> a >= v.floor)) by {
                    if i < rest.len() {
                        assert(st[i] == rest[i]);
                    }
                }
            }
            assert(places_ge(p, n, st, v.floor));
            super::btutf::lemma_run_view_cv(p, v, n, st, (fuel - 1) as nat);
        },
        GroupNext::Back(st) => {
            super::btutf::lemma_back_view_cv(p, v, st, (fuel - 1) as nat);
        },
        GroupNext::Stuck => {},
    }
}

} // verus!
