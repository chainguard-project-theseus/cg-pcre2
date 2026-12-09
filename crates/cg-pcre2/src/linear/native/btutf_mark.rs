//! VS-mark-U (#2393, part a of the UTF twin's Verb family): the read-set
//! bridge over the run with marks, `spec::vm_run_cm`.
//!
//! `btutf::lemma_run_view_cv` says that a UTF program whose `nonutf`
//! twin's run with verbs reads only units below 0x80 runs as the twin.
//! Its runs are `spec::vm_run_cv`'s, which take no mark-setting verb
//! (`spec::verb_kind_m`) and no `(*SKIP:NAME)` (`spec::skip_named`). This
//! module says the same of `spec::vm_run_cm` (VS-mark-b), answer and
//! marks, for a program with no lookaround ([`cm_ok`]): the mark-setting
//! verbs and `(*SKIP:NAME)` read no unit, and what they set, push and
//! search (`spec::mark_set`, `spec::last_set`, `spec::skip_next`,
//! `spec::verb_boundary`) reads the instructions and the stack only, the
//! same in either mode.
//!
//! [`reads_ascii_cm`], [`reads_back_cm`] and [`reads_rep_cm`] are
//! `btutf::reads_ascii`'s reads along `vm_run_cm`'s paths; an instruction
//! the bridge does not take reads `false`. The cuts are the run with
//! marks' own (`spec::verb_boundary`): the code's static boundaries are
//! `spec_csm`'s to relate to them, outside UTF mode
//! (`spec_csm::lemma_run_csm_cm`), so the read set needs no guard on
//! them. Spec and proof only; nothing here is a seam.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btsim::{nl_unit, nonutf, reads_nl};
#[cfg(verus_keep_ghost)]
use super::btutf::{
    anchor_reads, back_reads, frame_ok, frames_ok, greedy_at, item_reads_n, places_ge,
    rep_frame_ok, rep_ge, rep_reads, rlit_free, wb_reads,
};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::RepeatMode;
use crate::vm::prog::{Inst, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, ChoiceC, Config, GroupNext, RepNext, SkipFound, SkipNext, anchor_spec,
    boundary_spec, call_cost, count_next_c, count_stack, group_step, inert_c, inert_ch, last_set,
    lift, local_item, local_item_spec, mark_set, match_ok, moved, nlw_next, push_lift, rep_back,
    rep_start, ret_config, ret_cost, ret_step, skip_named, skip_next, skip_search, snap,
    state_inst, state_step, state_view, ucp_boundary_spec, verb_boundary, verb_kind_m, vm_back_cm,
    vm_rep_cm, vm_run_cm, wany_spec,
};

verus! {

// ---- The programs and the read set ----

/// The UTF programs the bridge over the run with marks takes: no
/// lookaround of any kind, so that no step reads the mode but an item's,
/// an anchor's or a boundary's (`btutf`'s step lemmas), and so that no
/// condition, non-atomic lookaround or scan_substring steps
/// ([`lemma_cm_kinds`]). The instructions the read set does not take are
/// left to it ([`reads_ascii_cm`] is `false` at them).
pub(crate) open spec fn cm_ok<U>(p: Program<U>) -> bool {
    forall|k: int| 0 <= k < p.insts@.len() ==> !(#[trigger] p.insts@[k] is LookStart)
}

/// Every read of the run with marks of `q` (a program outside UTF mode)
/// from `c` over `stack` for `fuel` steps that UTF mode could decide
/// otherwise is below 0x80: `btutf::reads_ascii`'s reads, along
/// `spec::vm_run_cm`'s paths (the last mark decides none, so it is not
/// an argument). A mark-setting verb and a `(*SKIP:NAME)` read no unit:
/// the reads of where they go, their choice point pushed with the mark
/// set. An atomic group's start or end reads none: the reads of where
/// its step goes. A call and a called group's end read none
/// (BT-verbs-mur, #2463): the reads of where they go, as `vm_run_cm`
/// steps them ([`reads_call_cm`], [`reads_end_cm`]). Any instruction the
/// bridge does not take (a lookaround's, a backreference, a condition, a
/// script run's check, `\X`, `\R`, a `\X` or `\R` repeat, an `(*ACCEPT)`)
/// reads `false`.
#[verifier::opaque]
pub(crate) open spec fn reads_ascii_cm(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat) -> bool
    decreases fuel, 0nat,
{
    if fuel == 0 || !(0 <= c.pc < q.insts@.len()) {
        true
    } else {
        let f = (fuel - 1) as nat;
        let inst = q.insts@[c.pc];
        let pos = c.pos;
        match inst {
            Inst::Jump(t) => reads_ascii_cm(q, v, moved(c, t as int, pos), stack, f),
            Inst::Split { first, second } => reads_ascii_cm(
                q,
                v,
                moved(c, first as int, pos),
                stack.push(ChoiceC::At(moved(c, second as int, pos))),
                f,
            ),
            Inst::Fail => reads_back_cm(q, v, stack, f),
            Inst::Match => if match_ok(state_view(v, c), pos) {
                true
            } else {
                reads_back_cm(q, v, stack, f)
            },
            Inst::Assert(a) => (reads_nl(a) ==> nl_unit(q.newline) < 256) && anchor_reads(a, v.s, pos) && if anchor_spec(
                a,
                v.s,
                v.whole,
                v.true_end,
                v.notbol,
                v.noteol,
                v.start_offset,
                q.newline,
                q.utf,
                pos,
            ) {
                reads_ascii_cm(q, v, moved(c, c.pc + 1, pos), stack, f)
            } else {
                reads_back_cm(q, v, stack, f)
            },
            Inst::WordBoundary { negated } => wb_reads(v.s, v.floor, pos) && if boundary_spec(
                q.tables,
                v.s,
                v.floor,
                q.utf,
                pos,
                negated,
            ) {
                reads_ascii_cm(q, v, moved(c, c.pc + 1, pos), stack, f)
            } else {
                reads_back_cm(q, v, stack, f)
            },
            Inst::UcpWordBoundary { negated } => wb_reads(v.s, v.floor, pos) && if ucp_boundary_spec(
                v.s,
                v.floor,
                q.utf,
                pos,
                negated,
            ) {
                reads_ascii_cm(q, v, moved(c, c.pc + 1, pos), stack, f)
            } else {
                reads_back_cm(q, v, stack, f)
            },
            Inst::Repeat { .. } | Inst::NullCheck { .. } => match count_next_c(c, inst) {
                Some((t, x)) => reads_ascii_cm(q, v, moved(c, t, pos), count_stack(stack, x), f),
                None => true,
            },
            Inst::Callout(_) => reads_ascii_cm(q, v, moved(c, c.pc + 1, pos), stack, f),
            Inst::LiteralAlt { first, count } => match crate::vm::spec_lalt::lalt_spec(q.literals@, v.s, pos, first, count) {
                Some(e) => reads_ascii_cm(q, v, moved(c, c.pc + 1, e), stack, f),
                None => reads_back_cm(q, v, stack, f),
            },
            Inst::AnyWide { nl } => match wany_spec(q, v.s, pos, nl) {
                Some(e) => reads_ascii_cm(q, v, moved(c, c.pc + 1, e), stack, f),
                None => reads_back_cm(q, v, stack, f),
            },
            Inst::NlWide => match nlw_next(q, v, pos) {
                Some(e) => reads_ascii_cm(q, v, moved(c, c.pc + 1, e), stack, f),
                None => reads_back_cm(q, v, stack, f),
            },
            Inst::RepeatOne { min, max, mode } => !crate::vm::xrep::xg_rep(q, c.pc) && !crate::vm::nlrep::nl_rep(q, c.pc)
                && (rlit_free(q, c.pc) || rep_reads(q, v.s, c.pc, pos, min, max, mode)) && reads_rep_cm(
                q,
                v,
                c,
                rep_start(q, v.s, c.pc, pos, min, max, mode),
                stack,
                f,
            ),
            Inst::Verb { .. } => (verb_kind_m(q, c.pc) is Some || skip_named(q, c.pc) is Some) && reads_ascii_cm(
                q,
                v,
                moved(mark_set(q, c), c.pc + 1, pos),
                stack.push(ChoiceC::Verb(mark_set(q, c))),
                f,
            ),
            Inst::AtomicStart | Inst::AtomicEnd => match group_step(q, v, c, stack) {
                GroupNext::Go(n, st) => reads_ascii_cm(q, v, n, st, f),
                GroupNext::Back(st) => reads_back_cm(q, v, st, f),
                GroupNext::Stuck => true,
            },
            Inst::Recurse { .. } => reads_call_cm(q, v, c, stack, f),
            Inst::GroupEnd { .. } => reads_end_cm(q, v, c, stack, f),
            _ => if local_item(inst) {
                item_reads_n(q, v.s, pos, inst) && match local_item_spec(q, v.s, pos, inst) {
                    Some(e) => reads_ascii_cm(q, v, moved(c, c.pc + 1, e), stack, f),
                    None => reads_back_cm(q, v, stack, f),
                }
            } else if state_inst(inst) {
                match state_step(inst, c) {
                    Some(n) => reads_ascii_cm(q, v, n, stack, f),
                    None => true,
                }
            } else {
                false
            },
        }
    }
}

/// [`reads_ascii_cm`] for backtracking (`spec::vm_back_cm`): a place's
/// reads; a repeat's, as `btutf::reads_back`'s; an atomic group's mark
/// popped (no other mark); a verb's choice point as `vm_back_cm` steps
/// it: a marker or a `(*MARK)`'s passed over, a cutting verb's cut at its
/// boundary, a `(*SKIP:NAME)`'s search's step, an inert one's passed
/// over. A `(*SKIP:NAME)` whose search finds nothing reads the stack
/// below it, as the code passes over it, in a program whose
/// `(*SKIP:NAME)`s name one mark, where that answers as the stack made
/// inert (`spec_csn::lemma_inert_back`), beside recursion too
/// (BT-verbs-mur part 2, #2463). A recursion's mark is dropped, the
/// reads of the stack below it (BT-verbs-mur, #2463).
#[verifier::opaque]
pub(crate) open spec fn reads_back_cm(q: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, fuel: nat) -> bool
    decreases fuel, 1nat,
{
    if stack.len() == 0 {
        true
    } else {
        match stack.last() {
            ChoiceC::At(x) => reads_ascii_cm(q, v, x, stack.drop_last(), fuel),
            ChoiceC::Rep(x, aux) => if fuel == 0 {
                true
            } else {
                !crate::vm::xrep::xg_rep(q, x.pc) && !crate::vm::nlrep::nl_rep(q, x.pc) && back_reads(q, v.s, x.pc, x.pos)
                    && reads_rep_cm(q, v, x, rep_back(q, v.s, x.pc, x.pos, aux), stack.drop_last(), (fuel - 1) as nat)
            },
            ChoiceC::Mark(_, k) => k is Atomic && (fuel == 0 || reads_back_cm(q, v, stack.drop_last(), (fuel - 1) as nat)),
            ChoiceC::Verb(x) => if fuel == 0 {
                true
            } else {
                match verb_kind_m(q, x.pc) {
                    Some(k) => if k is Branch || k is GroupEnd || k is Mark {
                        reads_back_cm(q, v, stack.drop_last(), (fuel - 1) as nat)
                    } else {
                        let b = verb_boundary(q, stack.drop_last(), k is Then, x.pc, 0);
                        b < 0 || reads_back_cm(q, v, stack.subrange(0, b + 1), (fuel - 1) as nat)
                    },
                    None => match skip_named(q, x.pc) {
                        Some(n) => if skip_search(q, stack.drop_last(), n) is NotFound {
                            crate::vm::spec::one_skip_name(q) && reads_back_cm(
                                q,
                                v,
                                stack.drop_last(),
                                (fuel - 1) as nat,
                            )
                        } else {
                            match skip_next(q, stack.drop_last(), n) {
                                SkipNext::Back(st) => reads_back_cm(q, v, st, (fuel - 1) as nat),
                                _ => true,
                            }
                        },
                        None => crate::vm::spec::inert_at(q, x.pc) ==> reads_back_cm(
                            q,
                            v,
                            stack.drop_last(),
                            (fuel - 1) as nat,
                        ),
                    },
                }
            },
            ChoiceC::Rec(_) => fuel == 0 || reads_back_cm(q, v, stack.drop_last(), (fuel - 1) as nat),
        }
    }
}

/// [`reads_ascii_cm`]'s step at a call (`spec::vm_run_cm`'s `Recurse`
/// arm, BT-verbs-mur, #2463), `f` the fuel past the step's one unit: its
/// mark pushed, the reads of the group from the same place, for the
/// call's cost in fuel. A call reads no unit (`btutf_rec::reads_call`).
pub(crate) open spec fn reads_call_cm(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, f: nat) -> bool
    decreases f, 3nat,
{
    match q.insts@[c.pc] {
        Inst::Recurse { group, target, .. } => if f + 1 >= call_cost(c, group) {
            reads_ascii_cm(
                q,
                v,
                moved(c, target as int, c.pos),
                stack.push(ChoiceC::Rec(c)),
                (f + 1 - call_cost(c, group)) as nat,
            )
        } else {
            true
        },
        _ => true,
    }
}

/// [`reads_ascii_cm`]'s step at a called group's end (`spec::vm_run_cm`'s
/// `GroupEnd` arm, BT-verbs-mur), `f` the fuel past the step's one unit:
/// the reads of the return (`spec::ret_step`, which keeps the callee's
/// mark) with its mark pushed, for its cost in fuel, or of the way on past
/// the `GroupEnd`. A `GroupEnd` reads no unit (`btutf_rec::reads_end`).
pub(crate) open spec fn reads_end_cm(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, f: nat) -> bool
    decreases f, 3nat,
{
    match q.insts@[c.pc] {
        Inst::GroupEnd { group } => match ret_step(q, stack, group) {
            Some(Some((x, list))) => if f + 1 >= ret_cost(c, list) {
                reads_ascii_cm(q, v, ret_config(x, c, list), stack.push(ChoiceC::Rec(c)), (f + 1 - ret_cost(c, list)) as nat)
            } else {
                true
            },
            Some(None) => reads_ascii_cm(q, v, moved(c, c.pc + 1, c.pos), stack, f),
            None => true,
        },
        _ => true,
    }
}

/// [`reads_ascii_cm`] after a repeat answered `r` (`spec::vm_rep_cm`).
#[verifier::opaque]
pub(crate) open spec fn reads_rep_cm(q: Program<u8>, v: AttemptView<u8>, c: Config, r: RepNext, stack: Seq<ChoiceC>, fuel: nat) -> bool
    decreases fuel, 2nat,
{
    match r {
        RepNext::Go(e, ch) => reads_ascii_cm(q, v, moved(c, c.pc + 2, e), push_lift(stack, ch, c), fuel),
        RepNext::Fail => reads_back_cm(q, v, stack, fuel),
        RepNext::Stuck => true,
    }
}

// ---- What reads the instructions only ----

/// In a program of [`cm_ok`], and in `nonutf(p)`, no instruction is a
/// non-atomic lookaround's, a variable-length lookbehind's, a
/// scan_substring's or an assertion condition's.
pub(crate) proof fn lemma_cm_kinds(p: Program<u8>)
    requires
        cm_ok(p),
    ensures
        crate::vm::spec_napl::no_napl(p),
        crate::vm::spec_napl::no_napl(nonutf(p)),
        crate::vm::spec_scs::no_scs(p),
        crate::vm::spec_scs::no_scs(nonutf(p)),
        forall|k: int| #[trigger] crate::vm::spec::look_c_at(p, k) == crate::vm::spec::look_c_at(nonutf(p), k),
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    assert forall|k: int| 0 <= k < p.insts@.len() implies !crate::vm::spec_napl::look_n_at(p, k) && !crate::vm::spec_vlb::look_v_at(
        p,
        k,
    ) && !crate::vm::spec_napl::look_n_at(q, k) && !crate::vm::spec_vlb::look_v_at(q, k) && !crate::vm::spec_scs::scs_at(p, k)
        && !crate::vm::spec_scs::scs_at(q, k) by {
        assert(!(p.insts@[k] is LookStart));
        assert(q.insts@[k] == p.insts@[k]);
        reveal(crate::vm::spec_napl::look_n_at);
        reveal(crate::vm::spec_vlb::look_v_at);
        reveal(crate::vm::spec_scs::scs_at);
    }
    assert forall|k: int| #[trigger] crate::vm::spec::look_c_at(p, k) == crate::vm::spec::look_c_at(q, k) by {
        if 0 <= k < p.insts@.len() {
            assert(!(p.insts@[k] is LookStart));
            assert(q.insts@[k] == p.insts@[k]);
        }
    }
}

/// A `(*SKIP:NAME)`'s search reads the instructions and the names only,
/// the same in `p` and `q` with the same of both.
pub(crate) proof fn lemma_skip_search_insts(p: Program<u8>, q: Program<u8>, stack: Seq<ChoiceC>, name: u32)
    requires
        p.insts == q.insts,
        p.verb_names == q.verb_names,
    ensures
        skip_search(p, stack, name) == skip_search(q, stack, name),
    decreases stack.len(),
{
    if stack.len() > 0 {
        lemma_skip_search_insts(p, q, stack.drop_last(), name);
    }
}

/// Making a stack's `(*SKIP:NAME)` choice points inert reads the
/// instructions only.
pub(crate) proof fn lemma_inert_insts(p: Program<u8>, q: Program<u8>, stack: Seq<ChoiceC>)
    requires
        p.insts == q.insts,
    ensures
        inert_c(p, stack) == inert_c(q, stack),
{
    assert forall|i: int| 0 <= i < stack.len() implies inert_ch(p, #[trigger] stack[i]) == inert_ch(q, stack[i]) by {}
    assert(inert_c(p, stack) =~= inert_c(q, stack));
}

/// A `(*SKIP:NAME)`'s step ([`skip_next`]) is the same in `nonutf(p)` as
/// in `p`, for a program of [`cm_ok`]; where it goes on, it does over a
/// prefix of the stack or the stack made inert, which keep the places,
/// the frames and the closed markers.
pub(crate) proof fn lemma_skip_next_same(p: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, name: u32)
    requires
        cm_ok(p),
        stack_ge(p, stack, v.floor),
        frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_napl::no_closed(stack),
    ensures
        skip_next(nonutf(p), stack, name) == skip_next(p, stack, name),
        skip_next(p, stack, name) matches SkipNext::Back(st) ==> stack_ge(p, st, v.floor) && frames_ok(nonutf(p), v.s, st)
            && crate::vm::spec_napl::no_closed(st),
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    lemma_cm_kinds(p);
    lemma_skip_search_insts(p, q, stack, name);
    lemma_inert_insts(p, q, stack);
    match skip_search(p, stack, name) {
        SkipFound::Mark(at) => {
            crate::vm::spec::lemma_skip_search(p, stack, name);
            let y = snap(stack[at]);
            let sub = stack.subrange(0, at);
            super::btutf::lemma_vb_insts(p, q, sub, false, y.pc, 0);
            crate::vm::spec::lemma_verb_boundary(p, sub, false, y.pc, 0);
            let b = verb_boundary(p, sub, false, y.pc, 0);
            if b >= 0 {
                lemma_stack_prefix(p, v, stack, b + 1);
            }
        },
        SkipFound::NotFound => {
            let st = inert_c(p, stack);
            assert forall|i: int| 0 <= i < st.len() implies snap(#[trigger] st[i]).pos >= v.floor && (st[i] matches ChoiceC::Rep(
                x,
                aux,
            ) ==> (greedy_at(p, x.pc) ==> aux >= v.floor)) && frame_ok(q, v.s, st[i]) && !crate::vm::spec_napl::is_closed(
                st[i],
            ) by {
                assert(st[i] == inert_ch(p, stack[i]));
                assert(frame_ok(q, v.s, stack[i]));
                assert(!crate::vm::spec_napl::is_closed(stack[i]));
            }
        },
        SkipFound::Call => {},
    }
}

// ---- The places and frames ----

/// The places of the choice points of `stack` are at least `m` (with a
/// greedy repeat's floor): `btutf::places_ge` without the position.
pub(crate) open spec fn stack_ge<U>(p: Program<U>, stack: Seq<ChoiceC>, m: int) -> bool {
    forall|i: int|
        0 <= i < stack.len() ==> snap(#[trigger] stack[i]).pos >= m && (stack[i] matches ChoiceC::Rep(x, aux) ==> (greedy_at(
            p,
            x.pc,
        ) ==> aux >= m))
}

/// [`places_ge`] with a choice point pushed.
proof fn lemma_ge_push_m(p: Program<u8>, stack: Seq<ChoiceC>, ch: ChoiceC, n: Config, m: int)
    requires
        stack_ge(p, stack, m),
        n.pos >= m,
        snap(ch).pos >= m,
        ch matches ChoiceC::Rep(x, aux) ==> (greedy_at(p, x.pc) ==> aux >= m),
    ensures
        places_ge(p, n, stack.push(ch), m),
        stack_ge(p, stack.push(ch), m),
{
    let st = stack.push(ch);
    assert forall|i: int| 0 <= i < st.len() implies snap(#[trigger] st[i]).pos >= m && (st[i] matches ChoiceC::Rep(
        x,
        aux,
    ) ==> (greedy_at(p, x.pc) ==> aux >= m)) by {
        if i < stack.len() {
            assert(st[i] == stack[i]);
        }
    }
}

/// What the bridge asks of a stack holds of its prefixes.
proof fn lemma_stack_prefix(p: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, n: int)
    requires
        stack_ge(p, stack, v.floor),
        frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_napl::no_closed(stack),
        0 <= n <= stack.len(),
    ensures
        stack_ge(p, stack.subrange(0, n), v.floor),
        frames_ok(nonutf(p), v.s, stack.subrange(0, n)),
        crate::vm::spec_napl::no_closed(stack.subrange(0, n)),
{
    let sub = stack.subrange(0, n);
    assert forall|i: int| 0 <= i < sub.len() implies #[trigger] sub[i] == stack[i] by {}
    assert forall|i: int| 0 <= i < sub.len() implies frame_ok(nonutf(p), v.s, #[trigger] sub[i]) by {
        assert(sub[i] == stack[i]);
    }
    crate::vm::spec_napl::lemma_no_closed(stack);
}

// ---- The bridge ----

/// The bridge over a read set over the run with marks (VS-mark-U): the
/// run with marks of `nonutf(p)` whose reads are below 0x80
/// ([`reads_ascii_cm`]) is the run of `p` itself, answer and marks, for
/// a program of [`cm_ok`], on any subject, from a configuration whose
/// places are at or past the floor and whose greedy choice points are
/// `btutf::frame_ok`. Each step is `btutf::lemma_run_view_cv`'s, by the
/// same step lemmas; a mark-setting verb and a `(*SKIP:NAME)` set, push
/// and search the same in either mode, as they read the instructions and
/// the stack only.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_view_cm(p: Program<u8>, v: AttemptView<u8>, last: int, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        cm_ok(p),
        0 <= v.floor,
        places_ge(p, c, stack, v.floor),
        frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_napl::no_closed(stack),
        reads_ascii_cm(nonutf(p), v, c, stack, fuel),
    ensures
        vm_run_cm(nonutf(p), v, last, c, stack, fuel) == vm_run_cm(p, v, last, c, stack, fuel),
    decreases fuel, 0nat,
{
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(reads_ascii_cm, 1);
    let q = nonutf(p);
    if fuel == 0 || !(0 <= c.pc < p.insts@.len()) {
        return;
    }
    let f = (fuel - 1) as nat;
    let inst = p.insts@[c.pc];
    let pos = c.pos;
    let m = v.floor;
    assert(q.insts == p.insts);
    assert(q.insts@[c.pc] == inst);
    assert(!(inst is LookStart));
    assert(!crate::vm::spec::look1_at(p, c.pc) && !crate::vm::spec::look1_at(q, c.pc));
    match inst {
        Inst::Jump(t) => lemma_run_view_cm(p, v, last, moved(c, t as int, pos), stack, f),
        Inst::Callout(_) => lemma_run_view_cm(p, v, last, moved(c, c.pc + 1, pos), stack, f),
        Inst::Split { first, second } => {
            let ch = ChoiceC::At(moved(c, second as int, pos));
            super::btutf::lemma_frames_push(q, v.s, stack, ch);
            lemma_ge_push_m(p, stack, ch, moved(c, first as int, pos), m);
            crate::vm::spec_napl::lemma_no_closed(stack);
            assert(crate::vm::spec_napl::no_closed(stack.push(ch))) by {
                assert forall|i: int| 0 <= i < stack.push(ch).len() implies !#[trigger] crate::vm::spec_napl::is_closed(
                    stack.push(ch)[i],
                ) by {
                    if i < stack.len() {
                        assert(stack.push(ch)[i] == stack[i]);
                    }
                }
            }
            lemma_run_view_cm(p, v, last, moved(c, first as int, pos), stack.push(ch), f);
        },
        Inst::Fail => lemma_back_view_cm(p, v, last, stack, f),
        Inst::Match => if !match_ok(state_view(v, c), pos) {
            lemma_back_view_cm(p, v, last, stack, f);
        },
        Inst::Assert(a) => {
            super::btutf::lemma_anchor_ascii(a, v.s, v.whole, v.true_end, v.notbol, v.noteol, v.start_offset, p.newline, pos);
            if anchor_spec(a, v.s, v.whole, v.true_end, v.notbol, v.noteol, v.start_offset, q.newline, false, pos) {
                lemma_run_view_cm(p, v, last, moved(c, c.pc + 1, pos), stack, f);
            } else {
                lemma_back_view_cm(p, v, last, stack, f);
            }
        },
        Inst::WordBoundary { negated } => {
            super::btutf::lemma_step_wb(p.tables, v.s, v.floor, pos, negated);
            if boundary_spec(q.tables, v.s, v.floor, false, pos, negated) {
                lemma_run_view_cm(p, v, last, moved(c, c.pc + 1, pos), stack, f);
            } else {
                lemma_back_view_cm(p, v, last, stack, f);
            }
        },
        Inst::UcpWordBoundary { negated } => {
            super::btutf::lemma_step_ucp_wb(v.s, v.floor, pos, negated);
            if ucp_boundary_spec(v.s, v.floor, false, pos, negated) {
                lemma_run_view_cm(p, v, last, moved(c, c.pc + 1, pos), stack, f);
            } else {
                lemma_back_view_cm(p, v, last, stack, f);
            }
        },
        Inst::Repeat { .. } | Inst::NullCheck { .. } => {
            if let Some((t, x)) = count_next_c(c, inst) {
                if let Some(y) = x {
                    let ch = ChoiceC::At(y);
                    assert(y.pos == pos);
                    super::btutf::lemma_frames_push(q, v.s, stack, ch);
                    lemma_ge_push_m(p, stack, ch, moved(c, t, pos), m);
                    assert(crate::vm::spec_napl::no_closed(stack.push(ch))) by {
                        assert forall|i: int| 0 <= i < stack.push(ch).len() implies !#[trigger] crate::vm::spec_napl::is_closed(
                            stack.push(ch)[i],
                        ) by {
                            if i < stack.len() {
                                assert(stack.push(ch)[i] == stack[i]);
                            }
                        }
                    }
                }
                lemma_run_view_cm(p, v, last, moved(c, t, pos), count_stack(stack, x), f);
            }
        },
        Inst::RepeatOne { min, max, mode } => {
            super::btutf::lemma_step_rep_start(p, v.s, m, c.pc, pos, min, max, mode);
            super::btutf::lemma_rep_start_ge(p, v.s, c.pc, pos, min, max, mode, m);
            crate::vm::spec::lemma_rep_at(q, v.s, c.pc, pos, 0, min, max, mode);
            lemma_rep_view_cm(p, v, last, c, rep_start(q, v.s, c.pc, pos, min, max, mode), stack, f);
        },
        Inst::LiteralAlt { first, count } => {
            crate::vm::spec_lalt::lemma_lalt_moves(q.literals@, v.s, pos, first, count);
            match crate::vm::spec_lalt::lalt_spec(q.literals@, v.s, pos, first, count) {
                Some(e) => lemma_run_view_cm(p, v, last, moved(c, c.pc + 1, e), stack, f),
                None => lemma_back_view_cm(p, v, last, stack, f),
            }
        },
        Inst::AnyWide { nl } => {
            crate::vm::spec::lemma_wany_mode(q, p, v.s, pos, nl);
            crate::vm::spec::lemma_wany_moves(q, v.s, pos, nl);
            match wany_spec(q, v.s, pos, nl) {
                Some(e) => lemma_run_view_cm(p, v, last, moved(c, c.pc + 1, e), stack, f),
                None => lemma_back_view_cm(p, v, last, stack, f),
            }
        },
        Inst::NlWide => {
            crate::vm::spec::lemma_nlw_mode(q, p, v, pos);
            crate::vm::spec::lemma_nlw_moves(q, v, pos);
            match nlw_next(q, v, pos) {
                Some(e) => lemma_run_view_cm(p, v, last, moved(c, c.pc + 1, e), stack, f),
                None => lemma_back_view_cm(p, v, last, stack, f),
            }
        },
        Inst::Verb { .. } => lemma_verb_view_cm(p, v, last, c, stack, f),
        Inst::AtomicStart | Inst::AtomicEnd => lemma_grp_view_cm(p, v, last, c, stack, f),
        Inst::Recurse { .. } | Inst::GroupEnd { .. } => lemma_rec_view_cm(p, v, last, c, stack, fuel),
        _ => {
            if local_item(inst) {
                super::btnarrow::lemma_step_item_n(p, v.s, m, pos, inst);
                super::btutf::lemma_item_fwd(q, v.s, pos, inst);
                match local_item_spec(q, v.s, pos, inst) {
                    Some(e) => lemma_run_view_cm(p, v, last, moved(c, c.pc + 1, e), stack, f),
                    None => lemma_back_view_cm(p, v, last, stack, f),
                }
            } else if state_inst(inst) {
                if let Some(n) = state_step(inst, c) {
                    assert(n.pos == c.pos);
                    lemma_run_view_cm(p, v, last, n, stack, f);
                }
            }
        },
    }
}

/// [`lemma_run_view_cm`] at a verb: a mark-setting verb, a `(*SKIP:NAME)`
/// or an unnamed cutting verb (the read set takes no other) sets the same
/// mark and last mark and pushes the same choice point in both, reading
/// no unit; the choice point is a place at the position.
#[verifier::spinoff_prover]
proof fn lemma_verb_view_cm(p: Program<u8>, v: AttemptView<u8>, last: int, c: Config, stack: Seq<ChoiceC>, f: nat)
    requires
        cm_ok(p),
        0 <= v.floor,
        0 <= c.pc < p.insts@.len(),
        p.insts@[c.pc] is Verb,
        places_ge(p, c, stack, v.floor),
        frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_napl::no_closed(stack),
        reads_ascii_cm(nonutf(p), v, c, stack, f + 1),
    ensures
        vm_run_cm(nonutf(p), v, last, c, stack, f + 1) == vm_run_cm(p, v, last, c, stack, f + 1),
    decreases f, 3nat,
{
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(reads_ascii_cm, 1);
    let q = nonutf(p);
    assert(q.insts == p.insts);
    let inst = p.insts@[c.pc];
    assert(q.insts@[c.pc] == inst);
    assert(!local_item(inst) && !state_inst(inst));
    assert(!crate::vm::spec::look1_at(p, c.pc) && !crate::vm::spec::look1_at(q, c.pc));
    let y = mark_set(p, c);
    let ch = ChoiceC::Verb(y);
    let n = moved(y, c.pc + 1, c.pos);
    assert(y.pos == c.pos);
    super::btutf::lemma_frames_push(q, v.s, stack, ch);
    lemma_ge_push_m(p, stack, ch, n, v.floor);
    assert(crate::vm::spec_napl::no_closed(stack.push(ch))) by {
        assert forall|i: int| 0 <= i < stack.push(ch).len() implies !#[trigger] crate::vm::spec_napl::is_closed(
            stack.push(ch)[i],
        ) by {
            if i < stack.len() {
                assert(stack.push(ch)[i] == stack[i]);
            }
        }
    }
    lemma_run_view_cm(p, v, last_set(p, c.pc, last), n, stack.push(ch), f);
}

/// [`lemma_run_view_cm`] at an atomic group's start or end: the step is
/// the same in both programs and reads no unit; where it is `Stuck` (an
/// end with no atomic group's mark on top), so is the rest of
/// `vm_run_cm`'s fall-through in both, as the program has no condition,
/// non-atomic lookaround or scan_substring ([`lemma_cm_kinds`]) and the
/// stack no closed marker.
#[verifier::spinoff_prover]
proof fn lemma_grp_view_cm(p: Program<u8>, v: AttemptView<u8>, last: int, c: Config, stack: Seq<ChoiceC>, f: nat)
    requires
        cm_ok(p),
        0 <= v.floor,
        0 <= c.pc < p.insts@.len(),
        p.insts@[c.pc] is AtomicStart || p.insts@[c.pc] is AtomicEnd,
        places_ge(p, c, stack, v.floor),
        frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_napl::no_closed(stack),
        reads_ascii_cm(nonutf(p), v, c, stack, f + 1),
    ensures
        vm_run_cm(nonutf(p), v, last, c, stack, f + 1) == vm_run_cm(p, v, last, c, stack, f + 1),
    decreases f, 3nat,
{
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(reads_ascii_cm, 1);
    let q = nonutf(p);
    assert(q.insts == p.insts);
    let inst = p.insts@[c.pc];
    assert(q.insts@[c.pc] == inst);
    assert(!local_item(inst) && !state_inst(inst));
    assert(!crate::vm::spec::look1_at(p, c.pc) && !crate::vm::spec::look1_at(q, c.pc));
    super::btutfg::lemma_group_ge(p, q, v, v.s, c, stack, v.floor);
    crate::vm::spec_napl::lemma_no_closed(stack);
    match group_step(p, v, c, stack) {
        GroupNext::Go(n, st) => {
            assert(crate::vm::spec_napl::no_closed(st)) by {
                if inst is AtomicStart {
                    let ch = ChoiceC::Mark(c, crate::vm::spec::MarkKind::Atomic);
                    assert(st == stack.push(ch));
                    assert forall|i: int| 0 <= i < st.len() implies !#[trigger] crate::vm::spec_napl::is_closed(st[i]) by {
                        if i < stack.len() {
                            assert(st[i] == stack[i]);
                        }
                    }
                } else {
                    crate::vm::spec::lemma_top_mark(stack, false);
                    let t = crate::vm::spec::top_mark(stack, false);
                    assert(st == stack.subrange(0, t));
                    assert(crate::vm::spec_napl::no_closed(stack));
                }
            }
            lemma_run_view_cm(p, v, last, n, st, f);
        },
        GroupNext::Back(st) => {
            lemma_back_view_cm(p, v, last, st, f);
        },
        GroupNext::Stuck => {
            lemma_cm_kinds(p);
            assert(crate::vm::spec::cond_step(p, v, c, stack) is Stuck);
            assert(crate::vm::spec::cond_step(q, v, c, stack) is Stuck);
            crate::vm::spec_napl::lemma_napl_stuck(p, v, c, stack);
            crate::vm::spec_napl::lemma_napl_stuck(q, v, c, stack);
            crate::vm::spec_scs::lemma_scs_stuck(p, v, c, stack);
            crate::vm::spec_scs::lemma_scs_stuck(q, v, c, stack);
        },
    }
}

/// [`lemma_run_view_cm`] for backtracking (`spec::vm_back_cm`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_back_view_cm(p: Program<u8>, v: AttemptView<u8>, last: int, stack: Seq<ChoiceC>, fuel: nat)
    requires
        cm_ok(p),
        0 <= v.floor,
        stack_ge(p, stack, v.floor),
        frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_napl::no_closed(stack),
        reads_back_cm(nonutf(p), v, stack, fuel),
    ensures
        vm_back_cm(nonutf(p), v, last, stack, fuel) == vm_back_cm(p, v, last, stack, fuel),
    decreases fuel, 1nat,
{
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(reads_back_cm, 1);
    let q = nonutf(p);
    assert(q.insts == p.insts);
    if stack.len() == 0 {
        return;
    }
    if stack.last() is Verb && fuel > 0 {
        lemma_verb_back_cm(p, v, last, stack, fuel);
        return;
    }
    let rest = stack.drop_last();
    lemma_stack_prefix(p, v, stack, stack.len() - 1);
    assert(rest =~= stack.subrange(0, stack.len() - 1));
    let top = stack.last();
    assert(frame_ok(q, v.s, stack[stack.len() - 1]));
    assert(snap(top).pos >= v.floor);
    match top {
        ChoiceC::At(x) => {
            assert(places_ge(p, x, rest, v.floor));
            lemma_run_view_cm(p, v, last, x, rest, fuel);
        },
        ChoiceC::Rep(x, aux) => if fuel > 0 {
            super::btutf::lemma_step_rep_back(p, v.s, v.floor, x.pc, x.pos, aux);
            super::btutf::lemma_rep_back_ge(p, v.s, x.pc, x.pos, aux, v.floor);
            crate::vm::spec::lemma_rep_at(q, v.s, x.pc, x.pos, aux, 0, 0, RepeatMode::Greedy);
            assert(places_ge(p, x, rest, v.floor));
            lemma_rep_view_cm(p, v, last, x, rep_back(q, v.s, x.pc, x.pos, aux), rest, (fuel - 1) as nat);
        },
        ChoiceC::Mark(x, k) => {
            assert(!crate::vm::spec::mark_neg(q, x, k) && !crate::vm::spec::mark_neg(p, x, k));
            assert(!crate::vm::spec::mark_cond(q, x, k) && !crate::vm::spec::mark_cond(p, x, k));
            crate::vm::spec_scs::lemma_back_view(v, top);
            if fuel > 0 {
                lemma_back_view_cm(p, v, last, rest, (fuel - 1) as nat);
            }
        },
        ChoiceC::Verb(_) => {},
        // A recursion's mark both drop (BT-verbs-mur, #2463).
        ChoiceC::Rec(_) => if fuel > 0 {
            lemma_back_view_cm(p, v, last, rest, (fuel - 1) as nat);
        },
    }
}

/// [`lemma_run_view_cm`] at a call or a called group's end (BT-verbs-mur,
/// #2463; `btutf_rec::lemma_rec_view_cvr` over the run with marks, the
/// last mark passed through). A call pushes its mark, a place at the
/// position, and goes on into the group at the same place; a `GroupEnd`
/// takes the same return (`spec::ret_step`, which reads the instructions,
/// the lists and the stack only; `spec::ret_config` keeps the callee's
/// mark), or the same way on, in either mode, a return's mark a place at
/// the position, where it goes on.
#[verifier::spinoff_prover]
proof fn lemma_rec_view_cm(p: Program<u8>, v: AttemptView<u8>, last: int, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        cm_ok(p),
        0 <= v.floor,
        fuel >= 1,
        0 <= c.pc < p.insts@.len(),
        p.insts@[c.pc] is Recurse || p.insts@[c.pc] is GroupEnd,
        places_ge(p, c, stack, v.floor),
        frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_napl::no_closed(stack),
        reads_ascii_cm(nonutf(p), v, c, stack, fuel),
    ensures
        vm_run_cm(nonutf(p), v, last, c, stack, fuel) == vm_run_cm(p, v, last, c, stack, fuel),
    decreases (fuel - 1) as nat, 3nat,
{
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(reads_ascii_cm, 1);
    let q = nonutf(p);
    let f = (fuel - 1) as nat;
    let pos = c.pos;
    let m = v.floor;
    assert(q.insts == p.insts);
    assert(q.insts@[c.pc] == p.insts@[c.pc]);
    let ch = ChoiceC::Rec(c);
    assert(frame_ok(q, v.s, ch));
    crate::vm::spec_napl::lemma_no_closed(stack);
    assert(crate::vm::spec_napl::no_closed(stack.push(ch))) by {
        assert forall|i: int| 0 <= i < stack.push(ch).len() implies !#[trigger] crate::vm::spec_napl::is_closed(
            stack.push(ch)[i],
        ) by {
            if i < stack.len() {
                assert(stack.push(ch)[i] == stack[i]);
            }
        }
    }
    match p.insts@[c.pc] {
        Inst::Recurse { group, target, .. } => {
            assert(reads_ascii_cm(q, v, c, stack, fuel) == reads_call_cm(q, v, c, stack, f));
            if fuel >= call_cost(c, group) {
                let n = moved(c, target as int, pos);
                super::btutf::lemma_frames_push(q, v.s, stack, ch);
                lemma_ge_push_m(p, stack, ch, n, m);
                lemma_run_view_cm(p, v, last, n, stack.push(ch), (fuel - call_cost(c, group)) as nat);
            }
        },
        Inst::GroupEnd { group } => {
            assert(reads_ascii_cm(q, v, c, stack, fuel) == reads_end_cm(q, v, c, stack, f));
            super::btutf_rec::lemma_ret_step_mode(p, stack, group);
            match ret_step(q, stack, group) {
                Some(Some((x, list))) => if fuel >= ret_cost(c, list) {
                    let n = ret_config(x, c, list);
                    super::btutf::lemma_frames_push(q, v.s, stack, ch);
                    lemma_ge_push_m(p, stack, ch, n, m);
                    lemma_run_view_cm(p, v, last, n, stack.push(ch), (fuel - ret_cost(c, list)) as nat);
                },
                Some(None) => lemma_run_view_cm(p, v, last, moved(c, c.pc + 1, pos), stack, f),
                None => {},
            }
        },
        _ => {},
    }
}

/// [`lemma_back_view_cm`] at a verb's choice point: both programs step
/// alike, as `vm_back_cm` does. A marker or a `(*MARK)`'s is passed
/// over; a cutting verb has the same boundary in either mode
/// (`btutf::lemma_vb_insts`); a `(*SKIP:NAME)`'s search finds the same
/// in both ([`lemma_skip_next_same`]); an inert one's is passed over.
#[verifier::spinoff_prover]
proof fn lemma_verb_back_cm(p: Program<u8>, v: AttemptView<u8>, last: int, stack: Seq<ChoiceC>, fuel: nat)
    requires
        cm_ok(p),
        0 <= v.floor,
        stack_ge(p, stack, v.floor),
        frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_napl::no_closed(stack),
        reads_back_cm(nonutf(p), v, stack, fuel),
        stack.len() > 0,
        stack.last() is Verb,
        fuel > 0,
    ensures
        vm_back_cm(nonutf(p), v, last, stack, fuel) == vm_back_cm(p, v, last, stack, fuel),
    decreases fuel, 0nat,
{
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(reads_back_cm, 1);
    let q = nonutf(p);
    let f = (fuel - 1) as nat;
    let rest = stack.drop_last();
    let x = stack.last()->Verb_0;
    assert(q.insts == p.insts);
    lemma_cm_kinds(p);
    lemma_stack_prefix(p, v, stack, stack.len() - 1);
    assert(rest =~= stack.subrange(0, stack.len() - 1));
    match verb_kind_m(p, x.pc) {
        Some(k) => if k is Branch || k is GroupEnd || k is Mark {
            lemma_back_view_cm(p, v, last, rest, f);
        } else {
            super::btutf::lemma_vb_insts(p, q, rest, k is Then, x.pc, 0);
            crate::vm::spec::lemma_verb_boundary(p, rest, k is Then, x.pc, 0);
            let b = verb_boundary(p, rest, k is Then, x.pc, 0);
            if b >= 0 {
                lemma_stack_prefix(p, v, rest, b + 1);
                assert(rest.subrange(0, b + 1) =~= stack.subrange(0, b + 1));
                lemma_back_view_cm(p, v, last, stack.subrange(0, b + 1), f);
            }
        },
        None => match skip_named(p, x.pc) {
            Some(n) => {
                lemma_skip_next_same(p, v, rest, n);
                lemma_skip_search_insts(p, q, rest, n);
                if skip_search(p, rest, n) is NotFound {
                    // Both pass over the choice point to `rest`, which
                    // answers as the stack made inert.
                    assert(crate::vm::spec::one_skip_name(p)) by {
                        assert forall|i: int, j: int|
                            #[trigger] skip_named(p, i) is Some && #[trigger] skip_named(p, j) is Some implies crate::vm::spec::names_match(
                            p,
                            skip_named(p, i)->0,
                            skip_named(p, j)->0,
                        ) by {
                            assert(skip_named(q, i) == skip_named(p, i));
                            assert(skip_named(q, j) == skip_named(p, j));
                        }
                    }
                    assert(crate::vm::spec::no_look(p) && crate::vm::spec::no_look(q));
                    assert(inert_c(p, rest) == inert_c(q, rest)) by {
                        assert(inert_c(p, rest) =~= inert_c(q, rest));
                    }
                    crate::vm::spec_csn::lemma_inert_back(p, v, last, rest, x.pc, f);
                    crate::vm::spec_csn::lemma_inert_back(q, v, last, rest, x.pc, f);
                    lemma_back_view_cm(p, v, last, rest, f);
                } else if let SkipNext::Back(st) = skip_next(p, rest, n) {
                    lemma_back_view_cm(p, v, last, st, f);
                }
            },
            None => if crate::vm::spec::inert_at(p, x.pc) {
                lemma_back_view_cm(p, v, last, rest, f);
            },
        },
    }
}

/// [`lemma_run_view_cm`] after a repeat answered `r` (`spec::vm_rep_cm`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rep_view_cm(
    p: Program<u8>,
    v: AttemptView<u8>,
    last: int,
    c: Config,
    r: RepNext,
    stack: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        cm_ok(p),
        0 <= v.floor,
        places_ge(p, c, stack, v.floor),
        rep_ge(p, r, v.floor),
        frames_ok(nonutf(p), v.s, stack),
        rep_frame_ok(nonutf(p), v.s, r),
        crate::vm::spec_napl::no_closed(stack),
        reads_rep_cm(nonutf(p), v, c, r, stack, fuel),
        crate::vm::spec::rep_at(nonutf(p), r, c.pc),
    ensures
        vm_rep_cm(nonutf(p), v, last, c, r, stack, fuel) == vm_rep_cm(p, v, last, c, r, stack, fuel),
    decreases fuel, 2nat,
{
    reveal_with_fuel(vm_rep_cm, 1);
    reveal_with_fuel(reads_rep_cm, 1);
    let q = nonutf(p);
    match r {
        RepNext::Go(e, ch) => {
            let n = moved(c, c.pc + 2, e);
            if let Some(x) = ch {
                super::btutf::lemma_frames_push(q, v.s, stack, lift(x, c));
                lemma_ge_push_m(p, stack, lift(x, c), n, v.floor);
                assert(crate::vm::spec_napl::no_closed(stack.push(lift(x, c)))) by {
                    assert forall|i: int| 0 <= i < stack.push(lift(x, c)).len() implies !#[trigger] crate::vm::spec_napl::is_closed(
                        stack.push(lift(x, c))[i],
                    ) by {
                        if i < stack.len() {
                            assert(stack.push(lift(x, c))[i] == stack[i]);
                        }
                    }
                }
            }
            lemma_run_view_cm(p, v, last, n, push_lift(stack, ch, c), fuel);
        },
        RepNext::Fail => lemma_back_view_cm(p, v, last, stack, fuel),
        RepNext::Stuck => {},
    }
}

// ---- An attempt at a unit at or above 0x80 (VS-mark-U part b) ----

/// `btskip::lemma_led_rejects` for the run with marks (`vm_run_cm`): an
/// attempt of a UTF program from `c`, among the writes before its first
/// unit test, at a start whose unit is at or above 0x80 (or at the
/// window's end), ends with no match and no mark, its last mark `last`
/// unchanged, when the program is ASCII-led; the writes and the first
/// unit test step as in `vm_run_c`, and no verb comes before that test.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_led_rejects_cm(
    p: Program<u8>,
    v: AttemptView<u8>,
    w: AttemptView<u8>,
    last: int,
    c: Config,
    n: nat,
)
    requires
        p.utf,
        p.insts@.len() < 0x1000,
        super::btsim::ascii_led(nonutf(p)),
        0 <= c.pc <= super::btsim::lead_end(nonutf(p), 0),
        super::btsim::lead_end(nonutf(p), c.pc) == super::btsim::lead_end(nonutf(p), 0),
        0 <= c.pos <= v.s.len(),
        c.pos < v.s.len() ==> v.s[c.pos] >= 0x80,
        vm_run_cm(nonutf(p), w, last, c, Seq::<ChoiceC>::empty(), n) is Some,
    ensures
        vm_run_cm(p, v, last, c, Seq::<ChoiceC>::empty(), n) == Some(
            (crate::vm::spec::Ended::NoMatch, crate::vm::spec::MarkPair { mark: 0, last }),
        ),
    decreases super::btsim::lead_end(nonutf(p), 0) - c.pc,
{
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
    let q = nonutf(p);
    let kk = super::btsim::lead_end(q, 0);
    let st = Seq::<ChoiceC>::empty();
    assert(n >= 1);
    let f = (n - 1) as nat;
    if c.pc < kk {
        assert(0 <= c.pc < q.insts@.len() && super::btsim::write_inst(q.insts@[c.pc]));
        let inst = q.insts@[c.pc];
        assert(p.insts@[c.pc] == inst);
        assert(state_step(inst, c) is Some);
        let m = state_step(inst, c)->0;
        assert(m.pc == c.pc + 1 && m.pos == c.pos);
        assert(super::btsim::lead_end(q, c.pc + 1) == super::btsim::lead_end(q, c.pc));
        assert(vm_run_cm(q, w, last, c, st, n) == vm_run_cm(q, w, last, m, st, f));
        lemma_led_rejects_cm(p, v, w, last, m, f);
        assert(vm_run_cm(p, v, last, c, st, n) == vm_run_cm(p, v, last, m, st, f));
        return;
    }
    let item = super::btsim::first_item(q);
    super::btskip::lemma_led_item(p, v.s, c.pos);
    assert(vm_back_cm(p, v, last, st, f) == Some(
        (crate::vm::spec::Ended::NoMatch, crate::vm::spec::MarkPair { mark: 0, last }),
    ));
    assert(c.pc == kk && 0 <= kk < q.insts@.len());
    match q.insts@[kk] {
        Inst::RepeatOne { min, max, mode } => {
            assert(p.insts@[kk] == q.insts@[kk]);
            assert(p.insts@[kk + 1] == item);
            assert(crate::vm::spec::rep_local(p, kk)) by {
                reveal(crate::vm::spec::rep_local);
                assert(super::btsim::item_ok(q, item, false));
                assert(crate::vm::spec::moves(p, item));
            }
            reveal_with_fuel(crate::vm::spec::take_run, 2);
            let want = crate::vm::spec::rep_want(min, max, mode);
            assert(crate::vm::spec::take_run(p, v.s, item, c.pos, want).0 == 0);
            assert(rep_start(p, v.s, kk, c.pos, min, max, mode) == RepNext::Fail);
            assert(vm_rep_cm(p, v, last, c, RepNext::Fail, st, f) == vm_back_cm(p, v, last, st, f));
        },
        _ => {
            assert(p.insts@[kk] == item);
            assert(local_item(item));
        },
    }
}

// ---- From the code's read set (BT-verbs-mu) ----

/// The instruction at `k` is one [`reads_ascii_cm`] takes as
/// `btutf::reads_ascii` does (BT-verbs-mu): an anchor reading the
/// newline only with a one-unit newline, a repeat of no `\X` and no
/// `\R`, a `(*COMMIT)`, `(*PRUNE)` or `(*SKIP)`, named or not, or a
/// `(*MARK:NAME)` (no `(*THEN)`, so no `(*THEN)` scope, and no
/// `(*ACCEPT)`), a local item of no property, or a control or state
/// instruction both read sets step alike, a call or a called group's end
/// among them (BT-verbs-mur, #2463). No lookaround, backreference,
/// condition (a recursion condition included), script run, `\X`, `\R`,
/// `\h`, `\v` or property. The layout takes recursion since BT-verbs-mur
/// part 2 ([`mark_lay_u`]), and the scan refuses a named cutting verb
/// beside it (`btrecurse::rec_alone`).
pub(crate) open spec fn cm_inst<U>(q: Program<U>, k: int) -> bool {
    match q.insts@[k] {
        Inst::Assert(a) => reads_nl(a) ==> nl_unit(q.newline) < 256,
        Inst::RepeatOne { .. } => !crate::vm::xrep::xg_rep(q, k) && !crate::vm::nlrep::nl_rep(q, k),
        Inst::Verb { verb, name } => verb is Commit || verb is Prune || verb is Skip || (verb is Mark && name is Some),
        Inst::Jump(_)
        | Inst::Split { .. }
        | Inst::Fail
        | Inst::Match
        | Inst::WordBoundary { .. }
        | Inst::UcpWordBoundary { .. }
        | Inst::Repeat { .. }
        | Inst::NullCheck { .. }
        | Inst::Callout(_)
        | Inst::LiteralAlt { .. }
        | Inst::AnyWide { .. }
        | Inst::NlWide
        | Inst::AtomicStart
        | Inst::AtomicEnd
        | Inst::Char(_)
        | Inst::CharCaseless(..)
        | Inst::NotChar(_)
        | Inst::NotCharCaseless(..)
        | Inst::Literal(_)
        | Inst::Any
        | Inst::AnyUnit
        | Inst::AnyNotNewline
        | Inst::Class(_)
        | Inst::CaselessSet(_)
        | Inst::RegSet { .. }
        | Inst::RegIncr { .. }
        | Inst::RegSavePos { .. }
        | Inst::Save(_)
        | Inst::Capture { .. }
        | Inst::SetStart
        | Inst::Recurse { .. }
        | Inst::GroupEnd { .. } => true,
        _ => false,
    }
}

/// [`cm_inst`], computed.
fn cm_inst_x<U>(p: &Program<U>, k: usize) -> (r: bool)
    requires
        k < p.insts@.len(),
    ensures
        r == cm_inst(*p, k as int),
{
    match &p.insts[k] {
        Inst::Assert(a) => {
            let nl = match a {
                crate::vm::prog::Anchor::SubjectEndOrNewline
                | crate::vm::prog::Anchor::CircMultiline { .. }
                | crate::vm::prog::Anchor::DollarMultiline => true,
                crate::vm::prog::Anchor::Dollar { endonly } => !*endonly,
                _ => false,
            };
            !nl || super::btvalidate::nl_unit_x(p.newline) < 256
        },
        Inst::RepeatOne { .. } => {
            if k < p.insts.len() - 1 {
                !matches!(&p.insts[k + 1], Inst::ExtGrapheme | Inst::AnyNewline | Inst::NlWide)
            } else {
                true
            }
        },
        Inst::Verb { verb, name } => match verb {
            crate::vm::prog::Verb::Commit | crate::vm::prog::Verb::Prune | crate::vm::prog::Verb::Skip => true,
            crate::vm::prog::Verb::Mark => name.is_some(),
            _ => false,
        },
        Inst::Jump(_)
        | Inst::Split { .. }
        | Inst::Fail
        | Inst::Match
        | Inst::WordBoundary { .. }
        | Inst::UcpWordBoundary { .. }
        | Inst::Repeat { .. }
        | Inst::NullCheck { .. }
        | Inst::Callout(_)
        | Inst::LiteralAlt { .. }
        | Inst::AnyWide { .. }
        | Inst::NlWide
        | Inst::AtomicStart
        | Inst::AtomicEnd
        | Inst::Char(_)
        | Inst::CharCaseless(..)
        | Inst::NotChar(_)
        | Inst::NotCharCaseless(..)
        | Inst::Literal(_)
        | Inst::Any
        | Inst::AnyUnit
        | Inst::AnyNotNewline
        | Inst::Class(_)
        | Inst::CaselessSet(_)
        | Inst::RegSet { .. }
        | Inst::RegIncr { .. }
        | Inst::RegSavePos { .. }
        | Inst::Save(_)
        | Inst::Capture { .. }
        | Inst::SetStart
        | Inst::Recurse { .. }
        | Inst::GroupEnd { .. } => true,
        _ => false,
    }
}

/// The UTF programs whose mark-setting verbs and `(*SKIP:NAME)` native
/// code runs with the bail class (BT-verbs-mu): no lookaround
/// ([`cm_ok`]) and every instruction [`cm_inst`]. With recursion since
/// BT-verbs-mur (#2463): part 1 admits it here, and part 2 lays it out
/// ([`mark_lay_u`]).
pub(crate) open spec fn mark_u<U>(p: Program<U>) -> bool {
    cm_ok(p) && cm_insts(p)
}

/// What `btsim::mark_lay` asks of a program laid out with the bail class
/// (BT-verbs-mu): one of [`mark_u`] whose `(*SKIP:NAME)`s name one mark,
/// with recursion or not since BT-verbs-mur part 2 (#2463). Opaque, so
/// that the proofs that unfold the code (`btsim::bt_code_u`,
/// `btcert::lemma_bt_cert`) do not carry its quantifiers;
/// [`lemma_mark_lay_u`] gives them.
#[verifier::opaque]
pub(crate) open spec fn mark_lay_u(p: Program<u8>) -> bool {
    mark_u(p) && crate::vm::spec::one_skip_name(p)
}

/// [`mark_lay_u`], unfolded.
pub(crate) proof fn lemma_mark_lay_u(p: Program<u8>)
    ensures
        mark_lay_u(p) == (mark_u(p) && crate::vm::spec::one_skip_name(p)),
{
    reveal(mark_lay_u);
}

/// [`mark_u`], computed.
pub(crate) fn mark_u_x(p: &Program<u8>) -> (r: bool)
    ensures
        r == (mark_u(*p) && crate::vm::spec::one_skip_name(*p)),
{
    if !mark_u_only_x(p) {
        return false;
    }
    // Every `(*SKIP:NAME)` names one mark (`spec::one_skip_name`): the
    // bridge passes a search that finds nothing over to the stack below
    // (`spec_csn::lemma_inert_back`).
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            mark_u(*p),
            forall|j: int| 0 <= j < k ==> #[trigger] skip_named(*p, j) is None,
        decreases p.insts@.len() - k,
    {
        if let Inst::Verb { verb: crate::vm::prog::Verb::Skip, name: Some(nm) } = &p.insts[k] {
            assert(skip_named(*p, k as int) == Some(*nm));
            if (*nm as usize) < p.verb_names.len() {
                return super::btskipn::one_name_x(p, Ghost(k as int), *nm);
            }
            assert(!crate::vm::spec::one_skip_name(*p)) by {
                assert(skip_named(*p, k as int) is Some);
                assert(!crate::vm::spec::names_match(*p, *nm, *nm));
            }
            return false;
        }
        assert(skip_named(*p, k as int) is None);
        k += 1;
    }
    assert(crate::vm::spec::one_skip_name(*p));
    true
}

/// The UTF programs whose verbs `vm::bt::utf_looks` takes on the mark
/// route (BT-verbs-mu): a mark-setting verb or a `(*SKIP:NAME)`
/// (`btskipn::mk`) in a program of [`mark_u`]. The layout asks the rest
/// (`btsim::mark_lay`: one skip name).
pub(crate) open spec fn verbs_mu<U>(p: Program<U>) -> bool {
    super::btskipn::mk(p) && mark_u(p)
}

/// [`verbs_mu`], computed.
pub(crate) fn verbs_mu_x<U>(p: &Program<U>) -> (r: bool)
    ensures
        r == verbs_mu(*p),
{
    let mut k = 0;
    let mut m = false;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            m == exists|j: int| 0 <= j < k && (crate::vm::spec::mark_name(*p, j) is Some || #[trigger] skip_named(*p, j) is Some),
        decreases p.insts@.len() - k,
    {
        if let Inst::Verb { verb, name: Some(_) } = &p.insts[k] {
            match verb {
                crate::vm::prog::Verb::Mark | crate::vm::prog::Verb::Commit | crate::vm::prog::Verb::Prune
                | crate::vm::prog::Verb::Then | crate::vm::prog::Verb::Skip => {
                    m = true;
                },
                _ => {},
            }
        }
        proof {
            if m {
                if !(exists|j: int| 0 <= j < k && (crate::vm::spec::mark_name(*p, j) is Some || #[trigger] skip_named(*p, j) is Some)) {
                    assert(crate::vm::spec::mark_name(*p, k as int) is Some || skip_named(*p, k as int) is Some);
                }
            } else {
                assert(crate::vm::spec::mark_name(*p, k as int) is None && skip_named(*p, k as int) is None);
            }
        }
        k += 1;
    }
    proof {
        if m {
            let j = choose|j: int| 0 <= j < p.insts@.len() && (crate::vm::spec::mark_name(*p, j) is Some || #[trigger] skip_named(*p, j) is Some);
            if crate::vm::spec::mark_name(*p, j) is Some {
                assert(!crate::vm::spec::no_mark(*p));
            } else {
                assert(!crate::vm::spec::no_skip_name(*p));
            }
        } else {
            assert forall|j: int| 0 <= j < p.insts@.len() implies #[trigger] crate::vm::spec::mark_name(*p, j) is None by {
                assert(!(crate::vm::spec::mark_name(*p, j) is Some || skip_named(*p, j) is Some));
            }
            assert forall|j: int| 0 <= j < p.insts@.len() implies #[trigger] skip_named(*p, j) is None by {
                assert(!(crate::vm::spec::mark_name(*p, j) is Some || skip_named(*p, j) is Some));
            }
        }
    }
    m && mark_u_only_x(p)
}

/// The verbs `vm::bt::bt_scan` takes in a UTF program (BT-verbs-mu2,
/// #2429): `btutf::verbs_ur`'s, or [`verbs_mu`]'s beside a mark. Opaque,
/// so that the scan's arms that only carry it do not weigh either side.
#[verifier::opaque]
pub(crate) open spec fn verbs_um<U>(p: Program<U>) -> bool {
    super::btutf::verbs_ur(p) || verbs_mu(p)
}

/// [`verbs_um`], computed: each side walks the program once.
pub(crate) fn verbs_um_x<U>(p: &Program<U>) -> (r: bool)
    ensures
        r == verbs_um(*p),
{
    proof {
        reveal(verbs_um);
    }
    super::btutf::verbs_ur_x(p) || verbs_mu_x(p)
}

/// [`mark_u`] alone, computed.
pub(crate) fn mark_u_only_x<U>(p: &Program<U>) -> (r: bool)
    ensures
        r == mark_u(*p),
{
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            forall|j: int| 0 <= j < k ==> !(#[trigger] p.insts@[j] is LookStart) && cm_inst(*p, j),
        decreases p.insts@.len() - k,
    {
        if let Inst::LookStart { .. } = &p.insts[k] {
            return false;
        }
        if !cm_inst_x(p, k) {
            return false;
        }
        k += 1;
    }
    true
}

/// [`mark_u`] reads the instructions and the newline only: it holds of
/// `nonutf(p)` as of `p`.
pub(crate) proof fn lemma_mark_u_nonutf(p: Program<u8>)
    ensures
        mark_u(nonutf(p)) == mark_u(p),
        crate::vm::spec::one_skip_name(nonutf(p)) == crate::vm::spec::one_skip_name(p),
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    assert(q.verb_names == p.verb_names);
    assert forall|k: int| #[trigger] skip_named(q, k) == skip_named(p, k) by {}
    if crate::vm::spec::one_skip_name(p) {
        assert forall|i: int, j: int|
            #[trigger] skip_named(q, i) is Some && #[trigger] skip_named(q, j) is Some implies crate::vm::spec::names_match(
            q,
            skip_named(q, i)->0,
            skip_named(q, j)->0,
        ) by {
            assert(skip_named(p, i) is Some && skip_named(p, j) is Some);
        }
    }
    if crate::vm::spec::one_skip_name(q) {
        assert forall|i: int, j: int|
            #[trigger] skip_named(p, i) is Some && #[trigger] skip_named(p, j) is Some implies crate::vm::spec::names_match(
            p,
            skip_named(p, i)->0,
            skip_named(p, j)->0,
        ) by {
            assert(skip_named(q, i) is Some && skip_named(q, j) is Some);
        }
    }
    assert forall|k: int| 0 <= k < p.insts@.len() implies #[trigger] cm_inst(q, k) == cm_inst(p, k) by {
        assert(q.insts@[k] == p.insts@[k]);
    }
    assert(q.insts@.len() == p.insts@.len());
    if cm_insts(p) {
        assert forall|k: int| 0 <= k < q.insts@.len() implies #[trigger] cm_inst(q, k) by {
            assert(cm_inst(p, k));
        }
    }
    if cm_insts(q) {
        assert forall|k: int| 0 <= k < p.insts@.len() implies #[trigger] cm_inst(p, k) by {
            assert(cm_inst(q, k));
        }
    }
    assert(cm_ok(q) == cm_ok(p));
}

/// Every instruction of `q` is [`cm_inst`] (BT-verbs-mu).
pub(crate) open spec fn cm_insts<U>(q: Program<U>) -> bool {
    forall|k: int| 0 <= k < q.insts@.len() ==> #[trigger] cm_inst(q, k)
}

/// In a program of [`cm_ok`] no mark but an atomic group's is backtracked
/// onto by `btutf::reads_back` (its arm is `false` at a lookaround's), and
/// no repeat's frame is a lookbehind's retry.
proof fn lemma_cm_frames(q: Program<u8>, x: Config)
    requires
        cm_ok(q),
    ensures
        !crate::vm::spec::look_gc_at(q, x.pc),
        !crate::vm::spec_vlb::look_v_at(q, x.pc),
        !crate::vm::spec_vlb::retry_x(q, x),
        !super::btutf_scs::mark_ok(q, x, crate::vm::spec::MarkKind::Look),
{
    reveal(crate::vm::spec_vlb::look_v_at);
    reveal(crate::vm::spec_napl::look_n_at);
    reveal(crate::vm::spec_scs::scs_at);
    if 0 <= -2 - x.pc < q.insts@.len() {
        assert(!(q.insts@[-2 - x.pc] is LookStart));
    }
    if 0 <= x.pc < q.insts@.len() {
        assert(!(q.insts@[x.pc] is LookStart));
    }
    assert(crate::vm::spec_scs::no_scs(q)) by {
        assert forall|k: int| 0 <= k < q.insts@.len() implies !#[trigger] crate::vm::spec_scs::scs_at(q, k) by {
            assert(!(q.insts@[k] is LookStart));
        }
    }
    assert(crate::vm::spec_napl::no_look_n(q)) by {
        assert forall|k: int| 0 <= k < q.insts@.len() implies !#[trigger] crate::vm::spec_napl::look_n_at(q, k) by {
            assert(!(q.insts@[k] is LookStart));
        }
    }
}

/// The code's read set gives [`reads_ascii_cm`] (BT-verbs-mu): in a
/// program of [`cm_ok`] whose instructions are [`cm_insts`], over any
/// stack, `btutf::reads_ascii`, which since BT-verbs-mu steps the
/// mark-setting verbs and `(*SKIP:NAME)` as `spec::vm_run_cm` does, and
/// since BT-u-rec the calls, called groups' ends and recursion's marks
/// (BT-verbs-mur, #2463, [`lemma_rec_to_cm`]), implies the read set of the
/// run with marks. The cutting verbs' guards (`btutf_ctx::cut_static`,
/// `cut_static_m`) hold with no lookaround
/// (`btutf_ctx::lemma_cut_static_rv`, `lemma_cut_static_rv_m`).
pub(crate) proof fn lemma_reads_to_cm(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        cm_ok(q),
        cm_insts(q),
        crate::vm::spec::one_skip_name(q),
        super::btutf::reads_ascii(q, v, c, stack, fuel),
    ensures
        reads_ascii_cm(q, v, c, stack, fuel),
    decreases fuel, 0nat,
{
    if fuel > 0 && 0 <= c.pc < q.insts@.len() && crate::vm::spec::recurse_inst(q.insts@[c.pc]) {
        lemma_rec_to_cm(q, v, c, stack, fuel);
        return;
    }
    // The whole recursion revealed alike, so that its calls' fuel agrees
    // (as `btutf::lemma_grp_unfold`).
    reveal_with_fuel(super::btutf::reads_ascii, 1);
    reveal_with_fuel(super::btutf::reads_back, 1);
    reveal_with_fuel(super::btutf::reads_rep, 1);
    reveal_with_fuel(super::btutf::reads_grp, 1);
    reveal_with_fuel(super::btutf::reads_vback_m, 1);
    reveal_with_fuel(reads_ascii_cm, 1);
    reveal_with_fuel(reads_back_cm, 1);
    reveal_with_fuel(reads_rep_cm, 1);
    if fuel == 0 || !(0 <= c.pc < q.insts@.len()) {
        return;
    }
    let f = (fuel - 1) as nat;
    let inst = q.insts@[c.pc];
    let pos = c.pos;
    assert(cm_inst(q, c.pc));
    match inst {
        Inst::Jump(t) => lemma_reads_to_cm(q, v, moved(c, t as int, pos), stack, f),
        Inst::Callout(_) => lemma_reads_to_cm(q, v, moved(c, c.pc + 1, pos), stack, f),
        Inst::Split { first, second } => {
            let ch = ChoiceC::At(moved(c, second as int, pos));
            lemma_reads_to_cm(q, v, moved(c, first as int, pos), stack.push(ch), f);
        },
        Inst::Fail => lemma_reads_back_to_cm(q, v, stack, f),
        Inst::Match => {
            if !match_ok(state_view(v, c), pos) {
                lemma_reads_back_to_cm(q, v, stack, f);
            }
        },
        Inst::Assert(a) => {
            if anchor_spec(a, v.s, v.whole, v.true_end, v.notbol, v.noteol, v.start_offset, q.newline, q.utf, pos) {
                lemma_reads_to_cm(q, v, moved(c, c.pc + 1, pos), stack, f);
            } else {
                lemma_reads_back_to_cm(q, v, stack, f);
            }
        },
        Inst::WordBoundary { negated } => {
            if boundary_spec(q.tables, v.s, v.floor, q.utf, pos, negated) {
                lemma_reads_to_cm(q, v, moved(c, c.pc + 1, pos), stack, f);
            } else {
                lemma_reads_back_to_cm(q, v, stack, f);
            }
        },
        Inst::UcpWordBoundary { negated } => {
            if ucp_boundary_spec(v.s, v.floor, q.utf, pos, negated) {
                lemma_reads_to_cm(q, v, moved(c, c.pc + 1, pos), stack, f);
            } else {
                lemma_reads_back_to_cm(q, v, stack, f);
            }
        },
        Inst::Repeat { .. } | Inst::NullCheck { .. } => {
            if let Some((t, x)) = count_next_c(c, inst) {
                lemma_reads_to_cm(q, v, moved(c, t, pos), count_stack(stack, x), f);
            }
        },
        Inst::LiteralAlt { first, count } => {
            match crate::vm::spec_lalt::lalt_spec(q.literals@, v.s, pos, first, count) {
                Some(e) => lemma_reads_to_cm(q, v, moved(c, c.pc + 1, e), stack, f),
                None => lemma_reads_back_to_cm(q, v, stack, f),
            }
        },
        Inst::AnyWide { nl } => {
            match wany_spec(q, v.s, pos, nl) {
                Some(e) => lemma_reads_to_cm(q, v, moved(c, c.pc + 1, e), stack, f),
                None => lemma_reads_back_to_cm(q, v, stack, f),
            }
        },
        Inst::NlWide => {
            match nlw_next(q, v, pos) {
                Some(e) => lemma_reads_to_cm(q, v, moved(c, c.pc + 1, e), stack, f),
                None => lemma_reads_back_to_cm(q, v, stack, f),
            }
        },
        Inst::RepeatOne { min, max, mode } => {
            assert(!crate::vm::nlrep::nlw_rep(q, c.pc));
            lemma_reads_rep_to_cm(q, v, c, rep_start(q, v.s, c.pc, pos, min, max, mode), stack, f);
        },
        Inst::Verb { .. } => {
            crate::vm::spec::lemma_verb_kind_m(q, c.pc);
            let n = mark_set(q, c);
            lemma_reads_to_cm(q, v, moved(n, c.pc + 1, pos), stack.push(ChoiceC::Verb(n)), f);
        },
        Inst::AtomicStart | Inst::AtomicEnd => {
            super::btutf::lemma_grp_reads(q, v, c, stack, fuel);
            match group_step(q, v, c, stack) {
                GroupNext::Go(n, st) => {
                    lemma_reads_to_cm(q, v, n, st, f);
                },
                GroupNext::Back(st) => {},
                GroupNext::Stuck => {},
            }
        },
        _ => {
            if local_item(inst) {
                match local_item_spec(q, v.s, pos, inst) {
                    Some(e) => lemma_reads_to_cm(q, v, moved(c, c.pc + 1, e), stack, f),
                    None => lemma_reads_back_to_cm(q, v, stack, f),
                }
            } else if state_inst(inst) {
                if let Some(n) = state_step(inst, c) {
                    lemma_reads_to_cm(q, v, n, stack, f);
                }
            }
        },
    }
}

/// [`lemma_reads_to_cm`] for backtracking.
pub(crate) proof fn lemma_reads_back_to_cm(q: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, fuel: nat)
    requires
        cm_ok(q),
        cm_insts(q),
        crate::vm::spec::one_skip_name(q),
        super::btutf::reads_back(q, v, stack, fuel),
    ensures
        reads_back_cm(q, v, stack, fuel),
    decreases fuel, 1nat,
{
    if stack.len() > 0 && stack.last() is Rec {
        lemma_rec_back_to_cm(q, v, stack, fuel);
        return;
    }
    reveal_with_fuel(super::btutf::reads_ascii, 1);
    reveal_with_fuel(super::btutf::reads_back, 1);
    reveal_with_fuel(super::btutf::reads_rep, 1);
    reveal_with_fuel(super::btutf::reads_grp, 1);
    reveal_with_fuel(super::btutf::reads_vback_m, 1);
    reveal_with_fuel(reads_ascii_cm, 1);
    reveal_with_fuel(reads_back_cm, 1);
    reveal_with_fuel(reads_rep_cm, 1);
    if stack.len() == 0 {
        return;
    }
    let rest = stack.drop_last();
    assert(rest =~= stack.subrange(0, stack.len() - 1));
    assert(stack[stack.len() - 1] == stack.last());
    match stack.last() {
        ChoiceC::At(x) => lemma_reads_to_cm(q, v, x, rest, fuel),
        ChoiceC::Rep(x, aux) => {
            if fuel > 0 {
                lemma_cm_frames(q, x);
                if 0 <= x.pc < q.insts@.len() && q.insts@[x.pc] is RepeatOne {
                    assert(cm_inst(q, x.pc));
                }
                assert(!crate::vm::nlrep::nl_rep(q, x.pc));
                assert(!crate::vm::xrep::xg_rep(q, x.pc));
                lemma_reads_rep_to_cm(q, v, x, rep_back(q, v.s, x.pc, x.pos, aux), rest, (fuel - 1) as nat);
            }
        },
        ChoiceC::Mark(x, k) => {
            lemma_cm_frames(q, x);
            if k is Atomic && fuel > 0 {
                assert(!crate::vm::spec_scs::is_restore(stack.last()));
                lemma_reads_back_to_cm(q, v, rest, (fuel - 1) as nat);
            }
        },
        ChoiceC::Rec(_) => {},
        ChoiceC::Verb(x) => {
            if fuel > 0 {
                let g = (fuel - 1) as nat;
                crate::vm::spec::lemma_verb_kind_m(q, x.pc);
                assert(rest.push(ChoiceC::Verb(x)) =~= stack);
                if crate::vm::spec::verb_kind(q, x.pc) is None {
                    super::btutf::lemma_reads_vback_m_unfold(q, v, rest, x, fuel);
                }
                match verb_kind_m(q, x.pc) {
                    Some(k) => {
                        if k is Branch || k is GroupEnd || k is Mark {
                            lemma_reads_back_to_cm(q, v, rest, g);
                        } else {
                            let b = verb_boundary(q, rest, k is Then, x.pc, 0);
                            crate::vm::spec::lemma_verb_boundary(q, rest, k is Then, x.pc, 0);
                            assert(cm_inst(q, x.pc));
                            assert(!(k is Then));
                            assert(crate::vm::spec::rv_free(q, x.pc)) by {
                                assert forall|s: int| 0 <= s < q.insts@.len() implies !(#[trigger] q.insts@[s] is LookStart) by {}
                            }
                            if crate::vm::spec::verb_kind(q, x.pc) is Some {
                                super::btutf_ctx::lemma_cut_static_rv(q, rest, x);
                            } else {
                                super::btutf_ctx::lemma_cut_static_rv_m(q, rest, x);
                            }
                            if b >= 0 {
                                assert(rest.subrange(0, b + 1) =~= stack.subrange(0, b + 1));
                                lemma_reads_back_to_cm(q, v, rest.subrange(0, b + 1), g);
                            }
                        }
                    },
                    None => {
                        match skip_named(q, x.pc) {
                            Some(n) => {
                                if skip_search(q, rest, n) is NotFound {
                                    // Both read sets go on over `rest`.
                                    lemma_reads_back_to_cm(q, v, rest, g);
                                } else if let SkipNext::Back(st) = skip_next(q, rest, n) {
                                    lemma_reads_back_to_cm(q, v, st, g);
                                }
                            },
                            None => {
                                if crate::vm::spec::inert_at(q, x.pc) {
                                    lemma_reads_back_to_cm(q, v, rest, g);
                                }
                            },
                        }
                    },
                }
            }
        },
    }
}

/// `btutf::reads_back` onto a `(*SKIP:NAME)`'s choice point `y` over
/// `rest` (BT-verbs-mu), in a program of [`cm_ok`]: with no recursion's
/// instruction, a search that finds the mark ends the attempt (no
/// lookaround, so no boundary stops the skip,
/// `spec_csm::lemma_boundary_no_look`), reading nothing more; beside
/// recursion (BT-verbs-mur, #2463) it may go back below the open call's
/// mark, reading there. One that finds none goes on below the choice
/// point, as the code's ignore template does, beside recursion too
/// (part 2).
pub(crate) proof fn lemma_reads_skipn_back(q: Program<u8>, v: AttemptView<u8>, rest: Seq<ChoiceC>, y: Config, f: nat)
    requires
        cm_ok(q),
        f >= 1,
        crate::vm::spec::verb_kind(q, y.pc) is None,
        skip_named(q, y.pc) is Some,
        skip_search(q, rest, skip_named(q, y.pc)->0) is NotFound ==> super::btutf::reads_back(q, v, rest, (f - 1) as nat),
        !crate::vm::spec::no_recurse(q) && !(skip_search(q, rest, skip_named(q, y.pc)->0) is NotFound) ==> (skip_next(
            q,
            rest,
            skip_named(q, y.pc)->0,
        ) matches SkipNext::Back(st) ==> super::btutf::reads_back(q, v, st, (f - 1) as nat)),
    ensures
        super::btutf::reads_back(q, v, rest.push(ChoiceC::Verb(y)), f),
{
    super::btutf::lemma_reads_vback_m_unfold(q, v, rest, y, f);
    crate::vm::spec::lemma_verb_kind_m(q, y.pc);
    let n = skip_named(q, y.pc)->0;
    assert(verb_kind_m(q, y.pc) is None) by {
        assert(crate::vm::spec::mark_name(q, y.pc) is None);
    }
    if let SkipFound::Mark(at) = skip_search(q, rest, n) {
        if crate::vm::spec::no_recurse(q) {
            crate::vm::spec::lemma_skip_search(q, rest, n);
            let x = snap(rest[at]);
            crate::vm::spec_csm::lemma_boundary_no_look(q, rest.subrange(0, at), x.pc, 0);
        }
    }
}

/// [`lemma_reads_to_cm`] after a repeat answered `r`.
pub(crate) proof fn lemma_reads_rep_to_cm(
    q: Program<u8>,
    v: AttemptView<u8>,
    c: Config,
    r: RepNext,
    stack: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        cm_ok(q),
        cm_insts(q),
        crate::vm::spec::one_skip_name(q),
        super::btutf::reads_rep(q, v, c, r, stack, fuel),
    ensures
        reads_rep_cm(q, v, c, r, stack, fuel),
    decreases fuel, 2nat,
{
    reveal_with_fuel(super::btutf::reads_ascii, 1);
    reveal_with_fuel(super::btutf::reads_back, 1);
    reveal_with_fuel(super::btutf::reads_rep, 1);
    reveal_with_fuel(super::btutf::reads_grp, 1);
    reveal_with_fuel(super::btutf::reads_vback_m, 1);
    reveal_with_fuel(reads_ascii_cm, 1);
    reveal_with_fuel(reads_back_cm, 1);
    reveal_with_fuel(reads_rep_cm, 1);
    match r {
        RepNext::Go(e, ch) => {
            lemma_reads_to_cm(q, v, moved(c, c.pc + 2, e), push_lift(stack, ch, c), fuel);
        },
        RepNext::Fail => lemma_reads_back_to_cm(q, v, stack, fuel),
        RepNext::Stuck => {},
    }
}

/// [`lemma_reads_to_cm`] at a call or a called group's end (BT-verbs-mur,
/// #2463): `btutf::reads_ascii` steps them as [`reads_call_cm`] and
/// [`reads_end_cm`] do (`btutf_rec::lemma_reads_rec`), so the reads of
/// where they go give the read set's.
#[verifier::spinoff_prover]
proof fn lemma_rec_to_cm(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        cm_ok(q),
        cm_insts(q),
        crate::vm::spec::one_skip_name(q),
        fuel >= 1,
        0 <= c.pc < q.insts@.len(),
        crate::vm::spec::recurse_inst(q.insts@[c.pc]),
        super::btutf::reads_ascii(q, v, c, stack, fuel),
    ensures
        reads_ascii_cm(q, v, c, stack, fuel),
    decreases (fuel - 1) as nat, 3nat,
{
    reveal_with_fuel(reads_ascii_cm, 1);
    let f = (fuel - 1) as nat;
    super::btutf_rec::lemma_reads_rec(q, v, c, stack, fuel);
    match q.insts@[c.pc] {
        Inst::Recurse { group, target, .. } => {
            assert(reads_ascii_cm(q, v, c, stack, fuel) == reads_call_cm(q, v, c, stack, f));
            if fuel >= call_cost(c, group) {
                lemma_reads_to_cm(
                    q,
                    v,
                    moved(c, target as int, c.pos),
                    stack.push(ChoiceC::Rec(c)),
                    (fuel - call_cost(c, group)) as nat,
                );
            }
        },
        Inst::GroupEnd { group } => {
            assert(reads_ascii_cm(q, v, c, stack, fuel) == reads_end_cm(q, v, c, stack, f));
            match ret_step(q, stack, group) {
                Some(Some((x, list))) => if fuel >= ret_cost(c, list) {
                    lemma_reads_to_cm(q, v, ret_config(x, c, list), stack.push(ChoiceC::Rec(c)), (fuel - ret_cost(c, list)) as nat);
                },
                Some(None) => lemma_reads_to_cm(q, v, moved(c, c.pc + 1, c.pos), stack, f),
                None => {},
            }
        },
        _ => {},
    }
}

/// [`lemma_reads_back_to_cm`] onto a recursion's mark (BT-verbs-mur,
/// #2463): both read sets drop it, the reads of the stack below it
/// (`btutf_rec::lemma_reads_rec_back`).
#[verifier::spinoff_prover]
proof fn lemma_rec_back_to_cm(q: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, fuel: nat)
    requires
        cm_ok(q),
        cm_insts(q),
        crate::vm::spec::one_skip_name(q),
        stack.len() > 0,
        stack.last() is Rec,
        super::btutf::reads_back(q, v, stack, fuel),
    ensures
        reads_back_cm(q, v, stack, fuel),
    decreases fuel, 0nat,
{
    reveal_with_fuel(reads_back_cm, 1);
    if fuel > 0 {
        let rest = stack.drop_last();
        assert(rest.push(stack.last()) =~= stack);
        super::btutf_rec::lemma_reads_rec_back(q, v, rest, stack.last()->Rec_0, fuel);
        lemma_reads_back_to_cm(q, v, rest, (fuel - 1) as nat);
    }
}
// ---- The search with marks' premises, in either mode ----

/// [`spec::at_ctx`] reads the instructions only: it holds of `q` as of
/// `p` when they have the same.
proof fn lemma_at_ctx_insts(p: Program<u8>, q: Program<u8>, ctx: Seq<int>, o: int, pc: int)
    requires
        q.insts == p.insts,
    ensures
        crate::vm::spec::at_ctx(q, ctx, o, pc) == crate::vm::spec::at_ctx(p, ctx, o, pc),
    decreases p.insts@.len() - pc,
{
    if 0 <= pc < p.insts@.len() && crate::vm::spec::verb_kind(p, pc) == Some(crate::vm::spec::VerbKind::GroupEnd) {
        if 0 <= o < ctx.len() {
            lemma_at_ctx_insts(p, q, ctx, ctx[o], pc + 1);
        }
    }
}

/// What the search with marks asks of its program's context map
/// (`spec_csm::ctx_marks`, `spec_csm::sk_csm`) holds of `nonutf(p)` as of
/// `p` (BT-verbs-mu): it reads the instructions only.
pub(crate) proof fn lemma_csm_nonutf(p: Program<u8>, ctx: Seq<int>)
    ensures
        crate::vm::spec_csm::ctx_marks(nonutf(p), ctx) == crate::vm::spec_csm::ctx_marks(p, ctx),
        crate::vm::spec_csm::sk_csm(nonutf(p), ctx) == crate::vm::spec_csm::sk_csm(p, ctx),
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    assert forall|k: int| #[trigger] crate::vm::spec::mark_name(q, k) == crate::vm::spec::mark_name(p, k) by {}
    assert forall|k: int| #[trigger] skip_named(q, k) == skip_named(p, k) by {}
    if crate::vm::spec_csm::ctx_marks(p, ctx) {
        assert forall|k: int| 0 <= k < q.insts@.len() && #[trigger] crate::vm::spec::mark_name(q, k) is Some implies crate::vm::spec::at_ctx(
            q,
            ctx,
            ctx[k],
            k + 1,
        ) by {
            assert(crate::vm::spec::mark_name(p, k) is Some);
            lemma_at_ctx_insts(p, q, ctx, ctx[k], k + 1);
        }
    }
    if crate::vm::spec_csm::ctx_marks(q, ctx) {
        assert forall|k: int| 0 <= k < p.insts@.len() && #[trigger] crate::vm::spec::mark_name(p, k) is Some implies crate::vm::spec::at_ctx(
            p,
            ctx,
            ctx[k],
            k + 1,
        ) by {
            assert(crate::vm::spec::mark_name(q, k) is Some);
            lemma_at_ctx_insts(p, q, ctx, ctx[k], k + 1);
        }
    }
    if crate::vm::spec_csm::ctx_skips(p, ctx) {
        assert forall|k: int| 0 <= k < q.insts@.len() && #[trigger] skip_named(q, k) is Some implies crate::vm::spec::at_ctx(
            q,
            ctx,
            ctx[k],
            k + 1,
        ) by {
            assert(skip_named(p, k) is Some);
            lemma_at_ctx_insts(p, q, ctx, ctx[k], k + 1);
        }
    }
    if crate::vm::spec_csm::ctx_skips(q, ctx) {
        assert forall|k: int| 0 <= k < p.insts@.len() && #[trigger] skip_named(p, k) is Some implies crate::vm::spec::at_ctx(
            p,
            ctx,
            ctx[k],
            k + 1,
        ) by {
            assert(skip_named(q, k) is Some);
            lemma_at_ctx_insts(p, q, ctx, ctx[k], k + 1);
        }
    }
    assert(crate::vm::spec_csm::ctx_marks(q, ctx) == crate::vm::spec_csm::ctx_marks(p, ctx));
    assert(crate::vm::spec_csm::ctx_skips(q, ctx) == crate::vm::spec_csm::ctx_skips(p, ctx));
    assert(q.insts@.len() == p.insts@.len());
    assert forall|k: int| 0 <= k < p.insts@.len() implies #[trigger] q.insts@[k] == p.insts@[k] by {}
    if crate::vm::spec::no_skip_name(p) {
        assert forall|k: int| 0 <= k < q.insts@.len() implies #[trigger] skip_named(q, k) is None by {
            assert(skip_named(p, k) is None);
        }
    }
    if crate::vm::spec::no_skip_name(q) {
        assert forall|k: int| 0 <= k < p.insts@.len() implies #[trigger] skip_named(p, k) is None by {
            assert(skip_named(q, k) is None);
        }
    }
    assert(crate::vm::spec::no_look(q) == crate::vm::spec::no_look(p));
    assert(crate::vm::spec::no_recurse(q) == crate::vm::spec::no_recurse(p));
}

/// The sites a `(*SKIP:NAME)` scans for (`btskipn::sites_below`) read
/// the instructions and the verb names only: the same in `q` as in `p`
/// when those are (BT-verbs-mu).
pub(crate) proof fn lemma_sites_same(p: Program<u8>, q: Program<u8>, sitek: Seq<int>, nm: u32, t: int)
    requires
        q.insts == p.insts,
        q.verb_names == p.verb_names,
    ensures
        super::btskipn::sites_below(q, sitek, nm, t) == super::btskipn::sites_below(p, sitek, nm, t),
    decreases t,
{
    if t > 0 {
        assert(super::btskipn::skip_site(q, sitek, nm, t - 1) == super::btskipn::skip_site(p, sitek, nm, t - 1));
        lemma_sites_same(p, q, sitek, nm, t - 1);
    }
}

/// The answer of the code of a UTF program `p` of [`mark_u`] whose
/// `(*SKIP:NAME)`s name one mark (BT-verbs-mu), laid out with the bail
/// class, for a search of one start at or past the floor: the code runs
/// `nonutf(p)`, and the run with static boundaries and marks
/// `btnative::searched_m` states, whose reads were below 0x80
/// (`btutf::reads_ascii`), is the run with marks of `nonutf(p)`
/// (`btcall::lemma_run_csm_start_m`, beside recursion too), which read
/// below 0x80 in the run with marks' read set ([`lemma_reads_to_cm`]),
/// so is `p`'s ([`lemma_run_view_cm`]). Recursion is taken since
/// BT-verbs-mur part 2 (#2463), with the verbs `btcall::rec_verbs_m`
/// admits.
pub(crate) proof fn lemma_mark_answers_u(
    p: Program<u8>,
    v: AttemptView<u8>,
    at: int,
    n: int,
    s: int,
    fd: crate::vm::spec::Found,
    mp: crate::vm::spec::MarkPair,
    l0: int,
    ctx: Seq<int>,
    vo: Option<crate::vm::spec::Ended>,
)
    requires
        mark_u(p),
        crate::vm::spec::one_skip_name(p),
        // BT-verbs-mur part 2 (#2463): or, beside recursion, the verbs
        // `btrecurse::lemma_rec_marks` gives of the code's program.
        crate::vm::spec::no_recurse(p) || super::btcall::rec_verbs_m(nonutf(p)),
        crate::vm::spec_vlb::no_vlb(nonutf(p)),
        0 <= v.floor <= at,
        crate::vm::spec::ctx_ok(nonutf(p), ctx),
        crate::vm::spec_csm::ctx_marks(p, ctx),
        crate::vm::spec_csm::sk_csm(p, ctx),
        super::btnative::searched_m(nonutf(p), v, at, n, s, fd, mp, l0, ctx, vo, true),
    ensures
        s == 1 ==> exists|m: nat|
            m <= n && #[trigger] vm_run_cm(p, v, l0, crate::vm::exec::start_config(p, at), Seq::<ChoiceC>::empty(), m) == Some(
                (crate::vm::spec::Ended::Match(fd), mp),
            ),
        s == 0 ==> exists|m: nat|
            m <= n && #[trigger] vm_run_cm(p, v, l0, crate::vm::exec::start_config(p, at), Seq::<ChoiceC>::empty(), m) == Some(
                (
                    match vo {
                        Some(o) => o,
                        None => crate::vm::spec::Ended::NoMatch,
                    },
                    crate::vm::spec::MarkPair { mark: 0, last: mp.last },
                ),
            ),
{
    let q = nonutf(p);
    let e = Seq::<ChoiceC>::empty();
    let c = crate::vm::exec::start_config(p, at);
    assert(crate::vm::exec::start_config(q, at) == c);
    lemma_mark_u_nonutf(p);
    lemma_csm_nonutf(p, ctx);
    assert(q.insts == p.insts);
    if crate::vm::spec::no_recurse(p) {
        assert(crate::vm::spec::no_recurse(q)) by {
            assert forall|k: int| 0 <= k < q.insts@.len() implies !crate::vm::spec::recurse_inst(#[trigger] q.insts@[k]) by {
                assert(!crate::vm::spec::recurse_inst(p.insts@[k]));
            }
        }
    }
    assert(places_ge(p, c, e, v.floor));
    assert(frames_ok(q, v.s, e));
    assert(crate::vm::spec_napl::no_closed(e));
    if s == 1 {
        let m = choose|m: nat|
            m <= n && #[trigger] crate::vm::spec_csm::vm_run_csm(q, ctx, v, l0, c, e, m) == Some((crate::vm::spec::Ended::Match(fd), mp))
                && super::btutf::reads_ascii(q, v, c, e, m);
        super::btcall::lemma_run_csm_start_m(q, ctx, v, l0, c, m);
        lemma_reads_to_cm(q, v, c, e, m);
        lemma_run_view_cm(p, v, l0, c, e, m);
        assert(vm_run_cm(p, v, l0, c, e, m) == Some((crate::vm::spec::Ended::Match(fd), mp)));
    }
    if s == 0 {
        let o = (
            match vo {
                Some(o) => o,
                None => crate::vm::spec::Ended::NoMatch,
            },
            crate::vm::spec::MarkPair { mark: 0, last: mp.last },
        );
        let m = choose|m: nat|
            m <= n && #[trigger] crate::vm::spec_csm::vm_run_csm(q, ctx, v, l0, c, e, m) == Some(o) && super::btutf::reads_ascii(
                q,
                v,
                c,
                e,
                m,
            );
        super::btcall::lemma_run_csm_start_m(q, ctx, v, l0, c, m);
        lemma_reads_to_cm(q, v, c, e, m);
        lemma_run_view_cm(p, v, l0, c, e, m);
        assert(vm_run_cm(p, v, l0, c, e, m) == Some(o));
    }
}

} // verus!
