//! The read-set bridge over recursion (BT-u-rec, #1727's second slice,
//! docs/jit.md section 3.12): a UTF program with calls (`Recurse`) and
//! called groups' ends (`GroupEnd`) gets native backtracking code with the
//! bail class, as a condition's and a counted group's do (BT-u-cv).
//!
//! Neither instruction reads a unit, and each steps alike in either mode:
//! a call pushes its mark and goes into the group at the same place, a
//! `GroupEnd` finds the innermost open call over the stack
//! (`spec::ret_step`, which reads the program's instructions and return
//! lists only) and returns from it or goes on past itself, and
//! backtracking onto a recursion's mark drops it. So the read set
//! ([`btutf::reads_ascii`](super::btutf::reads_ascii)) follows
//! `vm_run_cv` through them ([`reads_call`], [`reads_end`],
//! [`reads_rec_back`]), each template's step keeps it
//! ([`lemma_reads_rec`], `btrecrun`), and the bridge over `vm_run_cv`
//! ([`lemma_run_view_cvr`]) carries a run of `nonutf(p)` whose reads are
//! below 0x80 to `p`'s for a program of [`cv_okr`]: `btutf`'s
//! [`cv_okl`](super::btutf::cv_okl) with recursion's instructions. A
//! recursion's mark is a place at the position, at or past the floor.
//! Since BT-verbs-ur (#2171) the unnamed cutting verbs `spec::rv_verbs`
//! admits go across too: a verb pushes its choice point
//! ([`lemma_verb_view_cvr`]), and backtracking onto it cuts at the same
//! boundary in either mode ([`lemma_verb_back_cvr`]), so an attempt that
//! ends with a verb's outcome ends so in both. (The proof that a run
//! with no such verb ends with no verb's outcome, `lemma_cvr_ends`, had
//! no caller left and is gone.)

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btsim::nonutf;
#[cfg(verus_keep_ghost)]
use super::btsim::{nl_unit, reads_nl};
#[cfg(verus_keep_ghost)]
use super::btutf::{
    anchors_okl, cv_okl, frame_ok, frames_ok, greedy_at, lemma_anchor_ascii, lemma_cv_okl_nonutf,
    lemma_frames_push, lemma_look1_view, lemma_okl_no_group, lemma_step_ref, lemma_step_rep_back,
    lemma_step_rep_start, lemma_step_ucp_wb, lemma_step_wb, look1_utf_at, places_ge, places_le,
    reads_ascii, reads_back, reads_rep, rep_frame_ok, rep_ge,
};
// BT-grp-ur (#2149): atomic and lookaround groups beside recursion.
#[cfg(verus_keep_ghost)]
use super::btutf::{anchors_okc, lemma_cv_stuck, lemma_group_same_c, lemma_okc_groups, reads_grp};
#[cfg(verus_keep_ghost)]
use super::btutfg::{anchors_okg, lemma_group_ge, lemma_look_g_same, lemma_okg_nonutf};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Inst, Program, RepeatMode};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, Choice, ChoiceC, Config, Ended, RepNext, anchor_spec, boundary_spec, call_cost,
    calls_c, cond_next_r, count_inst, count_next_c, count_stack, lemma_item_moves,
    lemma_no_group_stuck, lemma_no_look_c, lemma_rep_local_moves, lemma_take_bounds, lift,
    local_item, local_item_spec, look1_at, look1_holds, match_ok, moved, no_look_c, no_recurse,
    push_lift, rec_open, ref_next_c, rep_back, rep_local, rep_start, ret_config, ret_cost,
    ret_step, snap, state_inst, state_step, state_view, ucp_boundary_spec, vm_back_cv, vm_rep_cv,
    vm_run_cv,
};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::units::CodeUnit;

verus! {

// ---- The read set through recursion ----

/// [`reads_ascii`]'s step at a call (`vm_run_cv`'s `Recurse` arm), `f`
/// the fuel past the step's one unit: its mark pushed, the reads of the
/// group from the same place, for the call's cost in fuel. A call reads
/// no unit.
pub(crate) open spec fn reads_call(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, f: nat) -> bool
    decreases f, 3nat,
{
    match q.insts@[c.pc] {
        Inst::Recurse { group, target, .. } => if f + 1 >= call_cost(c, group) {
            reads_ascii(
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

/// [`reads_ascii`]'s step at a called group's end (`vm_run_cv`'s
/// `GroupEnd` arm), `f` the fuel past the step's one unit: the reads of
/// the return ([`ret_step`]) with its mark pushed, for its cost in fuel,
/// or of the way on past the `GroupEnd`. A `GroupEnd` reads no unit.
pub(crate) open spec fn reads_end(q: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, f: nat) -> bool
    decreases f, 3nat,
{
    match q.insts@[c.pc] {
        Inst::GroupEnd { group } => match ret_step(q, stack, group) {
            Some(Some((x, list))) => if f + 1 >= ret_cost(c, list) {
                reads_ascii(q, v, ret_config(x, c, list), stack.push(ChoiceC::Rec(c)), (f + 1 - ret_cost(c, list)) as nat)
            } else {
                true
            },
            Some(None) => reads_ascii(q, v, moved(c, c.pc + 1, c.pos), stack, f),
            None => true,
        },
        _ => true,
    }
}

/// [`reads_back`] onto a recursion's mark (`vm_back_cv`'s `Rec` arm):
/// dropped, the reads of backtracking below it.
pub(crate) open spec fn reads_rec_back(q: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, fuel: nat) -> bool
    decreases fuel, 0nat,
{
    if fuel == 0 {
        true
    } else {
        reads_back(q, v, stack.drop_last(), (fuel - 1) as nat)
    }
}

/// [`reads_ascii`] unfolded at a call and a called group's end, and
/// [`reads_back`] onto a recursion's mark: each the reads of where it
/// goes, as `vm_run_cv` and `vm_back_cv` step (BT-u-rec).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reads_rec(q: Program<u8>, v: AttemptView<u8>, c: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= c.pc < q.insts@.len(),
    ensures
        q.insts@[c.pc] matches Inst::Recurse { group, target, .. } ==> reads_ascii(q, v, c, st, f) == if f >= call_cost(
            c,
            group,
        ) {
            reads_ascii(q, v, moved(c, target as int, c.pos), st.push(ChoiceC::Rec(c)), (f - call_cost(c, group)) as nat)
        } else {
            true
        },
        q.insts@[c.pc] matches Inst::GroupEnd { group } ==> reads_ascii(q, v, c, st, f) == match ret_step(q, st, group) {
            Some(Some((x, list))) => if f >= ret_cost(c, list) {
                reads_ascii(q, v, ret_config(x, c, list), st.push(ChoiceC::Rec(c)), (f - ret_cost(c, list)) as nat)
            } else {
                true
            },
            Some(None) => reads_ascii(q, v, moved(c, c.pc + 1, c.pos), st, (f - 1) as nat),
            None => true,
        },
{
    reveal_with_fuel(reads_ascii, 1);
    let g = (f - 1) as nat;
    assert(g + 1 == f);
    if q.insts@[c.pc] is Recurse {
        assert(reads_ascii(q, v, c, st, f) == reads_call(q, v, c, st, g));
    }
    if q.insts@[c.pc] is GroupEnd {
        assert(reads_ascii(q, v, c, st, f) == reads_end(q, v, c, st, g));
    }
}

/// [`reads_back`] onto a recursion's mark: the reads of backtracking
/// below it, one unit of fuel on.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reads_rec_back(q: Program<u8>, v: AttemptView<u8>, rest: Seq<ChoiceC>, y: Config, f: nat)
    requires
        f >= 1,
    ensures
        reads_back(q, v, rest.push(ChoiceC::Rec(y)), f) == reads_back(q, v, rest, (f - 1) as nat),
{
    reveal_with_fuel(reads_back, 1);
    let st = rest.push(ChoiceC::Rec(y));
    assert(st.drop_last() =~= rest);
    assert(st.last() == ChoiceC::Rec(y));
    assert(reads_back(q, v, st, f) == reads_rec_back(q, v, st, f));
    assert(reads_rec_back(q, v, st, f) == reads_back(q, v, st.drop_last(), (f - 1) as nat));
}

// ---- The programs ----

/// What the read-set bridge over `vm_run_cv` with recursion
/// ([`lemma_run_view_cvr`]) asks of a UTF program: `btutf::cv_okl`'s
/// programs, with calls, called groups' ends and recursion conditions
/// too (BT-condR-u: a recursion condition reads the innermost open call
/// over the stack, the same in either mode, [`lemma_cond_next_r_mode`]).
/// Its verbs are unnamed `(*ACCEPT)`s (`spec::accept_at`, BT-accept-u
/// S2, #2120), whose step reads no unit and is the same in either mode
/// ([`lemma_accept_view_cvr`]), and (BT-verbs-ur, #2171) the unnamed
/// cutting verbs `spec::rv_verbs` admits: `(*COMMIT)`, `(*PRUNE)` and
/// `(*SKIP)` outside negative lookarounds and assertion conditions,
/// `(*THEN)` outside every lookaround in a program with no `(*THEN)`
/// alternative's marker. Each pushes its choice point and reads no unit
/// ([`lemma_verb_view_cvr`]); backtracking onto one cuts at the same
/// boundary in either mode, none or the open call's mark, which is its
/// static one under every context map (`spec::lemma_rv_boundary`,
/// `btutf_ctx::lemma_cut_static_rv`; [`lemma_verb_back_cvr`]). Its
/// anchors are `btutfg::anchors_okg`'s
/// (BT-grp-ur, #2149): beside one-step lookarounds, atomic groups and
/// lookaround groups (`spec::look_g_at`), whose steps read no unit but a
/// lookbehind's walk back, which the code bails on at a unit at or above
/// 0x80 (BT-lbu-c, `btutfg::grp_back`), and are then the same in either
/// mode over any stack, recursion's marks included
/// ([`lemma_grp_view_cvr`]); no assertion condition. Its callout points
/// (BT-callout-ur, #2332) step as a `Jump` to the next instruction in
/// either mode, reading no unit (`spec::vm_run_cv`'s Callout step).
pub(crate) open spec fn cv_okr<U: CodeUnit>(p: Program<U>) -> bool {
    &&& anchors_okg(p)
    &&& crate::vm::spec::rv_verbs(p)
    &&& forall|k: int|
        0 <= k < p.insts@.len() ==> (#[trigger] p.insts@[k] is Verb ==> crate::vm::spec::accept_at(p, k)
            || crate::vm::spec::verb_kind(p, k) is Some) && !(
        p.insts@[k] is ScriptRun) && !(p.insts@[k] is ExtGrapheme) && !(p.insts@[k] is AnyNewline)
        // VS-nlw-rep: nor a repeated `NlWide` (`btutf::cv_okl`'s).
        && !(p.insts@[k] is NlWide && k > 0 && p.insts@[k - 1] is RepeatOne)
}

/// BT-grp-ur: [`anchors_okg`] is one of [`anchors_okc`].
pub(crate) proof fn lemma_okg_okc(p: Program<u8>)
    requires
        anchors_okg(p),
    ensures
        anchors_okc(p),
{
}

/// [`cv_okr`] with no recursion's instruction is [`cv_okl`].
pub(crate) proof fn lemma_cvr_okl(p: Program<u8>)
    requires
        cv_okr(p),
        no_recurse(p),
    ensures
        cv_okl(p),
{
    lemma_okg_okc(p);
    // BT-accept-u S2, BT-verbs-ur: its verbs are unnamed `(*ACCEPT)`s
    // and verbs `spec::verb_kind` names, so `btutf::verbs_ua`'s.
    assert(super::btutf::verbs_ua(p)) by {
        assert forall|k: int| 0 <= k < p.insts@.len() && #[trigger] p.insts@[k] is Verb implies crate::vm::spec::verb_kind(p, k)
            is Some || crate::vm::spec::accept_at(p, k) by {}
    }
    assert forall|k: int| 0 <= k < p.insts@.len() implies (#[trigger] p.insts@[k] is Verb ==> super::btutf::verbs_ua(p))
        && !crate::vm::spec::recurse_inst(p.insts@[k]) && !(p.insts@[k] is ScriptRun) && !(p.insts@[k] is ExtGrapheme)
        && !crate::vm::xrep::xg_rep(p, k) && !(p.insts@[k] is AnyNewline) by {
        // BT-X: nor a `\X` repeat's item after it.
        if k + 1 < p.insts@.len() {
            assert(!(p.insts@[k + 1] is ExtGrapheme));
        }
    }
}

/// BT-verbs-ur (#2171): `spec::rv_verbs` reads the instructions only.
pub(crate) proof fn lemma_rv_insts<U>(p: Program<U>, q: Program<U>)
    requires
        p.insts == q.insts,
        crate::vm::spec::rv_verbs(p),
    ensures
        crate::vm::spec::rv_verbs(q),
{
    assert forall|k: int| 0 <= k < q.insts@.len() && #[trigger] crate::vm::spec::verb_kind(q, k) is Some implies crate::vm::spec::rv_verb(
        q,
        k,
    ) by {
        assert(crate::vm::spec::verb_kind(q, k) == crate::vm::spec::verb_kind(p, k));
        assert(crate::vm::spec::rv_verb(p, k));
        assert(crate::vm::spec::rv_free(q, k) == crate::vm::spec::rv_free(p, k));
        assert forall|j: int| 0 <= j < q.insts@.len() implies #[trigger] crate::vm::spec::verb_kind(q, j)
            == crate::vm::spec::verb_kind(p, j) by {}
        assert(crate::vm::spec::rv_then(q, k) == crate::vm::spec::rv_then(p, k));
    }
}

/// A program of [`cv_okr`] has no assertion condition, in either mode.
pub(crate) proof fn lemma_cvr_no_look_c(p: Program<u8>)
    requires
        cv_okr(p),
    ensures
        no_look_c(p),
        no_look_c(nonutf(p)),
{
    let q = nonutf(p);
    assert forall|k: int| 0 <= k < p.insts@.len() implies !#[trigger] crate::vm::spec::look_c_at(p, k) && !crate::vm::spec::look_c_at(
        q,
        k,
    ) by {
        assert(q.insts@[k] == p.insts@[k]);
        if p.insts@[k] is LookStart {
            // BT-grp-ur: a one-step lookaround or a group.
            lemma_look_g_same(p, k);
            crate::vm::spec::lemma_look_g_not_c(p, k);
            crate::vm::spec::lemma_look_g_not_c(q, k);
            if !crate::vm::spec::look_g_at(p, k) {
                assert(look1_utf_at(p, k));
            }
        }
    }
    assert forall|k: int| 0 <= k < q.insts@.len() implies !#[trigger] crate::vm::spec::look_c_at(q, k) by {
        assert(!crate::vm::spec::look_c_at(q, k));
    }
}

/// [`cv_okr`] of `p` holds of `nonutf(p)`.
pub(crate) proof fn lemma_cvr_nonutf(p: Program<u8>)
    requires
        cv_okr(p),
    ensures
        cv_okr(nonutf(p)),
        no_recurse(p) == no_recurse(nonutf(p)),
{
    let q = nonutf(p);
    assert(q.insts == p.insts && q.literals == p.literals && q.newline == p.newline && q.ucp == p.ucp
        && q.extra_options == p.extra_options && q.tables == p.tables);
    // BT-grp-ur: `btutfg::lemma_okg_nonutf`.
    lemma_okg_nonutf(p);
    assert(no_recurse(p) == no_recurse(q)) by {
        if no_recurse(p) {
            assert forall|k: int| 0 <= k < q.insts@.len() implies !crate::vm::spec::recurse_inst(#[trigger] q.insts@[k]) by {
                assert(q.insts@[k] == p.insts@[k]);
            }
        }
        if no_recurse(q) {
            assert forall|k: int| 0 <= k < p.insts@.len() implies !crate::vm::spec::recurse_inst(#[trigger] p.insts@[k]) by {
                assert(q.insts@[k] == p.insts@[k]);
            }
        }
    }
    // BT-verbs-ur: its verbs read the instructions only.
    lemma_rv_insts(p, q);
    assert forall|k: int| 0 <= k < q.insts@.len() implies (#[trigger] q.insts@[k] is Verb ==> crate::vm::spec::accept_at(q, k)
        || crate::vm::spec::verb_kind(q, k) is Some) && !(q.insts@[k] is ScriptRun) && !(q.insts@[k] is ExtGrapheme) && !(q.insts@[k] is AnyNewline) by {
        assert(q.insts@[k] == p.insts@[k]);
    }
}

/// A condition's step reads the program's instructions, its lists, the
/// slots and the innermost open call ([`rec_open`]) only: the same in
/// either mode (BT-condR-u).
pub(crate) proof fn lemma_cond_next_r_mode(p: Program<u8>, c: Config, stack: Seq<ChoiceC>, inst: Inst)
    ensures
        cond_next_r(nonutf(p), c, stack, inst) == cond_next_r(p, c, stack, inst),
{
    let q = nonutf(p);
    assert(q.insts == p.insts && q.lists == p.lists);
    lemma_rec_open_mode(p, stack, 0);
    assert(no_recurse(p) == no_recurse(q)) by {
        if no_recurse(p) {
            assert forall|k: int| 0 <= k < q.insts@.len() implies !crate::vm::spec::recurse_inst(#[trigger] q.insts@[k]) by {
                assert(q.insts@[k] == p.insts@[k]);
            }
        }
        if no_recurse(q) {
            assert forall|k: int| 0 <= k < p.insts@.len() implies !crate::vm::spec::recurse_inst(#[trigger] p.insts@[k]) by {
                assert(q.insts@[k] == p.insts@[k]);
            }
        }
    }
    assert(crate::vm::spec::rec_group_c(q, stack) == crate::vm::spec::rec_group_c(p, stack));
}

/// The innermost open call ([`rec_open`]) reads the program's
/// instructions only: the same in either mode.
proof fn lemma_rec_open_mode(p: Program<u8>, stack: Seq<ChoiceC>, d: nat)
    ensures
        rec_open(nonutf(p), stack, d) == rec_open(p, stack, d),
    decreases stack.len(),
{
    let q = nonutf(p);
    if stack.len() > 0 {
        let s = stack.drop_last();
        assert(forall|x: Config| calls_c(q, x) == calls_c(p, x));
        lemma_rec_open_mode(p, s, d + 1);
        if d > 0 {
            lemma_rec_open_mode(p, s, (d - 1) as nat);
        }
        lemma_rec_open_mode(p, s, d);
    }
}

/// A called group's end steps alike in either mode ([`ret_step`]).
pub(crate) proof fn lemma_ret_step_mode(p: Program<u8>, stack: Seq<ChoiceC>, group: u32)
    ensures
        ret_step(nonutf(p), stack, group) == ret_step(p, stack, group),
{
    lemma_rec_open_mode(p, stack, 0);
    assert(nonutf(p).insts == p.insts && nonutf(p).lists == p.lists);
}

// ---- Places ----

/// [`places_ge`] of a stack with a choice point pushed, at a place at
/// least `m` (`btutf`'s, which is private there).
proof fn lemma_ge_push_r<U>(p: Program<U>, c: Config, stack: Seq<ChoiceC>, ch: ChoiceC, n: Config, m: int)
    requires
        places_ge(p, c, stack, m),
        n.pos >= m,
        snap(ch).pos >= m,
        ch matches ChoiceC::Rep(x, aux) ==> (greedy_at(p, x.pc) ==> aux >= m),
    ensures
        places_ge(p, n, stack.push(ch), m),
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

/// A `RepeatOne`'s step from a position at least `m` is [`rep_ge`]
/// (`btutf`'s, private there).
proof fn lemma_rep_start_ge_r(p: Program<u8>, s: Seq<u8>, pc: int, pos: int, min: u32, max: u32, mode: RepeatMode, m: int)
    requires
        pos >= m,
        p.insts@[pc] == (Inst::RepeatOne { min, max, mode }),
    ensures
        rep_ge(p, rep_start(p, s, pc, pos, min, max, mode), m),
{
    if rep_local(p, pc) {
        lemma_rep_local_moves(p, pc);
        let item = p.insts@[pc + 1];
        lemma_take_bounds(p, s, item, pos, crate::vm::spec::rep_want(min, max, mode));
        lemma_take_bounds(p, s, item, pos, min as nat);
    }
}

/// Backtracking onto a choice point at least `m` is [`rep_ge`]
/// (`btutf`'s, private there).
proof fn lemma_rep_back_ge_r(p: Program<u8>, s: Seq<u8>, pc: int, pos: int, aux: int, m: int)
    requires
        pos >= m,
        greedy_at(p, pc) ==> aux >= m,
    ensures
        rep_ge(p, rep_back(p, s, pc, pos, aux), m),
{
    if rep_local(p, pc) {
        lemma_rep_local_moves(p, pc);
        assert(0 <= pc < p.insts@.len()) by {
            reveal(crate::vm::spec::rep_local);
        }
        let item = p.insts@[pc + 1];
        lemma_item_moves(p, s, pos, item);
    }
}

// ---- The bridge over `vm_run_cv` with recursion ----

/// The bridge over a read set over `vm_run_cv` with recursion (BT-u-rec):
/// `btutf::lemma_run_view_cv` for a program of [`cv_okr`]. A call and a
/// called group's end read no unit and step alike in either mode
/// ([`lemma_ret_step_mode`]); the mark each pushes is a place at the
/// position, so at or past the floor, and a return goes on at the
/// position too.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_view_cvr(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        cv_okr(p),
        0 <= v.floor,
        places_ge(p, c, stack, v.floor),
        frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_napl::no_closed(stack),
        reads_ascii(nonutf(p), v, c, stack, fuel),
    ensures
        vm_run_cv(nonutf(p), v, c, stack, fuel) == vm_run_cv(p, v, c, stack, fuel),
    decreases fuel, 0nat,
{
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(reads_ascii, 1);
    let q = nonutf(p);
    if fuel == 0 || !(0 <= c.pc < p.insts@.len()) {
        return;
    }
    let f = (fuel - 1) as nat;
    let inst = p.insts@[c.pc];
    let pos = c.pos;
    let m = v.floor;
    assert(q.insts@[c.pc] == inst);
    assert(q.insts == p.insts);
    if inst is Verb {
        // An unnamed `(*ACCEPT)` (BT-accept-u S2): [`lemma_accept_view_cvr`]'s;
        // an unnamed cutting verb (BT-verbs-ur): [`lemma_verb_view_cvr`]'s.
        if crate::vm::spec::accept_at(p, c.pc) {
            lemma_accept_view_cvr(p, v, c, stack, f);
        } else {
            lemma_verb_view_cvr(p, v, c, stack, f);
        }
        return;
    }
    assert(!(inst is Verb) && !(inst is ScriptRun) && !(inst is ExtGrapheme) && !(inst is AnyNewline));
    assert(look1_at(q, c.pc) == look1_at(p, c.pc));
    if inst is AtomicStart || inst is AtomicEnd || inst is LookEnd || inst is LookStart && !look1_at(p, c.pc) {
        // BT-grp-ur: a group's start or end: [`lemma_grp_view_cvr`]'s.
        assert(!local_item(inst) && !state_inst(inst));
        assert(reads_grp(q, v, c, stack, f));
        lemma_grp_view_cvr(p, v, c, stack, f);
        return;
    }
    lemma_okg_okc(p);
    lemma_okc_groups(p);
    crate::vm::spec_napl::lemma_no_closed(stack);
    lemma_cv_stuck(p, v, c, stack);
    lemma_cv_stuck(q, v, c, stack);
    lemma_cvr_no_look_c(p);
    lemma_no_look_c(p, v, c, stack);
    lemma_no_look_c(q, v, c, stack);
    assert(crate::vm::spec::verb_kind(p, c.pc) is None && crate::vm::spec::verb_kind(q, c.pc) is None);
    assert(!crate::vm::spec::accept_at(p, c.pc) && !crate::vm::spec::accept_at(q, c.pc));
    match inst {
        Inst::Jump(t) => lemma_run_view_cvr(p, v, moved(c, t as int, pos), stack, f),
        // BT-callout-ur (#2332): a callout point reads no unit and goes
        // on to the next instruction in either mode, as a `Jump`.
        Inst::Callout(_) => lemma_run_view_cvr(p, v, moved(c, c.pc + 1, pos), stack, f),
        Inst::Split { first, second } => {
            let ch = ChoiceC::At(moved(c, second as int, pos));
            lemma_frames_push(q, v.s, stack, ch);
            lemma_ge_push_r(p, c, stack, ch, moved(c, first as int, pos), m);
            lemma_run_view_cvr(p, v, moved(c, first as int, pos), stack.push(ch), f);
        },
        Inst::Fail => lemma_back_view_cvr(p, v, stack, f),
        Inst::Match => if !match_ok(state_view(v, c), pos) {
            lemma_back_view_cvr(p, v, stack, f);
        },
        Inst::Assert(a) => {
            assert(reads_nl(a) ==> nl_unit(p.newline) < 256);
            lemma_anchor_ascii(a, v.s, v.whole, v.true_end, v.notbol, v.noteol, v.start_offset, p.newline, pos);
            if anchor_spec(a, v.s, v.whole, v.true_end, v.notbol, v.noteol, v.start_offset, q.newline, false, pos) {
                lemma_run_view_cvr(p, v, moved(c, c.pc + 1, pos), stack, f);
            } else {
                lemma_back_view_cvr(p, v, stack, f);
            }
        },
        Inst::WordBoundary { negated } => {
            lemma_step_wb(p.tables, v.s, v.floor, pos, negated);
            if boundary_spec(q.tables, v.s, v.floor, false, pos, negated) {
                lemma_run_view_cvr(p, v, moved(c, c.pc + 1, pos), stack, f);
            } else {
                lemma_back_view_cvr(p, v, stack, f);
            }
        },
        Inst::UcpWordBoundary { negated } => {
            lemma_step_ucp_wb(v.s, v.floor, pos, negated);
            if ucp_boundary_spec(v.s, v.floor, false, pos, negated) {
                lemma_run_view_cvr(p, v, moved(c, c.pc + 1, pos), stack, f);
            } else {
                lemma_back_view_cvr(p, v, stack, f);
            }
        },
        Inst::LookStart { .. } => {
            super::btutfg::lemma_okg_look1(p, c.pc);
            assert(look1_utf_at(p, c.pc));
            lemma_look1_view(p, v, c.pc, pos);
            if look1_holds(q, v, c.pc, pos) {
                lemma_run_view_cvr(p, v, moved(c, c.pc + 3, pos), stack, f);
            } else {
                lemma_back_view_cvr(p, v, stack, f);
            }
        },
        Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } => {
            lemma_step_ref(p, v, c, inst);
            crate::vm::spec::lemma_ref_next_ge(q, v, c, inst);
            match ref_next_c(q, v, c, inst) {
                Some(Some(e)) => {
                    assert(e >= pos);
                    lemma_run_view_cvr(p, v, moved(c, c.pc + 1, e), stack, f);
                },
                Some(None) => lemma_back_view_cvr(p, v, stack, f),
                None => {},
            }
        },
        // A condition on the capture state or on the recursion
        // (BT-condR-u): the same branch in either mode.
        Inst::Cond { .. } => {
            lemma_cond_next_r_mode(p, c, stack, inst);
            if let Some(t) = cond_next_r(q, c, stack, inst) {
                lemma_run_view_cvr(p, v, moved(c, t, pos), stack, f);
            }
        },
        Inst::Repeat { .. } | Inst::NullCheck { .. } => {
            if let Some((t, x)) = count_next_c(c, inst) {
                if let Some(y) = x {
                    let ch = ChoiceC::At(y);
                    assert(y.pos == pos);
                    lemma_frames_push(q, v.s, stack, ch);
                    lemma_ge_push_r(p, c, stack, ch, moved(c, t, pos), m);
                }
                lemma_run_view_cvr(p, v, moved(c, t, pos), count_stack(stack, x), f);
            }
        },
        Inst::Recurse { .. } | Inst::GroupEnd { .. } => lemma_rec_view_cvr(p, v, c, stack, fuel),
        Inst::RepeatOne { min, max, mode } => {
            lemma_step_rep_start(p, v.s, m, c.pc, pos, min, max, mode);
            lemma_rep_start_ge_r(p, v.s, c.pc, pos, min, max, mode, m);
            lemma_rep_view_cvr(p, v, c, rep_start(q, v.s, c.pc, pos, min, max, mode), stack, f);
        },
        // BT-wide: a `LiteralAlt` steps the same in either mode.
        Inst::LiteralAlt { first, count } => {
            crate::vm::spec_lalt::lemma_lalt_moves(q.literals@, v.s, pos, first, count);
            match crate::vm::spec_lalt::lalt_spec(q.literals@, v.s, pos, first, count) {
                Some(e) => lemma_run_view_cvr(p, v, moved(c, c.pc + 1, e), stack, f),
                None => lemma_back_view_cvr(p, v, stack, f),
            }
        },
        // VS-wany: an `AnyWide` steps the same in either mode.
        Inst::AnyWide { nl } => {
            crate::vm::spec::lemma_wany_mode(q, p, v.s, pos, nl);
            crate::vm::spec::lemma_wany_moves(q, v.s, pos, nl);
            match crate::vm::spec::wany_spec(q, v.s, pos, nl) {
                Some(e) => lemma_run_view_cvr(p, v, moved(c, c.pc + 1, e), stack, f),
                None => lemma_back_view_cvr(p, v, stack, f),
            }
        },
        // VS-nlw: an `NlWide` steps the same in either mode.
        Inst::NlWide => {
            crate::vm::spec::lemma_nlw_mode(q, p, v, pos);
            crate::vm::spec::lemma_nlw_moves(q, v, pos);
            match crate::vm::spec::nlw_next(q, v, pos) {
                Some(e) => lemma_run_view_cvr(p, v, moved(c, c.pc + 1, e), stack, f),
                None => lemma_back_view_cvr(p, v, stack, f),
            }
        },
        _ => {
            if local_item(inst) {
                super::btnarrow::lemma_step_item_n(p, v.s, m, pos, inst);
                super::btutf::lemma_item_fwd(q, v.s, pos, inst);
                match local_item_spec(q, v.s, pos, inst) {
                    Some(e) => lemma_run_view_cvr(p, v, moved(c, c.pc + 1, e), stack, f),
                    None => lemma_back_view_cvr(p, v, stack, f),
                }
            } else if state_inst(inst) {
                if let Some(n) = state_step(inst, c) {
                    assert(n.pos == c.pos);
                    lemma_run_view_cvr(p, v, n, stack, f);
                }
            }
        },
    }
}

/// [`lemma_run_view_cvr`]'s step at a call or a called group's end
/// (BT-u-rec). A call pushes its mark, a place at the position, and goes
/// on into the group at the same place; a `GroupEnd` takes the same
/// return, or the same way on, in either mode, a return's mark a place at
/// the position, where it goes on.
#[verifier::spinoff_prover]
proof fn lemma_rec_view_cvr(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        cv_okr(p),
        0 <= v.floor,
        fuel >= 1,
        0 <= c.pc < p.insts@.len(),
        p.insts@[c.pc] is Recurse || p.insts@[c.pc] is GroupEnd,
        places_ge(p, c, stack, v.floor),
        frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_napl::no_closed(stack),
        reads_ascii(nonutf(p), v, c, stack, fuel),
    ensures
        vm_run_cv(nonutf(p), v, c, stack, fuel) == vm_run_cv(p, v, c, stack, fuel),
    decreases (fuel - 1) as nat, 3nat,
{
    reveal_with_fuel(vm_run_cv, 1);
    let q = nonutf(p);
    let f = (fuel - 1) as nat;
    let pos = c.pos;
    let m = v.floor;
    assert(q.insts == p.insts);
    lemma_reads_rec(q, v, c, stack, fuel);
    let ch = ChoiceC::Rec(c);
    crate::vm::spec_napl::lemma_no_closed(stack);
    match p.insts@[c.pc] {
        Inst::Recurse { group, target, .. } => {
            if fuel >= call_cost(c, group) {
                let n = moved(c, target as int, pos);
                lemma_frames_push(q, v.s, stack, ch);
                lemma_ge_push_r(p, c, stack, ch, n, m);
                lemma_run_view_cvr(p, v, n, stack.push(ch), (fuel - call_cost(c, group)) as nat);
            }
        },
        Inst::GroupEnd { group } => {
            lemma_ret_step_mode(p, stack, group);
            match ret_step(q, stack, group) {
                Some(Some((x, list))) => if fuel >= ret_cost(c, list) {
                    let n = ret_config(x, c, list);
                    lemma_frames_push(q, v.s, stack, ch);
                    lemma_ge_push_r(p, c, stack, ch, n, m);
                    lemma_run_view_cvr(p, v, n, stack.push(ch), (fuel - ret_cost(c, list)) as nat);
                },
                Some(None) => lemma_run_view_cvr(p, v, moved(c, c.pc + 1, pos), stack, f),
                None => {},
            }
        },
        _ => {},
    }
}

/// [`lemma_run_view_cvr`]'s step at an unnamed `(*ACCEPT)` (BT-accept-u
/// S2, #2120): both programs take the same step (`spec::accept_end`,
/// `spec::accept_step`, which read the instructions and the view; a
/// program of [`cv_okr`] has no assertion condition in either mode, and
/// its lookaround groups are the same in both, `spec::look_g_at`, so a
/// lookaround's mark ends there alike, BT-grp-ur), reading no unit.
/// Inside an open call it goes on at the called group's end
/// (`spec::accept_ret`, the same in either mode) at the position, over
/// the stack cut to the call's mark, a prefix that keeps the floor and
/// the frames; an empty match barred backtracks over the stack as it is.
#[verifier::spinoff_prover]
proof fn lemma_accept_view_cvr(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, f: nat)
    requires
        cv_okr(p),
        0 <= v.floor,
        0 <= c.pc < p.insts@.len(),
        crate::vm::spec::accept_at(p, c.pc),
        places_ge(p, c, stack, v.floor),
        frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_napl::no_closed(stack),
        reads_ascii(nonutf(p), v, c, stack, f + 1),
    ensures
        vm_run_cv(nonutf(p), v, c, stack, f + 1) == vm_run_cv(p, v, c, stack, f + 1),
    decreases f, 3nat,
{
    reveal_with_fuel(vm_run_cv, 1);
    let q = nonutf(p);
    assert(q.insts == p.insts);
    let inst = p.insts@[c.pc];
    assert(q.insts@[c.pc] == inst);
    assert(crate::vm::spec::accept_at(q, c.pc));
    assert(crate::vm::spec::verb_kind(p, c.pc) is None && crate::vm::spec::verb_kind(q, c.pc) is None);
    assert(!local_item(inst) && !state_inst(inst) && !look1_at(p, c.pc) && !look1_at(q, c.pc));
    super::btutf::lemma_reads_accept(q, v, c, stack, f + 1);
    super::btutf::lemma_accept_to_insts(p, q, stack, c.pc, 0);
    assert(crate::vm::spec::accept_end(p, v, c, stack) == crate::vm::spec::accept_end(q, v, c, stack));
    // BT-grp-ur: a lookaround's mark ends there the same way in either
    // mode: its group is one in both or neither (`lemma_look_g_same`), and
    // there is no assertion condition.
    lemma_cvr_no_look_c(p);
    let t = crate::vm::spec::top_mark(stack, true);
    crate::vm::spec::lemma_top_mark(stack, true);
    if 0 <= t < stack.len() {
        let mp = snap(stack[t]).pc;
        lemma_look_g_same(p, mp);
        if 0 <= mp < p.insts@.len() {
            assert(!crate::vm::spec::look_c_at(p, mp) && !crate::vm::spec::look_c_at(q, mp));
        }
    }
    assert(crate::vm::spec::accept_look(p, c, stack, t) == crate::vm::spec::accept_look(q, c, stack, t));
    let i = crate::vm::spec::accept_to(q, stack, c.pc, 0);
    crate::vm::spec::lemma_accept_to(q, stack, c.pc, 0);
    if 0 <= i < stack.len() {
        if let ChoiceC::Rec(x) = stack[i] {
            super::btsim::lemma_accept_ret_same(p, q, x.pc);
        }
    }
    assert(crate::vm::spec::accept_step(p, v, c, stack) == crate::vm::spec::accept_step(q, v, c, stack));
    crate::vm::spec_napl::lemma_no_closed(stack);
    if crate::vm::spec::accept_end(q, v, c, stack) is None {
        match crate::vm::spec::accept_step(q, v, c, stack) {
            crate::vm::spec::GroupNext::Go(n, st) => {
                assert(0 <= i < stack.len());
                if stack[i] is Rec {
                    assert(st =~= stack.subrange(0, i + 1));
                    assert(n.pos == c.pos);
                    assert(forall|j: int| 0 <= j < st.len() ==> #[trigger] st[j] == stack[j]);
                } else {
                    assert(0 <= t < stack.len());
                    assert(st =~= stack.subrange(0, t));
                    assert(n.pos == snap(stack[t]).pos);
                    assert(forall|j: int| 0 <= j < st.len() ==> #[trigger] st[j] == stack[j]);
                }
                assert(places_ge(p, n, st, v.floor));
                assert(frames_ok(q, v.s, st));
                lemma_run_view_cvr(p, v, n, st, f);
            },
            crate::vm::spec::GroupNext::Back(st) => {
                if 0 <= i < stack.len() {
                    assert(0 <= t < stack.len());
                    assert(st =~= stack.subrange(0, t));
                    assert(forall|j: int| 0 <= j < st.len() ==> #[trigger] st[j] == stack[j]);
                } else {
                    assert(st == stack);
                }
                assert(frames_ok(q, v.s, st));
                lemma_back_view_cvr(p, v, st, f);
            },
            crate::vm::spec::GroupNext::Stuck => {},
        }
    }
}

/// BT-verbs-ur (#2171): [`lemma_run_view_cvr`] at an unnamed cutting
/// verb (`spec::verb_kind`'s): both programs push its choice point and go
/// on past it, reading no unit; the choice point is a place at the
/// position, so at or past the floor.
#[verifier::spinoff_prover]
proof fn lemma_verb_view_cvr(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, f: nat)
    requires
        cv_okr(p),
        0 <= v.floor,
        0 <= c.pc < p.insts@.len(),
        p.insts@[c.pc] is Verb,
        !crate::vm::spec::accept_at(p, c.pc),
        places_ge(p, c, stack, v.floor),
        frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_napl::no_closed(stack),
        reads_ascii(nonutf(p), v, c, stack, f + 1),
    ensures
        vm_run_cv(nonutf(p), v, c, stack, f + 1) == vm_run_cv(p, v, c, stack, f + 1),
    decreases f, 3nat,
{
    reveal_with_fuel(vm_run_cv, 1);
    let q = nonutf(p);
    assert(q.insts == p.insts);
    let inst = p.insts@[c.pc];
    assert(q.insts@[c.pc] == inst);
    assert(crate::vm::spec::verb_kind(p, c.pc) is Some);
    assert(crate::vm::spec::verb_kind(q, c.pc) == crate::vm::spec::verb_kind(p, c.pc));
    assert(!local_item(inst) && !state_inst(inst) && !look1_at(p, c.pc) && !look1_at(q, c.pc));
    super::btutf::lemma_reads_verb(q, v, c, stack, f + 1);
    let ch = ChoiceC::Verb(c);
    let n = moved(c, c.pc + 1, c.pos);
    lemma_frames_push(q, v.s, stack, ch);
    lemma_ge_push_r(p, c, stack, ch, n, v.floor);
    crate::vm::spec_napl::lemma_no_closed(stack);
    assert(!crate::vm::spec_napl::is_closed(ch));
    assert(crate::vm::spec_napl::no_closed(stack.push(ch)));
    lemma_run_view_cvr(p, v, n, stack.push(ch), f);
}

/// BT-verbs-ur (#2171): [`lemma_back_view_cvr`] at a verb's choice point:
/// both programs step alike, as `vm_back_cv` does. The verb is one
/// `spec::rv_verbs` admits, a cutting one with the same boundary in
/// either mode (`btutf::lemma_vb_insts`; no assertion condition in
/// either, [`lemma_cvr_no_look_c`]): with none both end the attempt with
/// its outcome, and with one, the open call's mark, both go on below it
/// over a prefix that keeps the floor and the frames. The read set's
/// guard on that cut (`btutf_ctx::cut_static`) holds with no context
/// invariant (`btutf_ctx::lemma_cut_static_rv`).
#[verifier::spinoff_prover]
proof fn lemma_verb_back_cvr(p: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, fuel: nat)
    requires
        cv_okr(p),
        0 <= v.floor,
        forall|i: int|
            0 <= i < stack.len() ==> snap(#[trigger] stack[i]).pos >= v.floor && (stack[i] matches ChoiceC::Rep(x, aux) ==> (
            greedy_at(p, x.pc) ==> aux >= v.floor)),
        frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_napl::no_closed(stack),
        reads_back(nonutf(p), v, stack, fuel),
        stack.len() > 0,
        stack.last() is Verb,
        fuel > 0,
    ensures
        vm_back_cv(nonutf(p), v, stack, fuel) == vm_back_cv(p, v, stack, fuel),
    decreases fuel, 0nat,
{
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(reads_back, 1);
    let q = nonutf(p);
    let f = (fuel - 1) as nat;
    let rest = stack.drop_last();
    let x = stack.last()->Verb_0;
    assert(q.insts == p.insts);
    assert(crate::vm::spec::verb_kind(q, x.pc) == crate::vm::spec::verb_kind(p, x.pc));
    if let Some(k) = crate::vm::spec::verb_kind(p, x.pc) {
        lemma_cvr_nonutf(p);
        assert(crate::vm::spec::rv_verb(q, x.pc));
        lemma_cvr_no_look_c(p);
        assert forall|j: int| #[trigger] crate::vm::spec::look_c_at(p, j) == crate::vm::spec::look_c_at(q, j) by {
            if 0 <= j < p.insts@.len() {
                assert(!crate::vm::spec::look_c_at(p, j) && !crate::vm::spec::look_c_at(q, j));
            }
        }
        super::btutf::lemma_vb_insts(p, q, rest, k is Then, x.pc, 0);
        crate::vm::spec::lemma_verb_boundary(q, rest, k is Then, x.pc, 0);
        assert(!(k is Branch) && !(k is GroupEnd));
        let b = crate::vm::spec::verb_boundary(q, rest, k is Then, x.pc, 0);
        if b >= 0 {
            // The read set's guard on the cut.
            assert(stack =~= rest.push(ChoiceC::Verb(x)));
            super::btutf_ctx::lemma_cut_static_rv(q, rest, x);
            let sub = stack.subrange(0, b + 1);
            assert(reads_back(q, v, sub, f));
            super::btutf::lemma_back_prefix(p, v, stack, b + 1);
            lemma_back_view_cvr(p, v, sub, f);
        }
    }
}

/// BT-grp-ur: [`lemma_run_view_cvr`] at a group's start or end, an
/// atomic group's or a lookaround group's: `btutf::lemma_grp_view_cv`
/// without the contexts (its verbs' cuts need none, BT-verbs-ur,
/// `btutf_ctx::lemma_cut_static_rv`) and with no assertion condition.
#[verifier::spinoff_prover]
proof fn lemma_grp_view_cvr(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>, f: nat)
    requires
        cv_okr(p),
        0 <= v.floor,
        0 <= c.pc < p.insts@.len(),
        p.insts@[c.pc] is AtomicStart || p.insts@[c.pc] is AtomicEnd || p.insts@[c.pc] is LookEnd || p.insts@[c.pc] is LookStart
            && !look1_at(p, c.pc),
        places_ge(p, c, stack, v.floor),
        frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_napl::no_closed(stack),
        reads_grp(nonutf(p), v, c, stack, f),
    ensures
        vm_run_cv(nonutf(p), v, c, stack, f + 1) == vm_run_cv(p, v, c, stack, f + 1),
    decreases f, 3nat,
{
    reveal_with_fuel(vm_run_cv, 1);
    reveal(reads_grp);
    let q = nonutf(p);
    assert(q.insts == p.insts);
    let inst = p.insts@[c.pc];
    assert(q.insts@[c.pc] == inst);
    assert(!local_item(inst) && !state_inst(inst) && !look1_at(p, c.pc) && !look1_at(q, c.pc));
    assert(crate::vm::spec::verb_kind(p, c.pc) is None && crate::vm::spec::verb_kind(q, c.pc) is None);
    assert(!crate::vm::spec::accept_at(p, c.pc) && !crate::vm::spec::accept_at(q, c.pc));
    lemma_okg_okc(p);
    lemma_group_same_c(p, v, c, stack);
    lemma_group_ge(p, q, v, v.s, c, stack, v.floor);
    lemma_grp_stacks(c, stack);
    match crate::vm::spec::group_step(q, v, c, stack) {
        crate::vm::spec::GroupNext::Go(n, st) => {
            crate::vm::spec::lemma_top_mark(stack, true);
            crate::vm::spec::lemma_top_mark(stack, false);
            assert(st == stack || st == stack.push(ChoiceC::Mark(c, crate::vm::spec::MarkKind::Atomic)) || st == stack.push(
                ChoiceC::Mark(c, crate::vm::spec::MarkKind::Look),
            ) || exists|i: int| 0 <= i <= stack.len() && st == #[trigger] stack.subrange(0, i));
            assert(crate::vm::spec_napl::no_closed(st));
            lemma_run_view_cvr(p, v, n, st, f);
        },
        crate::vm::spec::GroupNext::Back(st) => {
            assert(crate::vm::spec_napl::no_closed(st));
            lemma_back_view_cvr(p, v, st, f);
        },
        crate::vm::spec::GroupNext::Stuck => {
            lemma_cvr_no_look_c(p);
            crate::vm::spec::lemma_no_look_c(p, v, c, stack);
            crate::vm::spec::lemma_no_look_c(q, v, c, stack);
            lemma_okc_groups(p);
            lemma_cv_stuck(p, v, c, stack);
            lemma_cv_stuck(q, v, c, stack);
        },
    }
}

/// [`lemma_run_view_cvr`] for backtracking: onto a recursion's mark, it
/// is dropped in either mode; onto a verb's choice point, both cut alike
/// (BT-verbs-ur, [`lemma_verb_back_cvr`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_back_view_cvr(p: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, fuel: nat)
    requires
        cv_okr(p),
        0 <= v.floor,
        forall|i: int|
            0 <= i < stack.len() ==> snap(#[trigger] stack[i]).pos >= v.floor && (stack[i] matches ChoiceC::Rep(x, aux) ==> (
            greedy_at(p, x.pc) ==> aux >= v.floor)),
        frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_napl::no_closed(stack),
        reads_back(nonutf(p), v, stack, fuel),
    ensures
        vm_back_cv(nonutf(p), v, stack, fuel) == vm_back_cv(p, v, stack, fuel),
    decreases fuel, 1nat,
{
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(reads_back, 1);
    let q = nonutf(p);
    if stack.len() == 0 {
        return;
    }
    if stack.last() is Verb && fuel > 0 {
        // BT-verbs-ur: [`lemma_verb_back_cvr`]'s.
        lemma_verb_back_cvr(p, v, stack, fuel);
        return;
    }
    let rest = stack.drop_last();
    crate::vm::spec_napl::lemma_no_closed(stack);
    assert forall|i: int| 0 <= i < rest.len() implies frame_ok(q, v.s, #[trigger] rest[i]) by {
        assert(rest[i] == stack[i]);
    }
    assert(forall|i: int| 0 <= i < rest.len() ==> #[trigger] rest[i] == stack[i]);
    let top = stack.last();
    assert(frame_ok(q, v.s, stack[stack.len() - 1]));
    assert(snap(top).pos >= v.floor);
    match top {
        ChoiceC::At(x) => lemma_run_view_cvr(p, v, x, rest, fuel),
        ChoiceC::Rep(x, aux) => if fuel > 0 {
            assert(q.insts == p.insts);
            lemma_step_rep_back(p, v.s, v.floor, x.pc, x.pos, aux);
            lemma_rep_back_ge_r(p, v.s, x.pc, x.pos, aux, v.floor);
            lemma_rep_view_cvr(p, v, x, rep_back(q, v.s, x.pc, x.pos, aux), rest, (fuel - 1) as nat);
        },
        ChoiceC::Rec(_) => if fuel > 0 {
            // BT-lbu: `reads_back` onto it, unfolded (`lemma_reads_rec_back`).
            assert(rest.push(stack.last()) =~= stack);
            lemma_reads_rec_back(q, v, rest, stack.last()->Rec_0, fuel);
            lemma_back_view_cvr(p, v, rest, (fuel - 1) as nat);
        },
        // An atomic group's mark both pop (BT-atomic-u), and a lookaround group's
        // both take alike (BT-grp-ur).
        ChoiceC::Mark(x, k) => if k is Atomic {
            assert(q.insts == p.insts);
            assert(!crate::vm::spec::mark_neg(q, x, k) && !crate::vm::spec::mark_cond(q, x, k));
            assert(!crate::vm::spec::mark_neg(p, x, k) && !crate::vm::spec::mark_cond(p, x, k));
            assert(!crate::vm::spec_scs::is_restore(top));
            crate::vm::spec_scs::lemma_back_view(v, top);
            if fuel > 0 {
                assert(reads_back(q, v, rest, (fuel - 1) as nat));
                assert(frames_ok(q, v.s, rest));
                lemma_back_view_cvr(p, v, rest, (fuel - 1) as nat);
                assert(vm_back_cv(q, v, stack, fuel) == vm_back_cv(q, v, rest, (fuel - 1) as nat));
                assert(vm_back_cv(p, v, stack, fuel) == vm_back_cv(p, v, rest, (fuel - 1) as nat));
            } else {
                assert(vm_back_cv(q, v, stack, fuel) == None::<crate::vm::spec::Ended>);
                assert(vm_back_cv(p, v, stack, fuel) == None::<crate::vm::spec::Ended>);
            }
        } else {
            // BT-grp-ur: a lookaround group's mark.
            assert(q.insts == p.insts);
            assert(stack =~= rest.push(top));
            lemma_mark_cvr(p, v, rest, x, k, fuel);
            crate::vm::spec_napl::lemma_no_closed(stack);
            if crate::vm::spec::mark_neg(q, x, k) {
                let n = moved(x, q.insts@[x.pc]->end as int + 1, x.pos);
                assert(reads_ascii(q, v, n, rest, fuel));
                assert(places_ge(p, n, rest, v.floor));
                lemma_run_view_cvr(p, v, n, rest, fuel);
            } else if fuel > 0 {
                assert(reads_back(q, v, rest, (fuel - 1) as nat));
                assert(frames_ok(q, v.s, rest));
                lemma_back_view_cvr(p, v, rest, (fuel - 1) as nat);
            }
        },
        // A verb's choice point with fuel left is [`lemma_verb_back_cvr`]'s.
        ChoiceC::Verb(..) => {},
    }
}

/// BT-grp-ur: `btutf::lemma_mark_cv` for a program of [`cv_okr`]
/// (no assertion condition).
#[verifier::spinoff_prover]
proof fn lemma_mark_cvr(p: Program<u8>, v: AttemptView<u8>, rest: Seq<ChoiceC>, x: Config, k: crate::vm::spec::MarkKind, fuel: nat)
    requires
        cv_okr(p),
        reads_back(nonutf(p), v, rest.push(ChoiceC::Mark(x, k)), fuel),
    ensures
        k is Atomic || k is Look && crate::vm::spec::look_gc_at(nonutf(p), x.pc),
        crate::vm::spec::mark_neg(nonutf(p), x, k) == crate::vm::spec::mark_neg(p, x, k),
        crate::vm::spec::mark_cond(nonutf(p), x, k) == crate::vm::spec::mark_cond(p, x, k),
        !crate::vm::spec::mark_cond(nonutf(p), x, k),
        crate::vm::spec::mark_neg(nonutf(p), x, k) ==> vm_back_cv(
            nonutf(p),
            v,
            rest.push(ChoiceC::Mark(x, k)),
            fuel,
        ) == vm_run_cv(nonutf(p), v, moved(x, p.insts@[x.pc]->end as int + 1, x.pos), rest, fuel) && vm_back_cv(
            p,
            v,
            rest.push(ChoiceC::Mark(x, k)),
            fuel,
        ) == vm_run_cv(p, v, moved(x, p.insts@[x.pc]->end as int + 1, x.pos), rest, fuel),
        !crate::vm::spec::mark_neg(nonutf(p), x, k) && fuel == 0 ==> vm_back_cv(
            nonutf(p),
            v,
            rest.push(ChoiceC::Mark(x, k)),
            fuel,
        ) is None && vm_back_cv(p, v, rest.push(ChoiceC::Mark(x, k)), fuel) is None,
        !crate::vm::spec::mark_neg(nonutf(p), x, k) && fuel > 0 ==> vm_back_cv(
            nonutf(p),
            v,
            rest.push(ChoiceC::Mark(x, k)),
            fuel,
        ) == vm_back_cv(nonutf(p), v, rest, (fuel - 1) as nat) && vm_back_cv(p, v, rest.push(ChoiceC::Mark(x, k)), fuel)
            == vm_back_cv(p, v, rest, (fuel - 1) as nat),
{
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(reads_back, 1);
    let q = nonutf(p);
    let top = ChoiceC::Mark(x, k);
    let st = rest.push(top);
    assert(st.last() == top);
    assert(st.drop_last() =~= rest);
    assert(q.insts == p.insts);
    lemma_okg_okc(p);
    super::btutf::lemma_okc_looks(p, x.pc);
    lemma_cvr_no_look_c(p);
    crate::vm::spec::lemma_no_look_c(p, v, x, rest);
    crate::vm::spec::lemma_no_look_c(q, v, x, rest);
    assert(!crate::vm::spec_scs::is_restore(top));
    crate::vm::spec_scs::lemma_back_view(v, top);
}

/// [`lemma_run_view_cvr`] after a repeat answered `r`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rep_view_cvr(p: Program<u8>, v: AttemptView<u8>, c: Config, r: RepNext, stack: Seq<ChoiceC>, fuel: nat)
    requires
        cv_okr(p),
        0 <= v.floor,
        places_ge(p, c, stack, v.floor),
        rep_ge(p, r, v.floor),
        frames_ok(nonutf(p), v.s, stack),
        crate::vm::spec_napl::no_closed(stack),
        rep_frame_ok(nonutf(p), v.s, r),
        reads_rep(nonutf(p), v, c, r, stack, fuel),
    ensures
        vm_rep_cv(nonutf(p), v, c, r, stack, fuel) == vm_rep_cv(p, v, c, r, stack, fuel),
    decreases fuel, 2nat,
{
    reveal_with_fuel(vm_rep_cv, 1);
    reveal_with_fuel(reads_rep, 1);
    let q = nonutf(p);
    crate::vm::spec_napl::lemma_no_closed(stack);
    match r {
        RepNext::Go(e, ch) => {
            let n = moved(c, c.pc + 2, e);
            if let Some(x) = ch {
                lemma_frames_push(q, v.s, stack, lift(x, c));
                lemma_ge_push_r(p, c, stack, lift(x, c), n, v.floor);
            }
            lemma_run_view_cvr(p, v, n, push_lift(stack, ch, c), fuel);
        },
        RepNext::Fail => lemma_back_view_cvr(p, v, stack, fuel),
        RepNext::Stuck => {},
    }
}

/// BT-grp-ur: the stacks a group's step leaves, from a stack with
/// no closed marker.
proof fn lemma_grp_stacks(c: Config, stack: Seq<ChoiceC>)
    requires
        0 <= c.pc,
        crate::vm::spec_napl::no_closed(stack),
    ensures
        crate::vm::spec_napl::no_closed(stack.push(ChoiceC::Mark(c, crate::vm::spec::MarkKind::Atomic))),
        crate::vm::spec_napl::no_closed(stack.push(ChoiceC::Mark(c, crate::vm::spec::MarkKind::Look))),
        forall|i: int| 0 <= i <= stack.len() ==> crate::vm::spec_napl::no_closed(#[trigger] stack.subrange(0, i)),
{
    crate::vm::spec_napl::lemma_no_closed(stack);
    assert(!crate::vm::spec_napl::is_closed(ChoiceC::Mark(c, crate::vm::spec::MarkKind::Atomic)));
    assert(!crate::vm::spec_napl::is_closed(ChoiceC::Mark(c, crate::vm::spec::MarkKind::Look)));
}

// ---- The cut bridge (`btcut`) through recursion ----

/// [`places_le`] of a stack with a recursion's mark at `c` pushed, going
/// on at `n`.
proof fn lemma_le_push_r(c: Config, stack: Seq<ChoiceC>, n: Config, f: int)
    requires
        places_le(c, stack, f),
        n.pos <= f,
    ensures
        places_le(n, stack.push(ChoiceC::Rec(c)), f),
{
    let st = stack.push(ChoiceC::Rec(c));
    assert forall|i: int| 0 <= i < st.len() implies snap(#[trigger] st[i]).pos <= f by {
        if i < stack.len() {
            assert(st[i] == stack[i]);
        }
    }
}

/// `btcut::lemma_run_cut`'s step at a call or a called group's end
/// (BT-u-rec): `vm_run_c` stops at it in either view, and its reads are
/// those of where it goes, which read the same in both; a recursion's
/// mark and a return's way on are at the position, at most the cut.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rec_cut(q: Program<u8>, v: AttemptView<u8>, f: int, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        super::btcut::cut_ok(q, v, f),
        fuel >= 1,
        0 <= c.pc < q.insts@.len(),
        q.insts@[c.pc] is Recurse || q.insts@[c.pc] is GroupEnd,
        places_le(c, stack, f),
        reads_ascii(q, v, c, stack, fuel),
    ensures
        crate::vm::spec::vm_run_c(q, crate::vm::spec::cut_view(v, f), c, stack, fuel) == crate::vm::spec::vm_run_c(
            q,
            v,
            c,
            stack,
            fuel,
        ),
        reads_ascii(q, crate::vm::spec::cut_view(v, f), c, stack, fuel),
    decreases (fuel - 1) as nat, 3nat,
{
    reveal_with_fuel(crate::vm::spec::vm_run_c, 1);
    let w = crate::vm::spec::cut_view(v, f);
    // BT-lbu: a call's or a group end's step is no group's.
    assert(crate::vm::spec::group_step(q, v, c, stack) is Stuck && crate::vm::spec::group_step(q, w, c, stack) is Stuck);
    lemma_reads_rec(q, v, c, stack, fuel);
    lemma_reads_rec(q, w, c, stack, fuel);
    let pos = c.pos;
    match q.insts@[c.pc] {
        Inst::Recurse { group, target, .. } => {
            if fuel >= call_cost(c, group) {
                let n = moved(c, target as int, pos);
                lemma_le_push_r(c, stack, n, f);
                super::btcut::lemma_run_cut(q, v, f, n, stack.push(ChoiceC::Rec(c)), (fuel - call_cost(c, group)) as nat);
            }
        },
        Inst::GroupEnd { group } => {
            match ret_step(q, stack, group) {
                Some(Some((x, list))) => if fuel >= ret_cost(c, list) {
                    let n = ret_config(x, c, list);
                    lemma_le_push_r(c, stack, n, f);
                    super::btcut::lemma_run_cut(q, v, f, n, stack.push(ChoiceC::Rec(c)), (fuel - ret_cost(c, list)) as nat);
                },
                Some(None) => super::btcut::lemma_run_cut(q, v, f, moved(c, c.pc + 1, pos), stack, (fuel - 1) as nat),
                None => {},
            }
        },
        _ => {},
    }
}

/// `btcut::lemma_back_cut` onto a recursion's mark (BT-u-rec):
/// `vm_back_c` stops there in either view, and the reads are those of
/// backtracking below it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rec_back_cut(q: Program<u8>, v: AttemptView<u8>, f: int, stack: Seq<ChoiceC>, fuel: nat)
    requires
        super::btcut::cut_ok(q, v, f),
        stack.len() > 0,
        stack.last() is Rec,
        forall|i: int| 0 <= i < stack.len() ==> snap(#[trigger] stack[i]).pos <= f,
        reads_back(q, v, stack, fuel),
    ensures
        crate::vm::spec::vm_back_c(q, crate::vm::spec::cut_view(v, f), stack, fuel) == crate::vm::spec::vm_back_c(
            q,
            v,
            stack,
            fuel,
        ),
        reads_back(q, crate::vm::spec::cut_view(v, f), stack, fuel),
    decreases fuel, 0nat,
{
    reveal_with_fuel(crate::vm::spec::vm_back_c, 1);
    reveal_with_fuel(reads_back, 1);
    let rest = stack.drop_last();
    assert(rest.push(stack.last()) =~= stack);
    // BT-lbu: `reads_back` onto it, unfolded.
    let w = crate::vm::spec::cut_view(v, f);
    assert(reads_back(q, v, stack, fuel) == reads_rec_back(q, v, stack, fuel));
    assert(reads_back(q, w, stack, fuel) == reads_rec_back(q, w, stack, fuel));
    assert(reads_rec_back(q, v, stack, fuel) == (fuel == 0 || reads_back(q, v, rest, (fuel - 1) as nat)));
    assert(reads_rec_back(q, w, stack, fuel) == (fuel == 0 || reads_back(q, w, rest, (fuel - 1) as nat)));
    if fuel > 0 {
        assert(forall|i: int| 0 <= i < rest.len() ==> #[trigger] rest[i] == stack[i]);
        super::btcut::lemma_back_cut(q, v, f, rest, (fuel - 1) as nat);
    }
}

} // verus!
