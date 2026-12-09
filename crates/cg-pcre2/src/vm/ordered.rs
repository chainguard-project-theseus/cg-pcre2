//! Groups 1 and up end at or after they start (verus/theorems/OV1.md,
//! "Stage 4", part 2, step 4a): the machine invariant over the state
//! model's run ([`vm_run_c`], VS3c), which the VM answers as
//! (`exec::attempt_ran_c`).
//!
//! The invariant ([`cfg_ordered`]) is two facts of a configuration:
//! - for each frame `(s, c)` of the program ([`frame`]) that the
//!   configuration's instruction is in, past `s` (`s < pc <= c`), the
//!   frame's register is at most the position ([`regs_below`]);
//! - each pair of slots from group 1 up is unset, or set with its start at
//!   most its end ([`groups_ordered`]).
//!
//! A step keeps it ([`lemma_below_step`]): a frame is entered only through
//! its `RegSavePos` (`entered_at`), which sets the register to the
//! position; inside, the position does not go down and nothing else writes
//! the register (a count's write of it is refused by the position-register
//! table, `pos_regs_ok`). So a `Capture`, which lies in a frame of its
//! register ([`captures_framed`]), writes a start at most its end. The
//! state model's choice points snapshot the whole state, so a backtrack
//! resumes from a configuration the invariant held of
//! ([`choice_ordered`]); a greedy repeat's choice point also holds it at
//! its floor, the lowest position it gives back to.
//!
//! The state model has no lookarounds, atomic groups, counted loops or
//! recursion ([`specified_c`]): those are the steps still to come.

#[cfg(verus_keep_ghost)]
use super::exec::{Bounds, Input, Outcome, attempt_ran_c, slots_c, start_config, start_view};
#[cfg(verus_keep_ghost)]
use super::prog::{Inst, Program, RepeatMode};
#[cfg(verus_keep_ghost)]
use super::spec::{
    AttemptView, ChoiceC, Config, RepNext, give_back_spec, lemma_item_moves, lemma_rep_local_is,
    lemma_rep_local_moves, lemma_specified_c_at, lemma_state_step_shape, lemma_take_bounds, lift,
    local_item, local_item_spec, moved, push_lift, ref_next_c, rep_back, rep_start, specified_c,
    state_inst, state_step, take_run, vm_back_c, vm_rep_c, vm_run_c,
};
#[cfg(verus_keep_ghost)]
use super::verify::{captures_disciplined, captures_framed, cscan, frame, next_pc, pos_regs_ok};
#[cfg(verus_keep_ghost)]
use super::witness::lemma_back_char_le;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::units::CodeUnit;
use vstd::prelude::*;

verus! {

/// The register the `RegSavePos` `i` writes (`-1` for any other
/// instruction).
pub(crate) open spec fn save_reg(i: Inst) -> int {
    match i {
        Inst::RegSavePos { reg } => reg as int,
        _ => -1,
    }
}

/// `i` writes register `r`: a `RegSavePos`, `RegSet` or `RegIncr` of it.
pub(crate) open spec fn writes_reg(i: Inst, r: int) -> bool {
    match i {
        Inst::RegSavePos { reg } => reg as int == r,
        Inst::RegSet { reg, .. } => reg as int == r,
        Inst::RegIncr { reg } => reg as int == r,
        _ => false,
    }
}

/// Every frame of `p` that instruction `pc` is in, past its start, has
/// its register (where `regs` has it) at most `lo`.
pub(crate) open spec fn regs_below<U>(p: &Program<U>, pc: int, lo: int, regs: Seq<int>) -> bool {
    forall|s: int, c: int|
        #[trigger] frame(p.insts@, s, c) && s < pc <= c && 0 <= save_reg(p.insts@[s]) < regs.len() ==> regs[save_reg(
            p.insts@[s],
        )] <= lo
}

/// Group `g`'s pair of `slots` is unset, or set with its start at most its
/// end.
pub(crate) open spec fn pair_ordered(slots: Seq<Option<int>>, g: int) -> bool {
    &&& (slots[2 * g] is Some <==> slots[2 * g + 1] is Some)
    &&& (slots[2 * g] is Some && slots[2 * g + 1] is Some ==> slots[2 * g]->0 <= slots[2 * g + 1]->0)
}

/// Every group from 1 up is [`pair_ordered`] in `slots`: what a match
/// reports of them (OV1, stage 4).
pub(crate) open spec fn groups_ordered(slots: Seq<Option<int>>) -> bool {
    forall|g: int| 1 <= g && 2 * g + 1 < slots.len() ==> #[trigger] pair_ordered(slots, g)
}

/// The invariant at configuration `c`.
pub(crate) open spec fn cfg_ordered<U>(p: &Program<U>, c: Config) -> bool {
    regs_below(p, c.pc, c.pos, c.regs) && groups_ordered(c.slots)
}

/// A choice point resumes where the invariant holds: its snapshot, and a
/// greedy repeat's at its floor `aux` too (where it gives back down to).
pub(crate) open spec fn choice_ordered<U>(p: &Program<U>, ch: ChoiceC) -> bool {
    match ch {
        ChoiceC::At(c) => cfg_ordered(p, c),
        ChoiceC::Rep(x, aux) => cfg_ordered(p, x) && (p.insts@[x.pc] matches Inst::RepeatOne {
            mode: RepeatMode::Greedy,
            ..
        } ==> regs_below(p, x.pc, aux, x.regs)),
        // A `specified_c` program pushes no group's mark (VS-group).
        ChoiceC::Mark(..) => false,
        ChoiceC::Verb(..) | ChoiceC::Rec(..) => false,
    }
}

/// Every choice point of `st` is [`choice_ordered`].
pub(crate) open spec fn stack_ordered<U>(p: &Program<U>, st: Seq<ChoiceC>) -> bool {
    forall|i: int| 0 <= i < st.len() ==> choice_ordered(p, #[trigger] st[i])
}

/// The programs the invariant is proved for: the state model's
/// (`specified_c`), with no `Save`, every `Capture` in a frame of its
/// register, and the position-register table `t`.
pub(crate) open spec fn ordered_prog<U>(p: &Program<U>, t: Seq<bool>) -> bool {
    &&& specified_c(*p)
    &&& forall|k: int| 0 <= k < p.insts@.len() ==> !(#[trigger] p.insts@[k] is Save)
    &&& captures_framed(p)
    &&& pos_regs_ok(p, t)
}

/// A program the capture scan passes has no `Save` (`cstep` stops at one).
pub(crate) proof fn lemma_cscan_no_save(insts: Seq<Inst>, n: nat)
    requires
        cscan(insts, n) is Some,
    ensures
        forall|k: int| 0 <= k < n ==> !(#[trigger] insts[k] is Save),
    decreases n,
{
    if n > 0 {
        lemma_cscan_no_save(insts, (n - 1) as nat);
        assert(!(insts[n - 1] is Save));
    }
}

/// A move from `pc` to `pc2`, the position not going down, with only the
/// registers `pc`'s instruction writes changed and a `RegSavePos`'s set to
/// the new position, keeps [`regs_below`]. Into a frame past its start is
/// from inside it or from its `RegSavePos` (`entered_at`); inside it, the
/// register is no count's (`pos_regs_ok`, as its closing `Capture` reads
/// it).
pub(crate) proof fn lemma_below_step<U>(
    p: &Program<U>,
    t: Seq<bool>,
    pc: int,
    pos: int,
    regs: Seq<int>,
    pc2: int,
    pos2: int,
    regs2: Seq<int>,
)
    requires
        pos_regs_ok(p, t),
        0 <= pc < p.insts@.len(),
        regs_below(p, pc, pos, regs),
        next_pc(p.insts@, pc, pc2),
        pos <= pos2,
        regs2.len() == regs.len(),
        forall|r: int| 0 <= r < regs.len() && regs2[r] != regs[r] ==> writes_reg(p.insts@[pc], r),
        p.insts@[pc] is RegSavePos ==> (0 <= save_reg(p.insts@[pc]) < regs.len() ==> regs2[save_reg(p.insts@[pc])]
            == pos2),
    ensures
        regs_below(p, pc2, pos2, regs2),
{
    let insts = p.insts@;
    assert forall|s: int, c: int|
        #[trigger] frame(insts, s, c) && s < pc2 <= c && 0 <= save_reg(insts[s]) < regs2.len() implies regs2[save_reg(
            insts[s],
        )] <= pos2 by {
        let r = save_reg(insts[s]);
        assert(next_pc(insts, pc, pc2));
        assert(s <= pc < c);
        if pc != s {
            assert(regs[r] <= pos);
            if regs2[r] != regs[r] {
                assert(writes_reg(insts[pc], r));
                assert(insts[c] matches Inst::Capture { reg, .. } && reg as int == r);
                assert(pos_regs_ok(p, t));
                assert((r as int) < t.len() && t[r]) by {
                    assert(match insts[c] {
                        Inst::Capture { reg, .. } => (reg as int) < t.len() && t[reg as int],
                        _ => true,
                    });
                }
                assert(insts[pc] is RegSavePos) by {
                    assert(match insts[pc] {
                        Inst::RegSet { reg, .. } => !((reg as int) < t.len() && t[reg as int]),
                        Inst::RegIncr { reg } => !((reg as int) < t.len() && t[reg as int]),
                        _ => true,
                    });
                }
            }
        }
    }
}

/// A local item that matches does not move the position back.
pub(crate) proof fn lemma_local_ge<U: CodeUnit>(prog: Program<U>, s: Seq<U>, pos: int, item: Inst)
    requires
        local_item(item),
    ensures
        local_item_spec(prog, s, pos, item) matches Some(e) ==> pos <= e,
{
    if item is Literal {
    } else {
        lemma_item_moves(prog, s, pos, item);
    }
}

/// A backreference that goes on, case-sensitive or caseless (VS-ref-i,
/// VS-ref-iU), does not move the position back.
pub(crate) proof fn lemma_ref_ge<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, inst: Inst)
    ensures
        ref_next_c(prog, v, c, inst) matches Some(Some(e)) ==> c.pos <= e,
{
    super::spec::lemma_ref_next_ge(prog, v, c, inst);
}

/// A `RepeatOne`'s start from a configuration the invariant holds of goes
/// on past it where it holds, at or past the position, and the choice
/// point it pushes is [`choice_ordered`].
proof fn lemma_rep_start_ordered<U: CodeUnit>(prog: Program<U>, t: Seq<bool>, v: AttemptView<U>, c: Config)
    requires
        ordered_prog(&prog, t),
        cfg_ordered(&prog, c),
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] is RepeatOne,
    ensures
        prog.insts@[c.pc] matches Inst::RepeatOne { min, max, mode } && (rep_start(prog, v.s, c.pc, c.pos, min, max, mode) matches RepNext::Go(e, ch)
            ==> cfg_ordered(&prog, moved(c, c.pc + 2, e)) && (ch matches Some(x) ==> choice_ordered(&prog, lift(x, c)))),
{
    lemma_specified_c_at(prog, c.pc);
    lemma_rep_local_is(prog, c.pc);
    if let Inst::RepeatOne { min, max, mode } = prog.insts@[c.pc] {
        if let RepNext::Go(e, ch) = rep_start(prog, v.s, c.pc, c.pos, min, max, mode) {
            let item = prog.insts@[c.pc + 1];
            lemma_rep_local_moves(prog, c.pc);
            lemma_take_bounds(prog, v.s, item, c.pos, super::spec::rep_want(min, max, mode));
            lemma_take_bounds(prog, v.s, item, c.pos, min as nat);
            assert(c.pos <= e);
            assert(next_pc(prog.insts@, c.pc, c.pc + 2));
            lemma_below_step(&prog, t, c.pc, c.pos, c.regs, c.pc + 2, e, c.regs);
            if let Some(x) = ch {
                let fl = take_run(prog, v.s, item, c.pos, min as nat).1;
                assert(c.pos <= fl);
                assert(regs_below(&prog, c.pc, e, c.regs));
                assert(regs_below(&prog, c.pc, fl, c.regs));
            }
        }
    }
}

/// Backtracking onto a repeat's [`choice_ordered`] choice point goes on,
/// if it does, where the invariant holds, and the choice point it keeps is
/// [`choice_ordered`]: a greedy one gives back down to its floor at most,
/// a lazy one takes one more item.
proof fn lemma_rep_back_ordered<U: CodeUnit>(prog: Program<U>, t: Seq<bool>, v: AttemptView<U>, x: Config, aux: int)
    requires
        ordered_prog(&prog, t),
        choice_ordered(&prog, ChoiceC::Rep(x, aux)),
    ensures
        rep_back(prog, v.s, x.pc, x.pos, aux) matches RepNext::Go(e, ch) ==> cfg_ordered(&prog, moved(x, x.pc + 2, e)) && (
        ch matches Some(y) ==> choice_ordered(&prog, lift(y, x))),
{
    lemma_rep_local_is(prog, x.pc);
    if let RepNext::Go(e, ch) = rep_back(prog, v.s, x.pc, x.pos, aux) {
        let item = prog.insts@[x.pc + 1];
        assert(next_pc(prog.insts@, x.pc, x.pc + 2));
        if let Inst::RepeatOne { mode, .. } = prog.insts@[x.pc] {
            match mode {
                RepeatMode::Greedy => {
                    if (!(item is AnyUnit || item is Literal) && prog.utf) || item is PropWide {
                        lemma_back_char_le(v.s, x.pos - 1, aux);
                    }
                    assert(aux <= e <= x.pos) by {
                        assert(give_back_spec(prog, v.s, item, x.pos, aux) == Some(e));
                    }
                    lemma_below_step(&prog, t, x.pc, aux, x.regs, x.pc + 2, e, x.regs);
                    if let Some(y) = ch {
                        assert(lift(y, x) == ChoiceC::Rep(moved(x, x.pc, e), aux));
                        assert(regs_below(&prog, x.pc, e, x.regs));
                    }
                },
                RepeatMode::Lazy => {
                    lemma_rep_local_moves(prog, x.pc);
                    lemma_item_moves(prog, v.s, x.pos, item);
                    assert(x.pos <= e);
                    lemma_below_step(&prog, t, x.pc, x.pos, x.regs, x.pc + 2, e, x.regs);
                    if let Some(y) = ch {
                        assert(lift(y, x) == ChoiceC::Rep(moved(x, x.pc, e), y->Rep_2));
                        assert(regs_below(&prog, x.pc, e, x.regs));
                    }
                },
                RepeatMode::Possessive => {},
            }
        }
    }
}

/// A state item's step keeps the invariant: a `RegSavePos` sets its
/// register to the position, a count writes no frame's register, and a
/// `Capture` writes its group's start from a register at most the
/// position (its frame's), its end at the position.
#[verifier::spinoff_prover]
proof fn lemma_state_ordered<U>(prog: Program<U>, t: Seq<bool>, inst: Inst, c: Config)
    requires
        ordered_prog(&prog, t),
        cfg_ordered(&prog, c),
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] == inst,
        state_inst(inst),
        state_step(inst, c) is Some,
    ensures
        cfg_ordered(&prog, state_step(inst, c)->0),
{
    let d = state_step(inst, c)->0;
    lemma_state_step_shape(inst, c);
    lemma_state_regs(prog, t, inst, c);
    lemma_state_slots(prog, t, inst, c);
    assert(d.pc == c.pc + 1 && d.pos == c.pos);
    assert(regs_below(&prog, d.pc, d.pos, d.regs));
}

/// [`lemma_state_ordered`]'s registers: [`regs_below`] after the step.
#[verifier::spinoff_prover]
proof fn lemma_state_regs<U>(prog: Program<U>, t: Seq<bool>, inst: Inst, c: Config)
    requires
        pos_regs_ok(&prog, t),
        regs_below(&prog, c.pc, c.pos, c.regs),
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] == inst,
        state_inst(inst),
        state_step(inst, c) is Some,
    ensures
        regs_below(&prog, c.pc + 1, c.pos, state_step(inst, c)->0.regs),
{
    let d = state_step(inst, c)->0;
    assert(next_pc(prog.insts@, c.pc, c.pc + 1));
    match inst {
        Inst::RegSavePos { reg } => {
            assert(d.regs == c.regs.update(reg as int, c.pos));
            lemma_below_step(&prog, t, c.pc, c.pos, c.regs, c.pc + 1, c.pos, d.regs);
        },
        Inst::RegSet { reg, value } => {
            assert(d.regs == c.regs.update(reg as int, value as int));
            lemma_below_step(&prog, t, c.pc, c.pos, c.regs, c.pc + 1, c.pos, d.regs);
        },
        Inst::RegIncr { reg } => {
            assert(d.regs == c.regs.update(reg as int, c.regs[reg as int] + 1));
            lemma_below_step(&prog, t, c.pc, c.pos, c.regs, c.pc + 1, c.pos, d.regs);
        },
        _ => {
            assert(d.regs == c.regs);
            lemma_below_step(&prog, t, c.pc, c.pos, c.regs, c.pc + 1, c.pos, c.regs);
        },
    }
}

/// [`lemma_state_ordered`]'s slots: [`groups_ordered`] after the step.
/// Only a `Capture` writes them (there is no `Save`), with its frame's
/// register, at most the position, as the start.
#[verifier::spinoff_prover]
proof fn lemma_state_slots<U>(prog: Program<U>, t: Seq<bool>, inst: Inst, c: Config)
    requires
        ordered_prog(&prog, t),
        cfg_ordered(&prog, c),
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] == inst,
        state_inst(inst),
        state_step(inst, c) is Some,
    ensures
        groups_ordered(state_step(inst, c)->0.slots),
{
    assert(!(prog.insts@[c.pc] is Save));
    if let Inst::Capture { group, reg } = inst {
        lemma_capture_start(prog, c);
        lemma_pair_written(c.slots, group as int, c.regs[reg as int], c.pos);
    }
}

/// A `Capture` at `c.pc` reads a register at most the position: it lies
/// in a frame of its register ([`captures_framed`]), which
/// [`regs_below`] bounds.
proof fn lemma_capture_start<U>(prog: Program<U>, c: Config)
    requires
        captures_framed(&prog),
        regs_below(&prog, c.pc, c.pos, c.regs),
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] matches Inst::Capture { reg, .. } && (reg as int) < c.regs.len(),
    ensures
        prog.insts@[c.pc] matches Inst::Capture { reg, .. } && c.regs[reg as int] <= c.pos,
{
    let insts = prog.insts@;
    let q = c.pc;
    assert(insts[q] is Capture);
    let (s, e) = choose|s: int, e: int| #![trigger frame(insts, s, e)] frame(insts, s, e) && s < q <= e && insts[e] == insts[q];
    assert(regs_below(&prog, c.pc, c.pos, c.regs) && frame(insts, s, e));
}

/// Writing group `g`'s pair as `(a, b)` with `a <= b` keeps every group
/// from 1 up ordered.
proof fn lemma_pair_written(slots: Seq<Option<int>>, g: int, a: int, b: int)
    requires
        groups_ordered(slots),
        a <= b,
        0 <= g,
        2 * g + 1 < slots.len(),
    ensures
        groups_ordered(slots.update(2 * g, Some(a)).update(2 * g + 1, Some(b))),
{
    let w = slots.update(2 * g, Some(a)).update(2 * g + 1, Some(b));
    assert forall|k: int| 1 <= k && 2 * k + 1 < w.len() implies #[trigger] pair_ordered(w, k) by {
        if k != g {
            assert(pair_ordered(slots, k));
        }
    }
}

/// The invariant's result over the state model's run (VS3c): a match it
/// reports from a configuration the invariant holds of, over choice points
/// that are [`choice_ordered`], has every group from 1 up ordered.
pub(crate) proof fn lemma_run_c_ordered<U: CodeUnit>(
    prog: Program<U>,
    t: Seq<bool>,
    v: AttemptView<U>,
    c: Config,
    st: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        ordered_prog(&prog, t),
        cfg_ordered(&prog, c),
        stack_ordered(&prog, st),
    ensures
        vm_run_c(prog, v, c, st, fuel) matches Some(Some(x)) ==> groups_ordered(x.2),
    decreases fuel, 0nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    if fuel == 0 || !(0 <= c.pc < prog.insts@.len()) {
        return;
    }
    let f = (fuel - 1) as nat;
    let inst = prog.insts@[c.pc];
    let pos = c.pos;
    lemma_specified_c_at(prog, c.pc);
    match inst {
        Inst::Jump(x) => {
            assert(next_pc(prog.insts@, c.pc, x as int));
            lemma_below_step(&prog, t, c.pc, pos, c.regs, x as int, pos, c.regs);
            lemma_run_c_ordered(prog, t, v, moved(c, x as int, pos), st, f);
        },
        Inst::Split { first, second } => {
            assert(next_pc(prog.insts@, c.pc, first as int));
            lemma_below_step(&prog, t, c.pc, pos, c.regs, first as int, pos, c.regs);
            assert(next_pc(prog.insts@, c.pc, second as int));
            lemma_below_step(&prog, t, c.pc, pos, c.regs, second as int, pos, c.regs);
            let st2 = st.push(ChoiceC::At(moved(c, second as int, pos)));
            assert(stack_ordered(&prog, st2)) by {
                assert forall|i: int| 0 <= i < st2.len() implies choice_ordered(&prog, #[trigger] st2[i]) by {
                    if i < st.len() {
                        assert(st2[i] == st[i]);
                    }
                }
            }
            lemma_run_c_ordered(prog, t, v, moved(c, first as int, pos), st2, f);
        },
        Inst::Fail => {
            lemma_back_c_ordered(prog, t, v, st, f);
        },
        Inst::Match => {
            lemma_back_c_ordered(prog, t, v, st, f);
        },
        Inst::Assert(_) | Inst::WordBoundary { .. } | Inst::UcpWordBoundary { .. } => {
            assert(next_pc(prog.insts@, c.pc, c.pc + 1));
            lemma_below_step(&prog, t, c.pc, pos, c.regs, c.pc + 1, pos, c.regs);
            lemma_run_c_ordered(prog, t, v, moved(c, c.pc + 1, pos), st, f);
            lemma_back_c_ordered(prog, t, v, st, f);
        },
        Inst::Backref { .. } | Inst::BackrefList { .. } => {
            lemma_ref_ge(prog, v, c, inst);
            match ref_next_c(prog, v, c, inst) {
                Some(Some(e)) => {
                    assert(next_pc(prog.insts@, c.pc, c.pc + 1));
                    lemma_below_step(&prog, t, c.pc, pos, c.regs, c.pc + 1, e, c.regs);
                    lemma_run_c_ordered(prog, t, v, moved(c, c.pc + 1, e), st, f);
                },
                Some(None) => {
                    lemma_back_c_ordered(prog, t, v, st, f);
                },
                None => {},
            }
        },
        Inst::RepeatOne { min, max, mode } => {
            lemma_rep_start_ordered(prog, t, v, c);
            lemma_rep_c_ordered(prog, t, v, c, rep_start(prog, v.s, c.pc, pos, min, max, mode), st, f);
        },
        _ => {
            if local_item(inst) {
                lemma_back_c_ordered(prog, t, v, st, f);
                if let Some(e) = local_item_spec(prog, v.s, pos, inst) {
                    lemma_local_ge(prog, v.s, pos, inst);
                    assert(next_pc(prog.insts@, c.pc, c.pc + 1));
                    lemma_below_step(&prog, t, c.pc, pos, c.regs, c.pc + 1, e, c.regs);
                    lemma_run_c_ordered(prog, t, v, moved(c, c.pc + 1, e), st, f);
                }
            } else if state_inst(inst) {
                if state_step(inst, c) is Some {
                    lemma_state_ordered(prog, t, inst, c);
                    lemma_run_c_ordered(prog, t, v, state_step(inst, c)->0, st, f);
                }
            }
        },
    }
}

/// [`lemma_run_c_ordered`] for backtracking onto [`choice_ordered`]
/// choice points.
pub(crate) proof fn lemma_back_c_ordered<U: CodeUnit>(prog: Program<U>, t: Seq<bool>, v: AttemptView<U>, st: Seq<ChoiceC>, fuel: nat)
    requires
        ordered_prog(&prog, t),
        stack_ordered(&prog, st),
    ensures
        vm_back_c(prog, v, st, fuel) matches Some(Some(x)) ==> groups_ordered(x.2),
    decreases fuel, 1nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    if st.len() > 0 {
        let rest = st.drop_last();
        assert(stack_ordered(&prog, rest)) by {
            assert forall|i: int| 0 <= i < rest.len() implies choice_ordered(&prog, #[trigger] rest[i]) by {
                assert(rest[i] == st[i]);
            }
        }
        assert(choice_ordered(&prog, st[st.len() - 1]));
        match st.last() {
            ChoiceC::At(x) => {
                lemma_run_c_ordered(prog, t, v, x, rest, fuel);
            },
            ChoiceC::Rep(x, aux) => {
                if fuel > 0 {
                    lemma_rep_back_ordered(prog, t, v, x, aux);
                    lemma_rep_c_ordered(prog, t, v, x, rep_back(prog, v.s, x.pc, x.pos, aux), rest, (fuel - 1) as nat);
                }
            },
            ChoiceC::Mark(..) => {},
            ChoiceC::Verb(..) | ChoiceC::Rec(..) => {},
        }
    }
}

/// [`lemma_run_c_ordered`] after a `RepeatOne` at `c.pc` answered `r`,
/// when going on is where the invariant holds and the choice point it
/// pushes is [`choice_ordered`].
pub(crate) proof fn lemma_rep_c_ordered<U: CodeUnit>(
    prog: Program<U>,
    t: Seq<bool>,
    v: AttemptView<U>,
    c: Config,
    r: RepNext,
    st: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        ordered_prog(&prog, t),
        stack_ordered(&prog, st),
        r matches RepNext::Go(e, ch) ==> cfg_ordered(&prog, moved(c, c.pc + 2, e)) && (ch matches Some(x) ==> choice_ordered(
            &prog,
            lift(x, c),
        )),
    ensures
        vm_rep_c(prog, v, c, r, st, fuel) matches Some(Some(x)) ==> groups_ordered(x.2),
    decreases fuel, 2nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    match r {
        RepNext::Go(e, ch) => {
            let st2 = push_lift(st, ch, c);
            assert(stack_ordered(&prog, st2)) by {
                assert forall|i: int| 0 <= i < st2.len() implies choice_ordered(&prog, #[trigger] st2[i]) by {
                    if i < st.len() {
                        assert(st2[i] == st[i]);
                    }
                }
            }
            lemma_run_c_ordered(prog, t, v, moved(c, c.pc + 2, e), st2, fuel);
        },
        RepNext::Fail => {
            lemma_back_c_ordered(prog, t, v, st, fuel);
        },
        RepNext::Stuck => {},
    }
}

/// An attempt that answers a match as the state model's run does
/// (`attempt_ran_c`, which `exec::exec_attempt` ensures of the VM for the
/// programs the state model covers) reports every group from 1 up
/// ordered, for a program the capture scan passes, whose `Capture`s are
/// framed, and with a position-register table: the start configuration
/// holds the invariant (no frame is entered at instruction 0, every slot
/// is unset), and pair 0, which the attempt writes over, is not one of
/// them.
pub(crate) proof fn lemma_attempt_ordered<U: CodeUnit>(
    p: Program<U>,
    t: Seq<bool>,
    input: Input<'_, U>,
    bounds: Bounds,
    start: usize,
    end: usize,
    slots: Seq<Option<usize>>,
)
    requires
        specified_c(p),
        captures_disciplined(&p),
        captures_framed(&p),
        pos_regs_ok(&p, t),
        attempt_ran_c(p, input, bounds, Outcome::Match { start, end }, slots),
    ensures
        groups_ordered(slots_c(slots)),
{
    lemma_cscan_no_save(p.insts@, p.insts@.len());
    let v = start_view(input, bounds, 0);
    let c0 = start_config(p, input.at as int);
    let e = Seq::<ChoiceC>::empty();
    let (n, sl) = choose|n: nat, sl: Seq<Option<int>>|
        vm_run_c(p, v, c0, e, n) == Some(Some((start as int, end as int, sl)))
            && slots_c(slots) == sl.update(0, Some(start as int)).update(1, Some(end as int));
    assert(cfg_ordered(&p, c0)) by {
        assert forall|g: int| 1 <= g && 2 * g + 1 < c0.slots.len() implies #[trigger] pair_ordered(c0.slots, g) by {
            assert(c0.slots[2 * g] is None);
            assert(c0.slots[2 * g + 1] is None);
        }
    }
    lemma_run_c_ordered(p, t, v, c0, e, n);
    let w = slots_c(slots);
    assert forall|g: int| 1 <= g && 2 * g + 1 < w.len() implies #[trigger] pair_ordered(w, g) by {
        assert(pair_ordered(sl, g));
        assert(w[2 * g] == sl[2 * g]);
        assert(w[2 * g + 1] == sl[2 * g + 1]);
    }
}

} // verus!
