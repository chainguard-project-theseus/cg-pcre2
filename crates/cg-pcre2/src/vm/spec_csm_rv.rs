//! The run with static boundaries and marks beside recursion
//! (VS-csm-rv, BT-mark-rec, #2328; proof only).
//!
//! `spec_csm::lemma_run_csm_start` relates [`vm_run_csm`] to
//! [`vm_run_cm`] from the attempt's start through a context-map invariant
//! (`spec::run_ctx`) that holds only with no recursion's instruction. A
//! program whose verbs [`rv_verbs`] admits and whose only mark-setting
//! verb is `(*MARK:NAME)` needs none: backtracking onto a `(*MARK)`'s
//! choice point goes on below it in both runs, and an unnamed cutting
//! verb's boundary is the same in both ([`lemma_rv_boundary`]), as is a
//! `(*SKIP:NAME)`'s that finds its mark (#2329, `spec::skip_next`).
//! [`lemma_run_csm_rv`] is that twin of `spec::lemma_run_cs_nv`, from any
//! state, wherever the run answers.

#[cfg(verus_keep_ghost)]
use super::prog::{Inst, Program};
#[cfg(verus_keep_ghost)]
use super::spec::*;
#[cfg(verus_keep_ghost)]
use super::spec_csm::*;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::units::CodeUnit;
use vstd::prelude::*;

verus! {

/// [`vm_run_csm`] is [`vm_run_cm`] wherever it answers (VS-csm-rv), from
/// any state, on a program whose verbs [`rv_verbs`] admits, whose
/// mark-setting verbs are all `(*MARK:NAME)` ([`mark_only`]), with no
/// lookaround beside a `(*SKIP:NAME)` and no variable-length lookbehind,
/// recursion's instructions allowed: as `spec_csm::lemma_run_csm_cm_nv`,
/// the two runs take the same arms; a `(*MARK)` sets the same mark and
/// last mark in both and backtracking onto its choice point goes on below
/// it in both, an unnamed cutting verb's boundary is the open call's in
/// both ([`lemma_rv_boundary`]), and (#2329) a `(*SKIP:NAME)` that finds
/// its mark cuts to the same boundary below the mark in both
/// (`spec::skip_next`). The stack holds no restore marker unless the
/// program has a scan_substring, as for `lemma_run_cs_nv`
/// (`spec_scs::lemma_no_rs` gives it of the empty stack).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_csm_rv<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    stack: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        ctx_ok(prog, ctx),
        rv_verbs(prog),
        no_skip_name(prog) || no_look(prog),
        forall|k: int| 0 <= k < prog.insts@.len() && #[trigger] mark_name(prog, k) is Some ==> mark_only(prog, k) is Some,
        super::spec_vlb::no_vlb(prog),
        vm_run_csm(prog, ctx, v, last, c, stack, fuel) is Some,
        super::spec_scs::no_rs(stack) || !super::spec_scs::no_scs(prog),
    ensures
        vm_run_csm(prog, ctx, v, last, c, stack, fuel) == vm_run_cm(prog, v, last, c, stack, fuel),
    decreases fuel, 0nat, 1nat,
{
    reveal_with_fuel(vm_run_csm, 1);
    reveal_with_fuel(vm_back_csm, 1);
    reveal_with_fuel(vm_rep_csm, 1);
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
    if fuel > 0 && 0 <= c.pc < prog.insts@.len() {
        let f = (fuel - 1) as nat;
        let inst = prog.insts@[c.pc];
        let pos = c.pos;
        super::spec_napl::lemma_napl_other(prog, v, c, stack);
        if super::spec_scs::no_rs(stack) {
            super::spec_scs::lemma_no_rs(stack);
            super::spec_scs::lemma_steps_no_rs(prog, v, c, stack);
        }
        if !(inst is LookStart) && !(inst is LookEnd) {
            super::spec_scs::lemma_scs_other(prog, v, c, stack);
            super::spec_scs::lemma_scs_run_csm_stuck(prog, ctx, v, last, c, stack);
        }
        super::spec_vlb::lemma_no_vlb_any(prog, v, c, stack);
        match inst {
            Inst::Jump(t) => {
                lemma_run_csm_rv(prog, ctx, v, last, moved(c, t as int, pos), stack, f);
            },
            Inst::Split { first, second } => {
                lemma_run_csm_rv(prog, ctx, v, last, moved(c, first as int, pos), stack.push(ChoiceC::At(moved(c, second as int, pos))), f);
            },
            Inst::Fail | Inst::Match => {
                if vm_back_csm(prog, ctx, v, last, stack, f) is Some {
                    lemma_back_csm_rv(prog, ctx, v, last, stack, f);
                }
            },
            Inst::Assert(_) | Inst::WordBoundary { .. } | Inst::UcpWordBoundary { .. } => {
                if vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack, f) is Some {
                    lemma_run_csm_rv(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack, f);
                }
                if vm_back_csm(prog, ctx, v, last, stack, f) is Some {
                    lemma_back_csm_rv(prog, ctx, v, last, stack, f);
                }
            },
            Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } | Inst::BackrefCaseless { .. } => {
                if let Some(Some(e)) = ref_next_c(prog, v, c, inst) {
                    lemma_run_csm_rv(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
                }
                if vm_back_csm(prog, ctx, v, last, stack, f) is Some {
                    lemma_back_csm_rv(prog, ctx, v, last, stack, f);
                }
            },
            Inst::Cond { .. } => {
                if let Some(t) = cond_next_r(prog, c, stack, inst) {
                    lemma_run_csm_rv(prog, ctx, v, last, moved(c, t, pos), stack, f);
                }
            },
            Inst::Repeat { .. } | Inst::NullCheck { .. } => {
                if let Some((t, x)) = count_next_c(c, inst) {
                    lemma_run_csm_rv(prog, ctx, v, last, moved(c, t, pos), count_stack(stack, x), f);
                }
            },
            Inst::Recurse { group, target, .. } => {
                if fuel >= call_cost(c, group) {
                    lemma_run_csm_rv(
                        prog,
                        ctx,
                        v,
                        last,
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
                            lemma_run_csm_rv(
                                prog,
                                ctx,
                                v,
                                last,
                                ret_config(x, c, list),
                                stack.push(ChoiceC::Rec(c)),
                                (fuel - ret_cost(c, list)) as nat,
                            );
                        }
                    },
                    Some(None) => {
                        lemma_run_csm_rv(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack, f);
                    },
                    None => {},
                }
            },
            Inst::RepeatOne { min, max, mode } => {
                let rn = super::spec_xrep_cs::cs_rep_start(prog, v.s, v.floor, c.pc, pos, min, max, mode);
                lemma_rep_csm_rv(prog, ctx, v, last, c, rn, stack, f);
            },
            Inst::AnyNewline => {
                if let Some(e) = nl_next(prog, v, pos) {
                    lemma_run_csm_rv(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
                } else {
                    lemma_back_csm_rv(prog, ctx, v, last, stack, f);
                }
            },
            Inst::Callout(_) => {
                lemma_run_csm_rv(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack, f);
            },
            Inst::LiteralAlt { first, count } => {
                if let Some(e) = super::spec_lalt::lalt_spec(prog.literals@, v.s, pos, first, count) {
                    lemma_run_csm_rv(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
                } else {
                    lemma_back_csm_rv(prog, ctx, v, last, stack, f);
                }
            },
            Inst::AnyWide { nl } => {
                if let Some(e) = wany_spec(prog, v.s, pos, nl) {
                    lemma_run_csm_rv(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
                } else {
                    lemma_back_csm_rv(prog, ctx, v, last, stack, f);
                }
            },
            Inst::NlWide => {
                if let Some(e) = nlw_next(prog, v, pos) {
                    lemma_run_csm_rv(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
                } else {
                    lemma_back_csm_rv(prog, ctx, v, last, stack, f);
                }
            },
            Inst::ExtGrapheme => {
                if let Some(e) = xg_next(prog, v, pos) {
                    lemma_run_csm_rv(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
                } else {
                    lemma_back_csm_rv(prog, ctx, v, last, stack, f);
                }
            },
            Inst::ScriptRun { reg } => {
                if fuel >= sr_cost(c, reg) {
                    let g = (fuel - sr_cost(c, reg)) as nat;
                    if let Some(ok) = sr_next(prog, v, c, reg) {
                        if ok {
                            lemma_run_csm_rv(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack, g);
                        } else {
                            lemma_back_csm_rv(prog, ctx, v, last, stack, g);
                        }
                    }
                }
            },
            _ => {
                lemma_run_csm_rv_other(prog, ctx, v, last, c, stack, fuel);
            },
        }
    }
}

/// [`lemma_run_csm_rv`] at an instruction of the runs' last arm: a verb,
/// a `(*MARK)` among them, with its mark set and its choice point pushed
/// in both runs; a non-atomic lookaround's step only where the program
/// has no mark-setting verb (`spec_csm::csm_nv`), since elsewhere
/// [`vm_run_csm`] gives no answer there.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_csm_rv_other<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    stack: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        ctx_ok(prog, ctx),
        rv_verbs(prog),
        no_skip_name(prog) || no_look(prog),
        forall|k: int| 0 <= k < prog.insts@.len() && #[trigger] mark_name(prog, k) is Some ==> mark_only(prog, k) is Some,
        super::spec_vlb::no_vlb(prog),
        vm_run_csm(prog, ctx, v, last, c, stack, fuel) is Some,
        super::spec_scs::no_rs(stack) || !super::spec_scs::no_scs(prog),
        fuel > 0,
        0 <= c.pc < prog.insts@.len(),
        !(prog.insts@[c.pc] is Jump || prog.insts@[c.pc] is Split || prog.insts@[c.pc] is Fail || prog.insts@[c.pc] is Match
            || prog.insts@[c.pc] is Assert || prog.insts@[c.pc] is WordBoundary || prog.insts@[c.pc] is UcpWordBoundary
            || prog.insts@[c.pc] is Backref || prog.insts@[c.pc] is BackrefList || prog.insts@[c.pc] is BackrefWide
            || prog.insts@[c.pc] is BackrefCaseless
            || prog.insts@[c.pc] is Cond || prog.insts@[c.pc] is Repeat || prog.insts@[c.pc] is NullCheck
            || prog.insts@[c.pc] is Recurse || prog.insts@[c.pc] is GroupEnd || prog.insts@[c.pc] is AnyNewline
            || prog.insts@[c.pc] is Callout || prog.insts@[c.pc] is LiteralAlt || prog.insts@[c.pc] is ScriptRun
            || prog.insts@[c.pc] is RepeatOne || prog.insts@[c.pc] is AnyWide || prog.insts@[c.pc] is NlWide
            || prog.insts@[c.pc] is ExtGrapheme),
    ensures
        vm_run_csm(prog, ctx, v, last, c, stack, fuel) == vm_run_cm(prog, v, last, c, stack, fuel),
    decreases fuel, 0nat, 0nat,
{
    reveal_with_fuel(vm_run_csm, 1);
    reveal_with_fuel(vm_back_csm, 1);
    reveal_with_fuel(vm_rep_csm, 1);
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
    let f = (fuel - 1) as nat;
    let inst = prog.insts@[c.pc];
    let pos = c.pos;
    if super::spec_scs::no_rs(stack) {
        super::spec_scs::lemma_no_rs(stack);
        super::spec_scs::lemma_steps_no_rs(prog, v, c, stack);
    }
    if !(inst is LookStart) && !(inst is LookEnd) {
        super::spec_scs::lemma_scs_other(prog, v, c, stack);
        super::spec_scs::lemma_scs_run_csm_stuck(prog, ctx, v, last, c, stack);
    }
    super::spec_vlb::lemma_no_vlb_any(prog, v, c, stack);
    if local_item(inst) {
        if vm_back_csm(prog, ctx, v, last, stack, f) is Some {
            lemma_back_csm_rv(prog, ctx, v, last, stack, f);
        }
        if let Some(e) = local_item_spec(prog, v.s, pos, inst) {
            lemma_run_csm_rv(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
        }
    } else if state_inst(inst) {
        if let Some(x) = state_step(inst, c) {
            lemma_run_csm_rv(prog, ctx, v, last, x, stack, f);
        }
    } else if look1_at(prog, c.pc) {
        if vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 3, pos), stack, f) is Some {
            lemma_run_csm_rv(prog, ctx, v, last, moved(c, c.pc + 3, pos), stack, f);
        }
        if vm_back_csm(prog, ctx, v, last, stack, f) is Some {
            lemma_back_csm_rv(prog, ctx, v, last, stack, f);
        }
    } else if verb_kind_m(prog, c.pc) is Some || skip_named(prog, c.pc) is Some {
        // A verb, a `(*MARK)` or (#2329) a `(*SKIP:NAME)`: the same mark
        // and last mark set and the same choice point pushed in both runs.
        let m = mark_set(prog, c);
        if super::spec_scs::no_rs(stack) {
            assert(!super::spec_scs::is_restore(ChoiceC::Verb(m)));
        }
        lemma_run_csm_rv(prog, ctx, v, last_set(prog, c.pc, last), moved(m, c.pc + 1, pos), stack.push(ChoiceC::Verb(m)), f);
    } else if accept_at(prog, c.pc) {
        if accept_end(prog, v, c, stack) is None {
            match accept_step(prog, v, c, stack) {
                GroupNext::Go(x, st) => {
                    lemma_run_csm_rv(prog, ctx, v, last, x, st, f);
                },
                GroupNext::Back(st) => {
                    lemma_back_csm_rv(prog, ctx, v, last, st, f);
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
                lemma_run_csm_rv(prog, ctx, v, last, x, st, f);
            },
            GroupNext::Back(st) => {
                lemma_back_csm_rv(prog, ctx, v, last, st, f);
            },
            GroupNext::Stuck => {
                // With a mark-setting verb this run gives no answer here.
                assert(csm_nv(prog));
                if fuel >= super::spec_napl::napl_cost(prog, c) {
                    let g = (fuel - super::spec_napl::napl_cost(prog, c)) as nat;
                    match super::spec_napl::napl_step(prog, v, c, stack) {
                        GroupNext::Go(x, st) => {
                            lemma_run_csm_rv(prog, ctx, v, last, x, st, g);
                        },
                        GroupNext::Back(st) => {
                            lemma_back_csm_rv(prog, ctx, v, last, st, g);
                        },
                        GroupNext::Stuck => {
                            if super::spec_scs::no_scs(prog) {
                                super::spec_scs::lemma_scs_stuck(prog, v, c, stack);
                                super::spec_scs::lemma_scs_run_csm_stuck(prog, ctx, v, last, c, stack);
                            }
                            reveal_with_fuel(super::spec_scs::scs_run_csm, 1);
                            if inst is LookStart || inst is LookEnd {
                                lemma_run_csm_napl(prog, ctx, v, last, c, stack, g);
                                assert(g + super::spec_napl::napl_cost(prog, c) == fuel);
                                assert(vm_run_csm(prog, ctx, v, last, c, stack, fuel) == super::spec_scs::scs_run_csm(prog, ctx, v, last, c, stack, f));
                            }
                            if fuel >= super::spec_scs::scs_cost(prog, c) {
                                let h = (fuel - super::spec_scs::scs_cost(prog, c)) as nat;
                                match super::spec_scs::scs_step(prog, v, c, stack) {
                                    super::spec_scs::ScsNext::Go(w, x, st) => {
                                        lemma_run_csm_rv(prog, ctx, w, last, x, st, h);
                                    },
                                    super::spec_scs::ScsNext::Back(st) => {
                                        lemma_back_csm_rv(prog, ctx, v, last, st, h);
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
}

/// [`lemma_run_csm_rv`] for backtracking: onto a `(*MARK)`'s choice point
/// on below it in both runs, onto an unnamed cutting verb's to the same
/// boundary ([`lemma_rv_boundary`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_back_csm_rv<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    stack: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        ctx_ok(prog, ctx),
        rv_verbs(prog),
        no_skip_name(prog) || no_look(prog),
        forall|k: int| 0 <= k < prog.insts@.len() && #[trigger] mark_name(prog, k) is Some ==> mark_only(prog, k) is Some,
        super::spec_vlb::no_vlb(prog),
        vm_back_csm(prog, ctx, v, last, stack, fuel) is Some,
        super::spec_scs::no_rs(stack) || !super::spec_scs::no_scs(prog),
    ensures
        vm_back_csm(prog, ctx, v, last, stack, fuel) == vm_back_cm(prog, v, last, stack, fuel),
    decreases fuel, 1nat,
{
    reveal_with_fuel(vm_run_csm, 1);
    reveal_with_fuel(vm_back_csm, 1);
    reveal_with_fuel(vm_rep_csm, 1);
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
    if stack.len() > 0 {
        let d = stack.drop_last();
        if super::spec_scs::no_rs(stack) {
            super::spec_scs::lemma_no_rs(stack);
        }
        assert(stack.last() == stack[stack.len() - 1]);
        match stack.last() {
            ChoiceC::At(x) => {
                lemma_run_csm_rv(prog, ctx, v, last, x, d, fuel);
            },
            ChoiceC::Rep(x, aux) => {
                super::spec_vlb::lemma_no_vlb_any(prog, v, x, d);
                assert(!super::spec_vlb::is_retry(prog, stack.last()));
                if fuel > 0 {
                    let rn = super::spec_xrep_cs::cs_rep_back(prog, v.s, v.floor, x.pc, x.pos, aux);
                    lemma_rep_csm_rv(prog, ctx, v, last, x, rn, d, (fuel - 1) as nat);
                }
            },
            ChoiceC::Mark(x, k) => {
                if mark_neg(prog, x, k) {
                    lemma_run_csm_rv(prog, ctx, v, last, moved(x, prog.insts@[x.pc]->end as int + 1, x.pos), d, fuel);
                } else if mark_cond(prog, x, k) {
                    lemma_run_csm_rv(prog, ctx, v, last, moved(x, cond_target(prog, x.pc, false), x.pos), d, fuel);
                } else if fuel > 0 {
                    // BT-scs: the view a restore marker puts back, in both.
                    super::spec_scs::lemma_cs_view(prog, v, stack.last());
                    if super::spec_scs::no_scs(prog) {
                        super::spec_scs::lemma_back_view(v, stack.last());
                    }
                    lemma_back_csm_rv(prog, ctx, super::spec_scs::back_view(v, stack.last()), last, d, (fuel - 1) as nat);
                }
            },
            ChoiceC::Verb(x) => {
                lemma_verb_kind_m(prog, x.pc);
                if fuel > 0 && verb_kind_m(prog, x.pc) is Some {
                    if mark_name(prog, x.pc) is Some {
                        // A `(*MARK)`'s: on below it in both runs.
                        assert(mark_only(prog, x.pc) is Some);
                        assert(verb_kind_m(prog, x.pc) == Some(VerbKind::Mark));
                        lemma_back_csm_rv(prog, ctx, v, last, d, (fuel - 1) as nat);
                    } else {
                        let k = verb_kind(prog, x.pc)->0;
                        assert(rv_verb(prog, x.pc));
                        lemma_rv_boundary(prog, ctx, d, k, x.pc);
                        lemma_verb_boundary(prog, d, k is Then, x.pc, 0);
                        let b = static_boundary(prog, ctx, d, k, x.pc);
                        if b >= 0 {
                            lemma_back_csm_rv(prog, ctx, v, last, stack.subrange(0, b + 1), (fuel - 1) as nat);
                        }
                    }
                } else if fuel > 0 {
                    if let Some(nm) = skip_named(prog, x.pc) {
                        // A `(*SKIP:NAME)`'s (#2329): found, the same
                        // boundary below the mark in both runs
                        // (`spec::skip_next`); found nothing, going on
                        // below it is going on below the stack made
                        // inert (`spec_csn::lemma_inert_back`), recursion's
                        // marks included.
                        assert(!no_skip_name(prog));
                        let f = (fuel - 1) as nat;
                        lemma_skip_search(prog, d, nm);
                        if let SkipFound::Mark(at) = skip_search(prog, d, nm) {
                            let b = verb_boundary(prog, d.subrange(0, at), false, snap(d[at]).pc, 0);
                            lemma_verb_boundary(prog, d.subrange(0, at), false, snap(d[at]).pc, 0);
                            if b >= 0 {
                                assert(d.subrange(0, b + 1) =~= stack.subrange(0, b + 1));
                                lemma_back_csm_rv(prog, ctx, v, last, stack.subrange(0, b + 1), f);
                            }
                        } else if skip_search(prog, d, nm) is NotFound && one_skip_name(prog) {
                            lemma_back_csm_rv(prog, ctx, v, last, d, f);
                            super::spec_csn::lemma_inert_back(prog, v, last, d, x.pc, f);
                        }
                    }
                }
            },
            ChoiceC::Rec(_) => {
                if fuel > 0 {
                    lemma_back_csm_rv(prog, ctx, v, last, d, (fuel - 1) as nat);
                }
            },
        }
    }
}

/// [`lemma_run_csm_rv`] for a `RepeatOne`'s answer.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rep_csm_rv<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    rn: RepNext,
    stack: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        ctx_ok(prog, ctx),
        rv_verbs(prog),
        no_skip_name(prog) || no_look(prog),
        forall|k: int| 0 <= k < prog.insts@.len() && #[trigger] mark_name(prog, k) is Some ==> mark_only(prog, k) is Some,
        super::spec_vlb::no_vlb(prog),
        vm_rep_csm(prog, ctx, v, last, c, rn, stack, fuel) is Some,
        super::spec_scs::no_rs(stack) || !super::spec_scs::no_scs(prog),
    ensures
        vm_rep_csm(prog, ctx, v, last, c, rn, stack, fuel) == vm_rep_cm(prog, v, last, c, rn, stack, fuel),
    decreases fuel, 2nat,
{
    reveal_with_fuel(vm_run_csm, 1);
    reveal_with_fuel(vm_back_csm, 1);
    reveal_with_fuel(vm_rep_csm, 1);
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
    if super::spec_scs::no_rs(stack) {
        super::spec_scs::lemma_no_rs(stack);
    }
    match rn {
        RepNext::Go(e, ch) => {
            lemma_run_csm_rv(prog, ctx, v, last, moved(c, c.pc + 2, e), push_lift(stack, ch, c), fuel);
        },
        RepNext::Fail => {
            lemma_back_csm_rv(prog, ctx, v, last, stack, fuel);
        },
        RepNext::Stuck => {},
    }
}

} // verus!
