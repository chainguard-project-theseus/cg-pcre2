//! The run with the verbs' static boundaries and marks, `vm_run_csm`
//! (VS-csm, BT-mark part 1, #1947; proof and spec only).
//!
//! `spec::vm_run_cs` is the run whose cutting verbs cut to a boundary
//! read from a context map fixed at compile time; marks exist only in
//! `spec::vm_run_cm` (VS-mark-b), beside `spec::vm_run_cv`.
//! [`vm_run_csm`] has both: it is `vm_run_cs` with the mark-setting verbs
//! (`spec::verb_kind_m`) and the answer's marks (`spec::MarkPair`), as
//! `vm_run_cm` is `vm_run_cv` with them.
//!
//! Since BT-mark part 3 (#1941), the native templates' run equations are
//! stated against `vm_run_csm`, `vm_back_csm` and `vm_rep_csm` from the
//! search's last mark (`btnative`'s `run_t`, `back_t`, `rep_t`); only
//! `btnative::lemma_search` projects the answer back to `vm_run_cs`
//! ([`lemma_run_csm_cs`]), so the search's statement is unchanged.
//!
//! - From the attempt's start it is `vm_run_cm`, answer and marks
//!   ([`lemma_run_csm_start`]), for a context map that also gives each
//!   mark-setting verb's move ([`ctx_marks`]), in a program whose
//!   `(*SKIP:NAME)`s it steps as `vm_run_cm` does ([`sk_csm`]; BT-skipname).
//! - On a program with no mark-setting verb and no `(*SKIP:NAME)`
//!   (`spec::no_skip_name`) its answer without the marks is `vm_run_cs`'s
//!   and the last mark is the one it started with ([`lemma_run_csm_cs`]).
//! - Beside recursion, on a program whose only mark-setting verb is
//!   `(*MARK:NAME)`, it is `vm_run_cm` from any state wherever it answers,
//!   with no context-map invariant (`spec_csm_rv::lemma_run_csm_rv`,
//!   BT-mark-rec, #2328).

#[cfg(verus_keep_ghost)]
use super::prog::{Inst, LookKind, Program, RepeatMode};
#[cfg(verus_keep_ghost)]
use super::spec::*;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::units::CodeUnit;
use vstd::prelude::*;

verus! {

// ---- The run ----

/// The programs whose non-atomic lookarounds and variable-length
/// lookbehinds [`vm_run_csm`] steps (VS-csm): `vm_run_cs`'s
/// ([`rv_verbs`]) with no mark-setting verb ([`no_mark`]), whose cutting
/// verbs need no context map.
pub(crate) open spec fn csm_nv<U>(prog: Program<U>) -> bool {
    rv_verbs(prog) && no_mark(prog)
}

/// The run with the verbs' static boundaries and marks (VS-csm):
/// [`vm_run_cs`], with the mark-setting verbs ([`verb_kind_m`]) and the
/// answer's marks ([`MarkPair`]) as [`vm_run_cm`] has them. A
/// mark-setting verb sets the config's mark and the last mark
/// ([`mark_set`], [`last_set`]) and pushes its choice point with the mark
/// set; backtracking onto a `(*MARK)`'s goes on below it, and onto a
/// named cutting verb's cuts to the unnamed one's [`static_boundary`].
/// A non-atomic lookaround and a variable-length lookbehind step only in
/// a program [`csm_nv`] admits. From the attempt's start it is
/// [`vm_run_cm`] ([`lemma_run_csm_start`], under [`sk_csm`]); with no
/// mark-setting verb and no `(*SKIP:NAME)` it is [`vm_run_cs`]
/// ([`lemma_run_csm_cs`]).
#[verifier::opaque]
pub(crate) open spec fn vm_run_csm<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    stack: Seq<ChoiceC>,
    fuel: nat,
) -> Option<(Ended, MarkPair)>
    decreases fuel, 0nat,
{
    if fuel == 0 || !(0 <= c.pc < prog.insts@.len()) {
        None
    } else {
        let f = (fuel - 1) as nat;
        let inst = prog.insts@[c.pc];
        let pos = c.pos;
        match inst {
            Inst::Jump(t) => vm_run_csm(prog, ctx, v, last, moved(c, t as int, pos), stack, f),
            Inst::Split { first, second } => vm_run_csm(
                prog,
                ctx,
                v,
                last,
                moved(c, first as int, pos),
                stack.push(ChoiceC::At(moved(c, second as int, pos))),
                f,
            ),
            Inst::Fail => vm_back_csm(prog, ctx, v, last, stack, f),
            Inst::Match => if match_ok(state_view(v, c), pos) {
                Some(marked(Ended::Match((c.start, pos, c.slots)), c, last))
            } else {
                vm_back_csm(prog, ctx, v, last, stack, f)
            },
            Inst::Assert(a) => if anchor_spec(
                a,
                v.s,
                v.whole,
                v.true_end,
                v.notbol,
                v.noteol,
                v.start_offset,
                prog.newline,
                prog.utf,
                pos,
            ) {
                vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack, f)
            } else {
                vm_back_csm(prog, ctx, v, last, stack, f)
            },
            Inst::WordBoundary { negated } => if boundary_spec(prog.tables, v.s, v.floor, prog.utf, pos, negated) {
                vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack, f)
            } else {
                vm_back_csm(prog, ctx, v, last, stack, f)
            },
            Inst::UcpWordBoundary { negated } => if ucp_boundary_spec(v.s, v.floor, prog.utf, pos, negated) {
                vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack, f)
            } else {
                vm_back_csm(prog, ctx, v, last, stack, f)
            },
            Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } | Inst::BackrefCaseless { .. } => match ref_next_c(prog, v, c, inst) {
                Some(Some(e)) => vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f),
                Some(None) => vm_back_csm(prog, ctx, v, last, stack, f),
                None => None,
            },
            Inst::Cond { .. } => match cond_next_r(prog, c, stack, inst) {
                Some(t) => vm_run_csm(prog, ctx, v, last, moved(c, t, pos), stack, f),
                None => None,
            },
            Inst::Repeat { .. } | Inst::NullCheck { .. } => match count_next_c(c, inst) {
                Some((t, x)) => vm_run_csm(prog, ctx, v, last, moved(c, t, pos), count_stack(stack, x), f),
                None => None,
            },
            Inst::Recurse { group, target, .. } => if fuel >= call_cost(c, group) {
                vm_run_csm(
                    prog,
                    ctx,
                    v,
                    last,
                    moved(c, target as int, pos),
                    stack.push(ChoiceC::Rec(c)),
                    (fuel - call_cost(c, group)) as nat,
                )
            } else {
                None
            },
            Inst::GroupEnd { group } => match ret_step(prog, stack, group) {
                Some(Some((x, list))) => if fuel >= ret_cost(c, list) {
                    vm_run_csm(
                        prog,
                        ctx,
                        v,
                        last,
                        ret_config(x, c, list),
                        stack.push(ChoiceC::Rec(c)),
                        (fuel - ret_cost(c, list)) as nat,
                    )
                } else {
                    None
                },
                Some(None) => vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack, f),
                None => None,
            },
            Inst::AnyNewline => match nl_next(prog, v, pos) {
                Some(e) => vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f),
                None => vm_back_csm(prog, ctx, v, last, stack, f),
            },
            Inst::Callout(_) => vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack, f),
            Inst::LiteralAlt { first, count } => match super::spec_lalt::lalt_spec(prog.literals@, v.s, pos, first, count) {
                Some(e) => vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f),
                None => vm_back_csm(prog, ctx, v, last, stack, f),
            },
            // VS-wany: the view's mode-free `.`, as in `vm_run_cs`.
            Inst::AnyWide { nl } => match super::spec::wany_spec(prog, v.s, pos, nl) {
                Some(e) => vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f),
                None => vm_back_csm(prog, ctx, v, last, stack, f),
            },
            // VS-nlw: the view's mode-free `\R`, as in `vm_run_cs`.
            Inst::NlWide => match super::spec::nlw_next(prog, v, pos) {
                Some(e) => vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f),
                None => vm_back_csm(prog, ctx, v, last, stack, f),
            },
            // VS-X-c: a lone `\X`, as in `vm_run_cs`.
            Inst::ExtGrapheme => match xg_next(prog, v, pos) {
                Some(e) => vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f),
                None => vm_back_csm(prog, ctx, v, last, stack, f),
            },
            Inst::ScriptRun { reg } => if fuel >= sr_cost(c, reg) {
                match sr_next(prog, v, c, reg) {
                    Some(ok) => if ok {
                        vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack, (fuel - sr_cost(c, reg)) as nat)
                    } else {
                        vm_back_csm(prog, ctx, v, last, stack, (fuel - sr_cost(c, reg)) as nat)
                    },
                    None => None,
                }
            } else {
                None
            },
            Inst::RepeatOne { min, max, mode } => vm_rep_csm(
                prog,
                ctx,
                v,
                last,
                c,
                super::spec_xrep_cs::cs_rep_start(prog, v.s, v.floor, c.pc, pos, min, max, mode),
                stack,
                f,
            ),
            _ => if local_item(inst) {
                match local_item_spec(prog, v.s, pos, inst) {
                    Some(e) => vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f),
                    None => vm_back_csm(prog, ctx, v, last, stack, f),
                }
            } else if state_inst(inst) {
                match state_step(inst, c) {
                    Some(n) => vm_run_csm(prog, ctx, v, last, n, stack, f),
                    None => None,
                }
            } else if look1_at(prog, c.pc) {
                if look1_holds(prog, v, c.pc, pos) {
                    vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 3, pos), stack, f)
                } else {
                    vm_back_csm(prog, ctx, v, last, stack, f)
                }
            } else if verb_kind_m(prog, c.pc) is Some || skip_named(prog, c.pc) is Some {
                // A verb, or one that sets a mark, or (BT-skipname) a
                // `(*SKIP:NAME)`, which sets none, as in [`vm_run_cm`].
                vm_run_csm(
                    prog,
                    ctx,
                    v,
                    last_set(prog, c.pc, last),
                    moved(mark_set(prog, c), c.pc + 1, pos),
                    stack.push(ChoiceC::Verb(mark_set(prog, c))),
                    f,
                )
            } else if accept_at(prog, c.pc) {
                match accept_end(prog, v, c, stack) {
                    Some(e) => Some(marked(e, c, last)),
                    None => match accept_step(prog, v, c, stack) {
                        GroupNext::Go(n, st) => vm_run_csm(prog, ctx, v, last, n, st, f),
                        GroupNext::Back(st) => vm_back_csm(prog, ctx, v, last, st, f),
                        GroupNext::Stuck => None,
                    },
                }
            } else {
                match group_step(prog, v, c, stack) {
                    GroupNext::Go(n, st) => vm_run_csm(prog, ctx, v, last, n, st, f),
                    GroupNext::Back(st) => vm_back_csm(prog, ctx, v, last, st, f),
                    GroupNext::Stuck => match cond_step(prog, v, c, stack) {
                        GroupNext::Go(n, st) => vm_run_csm(prog, ctx, v, last, n, st, f),
                        GroupNext::Back(st) => vm_back_csm(prog, ctx, v, last, st, f),
                        // A non-atomic lookaround, then a variable-length
                        // lookbehind, as in [`vm_run_cs`], in a program
                        // [`csm_nv`] admits.
                        GroupNext::Stuck => if csm_nv(prog) && fuel >= super::spec_napl::napl_cost(prog, c) {
                            match super::spec_napl::napl_step(prog, v, c, stack) {
                                GroupNext::Go(n, st) => vm_run_csm(
                                    prog,
                                    ctx,
                                    v,
                                    last,
                                    n,
                                    st,
                                    (fuel - super::spec_napl::napl_cost(prog, c)) as nat,
                                ),
                                GroupNext::Back(st) => vm_back_csm(
                                    prog,
                                    ctx,
                                    v,
                                    last,
                                    st,
                                    (fuel - super::spec_napl::napl_cost(prog, c)) as nat,
                                ),
                                // A scan_substring (BT-scs) where no
                                // variable-length lookbehind steps.
                                GroupNext::Stuck => if super::spec_vlb::vlb_step(prog, v, c, stack) is Stuck {
                                    super::spec_scs::scs_run_csm(prog, ctx, v, last, c, stack, f)
                                } else if fuel >= super::spec_vlb::vlb_cost(prog, c, stack) {
                                    match super::spec_vlb::vlb_step(prog, v, c, stack) {
                                        GroupNext::Go(n, st) => vm_run_csm(
                                            prog,
                                            ctx,
                                            v,
                                            last,
                                            n,
                                            st,
                                            (fuel - super::spec_vlb::vlb_cost(prog, c, stack)) as nat,
                                        ),
                                        GroupNext::Back(st) => vm_back_csm(
                                            prog,
                                            ctx,
                                            v,
                                            last,
                                            st,
                                            (fuel - super::spec_vlb::vlb_cost(prog, c, stack)) as nat,
                                        ),
                                        GroupNext::Stuck => None,
                                    }
                                } else {
                                    None
                                },
                            }
                        } else {
                            None
                        },
                    },
                }
            },
        }
    }
}

/// Backtracking in [`vm_run_csm`] (VS-csm): [`vm_back_cs`]'s, with the
/// last mark carried, onto a `(*MARK)`'s choice point on below it, and
/// onto a named cutting verb's as onto the unnamed one's, as
/// [`vm_back_cm`].
#[verifier::opaque]
pub(crate) open spec fn vm_back_csm<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    stack: Seq<ChoiceC>,
    fuel: nat,
) -> Option<(Ended, MarkPair)>
    decreases fuel, 1nat,
{
    if stack.len() == 0 {
        Some((Ended::NoMatch, MarkPair { mark: 0, last }))
    } else {
        match stack.last() {
            ChoiceC::At(x) => vm_run_csm(prog, ctx, v, last, x, stack.drop_last(), fuel),
            ChoiceC::Rep(x, aux) => if fuel == 0 {
                None
            } else if csm_nv(prog) && super::spec_vlb::retry_x(prog, x) {
                match super::spec_vlb::retry_step(prog, v, x, aux, stack.drop_last()) {
                    GroupNext::Go(n, st) => vm_run_csm(prog, ctx, v, last, n, st, (fuel - 1) as nat),
                    GroupNext::Back(st) => vm_back_csm(prog, ctx, v, last, st, (fuel - 1) as nat),
                    GroupNext::Stuck => None,
                }
            } else {
                vm_rep_csm(
                    prog,
                    ctx,
                    v,
                    last,
                    x,
                    super::spec_xrep_cs::cs_rep_back(prog, v.s, v.floor, x.pc, x.pos, aux),
                    stack.drop_last(),
                    (fuel - 1) as nat,
                )
            },
            ChoiceC::Mark(x, k) => if mark_neg(prog, x, k) {
                vm_run_csm(prog, ctx, v, last, moved(x, prog.insts@[x.pc]->end as int + 1, x.pos), stack.drop_last(), fuel)
            } else if mark_cond(prog, x, k) {
                vm_run_csm(prog, ctx, v, last, moved(x, cond_target(prog, x.pc, false), x.pos), stack.drop_last(), fuel)
            } else if fuel == 0 {
                None
            } else {
                // BT-scs: a restore marker puts its view back.
                vm_back_csm(prog, ctx, super::spec_scs::cs_view(prog, v, stack.last()), last, stack.drop_last(), (fuel - 1) as nat)
            },
            ChoiceC::Verb(x) => if fuel == 0 {
                None
            } else {
                match verb_kind_m(prog, x.pc) {
                    Some(k) => if k is Branch || k is GroupEnd || k is Mark {
                        vm_back_csm(prog, ctx, v, last, stack.drop_last(), (fuel - 1) as nat)
                    } else {
                        let b = static_boundary(prog, ctx, stack.drop_last(), k, x.pc);
                        if b < 0 {
                            Some(marked(verb_end(k, x), x, last))
                        } else {
                            vm_back_csm(prog, ctx, v, last, stack.subrange(0, b + 1), (fuel - 1) as nat)
                        }
                    },
                    // A `(*SKIP:NAME)` (BT-skipname): its search found the
                    // mark, and, as `vm_run_cm`'s step (`spec::skip_next`),
                    // with no boundary below the mark the attempt ends
                    // skipping to the mark's position, else backtracking
                    // goes on onto the boundary (#2329: beside recursion,
                    // the innermost open call below the mark, whose call
                    // fails; with no lookaround and no recursion there is
                    // none, `lemma_boundary_no_look`). Found nothing in a
                    // program with one skip name (BT-skipname-ign,
                    // `spec_csn`; beside recursion too since #2444): on
                    // below it, as a marker. Else (a call's or a return's
                    // frame first, `Call`) no answer, where native code
                    // bails.
                    None => match skip_named(prog, x.pc) {
                        Some(n) => match skip_search(prog, stack.drop_last(), n) {
                            SkipFound::Mark(at) => {
                                let d = stack.drop_last();
                                let b = verb_boundary(prog, d.subrange(0, at), false, snap(d[at]).pc, 0);
                                if b < 0 {
                                    Some(marked(Ended::Skip(snap(d[at]).pos), x, last))
                                } else {
                                    vm_back_csm(prog, ctx, v, last, d.subrange(0, b + 1), (fuel - 1) as nat)
                                }
                            },
                            SkipFound::NotFound => if one_skip_name(prog) {
                                vm_back_csm(prog, ctx, v, last, stack.drop_last(), (fuel - 1) as nat)
                            } else {
                                None
                            },
                            _ => None,
                        },
                        None => None,
                    },
                }
            },
            ChoiceC::Rec(_) => if fuel == 0 {
                None
            } else {
                vm_back_csm(prog, ctx, v, last, stack.drop_last(), (fuel - 1) as nat)
            },
        }
    }
}

/// [`vm_run_csm`] after the `RepeatOne` at `c.pc` answered `r`, as
/// [`vm_rep_cs`].
#[verifier::opaque]
pub(crate) open spec fn vm_rep_csm<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    r: RepNext,
    stack: Seq<ChoiceC>,
    fuel: nat,
) -> Option<(Ended, MarkPair)>
    decreases fuel, 2nat,
{
    match r {
        RepNext::Go(e, ch) => vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 2, e), push_lift(stack, ch, c), fuel),
        RepNext::Fail => vm_back_csm(prog, ctx, v, last, stack, fuel),
        RepNext::Stuck => None,
    }
}

// ---- With no mark-setting verb, the run with static boundaries ----

/// [`vm_run_csm`] is [`vm_run_cs`] with marks (VS-csm): on a program with
/// no mark-setting verb ([`no_mark`]) its answer without the marks is
/// `vm_run_cs`'s, and the last mark is the one it started with.
pub(crate) proof fn lemma_run_csm_cs<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    stack: Seq<ChoiceC>,
    n: nat,
)
    requires
        no_mark(prog),
        no_skip_name(prog),
    ensures
        ended_of(vm_run_csm(prog, ctx, v, last, c, stack, n)) == vm_run_cs(prog, ctx, v, c, stack, n),
        vm_run_csm(prog, ctx, v, last, c, stack, n) matches Some((_, p)) ==> p.last == last,
    decreases n, 0nat,
{
    reveal_with_fuel(super::spec::vm_run_cs, 1);
    reveal_with_fuel(super::spec::vm_back_cs, 1);
    reveal_with_fuel(super::spec::vm_rep_cs, 1);
    reveal_with_fuel(vm_run_csm, 1);
    reveal_with_fuel(vm_back_csm, 1);
    reveal_with_fuel(vm_rep_csm, 1);
    if n == 0 || !(0 <= c.pc < prog.insts@.len()) {
    } else {
        let f = (n - 1) as nat;
        let inst = prog.insts@[c.pc];
        let pos = c.pos;
        assert(mark_name(prog, c.pc) is None);
        assert(verb_kind_m(prog, c.pc) == verb_kind(prog, c.pc));
        assert(mark_set(prog, c) == c);
        assert(last_set(prog, c.pc, last) == last);
        match inst {
            Inst::Jump(t) => {
                lemma_run_csm_cs(prog, ctx, v, last, moved(c, t as int, pos), stack, f);
            },
            Inst::Split { first, second } => {
                lemma_run_csm_cs(prog, ctx, v, last, moved(c, first as int, pos), stack.push(ChoiceC::At(moved(c, second as int, pos))), f);
            },
            Inst::Fail | Inst::Match => {
                lemma_back_csm_cs(prog, ctx, v, last, stack, f);
            },
            Inst::Assert(_) | Inst::WordBoundary { .. } | Inst::UcpWordBoundary { .. } => {
                lemma_run_csm_cs(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack, f);
                lemma_back_csm_cs(prog, ctx, v, last, stack, f);
            },
            Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } | Inst::BackrefCaseless { .. } => {
                if let Some(Some(e)) = ref_next_c(prog, v, c, inst) {
                    lemma_run_csm_cs(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
                }
                lemma_back_csm_cs(prog, ctx, v, last, stack, f);
            },
            Inst::Cond { .. } => {
                if let Some(t) = cond_next_r(prog, c, stack, inst) {
                    lemma_run_csm_cs(prog, ctx, v, last, moved(c, t, pos), stack, f);
                }
            },
            Inst::Repeat { .. } | Inst::NullCheck { .. } => {
                if let Some((t, x)) = count_next_c(c, inst) {
                    lemma_run_csm_cs(prog, ctx, v, last, moved(c, t, pos), count_stack(stack, x), f);
                }
            },
            Inst::Recurse { group, target, .. } => {
                if n >= call_cost(c, group) {
                    lemma_run_csm_cs(
                        prog,
                        ctx,
                        v,
                        last,
                        moved(c, target as int, pos),
                        stack.push(ChoiceC::Rec(c)),
                        (n - call_cost(c, group)) as nat,
                    );
                }
            },
            Inst::GroupEnd { group } => {
                match ret_step(prog, stack, group) {
                    Some(Some((x, list))) => {
                        if n >= ret_cost(c, list) {
                            lemma_run_csm_cs(
                                prog,
                                ctx,
                                v,
                                last,
                                ret_config(x, c, list),
                                stack.push(ChoiceC::Rec(c)),
                                (n - ret_cost(c, list)) as nat,
                            );
                        }
                    },
                    Some(None) => {
                        lemma_run_csm_cs(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack, f);
                    },
                    None => {},
                }
            },
            Inst::AnyNewline => {
                if let Some(e) = nl_next(prog, v, pos) {
                    lemma_run_csm_cs(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
                } else {
                    lemma_back_csm_cs(prog, ctx, v, last, stack, f);
                }
            },
            Inst::Callout(_) => {
                lemma_run_csm_cs(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack, f);
            },
            Inst::LiteralAlt { first, count } => {
                if let Some(e) = super::spec_lalt::lalt_spec(prog.literals@, v.s, pos, first, count) {
                    lemma_run_csm_cs(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
                } else {
                    lemma_back_csm_cs(prog, ctx, v, last, stack, f);
                }
            },
            Inst::AnyWide { nl } => {
                if let Some(e) = super::spec::wany_spec(prog, v.s, pos, nl) {
                    lemma_run_csm_cs(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
                } else {
                    lemma_back_csm_cs(prog, ctx, v, last, stack, f);
                }
            },
            // VS-nlw: the same arm in both runs.
            Inst::NlWide => {
                if let Some(e) = super::spec::nlw_next(prog, v, pos) {
                    lemma_run_csm_cs(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
                } else {
                    lemma_back_csm_cs(prog, ctx, v, last, stack, f);
                }
            },
            // VS-X-c: the same arm in both runs.
            Inst::ExtGrapheme => {
                if let Some(e) = xg_next(prog, v, pos) {
                    lemma_run_csm_cs(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
                } else {
                    lemma_back_csm_cs(prog, ctx, v, last, stack, f);
                }
            },
            Inst::ScriptRun { reg } => {
                if n >= sr_cost(c, reg) {
                    let g = (n - sr_cost(c, reg)) as nat;
                    if let Some(ok) = sr_next(prog, v, c, reg) {
                        if ok {
                            lemma_run_csm_cs(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack, g);
                        } else {
                            lemma_back_csm_cs(prog, ctx, v, last, stack, g);
                        }
                    }
                }
            },
            Inst::RepeatOne { min, max, mode } => {
                let rn = super::spec_xrep_cs::cs_rep_start(prog, v.s, v.floor, c.pc, pos, min, max, mode);
                lemma_rep_csm_cs(prog, ctx, v, last, c, rn, stack, f);
            },
            _ => {
                lemma_run_csm_cs_other(prog, ctx, v, last, c, stack, n);
            },
        }
    }
}

/// [`lemma_run_csm_cs`] at an instruction of the run's last arm: a local
/// item, a state step, a one-step lookaround, a verb, an `(*ACCEPT)` or a
/// group's.
pub(crate) proof fn lemma_run_csm_cs_other<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    stack: Seq<ChoiceC>,
    n: nat,
)
    requires
        no_mark(prog),
        no_skip_name(prog),
        n > 0,
        0 <= c.pc < prog.insts@.len(),
        !(prog.insts@[c.pc] is Jump || prog.insts@[c.pc] is Split || prog.insts@[c.pc] is Fail || prog.insts@[c.pc] is Match
            || prog.insts@[c.pc] is Assert || prog.insts@[c.pc] is WordBoundary || prog.insts@[c.pc] is UcpWordBoundary
            || prog.insts@[c.pc] is Backref || prog.insts@[c.pc] is BackrefList || prog.insts@[c.pc] is BackrefWide
            || prog.insts@[c.pc] is BackrefCaseless
            || prog.insts@[c.pc] is Cond || prog.insts@[c.pc] is Repeat || prog.insts@[c.pc] is NullCheck
            || prog.insts@[c.pc] is Recurse || prog.insts@[c.pc] is GroupEnd || prog.insts@[c.pc] is AnyNewline
            || prog.insts@[c.pc] is Callout || prog.insts@[c.pc] is LiteralAlt || prog.insts@[c.pc] is ScriptRun
            || prog.insts@[c.pc] is RepeatOne || prog.insts@[c.pc] is AnyWide || prog.insts@[c.pc] is ExtGrapheme),
        // VS-nlw: the caller's arm of its own.
        !(prog.insts@[c.pc] is NlWide),
    ensures
        ended_of(vm_run_csm(prog, ctx, v, last, c, stack, n)) == vm_run_cs(prog, ctx, v, c, stack, n),
        vm_run_csm(prog, ctx, v, last, c, stack, n) matches Some((_, p)) ==> p.last == last,
    decreases n, 0nat, 0nat,
{
    reveal_with_fuel(super::spec::vm_run_cs, 1);
    reveal_with_fuel(super::spec::vm_back_cs, 1);
    reveal_with_fuel(super::spec::vm_rep_cs, 1);
    reveal_with_fuel(vm_run_csm, 1);
    reveal_with_fuel(vm_back_csm, 1);
    reveal_with_fuel(vm_rep_csm, 1);
    let f = (n - 1) as nat;
    let inst = prog.insts@[c.pc];
    let pos = c.pos;
    assert(mark_name(prog, c.pc) is None);
    assert(verb_kind_m(prog, c.pc) == verb_kind(prog, c.pc));
    assert(mark_set(prog, c) == c);
    assert(last_set(prog, c.pc, last) == last);
    assert(csm_nv(prog) == rv_verbs(prog));
    // BT-scs: no scan_substring's step at an instruction that is no
    // lookaround's.
    if !(inst is LookStart) && !(inst is LookEnd) {
        super::spec_scs::lemma_scs_other(prog, v, c, stack);
        super::spec_scs::lemma_scs_run_csm_stuck(prog, ctx, v, last, c, stack);
    }
    if local_item(inst) {
        lemma_back_csm_cs(prog, ctx, v, last, stack, f);
        if let Some(e) = local_item_spec(prog, v.s, pos, inst) {
            lemma_run_csm_cs(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
        }
    } else if state_inst(inst) {
        if let Some(x) = state_step(inst, c) {
            lemma_run_csm_cs(prog, ctx, v, last, x, stack, f);
        }
    } else if look1_at(prog, c.pc) {
        lemma_run_csm_cs(prog, ctx, v, last, moved(c, c.pc + 3, pos), stack, f);
        lemma_back_csm_cs(prog, ctx, v, last, stack, f);
    } else if verb_kind(prog, c.pc) is Some {
        lemma_run_csm_cs(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack.push(ChoiceC::Verb(c)), f);
    } else if accept_at(prog, c.pc) {
        if accept_end(prog, v, c, stack) is None {
            match accept_step(prog, v, c, stack) {
                GroupNext::Go(x, st) => {
                    lemma_run_csm_cs(prog, ctx, v, last, x, st, f);
                },
                GroupNext::Back(st) => {
                    lemma_back_csm_cs(prog, ctx, v, last, st, f);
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
                lemma_run_csm_cs(prog, ctx, v, last, x, st, f);
            },
            GroupNext::Back(st) => {
                lemma_back_csm_cs(prog, ctx, v, last, st, f);
            },
            GroupNext::Stuck => {
                if rv_verbs(prog) && n >= super::spec_napl::napl_cost(prog, c) {
                    let g = (n - super::spec_napl::napl_cost(prog, c)) as nat;
                    match super::spec_napl::napl_step(prog, v, c, stack) {
                        GroupNext::Go(x, st) => {
                            lemma_run_csm_cs(prog, ctx, v, last, x, st, g);
                        },
                        GroupNext::Back(st) => {
                            lemma_back_csm_cs(prog, ctx, v, last, st, g);
                        },
                        GroupNext::Stuck => if super::spec_vlb::vlb_step(prog, v, c, stack) is Stuck {
                            // BT-scs: a scan_substring's step, the same in
                            // both.
                            reveal_with_fuel(super::spec_scs::scs_run_csm, 1);
                            if inst is LookStart || inst is LookEnd {
                                lemma_run_csm_napl(prog, ctx, v, last, c, stack, g);
                                super::spec_napl::lemma_run_cs_napl(prog, ctx, v, c, stack, g);
                                assert(g + super::spec_napl::napl_cost(prog, c) == n);
                                assert(vm_run_csm(prog, ctx, v, last, c, stack, n) == super::spec_scs::scs_run_csm(prog, ctx, v, last, c, stack, f));
                                assert(vm_run_cs(prog, ctx, v, c, stack, n) == super::spec_scs::scs_run_cs(prog, ctx, v, c, stack, n));
                            }
                            if n >= super::spec_scs::scs_cost(prog, c) {
                                let h = (n - super::spec_scs::scs_cost(prog, c)) as nat;
                                match super::spec_scs::scs_step(prog, v, c, stack) {
                                    super::spec_scs::ScsNext::Go(w, x, st) => {
                                        lemma_run_csm_cs(prog, ctx, w, last, x, st, h);
                                    },
                                    super::spec_scs::ScsNext::Back(st) => {
                                        lemma_back_csm_cs(prog, ctx, v, last, st, h);
                                    },
                                    super::spec_scs::ScsNext::Stuck => {},
                                }
                            }
                        } else {
                            if n >= super::spec_vlb::vlb_cost(prog, c, stack) {
                                let h = (n - super::spec_vlb::vlb_cost(prog, c, stack)) as nat;
                                match super::spec_vlb::vlb_step(prog, v, c, stack) {
                                    GroupNext::Go(x, st) => {
                                        lemma_run_csm_cs(prog, ctx, v, last, x, st, h);
                                    },
                                    GroupNext::Back(st) => {
                                        lemma_back_csm_cs(prog, ctx, v, last, st, h);
                                    },
                                    GroupNext::Stuck => {},
                                }
                            }
                        },
                    }
                }
            },
        }
    }
}

/// [`lemma_run_csm_cs`] for backtracking.
pub(crate) proof fn lemma_back_csm_cs<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    stack: Seq<ChoiceC>,
    n: nat,
)
    requires
        no_mark(prog),
        no_skip_name(prog),
    ensures
        ended_of(vm_back_csm(prog, ctx, v, last, stack, n)) == vm_back_cs(prog, ctx, v, stack, n),
        vm_back_csm(prog, ctx, v, last, stack, n) matches Some((_, p)) ==> p.last == last,
    decreases n, 1nat,
{
    reveal_with_fuel(super::spec::vm_run_cs, 1);
    reveal_with_fuel(super::spec::vm_back_cs, 1);
    reveal_with_fuel(super::spec::vm_rep_cs, 1);
    reveal_with_fuel(vm_run_csm, 1);
    reveal_with_fuel(vm_back_csm, 1);
    reveal_with_fuel(vm_rep_csm, 1);
    if stack.len() > 0 {
        let d = stack.drop_last();
        assert(csm_nv(prog) == rv_verbs(prog));
        match stack.last() {
            ChoiceC::At(x) => {
                lemma_run_csm_cs(prog, ctx, v, last, x, d, n);
            },
            ChoiceC::Rep(x, aux) => {
                if n > 0 && rv_verbs(prog) && super::spec_vlb::retry_x(prog, x) {
                    match super::spec_vlb::retry_step(prog, v, x, aux, d) {
                        GroupNext::Go(y, st) => {
                            lemma_run_csm_cs(prog, ctx, v, last, y, st, (n - 1) as nat);
                        },
                        GroupNext::Back(st) => {
                            lemma_back_csm_cs(prog, ctx, v, last, st, (n - 1) as nat);
                        },
                        GroupNext::Stuck => {},
                    }
                } else if n > 0 {
                    let rn = super::spec_xrep_cs::cs_rep_back(prog, v.s, v.floor, x.pc, x.pos, aux);
                    lemma_rep_csm_cs(prog, ctx, v, last, x, rn, d, (n - 1) as nat);
                }
            },
            ChoiceC::Mark(x, k) => {
                if mark_neg(prog, x, k) {
                    lemma_run_csm_cs(prog, ctx, v, last, moved(x, prog.insts@[x.pc]->end as int + 1, x.pos), d, n);
                } else if mark_cond(prog, x, k) {
                    lemma_run_csm_cs(prog, ctx, v, last, moved(x, cond_target(prog, x.pc, false), x.pos), d, n);
                } else if n > 0 {
                    // BT-scs: both put back the same view.
                    lemma_back_csm_cs(prog, ctx, super::spec_scs::cs_view(prog, v, stack.last()), last, d, (n - 1) as nat);
                }
            },
            ChoiceC::Verb(x) => {
                lemma_no_mark_kind(prog);
                assert(verb_kind_m(prog, x.pc) == verb_kind(prog, x.pc));
                if n > 0 {
                    if let Some(k) = verb_kind(prog, x.pc) {
                        lemma_verb_kind_m(prog, x.pc);
                        if k is Branch || k is GroupEnd {
                            lemma_back_csm_cs(prog, ctx, v, last, d, (n - 1) as nat);
                        } else {
                            let b = static_boundary(prog, ctx, d, k, x.pc);
                            if b >= 0 {
                                lemma_back_csm_cs(prog, ctx, v, last, stack.subrange(0, b + 1), (n - 1) as nat);
                            }
                        }
                    }
                }
            },
            ChoiceC::Rec(_) => {
                if n > 0 {
                    lemma_back_csm_cs(prog, ctx, v, last, d, (n - 1) as nat);
                }
            },
        }
    }
}

/// [`lemma_run_csm_cs`] for a `RepeatOne`'s answer.
pub(crate) proof fn lemma_rep_csm_cs<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    rn: RepNext,
    stack: Seq<ChoiceC>,
    n: nat,
)
    requires
        no_mark(prog),
        no_skip_name(prog),
    ensures
        ended_of(vm_rep_csm(prog, ctx, v, last, c, rn, stack, n)) == vm_rep_cs(prog, ctx, v, c, rn, stack, n),
        vm_rep_csm(prog, ctx, v, last, c, rn, stack, n) matches Some((_, p)) ==> p.last == last,
    decreases n, 2nat,
{
    reveal_with_fuel(super::spec::vm_run_cs, 1);
    reveal_with_fuel(super::spec::vm_back_cs, 1);
    reveal_with_fuel(super::spec::vm_rep_cs, 1);
    reveal_with_fuel(vm_run_csm, 1);
    reveal_with_fuel(vm_back_csm, 1);
    reveal_with_fuel(vm_rep_csm, 1);
    match rn {
        RepNext::Go(e, ch) => {
            lemma_run_csm_cs(prog, ctx, v, last, moved(c, c.pc + 2, e), push_lift(stack, ch, c), n);
        },
        RepNext::Fail => {
            lemma_back_csm_cs(prog, ctx, v, last, stack, n);
        },
        RepNext::Stuck => {},
    }
}


// ---- From the attempt's start, the run with marks ----

/// The programs whose non-atomic lookarounds [`vm_run_csm`] steps as
/// [`vm_run_cm`] does with no other premise (VS-csm): none, or a program
/// [`csm_nv`] admits, and no scan_substring, as `spec_napl::napl_cs` is
/// for [`vm_run_cs`].
pub(crate) open spec fn napl_csm<U>(prog: Program<U>) -> bool {
    (super::spec_napl::no_napl(prog) || csm_nv(prog)) && super::spec_scs::no_scs(prog)
}

/// The programs [`vm_run_csm`] is [`vm_run_cm`] on whatever it answers
/// (VS-csm): no `\X`, no callout point the native view leaves out, and
/// [`napl_csm`], and (BT-skipname) no `(*SKIP:NAME)`, whose search finding
/// nothing this run does not answer. Elsewhere it is where it answers.
pub(crate) open spec fn csm_ok<U>(prog: Program<U>) -> bool {
    no_xg(prog) && napl_csm(prog) && no_co(prog) && no_skip_name(prog)
}

/// The programs whose `(*SKIP:NAME)`s [`vm_run_csm`] steps as
/// [`vm_run_cm`] does (BT-skipname): none, or no lookaround (as
/// `spec::specified_sk` asks of a program with one), so that a search
/// that finds its mark meets no boundary but an open call's (#2329; none
/// with no recursion's instruction, [`lemma_boundary_no_look`]), with
/// the context map giving each one's move ([`ctx_skips`]).
pub(crate) open spec fn sk_csm<U>(prog: Program<U>, ctx: Seq<int>) -> bool {
    no_skip_name(prog) || (no_look(prog) && ctx_skips(prog, ctx))
}

/// The context map gives each `(*SKIP:NAME)`'s move (BT-skipname): on
/// past it in its context, as [`ctx_marks`] gives a mark-setting verb's.
pub(crate) open spec fn ctx_skips<U>(prog: Program<U>, ctx: Seq<int>) -> bool {
    forall|k: int| 0 <= k < prog.insts@.len() && #[trigger] skip_named(prog, k) is Some ==> at_ctx(prog, ctx, ctx[k], k + 1)
}

/// The context map gives each mark-setting verb's move (VS-csm): on past
/// it in its context, as [`ctx_moves`] gives an unnamed cutting verb's.
pub(crate) open spec fn ctx_marks<U>(prog: Program<U>, ctx: Seq<int>) -> bool {
    forall|k: int| 0 <= k < prog.insts@.len() && #[trigger] mark_name(prog, k) is Some ==> at_ctx(prog, ctx, ctx[k], k + 1)
}

/// From the attempt's start, the run with static boundaries and marks is
/// the run with marks ([`vm_run_cm`]), answer and marks (VS-csm), for a
/// context map of a program with no recursion's instruction, no
/// variable-length lookbehind (which [`vm_run_cm`] does not step) and
/// whose `(*SKIP:NAME)`s this run steps as [`vm_run_cm`] does
/// ([`sk_csm`], BT-skipname) that also gives the mark-setting verbs'
/// moves ([`ctx_marks`]): as
/// [`lemma_run_cs_start`], the run keeps [`run_ctx`], under which every
/// cutting verb's boundary, a named one's too, is its static one.
pub(crate) proof fn lemma_run_csm_start<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    fuel: nat,
)
    requires
        ctx_ok(prog, ctx),
        ctx_marks(prog, ctx),
        no_recurse(prog),
        super::spec_vlb::no_vlb(prog),
        sk_csm(prog, ctx),
        csm_ok(prog) || vm_run_csm(prog, ctx, v, last, c, Seq::empty(), fuel) is Some,
        c.pc == 0,
    ensures
        vm_run_csm(prog, ctx, v, last, c, Seq::empty(), fuel) == vm_run_cm(prog, v, last, c, Seq::empty(), fuel),
{
    reveal_with_fuel(vm_run_csm, 1);
    reveal_with_fuel(vm_back_csm, 1);
    reveal_with_fuel(vm_rep_csm, 1);
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
    if prog.insts@.len() > 0 {
        let e = Seq::<ChoiceC>::empty();
        reveal(stack_ctx);
        lemma_marks_ok(prog, e);
        assert(open_idx(prog, e).len() == 0);
        assert(stack_ctx(prog, ctx, e));
        assert(pt_ctx(prog, ctx, e, 0));
        lemma_run_csm_cm(prog, ctx, v, last, c, e, fuel);
    }
}

/// [`vm_run_csm`] is [`vm_run_cm`] from a state of [`run_ctx`] (VS-csm),
/// as [`lemma_run_cs`].
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_csm_cm<U: CodeUnit>(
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
        ctx_marks(prog, ctx),
        no_recurse(prog),
        super::spec_vlb::no_vlb(prog),
        csm_ok(prog) || vm_run_csm(prog, ctx, v, last, c, stack, fuel) is Some,
        run_ctx(prog, ctx, c.pc, stack),
        sk_csm(prog, ctx),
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
        lemma_ctx_moves(prog, ctx, c.pc);
        reveal(ctx_moves);
        assert(!recurse_inst(inst));
        super::spec_napl::lemma_napl_other(prog, v, c, stack);
        if super::spec_scs::no_scs(prog) {
            super::spec_scs::lemma_scs_stuck(prog, v, c, stack);
            super::spec_scs::lemma_scs_run_csm_stuck(prog, ctx, v, last, c, stack);
        }
        // BT-scs: no scan_substring's step at an instruction that is no
        // lookaround's.
        if !(inst is LookStart) && !(inst is LookEnd) {
            super::spec_scs::lemma_scs_other(prog, v, c, stack);
            super::spec_scs::lemma_scs_run_csm_stuck(prog, ctx, v, last, c, stack);
        }
        lemma_verb_kind_m(prog, c.pc);
        if verb_kind_m(prog, c.pc) is Some || skip_named(prog, c.pc) is Some {
            lemma_run_csm_cm_verb(prog, ctx, v, last, c, stack, fuel);
        } else if accept_at(prog, c.pc) {
            lemma_run_csm_cm_accept(prog, ctx, v, last, c, stack, fuel);
        } else {
            match inst {
                Inst::Jump(t) => {
                    lemma_ctx_go(prog, ctx, stack, c.pc, t as int);
                    lemma_run_csm_cm(prog, ctx, v, last, moved(c, t as int, pos), stack, f);
                },
                Inst::Split { first, second } => {
                    let ch = ChoiceC::At(moved(c, second as int, pos));
                    lemma_ctx_go(prog, ctx, stack, c.pc, second as int);
                    lemma_ctx_go(prog, ctx, stack, c.pc, first as int);
                    lemma_stack_ctx_push(prog, ctx, stack, ch);
                    lemma_open_push_plain(prog, ctx, stack, ch);
                    lemma_run_csm_cm(prog, ctx, v, last, moved(c, first as int, pos), stack.push(ch), f);
                },
                Inst::Cond { no, .. } => {
                    if let Some(t) = cond_next_r(prog, c, stack, inst) {
                        if t == c.pc + 1 {
                            lemma_ctx_go(prog, ctx, stack, c.pc, c.pc + 1);
                        } else {
                            lemma_ctx_go(prog, ctx, stack, c.pc, no as int);
                        }
                        lemma_run_csm_cm(prog, ctx, v, last, moved(c, t, pos), stack, f);
                    }
                },
                Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => {
                    if let Some((t, x)) = count_next_c(c, inst) {
                        lemma_ctx_go(prog, ctx, stack, c.pc, c.pc + 1);
                        lemma_ctx_go(prog, ctx, stack, c.pc, exit as int);
                        if let Some(y) = x {
                            let ch = ChoiceC::At(y);
                            lemma_stack_ctx_push(prog, ctx, stack, ch);
                            lemma_open_push_plain(prog, ctx, stack, ch);
                        }
                        lemma_run_csm_cm(prog, ctx, v, last, moved(c, t, pos), count_stack(stack, x), f);
                    }
                },
                Inst::Fail | Inst::Match => {
                    if csm_ok(prog) || vm_back_csm(prog, ctx, v, last, stack, f) is Some {
                        lemma_back_csm_cm(prog, ctx, v, last, stack, f);
                    }
                },
                Inst::RepeatOne { min, max, mode } => {
                    let rn = super::spec_xrep_cs::cs_rep_start(prog, v.s, v.floor, c.pc, pos, min, max, mode);
                    super::spec_xrep_cs::lemma_cs_rep_at(prog, v.s, v.floor, c.pc, pos, 0, min, max, mode);
                    lemma_rep_csm_cm(prog, ctx, v, last, c, rn, stack, f);
                },
                Inst::ScriptRun { reg } => {
                    if fuel >= sr_cost(c, reg) {
                        let g = (fuel - sr_cost(c, reg)) as nat;
                        if let Some(ok) = sr_next(prog, v, c, reg) {
                            if ok {
                                lemma_ctx_go(prog, ctx, stack, c.pc, c.pc + 1);
                                lemma_run_csm_cm(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack, g);
                            } else {
                                lemma_back_csm_cm(prog, ctx, v, last, stack, g);
                            }
                        }
                    }
                },
                Inst::AnyNewline => {
                    if let Some(e) = nl_next(prog, v, pos) {
                        lemma_ctx_go(prog, ctx, stack, c.pc, c.pc + 1);
                        lemma_run_csm_cm(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
                    } else {
                        lemma_back_csm_cm(prog, ctx, v, last, stack, f);
                    }
                },
                Inst::Callout(_) => {
                    lemma_ctx_go(prog, ctx, stack, c.pc, c.pc + 1);
                    lemma_run_csm_cm(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack, f);
                },
                Inst::LiteralAlt { first, count } => {
                    if let Some(e) = super::spec_lalt::lalt_spec(prog.literals@, v.s, pos, first, count) {
                        lemma_ctx_go(prog, ctx, stack, c.pc, c.pc + 1);
                        lemma_run_csm_cm(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
                    } else {
                        lemma_back_csm_cm(prog, ctx, v, last, stack, f);
                    }
                },
                Inst::AnyWide { nl } => {
                    if let Some(e) = super::spec::wany_spec(prog, v.s, pos, nl) {
                        lemma_ctx_go(prog, ctx, stack, c.pc, c.pc + 1);
                        lemma_run_csm_cm(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
                    } else {
                        lemma_back_csm_cm(prog, ctx, v, last, stack, f);
                    }
                },
                // VS-nlw: as `AnyWide`.
                Inst::NlWide => {
                    if let Some(e) = super::spec::nlw_next(prog, v, pos) {
                        lemma_ctx_go(prog, ctx, stack, c.pc, c.pc + 1);
                        lemma_run_csm_cm(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
                    } else {
                        lemma_back_csm_cm(prog, ctx, v, last, stack, f);
                    }
                },
                // VS-X-c: a lone `\X`, as `AnyWide`.
                Inst::ExtGrapheme => {
                    if let Some(e) = xg_next(prog, v, pos) {
                        lemma_ctx_go(prog, ctx, stack, c.pc, c.pc + 1);
                        lemma_run_csm_cm(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
                    } else {
                        lemma_back_csm_cm(prog, ctx, v, last, stack, f);
                    }
                },
                Inst::LookStart { .. } | Inst::LookEnd | Inst::AtomicStart | Inst::AtomicEnd => {
                    if look1_at(prog, c.pc) {
                        lemma_ctx_go(prog, ctx, stack, c.pc, c.pc + 3);
                        if csm_ok(prog) || vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 3, pos), stack, f) is Some {
                            lemma_run_csm_cm(prog, ctx, v, last, moved(c, c.pc + 3, pos), stack, f);
                        }
                        if csm_ok(prog) || vm_back_csm(prog, ctx, v, last, stack, f) is Some {
                            lemma_back_csm_cm(prog, ctx, v, last, stack, f);
                        }
                    } else if csm_nv(prog) {
                        // A group's step, a non-atomic lookaround's too,
                        // with no mark-setting verb and no context map.
                        super::spec_scs::lemma_ctx_no_rs(prog, ctx, stack);
                        lemma_run_csm_cm_nv(prog, ctx, v, last, c, stack, fuel);
                    } else {
                        lemma_run_csm_cm_group(prog, ctx, v, last, c, stack, fuel);
                    }
                },
                _ => {
                    assert(super::spec_napl::napl_step(prog, v, c, stack) is Stuck) by {
                        reveal(super::spec_napl::napl_step);
                    }
                    super::spec_scs::lemma_scs_other(prog, v, c, stack);
                    super::spec_scs::lemma_scs_run_csm_stuck(prog, ctx, v, last, c, stack);
                    if csm_ok(prog) || vm_back_csm(prog, ctx, v, last, stack, f) is Some {
                        lemma_back_csm_cm(prog, ctx, v, last, stack, f);
                    }
                    if !(inst is Verb) {
                        lemma_ctx_go(prog, ctx, stack, c.pc, c.pc + 1);
                        if csm_ok(prog) || vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack, f) is Some {
                            lemma_run_csm_cm(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack, f);
                        }
                        if let Some(x) = state_step(inst, c) {
                            assert(x.pc == c.pc + 1);
                            if csm_ok(prog) || vm_run_csm(prog, ctx, v, last, x, stack, f) is Some {
                                lemma_run_csm_cm(prog, ctx, v, last, x, stack, f);
                            }
                        }
                        match inst {
                            Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } | Inst::BackrefCaseless { .. } => {
                                if let Some(Some(e)) = ref_next_c(prog, v, c, inst) {
                                    if csm_ok(prog) || vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f) is Some {
                                        lemma_run_csm_cm(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
                                    }
                                }
                            },
                            _ => {
                                if let Some(e) = local_item_spec(prog, v.s, pos, inst) {
                                    if csm_ok(prog) || vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f) is Some {
                                        lemma_run_csm_cm(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
                                    }
                                }
                            },
                        }
                    }
                },
            }
        }
    }
}

/// [`lemma_run_csm_cm`] at a verb, a mark-setting one too: the mark set,
/// its choice point pushed, on past it in its context.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_csm_cm_verb<U: CodeUnit>(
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
        ctx_marks(prog, ctx),
        no_recurse(prog),
        super::spec_vlb::no_vlb(prog),
        csm_ok(prog) || vm_run_csm(prog, ctx, v, last, c, stack, fuel) is Some,
        run_ctx(prog, ctx, c.pc, stack),
        fuel > 0,
        sk_csm(prog, ctx),
        verb_kind_m(prog, c.pc) is Some || skip_named(prog, c.pc) is Some,
    ensures
        vm_run_csm(prog, ctx, v, last, c, stack, fuel) == vm_run_cm(prog, v, last, c, stack, fuel),
    decreases fuel, 0nat, 0nat,
{
    // BT-skipname: a `(*SKIP:NAME)`'s move is the context map's
    // (`ctx_skips`), as a mark-setting verb's is (`ctx_marks`).
    if skip_named(prog, c.pc) is Some {
        assert(!no_skip_name(prog));
        assert(at_ctx(prog, ctx, ctx[c.pc], c.pc + 1));
    }
    reveal_with_fuel(vm_run_csm, 1);
    reveal_with_fuel(vm_back_csm, 1);
    reveal_with_fuel(vm_rep_csm, 1);
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
    let f = (fuel - 1) as nat;
    let m = mark_set(prog, c);
    let ch = ChoiceC::Verb(m);
    let n = moved(m, c.pc + 1, c.pos);
    let st = stack.push(ch);
    lemma_ctx_moves(prog, ctx, c.pc);
    reveal(ctx_moves);
    lemma_verb_kind_m(prog, c.pc);
    assert(prog.insts@[c.pc] is Verb);
    assert(m.pc == c.pc);
    lemma_verb_ok_m(prog, c.pc);
    assert(mark_ok(prog, ch));
    assert(snap(ch).pc == c.pc);
    lemma_stack_ctx_push(prog, ctx, stack, ch);
    if verb_kind(prog, c.pc) == Some(VerbKind::GroupEnd) {
        assert(m == c);
        lemma_open_push_end(prog, ctx, stack, c);
    } else if verb_kind(prog, c.pc) == Some(VerbKind::Branch) {
        lemma_open_push_opener(prog, ctx, stack, ch);
    } else {
        lemma_ctx_go(prog, ctx, stack, c.pc, c.pc + 1);
        lemma_open_push_plain(prog, ctx, stack, ch);
    }
    lemma_run_csm_cm(prog, ctx, v, last_set(prog, c.pc, last), n, st, f);
}

/// [`lemma_run_csm_cm`] at an `(*ACCEPT)`, as [`lemma_run_cs_accept`].
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_csm_cm_accept<U: CodeUnit>(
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
        ctx_marks(prog, ctx),
        no_recurse(prog),
        super::spec_vlb::no_vlb(prog),
        csm_ok(prog) || vm_run_csm(prog, ctx, v, last, c, stack, fuel) is Some,
        run_ctx(prog, ctx, c.pc, stack),
        fuel > 0,
        sk_csm(prog, ctx),
        accept_at(prog, c.pc),
        verb_kind_m(prog, c.pc) is None,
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
    let pc = c.pc;
    assert(prog.insts@[pc] is Verb);
    assert(!look1_at(prog, pc));
    assert(!local_item(prog.insts@[pc]) && !state_inst(prog.insts@[pc]));
    if accept_end(prog, v, c, stack) is None {
        lemma_accept_to_norec(prog, stack, pc);
        let i = accept_to(prog, stack, pc, 0);
        if i >= 0 {
            let t = top_mark(stack, true);
            lemma_top_mark(stack, true);
            assert(t >= i) by {
                if t < i {
                    assert(passed(stack[i], true));
                }
            }
            lemma_stack_ctx_at(prog, ctx, stack, t);
            lemma_stack_ctx_prefix(prog, ctx, stack, t);
            assert(mark_ok(prog, stack[t]));
            let m = snap(stack[t]);
            let cut = stack.subrange(0, t);
            if let ChoiceC::Mark(mm, k) = stack[t] {
                assert(mm == m);
                assert(k is Look);
                lemma_look_g_not_c(prog, m.pc);
                if look_c_at(prog, m.pc) {
                    lemma_ctx_moves(prog, ctx, m.pc);
                    reveal(ctx_moves);
                    lemma_ctx_go(prog, ctx, cut, m.pc, prog.insts@[m.pc]->end as int + 1);
                    if let Some(t2) = prog.insts@[m.pc]->cond_no {
                        lemma_ctx_go(prog, ctx, cut, m.pc, t2 as int);
                    }
                    let n = Config {
                        pc: cond_target(prog, m.pc, !mark_neg(prog, m, MarkKind::Look)),
                        pos: m.pos,
                        start: m.start,
                        mark: m.mark,
                        ..c
                    };
                    assert(accept_step(prog, v, c, stack) == GroupNext::Go(n, cut));
                    lemma_run_csm_cm(prog, ctx, v, last, n, cut, f);
                } else if look_g_at(prog, m.pc) && !mark_neg(prog, m, MarkKind::Look) {
                    let end = prog.insts@[m.pc]->end as int;
                    lemma_ctx_moves(prog, ctx, m.pc);
                    reveal(ctx_moves);
                    lemma_ctx_go(prog, ctx, cut, m.pc, end + 1);
                    let n = Config { pc: end + 1, pos: m.pos, start: m.start, ..c };
                    assert(accept_step(prog, v, c, stack) == GroupNext::Go(n, cut));
                    lemma_run_csm_cm(prog, ctx, v, last, n, cut, f);
                } else {
                    lemma_back_csm_cm(prog, ctx, v, last, cut, f);
                }
            }
        } else {
            lemma_back_csm_cm(prog, ctx, v, last, stack, f);
        }
    }
}

/// [`lemma_run_csm_cm`] at a group's instruction, as
/// [`lemma_run_cs_group`].
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_csm_cm_group<U: CodeUnit>(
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
        ctx_marks(prog, ctx),
        no_recurse(prog),
        super::spec_vlb::no_vlb(prog),
        csm_ok(prog) || vm_run_csm(prog, ctx, v, last, c, stack, fuel) is Some,
        run_ctx(prog, ctx, c.pc, stack),
        fuel > 0,
        sk_csm(prog, ctx),
        0 <= c.pc < prog.insts@.len(),
        verb_kind_m(prog, c.pc) is None,
        !look1_at(prog, c.pc),
        !csm_nv(prog),
        prog.insts@[c.pc] is LookStart || prog.insts@[c.pc] is LookEnd || prog.insts@[c.pc] is AtomicStart
            || prog.insts@[c.pc] is AtomicEnd,
    ensures
        vm_run_csm(prog, ctx, v, last, c, stack, fuel) == vm_run_cm(prog, v, last, c, stack, fuel),
    decreases fuel, 0nat, 0nat,
{
    if let Inst::LookStart { look, end, .. } = prog.insts@[c.pc] {
        if let LookKind::Behind { max, .. } = look.kind {
            crate::vm::spec_lbu::lemma_behind_u_places(prog, v, c, stack, max, look.negated, end as int);
        }
    }
    reveal_with_fuel(vm_run_csm, 1);
    reveal_with_fuel(vm_back_csm, 1);
    reveal_with_fuel(vm_rep_csm, 1);
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
    let f = (fuel - 1) as nat;
    let pc = c.pc;
    lemma_ctx_moves(prog, ctx, pc);
    reveal(ctx_moves);
    lemma_look_g_not_c(prog, pc);
    assert(!local_item(prog.insts@[pc]) && !state_inst(prog.insts@[pc]));
    if super::spec_napl::no_napl(prog) {
        super::spec_napl::lemma_napl_stuck_gc(prog, ctx, v, c, stack);
    }
    if super::spec_scs::no_scs(prog) {
        super::spec_scs::lemma_scs_stuck(prog, v, c, stack);
        super::spec_scs::lemma_scs_run_csm_stuck(prog, ctx, v, last, c, stack);
    }
    match prog.insts@[pc] {
        Inst::AtomicStart => {
            let ch = ChoiceC::Mark(c, MarkKind::Atomic);
            lemma_stack_ctx_push(prog, ctx, stack, ch);
            lemma_open_push_opener(prog, ctx, stack, ch);
            lemma_run_csm_cm(prog, ctx, v, last, moved(c, pc + 1, c.pos), stack.push(ch), f);
        },
        Inst::AtomicEnd => {
            let o = ctx[pc];
            lemma_ctx_go(prog, ctx, stack, pc, pc);
            lemma_ctx_top(prog, ctx, stack);
            let i = top_mark(stack, false);
            lemma_ctx_moves(prog, ctx, o);
            assert(snap(stack[i]).pc == o);
            lemma_ctx_go(prog, ctx, stack.subrange(0, i), o, pc + 1);
            lemma_run_csm_cm(prog, ctx, v, last, moved(c, pc + 1, c.pos), stack.subrange(0, i), f);
        },
        Inst::LookStart { look, end, .. } => {
            if look_g_at(prog, pc) {
                let ch = ChoiceC::Mark(c, MarkKind::Look);
                lemma_stack_ctx_push(prog, ctx, stack, ch);
                lemma_open_push_opener(prog, ctx, stack, ch);
                lemma_ctx_go(prog, ctx, stack, pc, end + 1);
                match group_step(prog, v, c, stack) {
                    GroupNext::Go(n, st) => {
                        lemma_run_csm_cm(prog, ctx, v, last, n, st, f);
                    },
                    GroupNext::Back(st) => {
                        lemma_back_csm_cm(prog, ctx, v, last, st, f);
                    },
                    GroupNext::Stuck => {},
                }
            } else if look_c_at(prog, pc) {
                assert(group_step(prog, v, c, stack) is Stuck);
                let ch = ChoiceC::Mark(c, MarkKind::Look);
                lemma_stack_ctx_push(prog, ctx, stack, ch);
                lemma_open_push_opener(prog, ctx, stack, ch);
                lemma_ctx_go(prog, ctx, stack, pc, end + 1);
                if let Some(t) = prog.insts@[pc]->cond_no {
                    lemma_ctx_go(prog, ctx, stack, pc, t as int);
                }
                match cond_step(prog, v, c, stack) {
                    GroupNext::Go(n, st) => {
                        lemma_run_csm_cm(prog, ctx, v, last, n, st, f);
                    },
                    GroupNext::Back(st) => {
                        lemma_back_csm_cm(prog, ctx, v, last, st, f);
                    },
                    GroupNext::Stuck => {},
                }
            }
        },
        Inst::LookEnd => {
            let i = top_mark(stack, true);
            lemma_top_mark(stack, true);
            if 0 <= i < stack.len() {
                if let ChoiceC::Mark(m, _) = stack[i] {
                    if look_g_at(prog, m.pc) && prog.insts@[m.pc]->end as int == pc {
                        lemma_ctx_moves(prog, ctx, m.pc);
                        lemma_ctx_go(prog, ctx, stack, pc, pc);
                        assert(open_top(prog, stack) == m.pc);
                        lemma_ctx_top(prog, ctx, stack);
                        let j = open_idx(prog, stack).last();
                        assert(!atomic_ch(stack[j]));
                        assert(j == i);
                        lemma_ctx_go(prog, ctx, stack.subrange(0, i), m.pc, pc + 1);
                        match group_step(prog, v, c, stack) {
                            GroupNext::Go(n, st) => {
                                lemma_run_csm_cm(prog, ctx, v, last, n, st, f);
                            },
                            GroupNext::Back(st) => {
                                lemma_back_csm_cm(prog, ctx, v, last, st, f);
                            },
                            GroupNext::Stuck => {},
                        }
                    } else if look_c_at(prog, m.pc) && prog.insts@[m.pc]->end as int == pc {
                        lemma_look_g_not_c(prog, m.pc);
                        assert(group_step(prog, v, c, stack) is Stuck);
                        lemma_ctx_moves(prog, ctx, m.pc);
                        lemma_ctx_go(prog, ctx, stack, pc, pc);
                        assert(open_top(prog, stack) == m.pc);
                        lemma_ctx_top(prog, ctx, stack);
                        let j = open_idx(prog, stack).last();
                        assert(!atomic_ch(stack[j]));
                        assert(j == i);
                        lemma_ctx_go(prog, ctx, stack.subrange(0, i), m.pc, prog.insts@[m.pc]->end as int + 1);
                        if let Some(t) = prog.insts@[m.pc]->cond_no {
                            lemma_ctx_go(prog, ctx, stack.subrange(0, i), m.pc, t as int);
                        }
                        match cond_step(prog, v, c, stack) {
                            GroupNext::Go(n, st) => {
                                lemma_run_csm_cm(prog, ctx, v, last, n, st, f);
                            },
                            GroupNext::Back(st) => {
                                lemma_back_csm_cm(prog, ctx, v, last, st, f);
                            },
                            GroupNext::Stuck => {},
                        }
                    }
                }
            }
        },
        _ => {},
    }
}

/// [`lemma_run_csm_cm`] for backtracking, from a stack of [`stack_ctx`]:
/// onto a cutting verb's choice point, a named one's too, both runs cut
/// to the same boundary ([`lemma_static_boundary_ctx_m`],
/// [`lemma_then_boundary_ctx_m`]).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_back_csm_cm<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    stack: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        ctx_ok(prog, ctx),
        ctx_marks(prog, ctx),
        no_recurse(prog),
        super::spec_vlb::no_vlb(prog),
        csm_ok(prog) || vm_back_csm(prog, ctx, v, last, stack, fuel) is Some,
        stack_ctx(prog, ctx, stack),
        sk_csm(prog, ctx),
    ensures
        vm_back_csm(prog, ctx, v, last, stack, fuel) == vm_back_cm(prog, v, last, stack, fuel),
    decreases fuel, 1nat, 0nat,
{
    reveal_with_fuel(vm_run_csm, 1);
    reveal_with_fuel(vm_back_csm, 1);
    reveal_with_fuel(vm_rep_csm, 1);
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
    if stack.len() > 0 {
        let n = stack.len() - 1;
        let d = stack.drop_last();
        assert(d =~= stack.subrange(0, n));
        assert(stack.last() == stack[n]);
        lemma_stack_ctx_at(prog, ctx, stack, n);
        lemma_stack_ctx_prefix(prog, ctx, stack, n);
        lemma_marks_ok(prog, stack);
        match stack.last() {
            ChoiceC::At(x) => {
                lemma_run_csm_cm(prog, ctx, v, last, x, d, fuel);
            },
            ChoiceC::Rep(x, aux) => {
                super::spec_vlb::lemma_no_vlb_any(prog, v, x, d);
                assert(!super::spec_vlb::is_retry(prog, stack.last()));
                if fuel > 0 {
                    let rn = super::spec_xrep_cs::cs_rep_back(prog, v.s, v.floor, x.pc, x.pos, aux);
                    super::spec_xrep_cs::lemma_cs_rep_at(prog, v.s, v.floor, x.pc, x.pos, aux, 0, 0, RepeatMode::Greedy);
                    lemma_rep_csm_cm(prog, ctx, v, last, x, rn, d, (fuel - 1) as nat);
                }
            },
            ChoiceC::Mark(x, k) => {
                if mark_neg(prog, x, k) {
                    assert(look_gc_at(prog, x.pc));
                    lemma_look_g_not_c(prog, x.pc);
                    lemma_ctx_moves(prog, ctx, x.pc);
                    reveal(ctx_moves);
                    lemma_ctx_go(prog, ctx, d, x.pc, prog.insts@[x.pc]->end as int + 1);
                    lemma_run_csm_cm(prog, ctx, v, last, moved(x, prog.insts@[x.pc]->end as int + 1, x.pos), d, fuel);
                } else if mark_cond(prog, x, k) {
                    lemma_ctx_moves(prog, ctx, x.pc);
                    reveal(ctx_moves);
                    let t = cond_target(prog, x.pc, false);
                    lemma_look_g_not_c(prog, x.pc);
                    lemma_ctx_go(prog, ctx, d, x.pc, t);
                    lemma_run_csm_cm(prog, ctx, v, last, moved(x, t, x.pos), d, fuel);
                } else if fuel > 0 {
                    super::spec_scs::lemma_ctx_no_rs(prog, ctx, stack);
                    assert(stack.last() == stack[stack.len() - 1]);
                    super::spec_scs::lemma_back_view(v, stack.last());
                    // BT-scs: no restore marker's view here.
                    super::spec_scs::lemma_cs_view(prog, v, stack.last());
                    lemma_back_csm_cm(prog, ctx, v, last, d, (fuel - 1) as nat);
                }
            },
            ChoiceC::Verb(x) => {
                if fuel > 0 && verb_kind_m(prog, x.pc) is None {
                    if let Some(nm) = skip_named(prog, x.pc) {
                        // BT-skipname: a `(*SKIP:NAME)`'s search, which
                        // this run answers only where it found the mark;
                        // with no lookaround and no recursion no boundary
                        // stops the skip.
                        assert(!no_skip_name(prog));
                        assert(!csm_ok(prog));
                        lemma_skip_search(prog, d, nm);
                        if let SkipFound::Mark(at) = skip_search(prog, d, nm) {
                            assert(d.subrange(0, at) =~= stack.subrange(0, at));
                            assert(d[at] == stack[at]);
                            lemma_boundary_no_look(prog, d.subrange(0, at), snap(stack[at]).pc, 0);
                        } else if skip_search(prog, d, nm) is NotFound && one_skip_name(prog) {
                            // BT-skipname-ign: on below it in both.
                            lemma_back_csm_cm(prog, ctx, v, last, d, (fuel - 1) as nat);
                            super::spec_csn::lemma_inert_back(prog, v, last, d, x.pc, (fuel - 1) as nat);
                        }
                    }
                }
                if fuel > 0 {
                    if let Some(k) = verb_kind_m(prog, x.pc) {
                        lemma_verb_kind_m(prog, x.pc);
                        if k is Branch || k is GroupEnd || k is Mark {
                            lemma_back_csm_cm(prog, ctx, v, last, d, (fuel - 1) as nat);
                        } else {
                            assert(verb_kind(prog, x.pc) != Some(VerbKind::GroupEnd));
                            if k is Then {
                                lemma_then_boundary_ctx_m(prog, ctx, d, x.pc);
                            } else {
                                lemma_static_boundary_ctx_m(prog, ctx, d, x.pc);
                            }
                            let b = verb_boundary(prog, d, k is Then, x.pc, 0);
                            assert(b == static_boundary(prog, ctx, d, k, x.pc));
                            lemma_verb_boundary(prog, d, k is Then, x.pc, 0);
                            if b >= 0 {
                                lemma_stack_ctx_prefix(prog, ctx, stack, b + 1);
                                lemma_back_csm_cm(prog, ctx, v, last, stack.subrange(0, b + 1), (fuel - 1) as nat);
                            }
                        }
                    }
                }
            },
            ChoiceC::Rec(_) => {
                if fuel > 0 {
                    lemma_back_csm_cm(prog, ctx, v, last, d, (fuel - 1) as nat);
                }
            },
        }
    }
}

/// With no lookaround and no recursion's instruction (BT-skipname,
/// [`sk_csm`]) no `(*SKIP)`'s boundary stops it: [`verb_boundary`] is -1
/// over any stack, as no lookaround's mark encloses a verb and no
/// recursion's mark is a call's.
pub(crate) proof fn lemma_boundary_no_look<U>(prog: Program<U>, stack: Seq<ChoiceC>, pc: int, ends: nat)
    requires
        no_look(prog),
        no_recurse(prog),
    ensures
        verb_boundary(prog, stack, false, pc, ends) == -1,
    decreases stack.len(),
{
    if stack.len() > 0 {
        let d = stack.drop_last();
        match stack.last() {
            ChoiceC::Mark(y, k) => {
                if 0 <= y.pc < prog.insts@.len() {
                    assert(!(prog.insts@[y.pc] is LookStart));
                    assert(!recurse_inst(prog.insts@[y.pc]));
                }
                lemma_boundary_no_look(prog, d, pc, ends);
            },
            ChoiceC::Rec(y) => {
                if 0 <= y.pc < prog.insts@.len() {
                    assert(!recurse_inst(prog.insts@[y.pc]));
                }
                lemma_boundary_in_no_look(prog, d, pc, ends, 1);
            },
            _ => {
                lemma_boundary_no_look(prog, d, pc, ends);
            },
        }
    }
}

/// [`lemma_boundary_no_look`] inside returned recursions
/// ([`verb_boundary_in`]).
pub(crate) proof fn lemma_boundary_in_no_look<U>(prog: Program<U>, stack: Seq<ChoiceC>, pc: int, ends: nat, rets: nat)
    requires
        no_recurse(prog),
    ensures
        verb_boundary_in(prog, stack, false, pc, ends, rets) == -1,
    decreases stack.len(),
{
    if stack.len() > 0 {
        let d = stack.drop_last();
        match stack.last() {
            ChoiceC::Rec(y) => {
                if 0 <= y.pc < prog.insts@.len() {
                    assert(!recurse_inst(prog.insts@[y.pc]));
                }
                lemma_boundary_in_no_look(prog, d, pc, ends, rets + 1);
            },
            _ => {
                lemma_boundary_in_no_look(prog, d, pc, ends, rets);
            },
        }
    }
}

/// [`lemma_run_csm_cm`] for a `RepeatOne`'s answer at `c.pc`, where
/// control may stand.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rep_csm_cm<U: CodeUnit>(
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
        ctx_marks(prog, ctx),
        no_recurse(prog),
        super::spec_vlb::no_vlb(prog),
        csm_ok(prog) || vm_rep_csm(prog, ctx, v, last, c, rn, stack, fuel) is Some,
        stack_ctx(prog, ctx, stack),
        pt_ctx(prog, ctx, stack, c.pc),
        rep_at(prog, rn, c.pc),
        sk_csm(prog, ctx),
    ensures
        vm_rep_csm(prog, ctx, v, last, c, rn, stack, fuel) == vm_rep_cm(prog, v, last, c, rn, stack, fuel),
    decreases fuel, 2nat, 0nat,
{
    reveal_with_fuel(vm_run_csm, 1);
    reveal_with_fuel(vm_back_csm, 1);
    reveal_with_fuel(vm_rep_csm, 1);
    reveal_with_fuel(vm_run_cm, 1);
    reveal_with_fuel(vm_back_cm, 1);
    reveal_with_fuel(vm_rep_cm, 1);
    match rn {
        RepNext::Go(e, ch) => {
            lemma_ctx_moves(prog, ctx, c.pc);
            reveal(ctx_moves);
            lemma_ctx_go(prog, ctx, stack, c.pc, c.pc + 2);
            if let Some(ch) = ch {
                let l = lift(ch, c);
                assert(snap(l).pc == c.pc);
                lemma_stack_ctx_push(prog, ctx, stack, l);
                lemma_open_push_plain(prog, ctx, stack, l);
            }
            lemma_run_csm_cm(prog, ctx, v, last, moved(c, c.pc + 2, e), push_lift(stack, ch, c), fuel);
        },
        RepNext::Fail => {
            lemma_back_csm_cm(prog, ctx, v, last, stack, fuel);
        },
        RepNext::Stuck => {},
    }
}

/// [`lemma_run_csm_cm`] on a program [`csm_nv`] admits (VS-csm), as
/// [`lemma_run_cs_nv`]: with no mark-setting verb the two runs take the
/// same arms, the verbs' boundaries the same in both
/// ([`lemma_rv_boundary`]), and need no context map but a `(*THEN)`'s.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_csm_cm_nv<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    stack: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        csm_nv(prog),
        ctx_ok(prog, ctx),
        super::spec_vlb::no_vlb(prog),
        (no_xg(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && no_skip_name(prog)) || vm_run_csm(prog, ctx, v, last, c, stack, fuel) is Some,
        // BT-scs: or the program has a scan_substring, whose steps and
        // restore markers both runs take alike.
        super::spec_scs::no_rs(stack) || !super::spec_scs::no_scs(prog),
        sk_csm(prog, ctx),
    ensures
        vm_run_csm(prog, ctx, v, last, c, stack, fuel) == vm_run_cm(prog, v, last, c, stack, fuel),
    decreases fuel, 0nat,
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
        // BT-scs: no scan_substring's step at an instruction that is no
        // lookaround's.
        if !(inst is LookStart) && !(inst is LookEnd) {
            super::spec_scs::lemma_scs_other(prog, v, c, stack);
            super::spec_scs::lemma_scs_run_csm_stuck(prog, ctx, v, last, c, stack);
        }
        super::spec_vlb::lemma_no_vlb_any(prog, v, c, stack);
        assert(mark_name(prog, c.pc) is None);
        assert(verb_kind_m(prog, c.pc) == verb_kind(prog, c.pc));
        assert(mark_set(prog, c) == c);
        assert(last_set(prog, c.pc, last) == last);
        match inst {
            Inst::Jump(t) => {
                lemma_run_csm_cm_nv(prog, ctx, v, last, moved(c, t as int, pos), stack, f);
            },
            Inst::Split { first, second } => {
                lemma_run_csm_cm_nv(prog, ctx, v, last, moved(c, first as int, pos), stack.push(ChoiceC::At(moved(c, second as int, pos))), f);
            },
            Inst::Fail | Inst::Match => {
                if (no_xg(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && no_skip_name(prog)) || vm_back_csm(prog, ctx, v, last, stack, f) is Some {
                    lemma_back_csm_cm_nv(prog, ctx, v, last, stack, f);
                }
            },
            Inst::Assert(_) | Inst::WordBoundary { .. } | Inst::UcpWordBoundary { .. } => {
                if (no_xg(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && no_skip_name(prog)) || vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack, f) is Some {
                    lemma_run_csm_cm_nv(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack, f);
                }
                if (no_xg(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && no_skip_name(prog)) || vm_back_csm(prog, ctx, v, last, stack, f) is Some {
                    lemma_back_csm_cm_nv(prog, ctx, v, last, stack, f);
                }
            },
            Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefWide { .. } | Inst::BackrefCaseless { .. } => {
                if let Some(Some(e)) = ref_next_c(prog, v, c, inst) {
                    lemma_run_csm_cm_nv(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
                }
                if (no_xg(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && no_skip_name(prog)) || vm_back_csm(prog, ctx, v, last, stack, f) is Some {
                    lemma_back_csm_cm_nv(prog, ctx, v, last, stack, f);
                }
            },
            Inst::Cond { .. } => {
                if let Some(t) = cond_next_r(prog, c, stack, inst) {
                    lemma_run_csm_cm_nv(prog, ctx, v, last, moved(c, t, pos), stack, f);
                }
            },
            Inst::Repeat { .. } | Inst::NullCheck { .. } => {
                if let Some((t, x)) = count_next_c(c, inst) {
                    lemma_run_csm_cm_nv(prog, ctx, v, last, moved(c, t, pos), count_stack(stack, x), f);
                }
            },
            Inst::Recurse { group, target, .. } => {
                if fuel >= call_cost(c, group) {
                    lemma_run_csm_cm_nv(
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
                            lemma_run_csm_cm_nv(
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
                        if (no_xg(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && no_skip_name(prog)) || vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack, f) is Some {
                            lemma_run_csm_cm_nv(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack, f);
                        }
                    },
                    None => {},
                }
            },
            Inst::RepeatOne { min, max, mode } => {
                let rn = super::spec_xrep_cs::cs_rep_start(prog, v.s, v.floor, c.pc, pos, min, max, mode);
                lemma_rep_csm_cm_nv(prog, ctx, v, last, c, rn, stack, f);
            },
            Inst::AnyNewline => {
                if let Some(e) = nl_next(prog, v, pos) {
                    lemma_run_csm_cm_nv(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
                } else {
                    lemma_back_csm_cm_nv(prog, ctx, v, last, stack, f);
                }
            },
            Inst::Callout(_) => {
                lemma_run_csm_cm_nv(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack, f);
            },
            Inst::LiteralAlt { first, count } => {
                if let Some(e) = super::spec_lalt::lalt_spec(prog.literals@, v.s, pos, first, count) {
                    lemma_run_csm_cm_nv(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
                } else {
                    lemma_back_csm_cm_nv(prog, ctx, v, last, stack, f);
                }
            },
            Inst::AnyWide { nl } => {
                if let Some(e) = super::spec::wany_spec(prog, v.s, pos, nl) {
                    lemma_run_csm_cm_nv(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
                } else {
                    lemma_back_csm_cm_nv(prog, ctx, v, last, stack, f);
                }
            },
            // VS-nlw: the same arm in both runs.
            Inst::NlWide => {
                if let Some(e) = super::spec::nlw_next(prog, v, pos) {
                    lemma_run_csm_cm_nv(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
                } else {
                    lemma_back_csm_cm_nv(prog, ctx, v, last, stack, f);
                }
            },
            // VS-X-c: the same arm in both runs.
            Inst::ExtGrapheme => {
                if let Some(e) = xg_next(prog, v, pos) {
                    lemma_run_csm_cm_nv(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
                } else {
                    lemma_back_csm_cm_nv(prog, ctx, v, last, stack, f);
                }
            },
            Inst::ScriptRun { reg } => {
                if fuel >= sr_cost(c, reg) {
                    let g = (fuel - sr_cost(c, reg)) as nat;
                    if let Some(ok) = sr_next(prog, v, c, reg) {
                        if ok {
                            lemma_run_csm_cm_nv(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack, g);
                        } else {
                            lemma_back_csm_cm_nv(prog, ctx, v, last, stack, g);
                        }
                    }
                }
            },
            _ => {
                lemma_run_csm_cm_nv_other(prog, ctx, v, last, c, stack, fuel);
            },
        }
    }
}

/// [`lemma_run_csm_cm_nv`] at an instruction of the runs' last arm.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_csm_cm_nv_other<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    stack: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        csm_nv(prog),
        ctx_ok(prog, ctx),
        super::spec_vlb::no_vlb(prog),
        (no_xg(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && no_skip_name(prog)) || vm_run_csm(prog, ctx, v, last, c, stack, fuel) is Some,
        // BT-scs: or the program has a scan_substring, whose steps and
        // restore markers both runs take alike.
        super::spec_scs::no_rs(stack) || !super::spec_scs::no_scs(prog),
        sk_csm(prog, ctx),
        fuel > 0,
        !xg_at(prog, c.pc),
        0 <= c.pc < prog.insts@.len(),
        !(prog.insts@[c.pc] is Jump || prog.insts@[c.pc] is Split || prog.insts@[c.pc] is Fail || prog.insts@[c.pc] is Match
            || prog.insts@[c.pc] is Assert || prog.insts@[c.pc] is WordBoundary || prog.insts@[c.pc] is UcpWordBoundary
            || prog.insts@[c.pc] is Backref || prog.insts@[c.pc] is BackrefList || prog.insts@[c.pc] is BackrefWide
            || prog.insts@[c.pc] is BackrefCaseless
            || prog.insts@[c.pc] is Cond || prog.insts@[c.pc] is Repeat || prog.insts@[c.pc] is NullCheck
            || prog.insts@[c.pc] is Recurse || prog.insts@[c.pc] is GroupEnd || prog.insts@[c.pc] is AnyNewline
            || prog.insts@[c.pc] is Callout || prog.insts@[c.pc] is LiteralAlt || prog.insts@[c.pc] is ScriptRun
            || prog.insts@[c.pc] is RepeatOne || prog.insts@[c.pc] is AnyWide),
        // VS-nlw: the caller's arm of its own.
        !(prog.insts@[c.pc] is NlWide),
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
    assert(!xg_at(prog, c.pc));
    assert(mark_name(prog, c.pc) is None);
    assert(verb_kind_m(prog, c.pc) == verb_kind(prog, c.pc));
    assert(mark_set(prog, c) == c);
    assert(last_set(prog, c.pc, last) == last);
    if local_item(inst) {
        if (no_xg(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && no_skip_name(prog)) || vm_back_csm(prog, ctx, v, last, stack, f) is Some {
            lemma_back_csm_cm_nv(prog, ctx, v, last, stack, f);
        }
        if let Some(e) = local_item_spec(prog, v.s, pos, inst) {
            lemma_run_csm_cm_nv(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, f);
        }
    } else if state_inst(inst) {
        if let Some(x) = state_step(inst, c) {
            lemma_run_csm_cm_nv(prog, ctx, v, last, x, stack, f);
        }
    } else if look1_at(prog, c.pc) {
        if (no_xg(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && no_skip_name(prog)) || vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 3, pos), stack, f) is Some {
            lemma_run_csm_cm_nv(prog, ctx, v, last, moved(c, c.pc + 3, pos), stack, f);
        }
        if (no_xg(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && no_skip_name(prog)) || vm_back_csm(prog, ctx, v, last, stack, f) is Some {
            lemma_back_csm_cm_nv(prog, ctx, v, last, stack, f);
        }
    } else if verb_kind(prog, c.pc) is Some || skip_named(prog, c.pc) is Some {
        // BT-skipname: or a `(*SKIP:NAME)`, its choice point pushed.
        lemma_run_csm_cm_nv(prog, ctx, v, last, moved(c, c.pc + 1, pos), stack.push(ChoiceC::Verb(c)), f);
    } else if accept_at(prog, c.pc) {
        if accept_end(prog, v, c, stack) is None {
            match accept_step(prog, v, c, stack) {
                GroupNext::Go(x, st) => {
                    lemma_run_csm_cm_nv(prog, ctx, v, last, x, st, f);
                },
                GroupNext::Back(st) => {
                    lemma_back_csm_cm_nv(prog, ctx, v, last, st, f);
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
                lemma_run_csm_cm_nv(prog, ctx, v, last, x, st, f);
            },
            GroupNext::Back(st) => {
                lemma_back_csm_cm_nv(prog, ctx, v, last, st, f);
            },
            GroupNext::Stuck => {
                if fuel >= super::spec_napl::napl_cost(prog, c) {
                    let g = (fuel - super::spec_napl::napl_cost(prog, c)) as nat;
                    match super::spec_napl::napl_step(prog, v, c, stack) {
                        GroupNext::Go(x, st) => {
                            lemma_run_csm_cm_nv(prog, ctx, v, last, x, st, g);
                        },
                        GroupNext::Back(st) => {
                            lemma_back_csm_cm_nv(prog, ctx, v, last, st, g);
                        },
                        GroupNext::Stuck => {
                            if super::spec_scs::no_scs(prog) {
                                super::spec_scs::lemma_scs_stuck(prog, v, c, stack);
                                super::spec_scs::lemma_scs_run_csm_stuck(prog, ctx, v, last, c, stack);
                            }
                            // BT-scs: a scan_substring's step, the same in
                            // both.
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
                                        lemma_run_csm_cm_nv(prog, ctx, w, last, x, st, h);
                                    },
                                    super::spec_scs::ScsNext::Back(st) => {
                                        lemma_back_csm_cm_nv(prog, ctx, v, last, st, h);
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

/// [`lemma_run_csm_cm_nv`] for backtracking.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_back_csm_cm_nv<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    stack: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        csm_nv(prog),
        ctx_ok(prog, ctx),
        super::spec_vlb::no_vlb(prog),
        (no_xg(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && no_skip_name(prog)) || vm_back_csm(prog, ctx, v, last, stack, fuel) is Some,
        // BT-scs: or the program has a scan_substring, whose steps and
        // restore markers both runs take alike.
        super::spec_scs::no_rs(stack) || !super::spec_scs::no_scs(prog),
        sk_csm(prog, ctx),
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
                lemma_run_csm_cm_nv(prog, ctx, v, last, x, d, fuel);
            },
            ChoiceC::Rep(x, aux) => {
                super::spec_vlb::lemma_no_vlb_any(prog, v, x, d);
                assert(!super::spec_vlb::is_retry(prog, stack.last()));
                if fuel > 0 {
                    let rn = super::spec_xrep_cs::cs_rep_back(prog, v.s, v.floor, x.pc, x.pos, aux);
                    lemma_rep_csm_cm_nv(prog, ctx, v, last, x, rn, d, (fuel - 1) as nat);
                }
            },
            ChoiceC::Mark(x, k) => {
                if mark_neg(prog, x, k) {
                    lemma_run_csm_cm_nv(prog, ctx, v, last, moved(x, prog.insts@[x.pc]->end as int + 1, x.pos), d, fuel);
                } else if mark_cond(prog, x, k) {
                    lemma_run_csm_cm_nv(prog, ctx, v, last, moved(x, cond_target(prog, x.pc, false), x.pos), d, fuel);
                } else if fuel > 0 {
                    // BT-scs: the view a restore marker puts back, in both.
                    super::spec_scs::lemma_cs_view(prog, v, stack.last());
                    if super::spec_scs::no_scs(prog) {
                        super::spec_scs::lemma_back_view(v, stack.last());
                    }
                    lemma_back_csm_cm_nv(prog, ctx, super::spec_scs::back_view(v, stack.last()), last, d, (fuel - 1) as nat);
                }
            },
            ChoiceC::Verb(x) => {
                if fuel > 0 {
                    if let Some(nm) = skip_named(prog, x.pc) {
                        // BT-skipname: the search, answered where it
                        // found the mark, cut to the same boundary below
                        // it in both (#2329, `spec::skip_next`).
                        assert(!no_skip_name(prog));
                        lemma_skip_search(prog, d, nm);
                        if let SkipFound::Mark(at) = skip_search(prog, d, nm) {
                            let b = verb_boundary(prog, d.subrange(0, at), false, snap(d[at]).pc, 0);
                            lemma_verb_boundary(prog, d.subrange(0, at), false, snap(d[at]).pc, 0);
                            if b >= 0 {
                                assert(d.subrange(0, b + 1) =~= stack.subrange(0, b + 1));
                                lemma_back_csm_cm_nv(prog, ctx, v, last, stack.subrange(0, b + 1), (fuel - 1) as nat);
                            }
                        } else if skip_search(prog, d, nm) is NotFound && one_skip_name(prog) {
                            // BT-skipname-ign: on below it in both.
                            lemma_back_csm_cm_nv(prog, ctx, v, last, d, (fuel - 1) as nat);
                            super::spec_csn::lemma_inert_back(prog, v, last, d, x.pc, (fuel - 1) as nat);
                        }
                    }
                }
                lemma_no_mark_kind(prog);
                assert(verb_kind_m(prog, x.pc) == verb_kind(prog, x.pc));
                if fuel > 0 && 0 <= x.pc < prog.insts@.len() && verb_kind(prog, x.pc) is Some {
                    let k = verb_kind(prog, x.pc)->0;
                    assert(rv_verb(prog, x.pc));
                    lemma_rv_boundary(prog, ctx, d, k, x.pc);
                    lemma_verb_boundary(prog, d, k is Then, x.pc, 0);
                    let b = static_boundary(prog, ctx, d, k, x.pc);
                    if b >= 0 {
                        lemma_back_csm_cm_nv(prog, ctx, v, last, stack.subrange(0, b + 1), (fuel - 1) as nat);
                    }
                }
            },
            ChoiceC::Rec(_) => {
                if fuel > 0 {
                    lemma_back_csm_cm_nv(prog, ctx, v, last, d, (fuel - 1) as nat);
                }
            },
        }
    }
}

/// [`lemma_run_csm_cm_nv`] for a `RepeatOne`'s answer.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rep_csm_cm_nv<U: CodeUnit>(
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
        csm_nv(prog),
        ctx_ok(prog, ctx),
        super::spec_vlb::no_vlb(prog),
        (no_xg(prog) && no_co(prog) && super::spec_scs::no_scs(prog) && no_skip_name(prog)) || vm_rep_csm(prog, ctx, v, last, c, rn, stack, fuel) is Some,
        // BT-scs: or the program has a scan_substring, whose steps and
        // restore markers both runs take alike.
        super::spec_scs::no_rs(stack) || !super::spec_scs::no_scs(prog),
        sk_csm(prog, ctx),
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
            lemma_run_csm_cm_nv(prog, ctx, v, last, moved(c, c.pc + 2, e), push_lift(stack, ch, c), fuel);
        },
        RepNext::Fail => {
            lemma_back_csm_cm_nv(prog, ctx, v, last, stack, fuel);
        },
        RepNext::Stuck => {},
    }
}

/// [`lemma_static_boundary_ctx`] at any verb but a `ThenGroupEnd` marker,
/// a mark-setting one's too (VS-csm), in a program with no
/// variable-length lookbehind.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_static_boundary_ctx_m<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>, pc: int)
    requires
        ctx_ok(prog, ctx),
        stack_ctx(prog, ctx, stack),
        pt_ctx(prog, ctx, stack, pc),
        0 <= pc < prog.insts@.len(),
        prog.insts@[pc] is Verb,
        super::spec_vlb::no_vlb(prog),
        verb_kind(prog, pc) != Some(VerbKind::GroupEnd),
        no_recurse(prog),
    ensures
        verb_scope(prog, pc, false) < 0 ==> verb_boundary(prog, stack, false, pc, 0) == -1,
        verb_scope(prog, pc, false) >= 0 ==> verb_boundary(prog, stack, false, pc, 0) == top_at(stack, verb_scope(prog, pc, false)),
{
    // VS-csm: no variable-length lookbehind (`no_vlb`) in place of the
    // unnamed verb that rules one out.
    if super::spec_vlb::vlb_prog(prog) {
        super::spec_vlb::lemma_vlb_prog(prog);
    }
    let r = open_idx(prog, stack);
    reveal_with_fuel(at_ctx, 1);
    assert(ctx[pc] == open_top(prog, stack));
    if r.len() > 0 {
        assert(r.last() == r[r.len() - 1]);
    }
    lemma_stack_ctx_at(prog, ctx, stack, 0);
    lemma_open_basic(prog, stack);
    lemma_open_marks(prog, ctx, stack);
    lemma_chain_pc(prog, ctx, stack, pc);
    let s = verb_scope(prog, pc, false);
    lemma_scope_from(prog, pc, false, pc - 1);
    reveal(look_stops_c);
    if s >= 0 {
        assert forall|i: int, j: int|
            0 <= i < j < stack.len() && stops_mark(prog, #[trigger] stack[i], pc, false) && stops_mark(prog, #[trigger] stack[j], pc, false)
                implies snap(stack[i]).pc <= snap(stack[j]).pc by {
            let pi = choose|p: int| 0 <= p < r.len() && r[p] == i;
            let pj = choose|p: int| 0 <= p < r.len() && r[p] == j;
            if pj < pi {
                assert(r[pj] < r[pi]);
            }
            assert(pi != pj);
            lemma_chain_rise(prog, ctx, stack, pi, pj);
        }
        reveal(in_look_g);
        assert(in_look_g(prog, s, pc));
        let j = choose|j: int| 0 <= j < r.len() && #[trigger] opc(prog, stack, j) == s;
        assert(open_entry(prog, stack[r[j]]));
        assert(mark_ok(prog, stack[r[j]]));
        assert(mark_at(stack[r[j]], s));
        lemma_top_at_some(stack, s, r[j]);
    }
    lemma_static_boundary(prog, stack, pc);
}

/// [`lemma_then_boundary_ctx`] at any verb but a `ThenGroupEnd` marker,
/// a named `(*THEN)` too (VS-csm).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_then_boundary_ctx_m<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>, pc: int)
    requires
        ctx_ok(prog, ctx),
        stack_ctx(prog, ctx, stack),
        pt_ctx(prog, ctx, stack, pc),
        0 <= pc < prog.insts@.len(),
        prog.insts@[pc] is Verb,
        verb_kind(prog, pc) != Some(VerbKind::GroupEnd),
        no_recurse(prog),
    ensures
        ({
            let s = then_scope(prog, ctx, ctx[pc]);
            verb_boundary(prog, stack, true, pc, 0) == if s < 0 {
                -1
            } else {
                top_then(stack, s)
            }
        }),
{
    let r = open_idx(prog, stack);
    reveal_with_fuel(at_ctx, 1);
    assert(ctx[pc] == open_top(prog, stack));
    if r.len() > 0 {
        assert(r.last() == r[r.len() - 1]);
    }
    lemma_open_basic(prog, stack);
    lemma_stack_ctx_at(prog, ctx, stack, 0);
    lemma_open_marks(prog, ctx, stack);
    lemma_marks_ok(prog, stack);
    lemma_chain_pc(prog, ctx, stack, pc);
    reveal(in_look_g);
    assert forall|i: int| 0 <= i < stack.len() implies look_mark_encl(prog, #[trigger] stack[i], pc) by {
      if stack[i] matches ChoiceC::Mark(_, k) && k is Look {
        let y = snap(stack[i]);
        let p = choose|p: int| 0 <= p < r.len() && r[p] == i;
        assert(mark_ok(prog, stack[i]));
        assert(opc(prog, stack, p) == y.pc);
        assert(in_look_g(prog, opc(prog, stack, p), pc));
      }
    }
    lemma_then_scan(prog, ctx, stack, pc, 0);
    let p = lemma_inner_na_scope(prog, ctx, stack, r.len() as int);
    let t = inner_na(prog, stack, r.len() as int);
    let s = then_scope(prog, ctx, ctx[pc]);
    if t != -1 {
        assert forall|j: int| t < j < stack.len() implies !then_at(#[trigger] stack[j], s) by {
            if then_at(stack[j], s) {
                assert(mark_ok(prog, stack[j]));
                if let ChoiceC::Verb(y) = stack[j] {
                    lemma_verb_ok_m(prog, y.pc);
                    lemma_verb_kind_m(prog, y.pc);
                }
                if stack[j] is Mark {
                    let q = choose|q: int| 0 <= q < r.len() && r[q] == j;
                    if q <= p {
                        if q < p {
                            assert(r[q] < r[p]);
                        }
                    }
                    assert(atomic_ch(stack[r[q]]));
                } else {
                    assert(prog.insts@[s] is Verb);
                    assert(open_entry(prog, stack[t]));
                    assert(mark_ok(prog, stack[t]));
                    assert(verb_kind(prog, s) == Some(VerbKind::Branch));
                    let sub = stack.subrange(0, j);
                    lemma_stack_ctx_at(prog, ctx, stack, j);
                    assert(at_ctx(prog, ctx, open_top(prog, sub), s));
                    assert(open_top(prog, sub) == ctx[s]);
                    lemma_open_prefix(prog, stack, p, j);
                    lemma_marks_ok(prog, stack);
                    let ls = open_idx(prog, sub).len();
                    assert(sub[t] == stack[t]);
                    assert(opc(prog, sub, p) == s);
                    assert(ctx_at(prog, ctx, s));
                    assert(open_idx(prog, sub).last() == open_idx(prog, sub)[ls - 1]);
                    if p < ls - 1 {
                        lemma_chain_rise(prog, ctx, sub, p, ls - 1);
                    }
                }
            }
        }
        lemma_top_then_is(stack, s, t);
    }
}

// ---- One step of the run, as `spec`'s lemmas step `vm_run_cs` ----

/// [`vm_run_csm`]'s arm for a variable-length lookbehind (VS-csm), or
/// where none steps a scan_substring's (BT-scs,
/// `spec_scs::scs_run_csm`), as `spec::cs_vlb_next` folds
/// [`vm_run_cs`]'s, so that
/// [`lemma_csm_group_step`]'s callers, which step no such lookbehind, do
/// not weigh it. Reveal it to read it.
#[verifier::opaque]
pub(crate) open spec fn csm_vlb_next<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    stack: Seq<ChoiceC>,
    k: nat,
) -> Option<(Ended, MarkPair)> {
    if super::spec_vlb::vlb_step(prog, v, c, stack) is Stuck {
        super::spec_scs::scs_run_csm(prog, ctx, v, last, c, stack, k)
    } else if k + 1 >= super::spec_vlb::vlb_cost(prog, c, stack) {
        match super::spec_vlb::vlb_step(prog, v, c, stack) {
            GroupNext::Go(n, st) => vm_run_csm(prog, ctx, v, last, n, st, (k + 1 - super::spec_vlb::vlb_cost(prog, c, stack)) as nat),
            GroupNext::Back(st) => vm_back_csm(prog, ctx, v, last, st, (k + 1 - super::spec_vlb::vlb_cost(prog, c, stack)) as nat),
            GroupNext::Stuck => None,
        }
    } else {
        None
    }
}

/// For [`vm_run_csm`] (VS-csm), as `spec::lemma_cs_group_step` for
/// [`vm_run_cs`]: a part of a group at `c`'s place ([`group_inst`]) that
/// is not a one-step lookaround takes one step, as [`group_step`] says;
/// a non-atomic lookaround's in a program [`csm_nv`] admits.
pub(crate) proof fn lemma_csm_group_step<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    stack: Seq<ChoiceC>,
    k: nat,
)
    requires
        0 <= c.pc < prog.insts@.len(),
        group_inst(prog, c.pc) || look_c_at(prog, c.pc),
        !look1_at(prog, c.pc),
    ensures
        vm_run_csm(prog, ctx, v, last, c, stack, k + 1) == match group_step(prog, v, c, stack) {
            GroupNext::Go(n, st) => vm_run_csm(prog, ctx, v, last, n, st, k),
            GroupNext::Back(st) => vm_back_csm(prog, ctx, v, last, st, k),
            GroupNext::Stuck => match cond_step(prog, v, c, stack) {
                GroupNext::Go(n, st) => vm_run_csm(prog, ctx, v, last, n, st, k),
                GroupNext::Back(st) => vm_back_csm(prog, ctx, v, last, st, k),
                GroupNext::Stuck => if csm_nv(prog) && k + 1 >= super::spec_napl::napl_cost(prog, c) {
                    match super::spec_napl::napl_step(prog, v, c, stack) {
                        GroupNext::Go(n, st) => vm_run_csm(prog, ctx, v, last, n, st, (k + 1 - super::spec_napl::napl_cost(prog, c)) as nat),
                        GroupNext::Back(st) => vm_back_csm(prog, ctx, v, last, st, (k + 1 - super::spec_napl::napl_cost(prog, c)) as nat),
                        GroupNext::Stuck => csm_vlb_next(prog, ctx, v, last, c, stack, k),
                    }
                } else {
                    None
                },
            },
        },
{
    reveal(csm_vlb_next);
    reveal_with_fuel(super::spec_scs::scs_run_csm, 1);
    reveal_with_fuel(vm_run_csm, 1);
    reveal_with_fuel(vm_back_csm, 1);
    reveal_with_fuel(vm_rep_csm, 1);
}

/// For [`vm_run_csm`] (VS-csm), as `spec::lemma_run_cs_look1`: a
/// one-step lookaround at `c`'s place ([`look1_at`]) takes one step, on
/// past its `LookEnd` at the same position where it holds, else
/// backtracking.
pub(crate) proof fn lemma_run_csm_look1<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    stack: Seq<ChoiceC>,
    k: nat,
)
    requires
        look1_at(prog, c.pc),
    ensures
        vm_run_csm(prog, ctx, v, last, c, stack, 0) is None,
        vm_run_csm(prog, ctx, v, last, c, stack, k + 1) == if look1_holds(prog, v, c.pc, c.pos) {
            vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 3, c.pos), stack, k)
        } else {
            vm_back_csm(prog, ctx, v, last, stack, k)
        },
{
    reveal_with_fuel(vm_run_csm, 1);
    reveal_with_fuel(vm_back_csm, 1);
    reveal_with_fuel(vm_rep_csm, 1);
}

/// For [`vm_run_csm`] (VS-csm), as `spec::lemma_run_cs_ref`: a
/// backreference's step, on after it where [`ref_next_c`] goes on,
/// backtracking where it fails.
pub(crate) proof fn lemma_run_csm_ref<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    stack: Seq<ChoiceC>,
    k: nat,
)
    requires
        0 <= c.pc < prog.insts@.len(),
        ref_next_c(prog, v, c, prog.insts@[c.pc]) is Some,
    ensures
        vm_run_csm(prog, ctx, v, last, c, stack, 0) is None,
        vm_run_csm(prog, ctx, v, last, c, stack, k + 1) == match ref_next_c(prog, v, c, prog.insts@[c.pc]) {
            Some(Some(e)) => vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, k),
            _ => vm_back_csm(prog, ctx, v, last, stack, k),
        },
{
    reveal_with_fuel(vm_run_csm, 1);
    reveal_with_fuel(vm_back_csm, 1);
    reveal_with_fuel(vm_rep_csm, 1);
}

/// For [`vm_run_csm`] (VS-csm), as `spec::lemma_back_cs_at`:
/// backtracking onto a choice point on top of the stack runs from its
/// snapshot.
pub(crate) proof fn lemma_back_csm_at<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    stack: Seq<ChoiceC>,
    k: nat,
)
    requires
        stack.len() > 0,
        stack.last() is At,
    ensures
        vm_back_csm(prog, ctx, v, last, stack, k) == vm_run_csm(prog, ctx, v, last, snap(stack.last()), stack.drop_last(), k),
{
    reveal_with_fuel(vm_run_csm, 1);
    reveal_with_fuel(vm_back_csm, 1);
    reveal_with_fuel(vm_rep_csm, 1);
}

/// For [`vm_run_csm`] (VS-csm): backtracking over the empty stack ends
/// the attempt with no match and the last mark, as
/// `btnative::lemma_vm_back_none` says of [`vm_back_cs`].
pub(crate) proof fn lemma_back_csm_none<U: CodeUnit>(prog: Program<U>, ctx: Seq<int>, v: AttemptView<U>, last: int, f: nat)
    ensures
        vm_back_csm(prog, ctx, v, last, Seq::<ChoiceC>::empty(), f) == Some((Ended::NoMatch, MarkPair { mark: 0, last })),
{
    reveal_with_fuel(vm_back_csm, 1);
}

/// [`vm_back_csm`] unfolded once (VS-csm), as `spec::lemma_back_cs_unfold`
/// unfolds [`vm_back_cs`].
pub(crate) proof fn lemma_back_csm_unfold<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    st: Seq<ChoiceC>,
    fuel: nat,
)
    ensures
        vm_back_csm(prog, ctx, v, last, st, fuel) == if st.len() == 0 {
            Some((Ended::NoMatch, MarkPair { mark: 0, last }))
        } else {
            match st.last() {
                ChoiceC::At(x) => vm_run_csm(prog, ctx, v, last, x, st.drop_last(), fuel),
                ChoiceC::Rep(x, aux) => if fuel == 0 {
                    None
                } else if csm_nv(prog) && super::spec_vlb::retry_x(prog, x) {
                    match super::spec_vlb::retry_step(prog, v, x, aux, st.drop_last()) {
                        GroupNext::Go(n, s2) => vm_run_csm(prog, ctx, v, last, n, s2, (fuel - 1) as nat),
                        GroupNext::Back(s2) => vm_back_csm(prog, ctx, v, last, s2, (fuel - 1) as nat),
                        GroupNext::Stuck => None,
                    }
                } else {
                    vm_rep_csm(
                        prog,
                        ctx,
                        v,
                        last,
                        x,
                        super::spec_xrep_cs::cs_rep_back(prog, v.s, v.floor, x.pc, x.pos, aux),
                        st.drop_last(),
                        (fuel - 1) as nat,
                    )
                },
                ChoiceC::Mark(x, k) => if mark_neg(prog, x, k) {
                    vm_run_csm(prog, ctx, v, last, moved(x, prog.insts@[x.pc]->end as int + 1, x.pos), st.drop_last(), fuel)
                } else if mark_cond(prog, x, k) {
                    vm_run_csm(prog, ctx, v, last, moved(x, cond_target(prog, x.pc, false), x.pos), st.drop_last(), fuel)
                } else if fuel == 0 {
                    None
                } else {
                    vm_back_csm(prog, ctx, super::spec_scs::cs_view(prog, v, st.last()), last, st.drop_last(), (fuel - 1) as nat)
                },
                ChoiceC::Verb(x) => if fuel == 0 {
                    None
                } else {
                    match verb_kind_m(prog, x.pc) {
                        Some(k) => if k is Branch || k is GroupEnd || k is Mark {
                            vm_back_csm(prog, ctx, v, last, st.drop_last(), (fuel - 1) as nat)
                        } else {
                            let b = static_boundary(prog, ctx, st.drop_last(), k, x.pc);
                            if b < 0 {
                                Some(marked(verb_end(k, x), x, last))
                            } else {
                                vm_back_csm(prog, ctx, v, last, st.subrange(0, b + 1), (fuel - 1) as nat)
                            }
                        },
                        // BT-skipname: a `(*SKIP:NAME)`'s search.
                        None => match skip_named(prog, x.pc) {
                            Some(n) => match skip_search(prog, st.drop_last(), n) {
                                SkipFound::Mark(at) => {
                                    let d = st.drop_last();
                                    let b = verb_boundary(prog, d.subrange(0, at), false, snap(d[at]).pc, 0);
                                    if b < 0 {
                                        Some(marked(Ended::Skip(snap(d[at]).pos), x, last))
                                    } else {
                                        vm_back_csm(prog, ctx, v, last, d.subrange(0, b + 1), (fuel - 1) as nat)
                                    }
                                },
                                SkipFound::NotFound => if one_skip_name(prog) {
                                    vm_back_csm(prog, ctx, v, last, st.drop_last(), (fuel - 1) as nat)
                                } else {
                                    None
                                },
                                _ => None,
                            },
                            None => None,
                        },
                    }
                },
                ChoiceC::Rec(_) => if fuel == 0 {
                    None
                } else {
                    vm_back_csm(prog, ctx, v, last, st.drop_last(), (fuel - 1) as nat)
                },
            }
        },
{
    reveal_with_fuel(vm_run_csm, 1);
    reveal_with_fuel(vm_back_csm, 1);
    reveal_with_fuel(vm_rep_csm, 1);
}

/// For [`vm_run_csm`] (VS-csm), as `spec_napl::lemma_run_cs_napl` for
/// [`vm_run_cs`]: at a group's start or end that neither [`group_step`]
/// nor [`cond_step`] takes, in a program [`csm_nv`] admits,
/// `spec_napl::napl_step`'s step, for its cost in fuel
/// (`spec_napl::napl_cost`), then a variable-length lookbehind's.
pub(crate) proof fn lemma_run_csm_napl<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    stack: Seq<ChoiceC>,
    k: nat,
)
    requires
        csm_nv(prog),
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] is LookStart || prog.insts@[c.pc] is LookEnd || prog.insts@[c.pc] is AtomicEnd,
        !look1_at(prog, c.pc),
        group_step(prog, v, c, stack) is Stuck,
        cond_step(prog, v, c, stack) is Stuck,
    ensures
        vm_run_csm(prog, ctx, v, last, c, stack, k + super::spec_napl::napl_cost(prog, c)) == match super::spec_napl::napl_step(
            prog,
            v,
            c,
            stack,
        ) {
            GroupNext::Go(n, st) => vm_run_csm(prog, ctx, v, last, n, st, k),
            GroupNext::Back(st) => vm_back_csm(prog, ctx, v, last, st, k),
            // BT-scs: where no variable-length lookbehind steps, a
            // scan_substring's.
            GroupNext::Stuck => if super::spec_vlb::vlb_step(prog, v, c, stack) is Stuck {
                super::spec_scs::scs_run_csm(prog, ctx, v, last, c, stack, (k + super::spec_napl::napl_cost(prog, c) - 1) as nat)
            } else if k + super::spec_napl::napl_cost(prog, c) >= super::spec_vlb::vlb_cost(prog, c, stack) {
                match super::spec_vlb::vlb_step(prog, v, c, stack) {
                    GroupNext::Go(n, st) => vm_run_csm(
                        prog,
                        ctx,
                        v,
                        last,
                        n,
                        st,
                        (k + super::spec_napl::napl_cost(prog, c) - super::spec_vlb::vlb_cost(prog, c, stack)) as nat,
                    ),
                    GroupNext::Back(st) => vm_back_csm(
                        prog,
                        ctx,
                        v,
                        last,
                        st,
                        (k + super::spec_napl::napl_cost(prog, c) - super::spec_vlb::vlb_cost(prog, c, stack)) as nat,
                    ),
                    GroupNext::Stuck => None,
                }
            } else {
                None
            },
        },
{
    reveal_with_fuel(vm_run_csm, 1);
    reveal_with_fuel(vm_back_csm, 1);
    reveal_with_fuel(vm_rep_csm, 1);
    reveal_with_fuel(super::spec_scs::scs_run_csm, 1);
    // `verb_kind_m` reads `mark_name` first.
    assert(mark_name(prog, c.pc) is None);
    assert(verb_kind_m(prog, c.pc) is None);
    assert(!accept_at(prog, c.pc));
    assert(!local_item(prog.insts@[c.pc]));
    assert(!state_inst(prog.insts@[c.pc]));
}

} // verus!
