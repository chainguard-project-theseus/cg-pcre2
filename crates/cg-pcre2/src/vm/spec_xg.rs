//! A lone `\X` in the state model's native runs (VS-X-c, #2019,
//! verus/theorems/JIT-UTF-xg.md; proof and spec only).
//!
//! VS-X (#1668, verus/theorems/VS4p.md, GB1.md) gave `Inst::ExtGrapheme`
//! its step in `spec::vm_run_cv` and `spec::vm_run_cm`: on past it at the
//! end of the cluster that starts at the position (`spec::xg_next`),
//! backtracking where none does. The runs native backtracking code's run
//! equations are stated over, `spec::vm_run_cs` and
//! `spec_csm::vm_run_csm`, had no such arm, so a `\X` was stuck in them.
//! VS-X-c gives them the same arm, for a step's fuel: [`lemma_xg_cs_step`]
//! and [`lemma_xg_csm_step`] state it beside the step of the run each is
//! related to, so that `spec::lemma_run_cs`, `spec::lemma_run_cs_nv`,
//! `spec_csm::lemma_run_csm_cs`, `spec_csm::lemma_run_csm_cm` and
//! `spec_csm::lemma_run_csm_cm_nv` take a lone `\X` as their own case.
//!
//! A `\X` repeat (`xrep::xg_rep`) steps in both by `vm_run_cv`'s arms
//! since BT-X-rep (#2292, `spec_xrep_cs`). `spec::vm_run_c`
//! steps no `\X`, so `spec::lemma_run_cs_c`, `spec::lemma_back_cs_c` and
//! `spec::lemma_rep_cs_c` ask for `spec::no_xg`, which `spec::plain`
//! carries.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::prog::Program;
#[cfg(verus_keep_ghost)]
use super::spec::*;
#[cfg(verus_keep_ghost)]
use super::spec_csm::{vm_back_csm, vm_run_csm};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::units::CodeUnit;

verus! {

// ---- The step ----

/// Where a lone `\X` at `c.pc` goes in [`vm_run_cs`] (VS-X-c): on at
/// `c.pc + 1` at the cluster's end, else backtracking, for a step's fuel.
pub(crate) open spec fn xg_cs_next<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    f: nat,
) -> Option<Ended> {
    match xg_next(prog, v, c.pos) {
        Some(e) => vm_run_cs(prog, ctx, v, moved(c, c.pc + 1, e), stack, f),
        None => vm_back_cs(prog, ctx, v, stack, f),
    }
}

/// Where a lone `\X` at `c.pc` goes in [`vm_run_cv`] (VS-X): the same
/// step as [`xg_cs_next`].
pub(crate) open spec fn xg_cv_next<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, f: nat) -> Option<
    Ended,
> {
    match xg_next(prog, v, c.pos) {
        Some(e) => vm_run_cv(prog, v, moved(c, c.pc + 1, e), stack, f),
        None => vm_back_cv(prog, v, stack, f),
    }
}

/// XG-c1: [`vm_run_cs`] steps a lone `\X` ([`xg_at`]) as [`vm_run_cv`]
/// does: each goes on at `c.pc + 1` at [`xg_next`]'s end, or backtracks,
/// for one unit of fuel.
pub(crate) proof fn lemma_xg_cs_step<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        fuel > 0,
        xg_at(prog, c.pc),
    ensures
        vm_run_cs(prog, ctx, v, c, stack, fuel) == xg_cs_next(prog, ctx, v, c, stack, (fuel - 1) as nat),
        vm_run_cv(prog, v, c, stack, fuel) == xg_cv_next(prog, v, c, stack, (fuel - 1) as nat),
{
    reveal_with_fuel(vm_run_cs, 1);
    reveal_with_fuel(vm_run_cv, 1);
}

/// XG-c2: [`vm_run_csm`] steps a lone `\X` as [`vm_run_cs`] and
/// [`vm_run_cm`] do, keeping the last mark.
pub(crate) proof fn lemma_xg_csm_step<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    stack: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        fuel > 0,
        xg_at(prog, c.pc),
    ensures
        vm_run_csm(prog, ctx, v, last, c, stack, fuel) == match xg_next(prog, v, c.pos) {
            Some(e) => vm_run_csm(prog, ctx, v, last, moved(c, c.pc + 1, e), stack, (fuel - 1) as nat),
            None => vm_back_csm(prog, ctx, v, last, stack, (fuel - 1) as nat),
        },
        vm_run_cm(prog, v, last, c, stack, fuel) == match xg_next(prog, v, c.pos) {
            Some(e) => vm_run_cm(prog, v, last, moved(c, c.pc + 1, e), stack, (fuel - 1) as nat),
            None => vm_back_cm(prog, v, last, stack, (fuel - 1) as nat),
        },
{
    reveal_with_fuel(vm_run_csm, 1);
    reveal_with_fuel(vm_run_cm, 1);
}

} // verus!
