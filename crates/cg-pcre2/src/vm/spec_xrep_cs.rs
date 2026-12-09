//! A `\X` repeat in the state model's native runs (S2 of BT-X-rep,
//! #2292, verus/theorems/JIT-UTF-xgrep.md; proof and spec only).
//!
//! #1356 (GB1 item 15) admitted a greedy, lazy, bounded or possessive
//! `\X` repeat (`xrep::xg_rep`) in `spec::vm_run_cv`: its `RepeatOne`
//! steps by `xrep::xrep_start`, and backtracking onto its choice point by
//! `xrep::xrep_back`, both with the window's floor. The runs native
//! backtracking code's run equations are stated over, `spec::vm_run_cs`
//! and `spec_csm::vm_run_csm`, stepped a `RepeatOne` by
//! `nlrep::nrep_start` and `nlrep::nrep_back` only, which are stuck on a
//! `\X` repeat. They now step it by [`cs_rep_start`] and [`cs_rep_back`]:
//! `vm_run_cv`'s arms, `xrep_start` and `xrep_back` for a `\X` repeat and
//! `nrep_start` and `nrep_back` for every other one.
//!
//! - [`lemma_cs_rep_at`]: both answer as `spec::rep_at` says, so
//!   `spec::lemma_rep_cs` (and its csm forms) take a `\X` repeat as any
//!   other: the runs are `vm_run_cv`'s, `vm_run_cm`'s, from any state
//!   of the contexts.
//! - [`lemma_cs_rep_nx`]: on every repeat but a `\X` one they are
//!   `nrep_start` and `nrep_back`, so the templates' proofs that read
//!   those are unchanged.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::nlrep::{nrep_back, nrep_start};
#[cfg(verus_keep_ghost)]
use super::prog::{Program, RepeatMode};
#[cfg(verus_keep_ghost)]
use super::spec::{Choice, RepNext, rep_at};
#[cfg(verus_keep_ghost)]
use super::xrep::{xg_rep, xrep_back, xrep_start};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::units::CodeUnit;

verus! {

/// The `RepeatOne` at `pc`'s step at `pos` in the static-boundary runs:
/// [`xrep_start`] with the window floor `wf` for a `\X` repeat, else
/// [`nrep_start`]; `spec::vm_run_cv`'s arm.
pub(crate) open spec fn cs_rep_start<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    wf: int,
    pc: int,
    pos: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
) -> RepNext {
    if xg_rep(prog, pc) {
        xrep_start(prog, s, wf, pc, pos, min, max, mode)
    } else {
        nrep_start(prog, s, pc, pos, min, max, mode)
    }
}

/// Backtracking onto the choice point `Rep` of the `RepeatOne` at `pc`
/// in the static-boundary runs: [`xrep_back`] with the window floor `wf`
/// for a `\X` repeat, else [`nrep_back`]; `spec::vm_back_cv`'s arm.
pub(crate) open spec fn cs_rep_back<U: CodeUnit>(prog: Program<U>, s: Seq<U>, wf: int, pc: int, pos: int, aux: int) -> RepNext {
    if xg_rep(prog, pc) {
        xrep_back(prog, s, wf, pc, pos, aux)
    } else {
        nrep_back(prog, s, pc, pos, aux)
    }
}

/// [`xrep_start`] and [`xrep_back`] of a `\X` repeat answer as `rep_at`
/// says: on only from the `RepeatOne`, pushing only its own choice point.
pub(crate) proof fn lemma_xrep_at<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    wf: int,
    pc: int,
    pos: int,
    aux: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
)
    requires
        xg_rep(prog, pc),
    ensures
        rep_at(prog, xrep_start(prog, s, wf, pc, pos, min, max, mode), pc),
        rep_at(prog, xrep_back(prog, s, wf, pc, pos, aux), pc),
{
    let a = xrep_start(prog, s, wf, pc, pos, min, max, mode);
    if let RepNext::Go(e, ch) = a {
        let r = super::xrep::take_xg(s, wf, prog.utf, pos, super::spec::rep_want(min, max, mode));
        let m = super::xrep::take_xg(s, wf, prog.utf, pos, min as nat).1;
        assert(ch == super::spec::rep_choice(pc, r.1, m, min, max, mode));
        match ch {
            Some(Choice::Rep(p, _, _)) => assert(p == pc),
            Some(Choice::At(..)) => assert(false),
            None => {},
        }
    }
}

/// [`cs_rep_start`] and [`cs_rep_back`] answer as `rep_at` says.
pub(crate) proof fn lemma_cs_rep_at<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    wf: int,
    pc: int,
    pos: int,
    aux: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
)
    ensures
        rep_at(prog, cs_rep_start(prog, s, wf, pc, pos, min, max, mode), pc),
        rep_at(prog, cs_rep_back(prog, s, wf, pc, pos, aux), pc),
{
    if xg_rep(prog, pc) {
        lemma_xrep_at(prog, s, wf, pc, pos, aux, min, max, mode);
    } else {
        super::nlrep::lemma_nrep_at(prog, s, pc, pos, aux, min, max, mode);
    }
}

/// On a repeat that is no `\X` one, [`cs_rep_start`] and [`cs_rep_back`]
/// are [`nrep_start`] and [`nrep_back`].
pub(crate) proof fn lemma_cs_rep_nx<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    wf: int,
    pc: int,
    pos: int,
    aux: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
)
    requires
        !xg_rep(prog, pc),
    ensures
        cs_rep_start(prog, s, wf, pc, pos, min, max, mode) == nrep_start(prog, s, pc, pos, min, max, mode),
        cs_rep_back(prog, s, wf, pc, pos, aux) == nrep_back(prog, s, pc, pos, aux),
{
}

} // verus!
