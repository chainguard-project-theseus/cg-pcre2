//! Unnamed cutting verbs beside UTF scan_substrings and non-atomic
//! lookarounds (BT-look-verb-u, #2426); proof only.
//!
//! The read-set bridge over non-atomic lookarounds and scan_substrings
//! (`btutf_scsb::cv_okn`) admits a verb only where it is an unnamed
//! `(*COMMIT)`, `(*PRUNE)` or `(*SKIP)` outside every negative lookaround
//! and assertion condition (`spec_scs::cps_inst`, `spec::rv_free`), in a
//! program with no recursion. Such a verb's boundary is -1 over every
//! stack, in either mode (`spec::lemma_rv_vb`, `spec::lemma_rec_open_nr`;
//! `spec_scs::lemma_scs_boundary` and `spec_napl::lemma_napl_boundary`
//! say the same of `scs_prog` and `napl_prog` programs), so backtracking
//! onto it ends the attempt with its outcome (`spec::verb_end`) in both
//! programs, and the verbs' contexts (`btutf_ctx`), which no stack with
//! a non-atomic lookaround's mark or a closed marker has, are never
//! asked. [`lemma_verb_back_n`] is the bridge's `ChoiceC::Verb` arm, for
//! `btutf_scsb::lemma_back_view_cvn` and `btutf_scsc::lemma_back_view_cvs`.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btsim::nonutf;
#[cfg(verus_keep_ghost)]
use super::btutf_scsb::{cv_okn, lemma_gm_push, lemma_okn_insts, places_gm};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::Program;
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{AttemptView, ChoiceC, Config, moved};

verus! {

/// A program of [`cv_okn`] has no recursion's instruction, in either
/// mode.
pub(crate) proof fn lemma_okn_norec(p: Program<u8>)
    requires
        cv_okn(p),
    ensures
        crate::vm::spec::no_recurse(p),
        crate::vm::spec::no_recurse(nonutf(p)),
{
    assert(nonutf(p).insts == p.insts);
    assert forall|k: int| 0 <= k < p.insts@.len() implies !crate::vm::spec::recurse_inst(#[trigger] p.insts@[k]) by {
        lemma_okn_insts(p, k);
    }
    assert forall|k: int| 0 <= k < nonutf(p).insts@.len() implies !crate::vm::spec::recurse_inst(
        #[trigger] nonutf(p).insts@[k],
    ) by {
        lemma_okn_insts(p, k);
    }
}

/// Every verb of `nonutf(p)`, for a program of [`cv_okn`], is one
/// `spec::rv_verb` admits (`spec::rv_verbs`): an unnamed `(*COMMIT)`,
/// `(*PRUNE)` or `(*SKIP)` that `spec::rv_free` holds at. So its run over
/// the static boundaries is its run with verbs
/// (`spec::lemma_run_cs_nv`).
pub(crate) proof fn lemma_okn_rv(p: Program<u8>)
    requires
        cv_okn(p),
    ensures
        crate::vm::spec::rv_verbs(nonutf(p)),
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    assert forall|j: int| 0 <= j < q.insts@.len() && #[trigger] crate::vm::spec::verb_kind(q, j) is Some implies crate::vm::spec::rv_verb(
        q,
        j,
    ) by {
        lemma_okn_insts(p, j);
        assert(q.insts@[j] == p.insts@[j]);
        assert(p.insts@[j] is Verb);
        assert(crate::vm::spec::rv_free(q, j));
    }
}

/// Backtracking onto a verb's choice point in a program of [`cv_okn`]
/// answers alike in both modes: its kind is the same in both
/// (`btutf_scsb::lemma_okn_insts`), and a verb's is an unnamed
/// `(*COMMIT)`, `(*PRUNE)` or `(*SKIP)` that `spec::rv_free` holds at, in
/// a program with no recursion, whose boundary over the stack below it
/// is -1 in both (`spec::lemma_rv_vb`, `spec::lemma_rec_open_nr`): the
/// attempt ends with the verb's outcome (`spec::verb_end`) in both.
pub(crate) proof fn lemma_verb_back_n(p: Program<u8>, v: AttemptView<u8>, stack: Seq<ChoiceC>, fuel: nat)
    requires
        cv_okn(p),
        stack.len() > 0,
        stack.last() is Verb,
    ensures
        crate::vm::spec::vm_back_cv(nonutf(p), v, stack, fuel) == crate::vm::spec::vm_back_cv(p, v, stack, fuel),
{
    reveal_with_fuel(crate::vm::spec::vm_back_cv, 1);
    let q = nonutf(p);
    assert(q.insts == p.insts);
    let rest = stack.drop_last();
    if let ChoiceC::Verb(x) = stack.last() {
        if fuel > 0 && 0 <= x.pc < p.insts@.len() {
            lemma_okn_insts(p, x.pc);
            if crate::vm::spec::verb_kind(p, x.pc) is Some {
                assert(p.insts@[x.pc] is Verb);
                assert(crate::vm::spec::rv_free(p, x.pc));
                assert(q.insts@[x.pc] == p.insts@[x.pc]);
                assert(crate::vm::spec::rv_free(q, x.pc));
                lemma_okn_norec(p);
                crate::vm::spec::lemma_rv_vb(p, rest, x.pc, 0, 1);
                crate::vm::spec::lemma_rv_vb(q, rest, x.pc, 0, 1);
                crate::vm::spec::lemma_rec_open_nr(p, rest, 0);
                crate::vm::spec::lemma_rec_open_nr(q, rest, 0);
            }
        }
    }
}

/// A verb's step in a program of [`cv_okn`] is the same in both modes:
/// its kind is the same in both, and it is no item, no state step and no
/// one-step lookaround, so `spec::vm_run_cv` pushes its choice point and
/// goes on past it in both. The pushed stack keeps the places (the
/// choice point's is the position), the frames (a verb's is no repeat's)
/// and the absence of restore markers.
pub(crate) proof fn lemma_verb_run_n(p: Program<u8>, s: Seq<u8>, c: Config, stack: Seq<ChoiceC>, m: int)
    requires
        cv_okn(p),
        0 <= c.pc < p.insts@.len(),
        p.insts@[c.pc] is Verb,
        places_gm(p, c, stack, m),
        super::btutf::frames_ok(nonutf(p), s, stack),
        crate::vm::spec_scs::no_rs(stack),
    ensures
        crate::vm::spec::verb_kind(p, c.pc) is Some,
        crate::vm::spec::verb_kind(nonutf(p), c.pc) == crate::vm::spec::verb_kind(p, c.pc),
        !crate::vm::spec::local_item(p.insts@[c.pc]) && !crate::vm::spec::state_inst(p.insts@[c.pc]),
        !crate::vm::spec::look1_at(p, c.pc) && !crate::vm::spec::look1_at(nonutf(p), c.pc),
        places_gm(p, moved(c, c.pc + 1, c.pos), stack.push(ChoiceC::Verb(c)), m),
        super::btutf::frames_ok(nonutf(p), s, stack.push(ChoiceC::Verb(c))),
        crate::vm::spec_scs::no_rs(stack.push(ChoiceC::Verb(c))),
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    lemma_okn_insts(p, c.pc);
    assert(q.insts@[c.pc] == p.insts@[c.pc]);
    let ch = ChoiceC::Verb(c);
    super::btutf::lemma_frames_push(q, s, stack, ch);
    lemma_gm_push(p, c, stack, ch, moved(c, c.pc + 1, c.pos), m);
    crate::vm::spec_scs::lemma_no_rs(stack);
    assert(!crate::vm::spec_scs::is_restore(ch));
    assert(crate::vm::spec_scs::no_rs(stack.push(ch)));
}

/// [`lemma_verb_run_n`] for the bridge over scan_substrings
/// (`btutf_scsc::scs_ok`): the pushed stack keeps the frames over the
/// view in force and the stack's structure (a verb's choice point is no
/// restore marker and no closed marker).
pub(crate) proof fn lemma_verb_run_s(p: Program<u8>, v: AttemptView<u8>, c: Config, stack: Seq<ChoiceC>)
    requires
        super::btutf_scsc::scs_ok(p, v, c, stack),
        0 <= c.pc < p.insts@.len(),
        p.insts@[c.pc] is Verb,
    ensures
        crate::vm::spec::verb_kind(p, c.pc) is Some,
        crate::vm::spec::verb_kind(nonutf(p), c.pc) == crate::vm::spec::verb_kind(p, c.pc),
        !crate::vm::spec::local_item(p.insts@[c.pc]) && !crate::vm::spec::state_inst(p.insts@[c.pc]),
        !crate::vm::spec::look1_at(p, c.pc) && !crate::vm::spec::look1_at(nonutf(p), c.pc),
        super::btutf_scsc::scs_ok(p, v, moved(c, c.pc + 1, c.pos), stack.push(ChoiceC::Verb(c))),
{
    let q = nonutf(p);
    assert(q.insts == p.insts);
    lemma_okn_insts(p, c.pc);
    assert(q.insts@[c.pc] == p.insts@[c.pc]);
    let ch = ChoiceC::Verb(c);
    super::btutf_scsb::lemma_frames_okv_push(q, v, stack, ch);
    assert(!crate::vm::spec_scs::is_restore(ch));
    assert(!crate::vm::spec_napl::is_closed(ch));
    super::btutf_scsc::lemma_inv_push(q, v, stack, ch);
    lemma_gm_push(p, c, stack, ch, moved(c, c.pc + 1, c.pos), v.floor);
}

} // verus!
