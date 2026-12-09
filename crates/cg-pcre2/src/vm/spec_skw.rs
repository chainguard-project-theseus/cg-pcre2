//! The programs the backtracking JIT's route takes with `(*SKIP:NAME)`
//! (BT-skipname, #2232; proof and spec only).
//!
//! `spec::specified_sk` names a `CodeUnit` (its `one_skip_name` compares
//! names up to NUL), which `vm::bt::Bt`'s invariant cannot. [`sk_wt`] is
//! what the route and the witness bridge with marks
//! (`witness::mark_wt`) need of such a program: `specified_sk`'s clause
//! at each instruction ([`sk_insts`]) and its side conditions, without
//! `one_skip_name`. Native code answers only where every `(*SKIP:NAME)`
//! it backtracks onto finds its mark (a search that finds none bails,
//! and the VM re-runs the attempt), so no answer of it depends on the
//! re-run `one_skip_name` is about.
//!
//! - [`lemma_sk_wt`]: every `specified_cm` program and every
//!   `specified_sk` one is a [`sk_wt`] one, and a `sk_wt` one with no
//!   `(*SKIP:NAME)` is a `specified_cm` one.
//! - [`lemma_sk_at`]: `spec::lemma_specified_cm_at` over [`sk_wt`].
//! - [`lemma_stack_inert`]: a stack made inert (`spec::inert_c`) is as
//!   justified as the stack (`witness::stack_reach_g`).

#[cfg(verus_keep_ghost)]
use super::prog::Program;
#[cfg(verus_keep_ghost)]
use super::spec::*;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::units::CodeUnit;
use vstd::prelude::*;

verus! {

/// `spec::specified_sk`'s clause at each instruction (BT-skipname): the
/// instructions the run with marks admits, and `(*SKIP:NAME)`. Opaque, as
/// `specified_sk` is.
#[verifier::opaque]
pub(crate) open spec fn sk_insts<U>(prog: Program<U>) -> bool {
    forall|i: int|
        0 <= i < prog.insts@.len() ==> (specified_inst(#[trigger] prog.insts@[i]) || state_inst(prog.insts@[i])
            || ref_any(prog, prog.insts@[i]) || look1_inst(prog, i) || group_inst(prog, i) || verb_kind(prog, i) is Some
            || cond_inst(prog.insts@[i]) || count_inst(prog.insts@[i]) || (recurse_inst(prog.insts@[i]) && rec_ready(prog))
            || look_c_inst(prog, i) || accept_inst(prog, i) || sr_inst(prog, i) || xg_inst(prog, i) || nl_inst(prog, i)
            || cond_r_ok(prog, i) || super::spec_napl::look_n_inst(prog, i) || co_inst(prog, i) || super::spec_scs::scs_inst(prog, i)
            || super::spec_vlb::look_v_inst(prog, i) || mark_name(prog, i) is Some || skip_named(prog, i) is Some) && (
        prog.insts@[i] is RepeatOne ==> super::spec::rep_cv(prog, i))
}

/// Every mark-setting verb of `prog` is a `(*MARK:NAME)` (BT-mark-rec,
/// #2328): no named `(*COMMIT)`, `(*PRUNE)` or `(*THEN)`, which cut.
/// Opaque, so that its quantifier stays out of the queries that unfold
/// [`sk_wt`] (`witness::lemma_back_v_matched` went from 1.6M to 21.1M
/// with it open).
#[verifier::opaque]
pub(crate) open spec fn marks_only<U>(prog: Program<U>) -> bool {
    forall|k: int| 0 <= k < prog.insts@.len() && #[trigger] mark_name(prog, k) is Some ==> mark_only(prog, k) is Some
}

/// `spec::specified_sk` without `one_skip_name` (BT-skipname): each
/// instruction one it admits ([`sk_insts`]), no scan_substring beside a
/// mark-setting verb, and no recursion's instruction beside one that
/// cuts (BT-mark-rec, #2328: a `(*MARK:NAME)` may sit beside recursion,
/// [`marks_only`]), and no lookaround beside a `(*SKIP:NAME)` (#2329: a
/// recursion's instruction may sit beside one; a search that finds its
/// mark then fails the innermost open call below it, as
/// `spec::skip_next`'s found arm, and one that meets a recursion's mark
/// first is a state the model does not say).
pub(crate) open spec fn sk_wt<U>(prog: Program<U>) -> bool {
    &&& sk_insts(prog)
    &&& !no_mark(prog) ==> super::spec_scs::no_scs(prog) && (no_recurse(prog) || marks_only(prog))
    &&& !no_skip_name(prog) ==> no_look(prog)
}

/// [`sk_wt`] is additive: every `specified_cm` program and every
/// `specified_sk` one is one, and one with no `(*SKIP:NAME)`, and no
/// recursion beside a mark-setting verb (BT-mark-rec, #2328), is a
/// `specified_cm` program.
pub(crate) proof fn lemma_sk_wt<U: CodeUnit>(prog: Program<U>)
    ensures
        specified_cm(prog) ==> sk_wt(prog),
        specified_sk(prog) ==> sk_wt(prog),
        sk_wt(prog) && no_skip_name(prog) && (no_mark(prog) || no_recurse(prog)) ==> specified_cm(prog),
{
    lemma_sk_wt_cm(prog);
    reveal(specified_sk);
    reveal(sk_insts);
}

/// [`lemma_sk_wt`]'s `specified_cm` clauses, over any unit.
pub(crate) proof fn lemma_sk_wt_cm<U>(prog: Program<U>)
    ensures
        specified_cm(prog) ==> sk_wt(prog),
        sk_wt(prog) && no_skip_name(prog) && (no_mark(prog) || no_recurse(prog)) ==> specified_cm(prog),
{
    if specified_cm(prog) {
        lemma_specified_cm_no_skip(prog);
    }
    reveal(specified_cm);
    reveal(sk_insts);
    if sk_wt(prog) && no_skip_name(prog) && (no_mark(prog) || no_recurse(prog)) {
        assert forall|i: int| 0 <= i < prog.insts@.len() implies (specified_inst(#[trigger] prog.insts@[i]) || state_inst(
            prog.insts@[i],
        ) || ref_any(prog, prog.insts@[i]) || look1_inst(prog, i) || group_inst(prog, i) || verb_kind(prog, i) is Some
            || cond_inst(prog.insts@[i]) || count_inst(prog.insts@[i]) || (recurse_inst(prog.insts@[i]) && rec_ready(prog))
            || look_c_inst(prog, i) || accept_inst(prog, i) || sr_inst(prog, i) || xg_inst(prog, i) || nl_inst(prog, i)
            || cond_r_ok(prog, i) || super::spec_napl::look_n_inst(prog, i) || co_inst(prog, i) || super::spec_scs::scs_inst(
            prog,
            i,
        ) || super::spec_vlb::look_v_inst(prog, i) || mark_name(prog, i) is Some) && (prog.insts@[i] is RepeatOne
            ==> super::spec::rep_cv(prog, i)) by {
            assert(skip_named(prog, i) is None);
        }
    }
}

/// `spec::lemma_specified_cm_at` over [`sk_wt`] (BT-skipname): at an
/// instruction that sets no mark and is no `(*SKIP:NAME)`, word for word.
pub(crate) proof fn lemma_sk_at<U>(prog: Program<U>, i: int)
    requires
        sk_wt(prog),
        0 <= i < prog.insts@.len(),
        mark_name(prog, i) is None,
        skip_named(prog, i) is None,
    ensures
        specified_inst(prog.insts@[i]) || state_inst(prog.insts@[i]) || ref_any(prog, prog.insts@[i]) || look1_inst(prog, i)
            || group_inst(prog, i) || verb_kind(prog, i) is Some || cond_inst(prog.insts@[i]) || count_inst(prog.insts@[i])
            || recurse_inst(prog.insts@[i]) || look_c_at(prog, i) || accept_at(prog, i) || sr_at(prog, i) || xg_at(prog, i)
            || nl_at(prog, i) || cond_r_ok(prog, i) || super::spec_napl::look_n_at(prog, i) || co_at(prog, i) || super::spec_scs::scs_at(prog, i)
            || super::spec_vlb::look_v_at(prog, i),
        recurse_inst(prog.insts@[i]) ==> rec_ready(prog),
        co_at(prog, i) ==> co_inst(prog, i),
        cond_r_inst(prog.insts@[i]) ==> cond_r_ok(prog, i),
        xg_at(prog, i) ==> xg_inst(prog, i),
        nl_at(prog, i) ==> nl_inst(prog, i),
        sr_at(prog, i) ==> sr_inst(prog, i),
        accept_at(prog, i) ==> accept_inst(prog, i) && verb_kind(prog, i) is None && !(specified_inst(prog.insts@[i])
            || state_inst(prog.insts@[i]) || ref_any(prog, prog.insts@[i]) || look1_inst(prog, i) || group_inst(prog, i)),
        prog.insts@[i] is Cond ==> cond_inst(prog.insts@[i]) || cond_r_inst(prog.insts@[i]),
        verb_kind(prog, i) is Some ==> prog.insts@[i] is Verb,
        look1_inst(prog, i) || group_inst(prog, i) || look_c_at(prog, i) || super::spec_napl::look_n_at(prog, i) || super::spec_scs::scs_at(prog, i)
            || super::spec_vlb::look_v_at(prog, i) ==> !(specified_inst(prog.insts@[i]) || state_inst(
            prog.insts@[i],
        ) || ref_any(prog, prog.insts@[i])) && (prog.insts@[i] is LookStart || prog.insts@[i] is LookEnd
            || prog.insts@[i] is AtomicStart || prog.insts@[i] is AtomicEnd),
        prog.insts@[i] is LookStart && look1_inst(prog, i) ==> look1_at(prog, i),
        prog.insts@[i] is RepeatOne ==> super::spec::rep_cv(prog, i),
        prog.insts@[i] is LookStart ==> look1_at(prog, i) || look_g_at(prog, i) || look_c_at(prog, i) || super::spec_napl::look_n_at(prog, i)
            || super::spec_scs::scs_at(prog, i) || super::spec_vlb::look_v_at(prog, i),
        super::spec_scs::scs_at(prog, i) ==> super::spec_scs::scs_inst(prog, i),
        super::spec_vlb::look_v_at(prog, i) ==> super::spec_vlb::look_v_inst(prog, i),
        super::spec_napl::look_n_at(prog, i) ==> super::spec_napl::look_n_inst(prog, i),
        look_g_at(prog, i) ==> !look1_at(prog, i),
        look_c_at(prog, i) ==> look_c_inst(prog, i) && !look1_at(prog, i) && !look_g_at(prog, i),
{
    if no_skip_name(prog) && (no_mark(prog) || no_recurse(prog)) {
        lemma_sk_wt_cm(prog);
        lemma_specified_cm_at(prog, i);
        return;
    }
    reveal(sk_insts);
    reveal(xg_inst);
    reveal(nl_inst);
    reveal(co_inst);
    assert(sk_insts(prog));
    assert(prog.insts@[i] == prog.insts@[i]);
    if look_c_at(prog, i) {
        lemma_look_g_not_c(prog, i);
    }
    if super::spec_scs::scs_at(prog, i) {
        super::spec_scs::lemma_scs_apart(prog, i);
    }
    if super::spec_vlb::look_v_at(prog, i) {
        super::spec_vlb::lemma_look_v_apart(prog, i);
    }
    if super::spec_napl::look_n_at(prog, i) {
        super::spec_napl::lemma_look_n_apart(prog, i);
    }
    if prog.insts@[i] is LookStart {
        if !look1_at(prog, i) && !look_g_at(prog, i) && !look_c_at(prog, i) && !super::spec_napl::look_n_at(prog, i)
            && !super::spec_scs::scs_at(prog, i) && !super::spec_vlb::look_v_at(prog, i) {
            assert(!look1_inst(prog, i) || look1_at(prog, i));
        }
    }
    if prog.insts@[i] is LookEnd && i >= 2 {
        assert(look1_at(prog, i - 2) ==> prog.insts@[i - 2] is LookStart);
    }
}

/// A stack made inert ([`inert_c`]) opens the lookarounds the stack opens
/// (`witness::opens`): only a `(*SKIP:NAME)`'s choice point changes, and
/// a verb's choice point opens and closes nothing.
pub(crate) proof fn lemma_opens_inert<U>(prog: Program<U>, st: Seq<ChoiceC>)
    ensures
        super::witness::opens(inert_c(prog, st)) == super::witness::opens(st),
    decreases st.len(),
{
    let t = inert_c(prog, st);
    if st.len() == 0 {
        return;
    }
    assert(t.len() == st.len());
    assert(t.last() == inert_ch(prog, st.last()));
    assert(t.drop_last() =~= inert_c(prog, st.drop_last()));
    if super::spec_napl::closes_c(st) {
        let q = snap(st.last()).pos;
        assert(st.last() is Mark);
        assert(t.last() == st.last());
        assert(t.subrange(0, q) =~= inert_c(prog, st.subrange(0, q)));
        lemma_opens_inert(prog, st.subrange(0, q));
    } else {
        assert(!super::spec_napl::closes_c(t)) by {
            if t.last() != st.last() {
                assert(t.last() is Verb);
            }
        }
        lemma_opens_inert(prog, st.drop_last());
        if t.last() != st.last() {
            assert(st.last() is Verb);
        }
    }
}

/// A justified stack made inert is justified (`witness::stack_reach_g`,
/// BT-skipname): a verb's choice point needs nothing, and every other is
/// as it was over the same open lookarounds ([`lemma_opens_inert`]).
pub(crate) proof fn lemma_stack_inert<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, n: int, st: Seq<ChoiceC>)
    requires
        super::witness::stack_reach_g(p, s, at, n, st),
    ensures
        super::witness::stack_reach_g(p, s, at, n, inert_c(*p, st)),
{
    let t = inert_c(*p, st);
    assert forall|i: int| 0 <= i < t.len() implies super::witness::choice_reach_g(
        p,
        s,
        at,
        n,
        #[trigger] t[i],
        super::witness::opens(t.subrange(0, i)),
    ) by {
        assert(t.subrange(0, i) =~= inert_c(*p, st.subrange(0, i)));
        lemma_opens_inert(*p, st.subrange(0, i));
        assert(super::witness::choice_reach_g(p, s, at, n, st[i], super::witness::opens(st.subrange(0, i))));
        assert(t[i] == inert_ch(*p, st[i]));
    }
}

} // verus!
