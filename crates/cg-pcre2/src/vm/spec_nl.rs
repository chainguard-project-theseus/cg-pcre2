//! BT-R (#1784): the programs native backtracking code's answers are
//! stated over `vm_run_c` for, now that a lone `\R` takes native code.
//! `vm_run_c` has no `\R` step (`spec::vm_run_cs` and `spec::vm_run_cv`
//! have one, VS-R and VS-R-c), so a program with one is laid out with
//! verbs (`linear::native::btsim::lay_nc`) and its answers are stated
//! over `vm_run_cv`.

use vstd::prelude::*;

use super::prog::Inst;
#[cfg(verus_keep_ghost)]
use super::prog::Program;

verus! {

/// A program native code's answers are stated over `vm_run_c` for
/// (`btcall::bt_searched`): `spec::plain` and no `\R` ([`nl_free`],
/// `spec::no_nl` by [`lemma_nl_free`]: a definition of its own, as
/// `spec::no_nl`'s in `vm::bt::Bt`'s invariant and `btemit::laid` took
/// `exec::Machine::run` past its rlimit share), and no callout point
/// ([`co_free`], BT-callout-nop, #1831), and no repeat of the wide view's
/// `NlWide` (`nlrep::nlw_free`, BT-R-rep-utf, #1783: `vm_run_c` has no
/// `\R` repeat step).
pub(crate) open spec fn plain_nl<U>(p: Program<U>) -> bool {
    super::spec::plain(p) && nl_free(p) && co_free(p) && super::nlrep::nlw_free(p)
}

/// Whether `p` repeats the wide view's `NlWide`: `nlrep::nlw_free`,
/// computed (BT-R-rep-utf, #1783).
pub(crate) fn has_nlw_x<U>(p: &super::prog::Program<U>) -> (r: bool)
    ensures
        r == !super::nlrep::nlw_free(*p),
{
    let mut k = 1;
    while k < p.insts.len()
        invariant
            1 <= k,
            k <= p.insts@.len() || p.insts@.len() == 0,
            forall|j: int| 0 < j < k && j < p.insts@.len() ==> !(#[trigger] p.insts@[j] is NlWide && p.insts@[j - 1] is RepeatOne),
        decreases p.insts@.len() - k,
    {
        if matches!(p.insts[k], Inst::NlWide) && matches!(p.insts[k - 1], Inst::RepeatOne { .. }) {
            return true;
        }
        k += 1;
    }
    false
}

/// Whether `p` has a `\R`: [`plain_nl`]'s second half, computed.
pub(crate) fn has_nl_x<U>(p: &super::prog::Program<U>) -> (r: bool)
    ensures
        r == !super::spec::no_nl(*p),
{
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            forall|j: int| 0 <= j < k ==> !#[trigger] super::spec::nl_at(*p, j),
        decreases p.insts@.len() - k,
    {
        if matches!(p.insts[k], Inst::AnyNewline) {
            proof {
                assert(super::spec::nl_at(*p, k as int));
            }
            return true;
        }
        k += 1;
    }
    false
}

/// No `\R` in `p`, as its instructions say: `spec::no_nl`
/// ([`lemma_nl_free`]).
pub(crate) open spec fn nl_free<U>(p: Program<U>) -> bool {
    forall|k: int| 0 <= k < p.insts@.len() ==> !(#[trigger] p.insts@[k] is AnyNewline)
}

/// [`nl_free`] is `spec::no_nl`.
pub(crate) proof fn lemma_nl_free<U>(p: Program<U>)
    ensures
        nl_free(p) == super::spec::no_nl(p),
{
    assert(nl_free(p) ==> super::spec::no_nl(p)) by {
        if nl_free(p) {
            assert forall|k: int| 0 <= k < p.insts@.len() implies !#[trigger] super::spec::nl_at(p, k) by {}
        }
    }
    assert(super::spec::no_nl(p) ==> nl_free(p)) by {
        if super::spec::no_nl(p) {
            assert forall|k: int| 0 <= k < p.insts@.len() implies !(#[trigger] p.insts@[k] is AnyNewline) by {
                assert(!super::spec::nl_at(p, k));
            }
        }
    }
}

/// [`plain_nl`]'s second half reads the instructions only.
pub(crate) proof fn lemma_plain_nl_insts<U>(p: Program<U>, q: Program<U>)
    requires
        p.insts == q.insts,
    ensures
        super::spec::no_nl(p) == super::spec::no_nl(q),
{
    assert forall|k: int| 0 <= k < q.insts@.len() implies super::spec::nl_at(q, k) == super::spec::nl_at(p, k) by {}
}

/// No callout point in `p`, as its instructions say (BT-callout-nop,
/// #1831): `spec::no_co` ([`lemma_co_free`]). [`plain_nl`]'s third part:
/// `vm_run_c` has no callout step, so a program with one is laid out with
/// verbs and its answers are stated over `vm_run_cv`, as a `\R`'s are.
pub(crate) open spec fn co_free<U>(p: Program<U>) -> bool {
    forall|k: int| 0 <= k < p.insts@.len() ==> !(#[trigger] p.insts@[k] is Callout)
}

/// [`co_free`] is `spec::no_co`.
pub(crate) proof fn lemma_co_free<U>(p: Program<U>)
    ensures
        co_free(p) == super::spec::no_co(p),
{
    assert(co_free(p) ==> super::spec::no_co(p)) by {
        if co_free(p) {
            assert forall|k: int| 0 <= k < p.insts@.len() implies !#[trigger] super::spec::co_at(p, k) by {}
        }
    }
    assert(super::spec::no_co(p) ==> co_free(p)) by {
        if super::spec::no_co(p) {
            assert forall|k: int| 0 <= k < p.insts@.len() implies !(#[trigger] p.insts@[k] is Callout) by {
                assert(!super::spec::co_at(p, k));
            }
        }
    }
}

/// Whether `p` has a callout point: [`co_free`], computed.
pub(crate) fn has_co_x<U>(p: &super::prog::Program<U>) -> (r: bool)
    ensures
        r == !co_free(*p),
{
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            forall|j: int| 0 <= j < k ==> !(#[trigger] p.insts@[j] is Callout),
        decreases p.insts@.len() - k,
    {
        if matches!(p.insts[k], Inst::Callout(_)) {
            return true;
        }
        k += 1;
    }
    false
}

} // verus!
