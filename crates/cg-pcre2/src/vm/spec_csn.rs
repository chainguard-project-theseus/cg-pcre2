//! A `(*SKIP:NAME)` whose search finds nothing, in the run the native
//! relation stands for (BT-skipname-ign, #2275; proof only).
//!
//! `spec_csm::vm_back_csm` steps such a verb on below its frame where the
//! program's `(*SKIP:NAME)`s all name one mark (`spec::one_skip_name`),
//! as a marker's frame. The run with marks (`spec::vm_back_cm`, through
//! `spec::skip_next`) goes on below it over the stack made inert
//! (`spec::inert_c`). [`lemma_inert_back`] says both are the same there:
//! `spec::lemma_skip_inert_eq`'s argument (VS4r3.md parts 2 and 3) from
//! the clauses `spec_csm::sk_csm` and `one_skip_name` give, without the
//! rest of `spec::specified_sk`.

#[cfg(verus_keep_ghost)]
use super::prog::Program;
#[cfg(verus_keep_ghost)]
use super::spec::*;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::units::CodeUnit;
use vstd::prelude::*;

verus! {

/// Once the search of the `(*SKIP:NAME)` at `pc` finds nothing over
/// `stack`, in a program with one skip name and no lookaround,
/// recursion included, backtracking over `inert_c(prog, stack)`
/// answers as over `stack` itself, both marks included
/// (`spec::lemma_skip_inert_eq`, over the clauses it uses).
pub(crate) proof fn lemma_inert_back<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    last: int,
    stack: Seq<ChoiceC>,
    pc: int,
    fuel: nat,
)
    requires
        one_skip_name(prog),
        no_look(prog),
        skip_named(prog, pc) is Some,
        skip_search(prog, stack, skip_named(prog, pc)->0) is NotFound,
    ensures
        vm_back_cm(prog, v, last, inert_c(prog, stack), fuel) == vm_back_cm(prog, v, last, stack, fuel),
{
    let n = skip_named(prog, pc)->0;
    let e = inert_c(prog, stack);
    assert(sk_rel(prog, n, stack, e)) by {
        reveal(sk_rel);
        assert forall|i: int| 0 <= i < stack.len() implies inert_ch(prog, #[trigger] stack[i]) == inert_ch(prog, e[i]) by {
            lemma_inert_eq_ch(prog, stack[i], stack[i]);
        }
        assert forall|i: int| 0 <= i < stack.len() && #[trigger] stack[i] != e[i] implies skip_search(
            prog,
            stack.subrange(0, i),
            n,
        ) is NotFound by {
            lemma_skip_search_sub(prog, stack, n, i);
        }
    }
    lemma_back_cm_sk(prog, n, pc, v, last, stack, e, fuel);
}

} // verus!
