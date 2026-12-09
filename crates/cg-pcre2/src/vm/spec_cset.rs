//! A caseless set (`Inst::CaselessSet`), a character and the other
//! members of its Unicode caseless set, and its `RepeatOne`, in the state
//! model (VS-cset, #1825, verus/theorems/JIT-UTF-cset.md).
//!
//! A `CaselessSet(i)` is a [`super::spec::local_item`] and a
//! [`super::spec::unit_item`]: it tests the one character at the position
//! (`char_at_spec`) for membership of the program's set `i`
//! ([`cset_char`], [`super::spec::char_ok`]'s arm), as `Class(i)` tests
//! its class. [`cset_stepped`] is what the VM's step does for it
//! (`unicode::step`'s `CaselessSet` arm, `char_in_set`), and
//! [`lemma_cset_stepped`] gives `Machine::step` the facts it states of
//! every local item from it. A set index out of range is an internal
//! error, as a class's is, which [`cset_char`] refuses. A `RepeatOne` of
//! one is then a [`super::spec::rep_local`] repeat, which
//! `Machine::repeat_one` runs through its item's step
//! (`Machine::item_at`) as for every local item.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::exec::{CodeUnit, Machine, Step};
#[cfg(verus_keep_ghost)]
use super::prog::Inst;
#[cfg(verus_keep_ghost)]
use super::spec::{char_at_spec, local_item, local_item_spec, unit_item};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::NodeKind;

verus! {

/// Whether the character `v` passes `CaselessSet(i)` of a program whose
/// sets are `sets` ([`super::spec::char_ok`]'s arm): the set exists and
/// holds `v`. Opaque, as `char_ok` is unfolded wherever an item's kind is
/// cased on.
#[verifier::opaque]
pub(crate) open spec fn cset_char(sets: Seq<Vec<u32>>, i: u32, v: u32) -> bool {
    (i as int) < sets.len() && sets[i as int]@.contains(v)
}

/// The set `set` was emitted for a node of kind `kind`
/// (`compile::prov::item_from`'s arm): over ASCII it holds only the
/// node's characters, a literal's one or a caseless literal's and its
/// other cases. Opaque, so that the compiler's proofs, which unfold
/// `item_from`, do not see the quantifier.
#[verifier::opaque]
pub(crate) open spec fn cset_from(set: Seq<u32>, kind: NodeKind) -> bool {
    forall|x: u32|
        x < 0x80 && #[trigger] set.contains(x) ==> match kind {
            NodeKind::Literal(c) => x == c,
            NodeKind::CaselessLiteral(cl) => x == cl.c || cl.others@.contains(x),
            _ => false,
        }
}

/// [`cset_from`]'s compiler arms: the set `[c]` followed by `others`,
/// for the literal node `c` (no others, or `c` again) or the caseless
/// literal node whose character is `c` and whose other cases hold
/// `others`.
pub(crate) proof fn lemma_cset_from(set: Seq<u32>, c: u32, others: Seq<u32>, kind: NodeKind)
    requires
        set == seq![c] + others,
        match kind {
            NodeKind::Literal(x) => x == c && forall|j: int| 0 <= j < others.len() ==> others[j] == c,
            NodeKind::CaselessLiteral(cl) => cl.c == c && forall|j: int|
                0 <= j < others.len() ==> cl.others@.contains(#[trigger] others[j]),
            _ => false,
        },
    ensures
        cset_from(set, kind),
{
    reveal(cset_from);
    assert forall|x: u32| x < 0x80 && #[trigger] set.contains(x) implies match kind {
        NodeKind::Literal(c) => x == c,
        NodeKind::CaselessLiteral(cl) => x == cl.c || cl.others@.contains(x),
        _ => false,
    } by {
        let j = choose|j: int| 0 <= j < set.len() && set[j] == x;
        if j > 0 {
            assert(set[j] == others[j - 1]);
        }
    }
}

/// What [`cset_from`] says of an ASCII member `x`.
pub(crate) proof fn lemma_cset_from_at(set: Seq<u32>, kind: NodeKind, x: u32)
    requires
        cset_from(set, kind),
        x < 0x80,
        set.contains(x),
    ensures
        match kind {
            NodeKind::Literal(c) => x == c,
            NodeKind::CaselessLiteral(cl) => x == cl.c || cl.others@.contains(x),
            _ => false,
        },
{
    reveal(cset_from);
}

/// What `unicode::step` did for a `CaselessSet(i)` from `a`, ending as
/// `b` with `r`: an error only where the set does not exist, and then
/// not a limit's and charging nothing; else on exactly where the
/// character at the position is in the set ([`cset_char`]), past that
/// character, and else backtracking, having inspected at most that
/// character and changed nothing the state model reads but the
/// position, and charged nothing.
pub(crate) open spec fn cset_stepped<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    r: Result<Step, i32>,
    i: u32,
) -> bool {
    &&& (i as int) < a.prog.sets@.len() ==> r is Ok
    &&& b.quiet(a, r)
    &&& r is Ok ==> {
        &&& b.kept_cfg(a)
        &&& b.read_near(a)
        &&& (r == Ok::<Step, i32>(Step::Next) || r == Ok::<Step, i32>(Step::Fail))
        &&& (r matches Ok(Step::Next)) == (char_at_spec(a.input.subject@, a.prog.utf, a.pos as int) matches Some(
            (c, n),
        ) && cset_char(a.prog.sets@, i, c))
        &&& r matches Ok(Step::Next) ==> b.read_within(a) && (char_at_spec(
            a.input.subject@,
            a.prog.utf,
            a.pos as int,
        ) matches Some((c, n)) && b.pos == a.pos + n)
    }
}

/// [`cset_stepped`] is what `Machine::step` states of a local item: it
/// moves on as [`local_item_spec`] does (`Machine::local_stepped`),
/// inspects what `Machine::reads_ok` allows, and charges nothing.
pub(crate) proof fn lemma_cset_stepped<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    r: Result<Step, i32>,
    inst: Inst,
)
    requires
        inst matches Inst::CaselessSet(i) && cset_stepped(a, b, r, i),
    ensures
        a.local_stepped(b, r, inst),
        local_item(inst) ==> b.quiet(a, r),
        local_item(inst) ==> (r matches Ok(Step::Next) ==> b.read_within(a)),
        unit_item(inst) ==> (r is Ok ==> b.read_near(a)),
{
    reveal(Machine::local_stepped);
    if let Inst::CaselessSet(i) = inst {
        if r is Ok {
            let s = a.input.subject@;
            assert(local_item_spec(*a.prog, s, a.pos as int, inst) == match char_at_spec(s, a.prog.utf, a.pos as int) {
                Some((v, n)) => if cset_char(a.prog.sets@, i, v) {
                    Some(a.pos + n)
                } else {
                    None
                },
                None => None,
            });
        }
    }
}

} // verus!
