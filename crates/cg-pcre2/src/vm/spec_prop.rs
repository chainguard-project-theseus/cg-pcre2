//! A lone `\p{..}` or `\P{..}` (`Inst::Prop`) and its `RepeatOne` in the
//! state model (VS-prop, #1791, verus/theorems/VS4r-prop.md).
//!
//! A property whose operand converts (`unicode::operand_ok`, the
//! premise under which `unicode::step` does not answer `ERROR_INTERNAL`)
//! is a [`super::spec::local_item`] ([`prop_local`]): it tests the one
//! character at the position (`char_at_spec`) with `has_property` on the
//! property it stands for, inverted when negated ([`prop_char`],
//! [`super::spec::char_ok`]'s arm). [`prop_stepped`] is what the VM's
//! step does for it (`unicode::step`'s `Prop` arm, `char_if`), and
//! [`lemma_prop_stepped`] gives `Machine::step` the facts it states of
//! every local item from it. A `RepeatOne` of one is then a
//! [`super::spec::rep_local`] repeat, which `Machine::repeat_one` runs
//! through its item's step (`Machine::item_at`) as for every local item.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::exec::{CodeUnit, Machine, Step};
#[cfg(verus_keep_ghost)]
use super::prog::{ClassProp, Inst, Property};
#[cfg(verus_keep_ghost)]
use super::spec::{char_at_spec, local_item, local_item_spec, unit_item};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::PropItem;

verus! {

/// The property `p` converts (`unicode::operand_ok`), so the VM's step
/// for it answers. Opaque: [`super::spec::local_item`] names it, and the
/// proofs that unfold that need not see the generated tables' `from_u8`.
#[verifier::opaque]
pub(crate) open spec fn prop_ok(p: Property) -> bool {
    super::unicode::operand_ok(p)
}

/// A `\p{..}` or `\P{..}` the state model takes as a local item
/// ([`super::spec::local_item`]'s arm): its property converts. Opaque,
/// as `local_item` is unfolded wherever an instruction's kind is cased on.
#[verifier::opaque]
pub(crate) open spec fn prop_local(inst: Inst) -> bool {
    inst matches Inst::Prop { prop, .. } && prop_ok(prop)
}

/// Whether the character `v` passes `Prop { prop, negated }`
/// ([`super::spec::char_ok`]'s arm): `verify::prop_spec`, the property's
/// `has_property`, inverted when negated.
#[verifier::opaque]
pub(crate) open spec fn prop_char(prop: Property, negated: bool, v: u32) -> bool {
    super::verify::prop_spec(ClassProp { prop, negated }, v)
}

/// `Prop { prop, negated }` was emitted for the property node `p`
/// (`compile::prov::item_from`'s arm): over ASCII it passes what `p`
/// holds of. Opaque, so that the compiler's proofs, which unfold
/// `item_from`, do not see the quantifier.
#[verifier::opaque]
pub(crate) open spec fn prop_from(prop: Property, negated: bool, p: PropItem) -> bool {
    forall|x: u32| x < 0x80 ==> #[trigger] prop_char(prop, negated, x) == p.spec_holds(x)
}

/// [`prop_from`]'s compiler arm: `compile::property` stores the
/// property it was given (`unicode::operand(prop) == p.prop`).
pub(crate) proof fn lemma_prop_from(prop: Property, p: PropItem)
    requires
        super::unicode::operand(prop) == p.prop,
    ensures
        prop_from(prop, p.negated, p),
{
    reveal(prop_from);
    reveal(prop_char);
}

/// What [`prop_from`] says of an ASCII character `x`.
pub(crate) proof fn lemma_prop_from_at(prop: Property, negated: bool, p: PropItem, x: u32)
    requires
        prop_from(prop, negated, p),
        x < 0x80,
    ensures
        prop_char(prop, negated, x) == p.spec_holds(x),
{
    reveal(prop_from);
}

/// What `unicode::step` did for a `Prop { prop, negated }` from `a`,
/// ending as `b` with `r`: with a property that converts, no error; on
/// exactly where the character at the position passes it
/// ([`prop_char`]), past that character, and else backtracking, having
/// inspected at most that character and changed nothing the state model
/// reads but the position, and charged nothing.
pub(crate) open spec fn prop_stepped<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    r: Result<Step, i32>,
    prop: Property,
    negated: bool,
) -> bool {
    &&& prop_local(Inst::Prop { prop, negated }) ==> r is Ok
    &&& r is Ok ==> {
        &&& b.quiet(a, r)
        &&& b.kept_cfg(a)
        &&& b.read_near(a)
        &&& (r == Ok::<Step, i32>(Step::Next) || r == Ok::<Step, i32>(Step::Fail))
        &&& (r matches Ok(Step::Next)) == (char_at_spec(a.input.subject@, a.prog.utf, a.pos as int) matches Some(
            (c, n),
        ) && prop_char(prop, negated, c))
        &&& r matches Ok(Step::Next) ==> b.read_within(a) && (char_at_spec(
            a.input.subject@,
            a.prog.utf,
            a.pos as int,
        ) matches Some((c, n)) && b.pos == a.pos + n)
    }
}

/// [`prop_stepped`] is what `Machine::step` states of a local item: it
/// answers (no error), moves on as [`local_item_spec`] does
/// (`Machine::local_stepped`), inspects what `Machine::reads_ok` allows,
/// and charges nothing.
pub(crate) proof fn lemma_prop_stepped<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    r: Result<Step, i32>,
    inst: Inst,
)
    requires
        inst matches Inst::Prop { prop, negated } && prop_stepped(a, b, r, prop, negated),
    ensures
        a.local_stepped(b, r, inst),
        local_item(inst) ==> r is Ok && b.quiet(a, r),
        local_item(inst) ==> (r matches Ok(Step::Next) ==> b.read_within(a)),
        unit_item(inst) ==> (r is Ok ==> b.read_near(a)),
{
    reveal(Machine::local_stepped);
    if let Inst::Prop { prop, negated } = inst {
        if r is Ok && local_item(inst) {
            let s = a.input.subject@;
            assert(local_item_spec(*a.prog, s, a.pos as int, inst) == match char_at_spec(s, a.prog.utf, a.pos as int) {
                Some((v, n)) => if prop_char(prop, negated, v) {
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
