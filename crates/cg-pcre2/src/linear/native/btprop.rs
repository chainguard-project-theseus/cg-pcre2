//! BT-prop (#1792, verus/theorems/JIT1-bt-prop.md): a lone `\p{..}` or
//! `\P{..}` (`Inst::Prop`) and its `RepeatOne` in native backtracking
//! code.
//!
//! Since VS-prop (#1791) a property whose operand converts is a
//! `spec::local_item` (`spec_prop::prop_local`) testing one character with
//! `spec_prop::prop_char`. Layer 1 tests it as it tests a class: one unit
//! through the class map (`btsim::item_ok`'s arm is [`prop_item`], which
//! is `prop_local` itself, so every proof that has a layer-1 item a local
//! item has it of a property too; `btsim::unit_ok`'s is `prop_char` of the
//! unit). The code is still the code for `btsim::nonutf(p)`:
//!
//! - Outside UTF mode the unit is the character, so the class map decides
//!   every unit as the VM does (Latin-1's properties from 0x80 on).
//! - In UTF mode every unit at or above 0x80 is of the bail class
//!   (`btsim::bchk`), and a unit below 0x80 is a whole character, which
//!   `btutf::lemma_item_ascii` already carries to `p` for every local
//!   item. This is the property arm of `btview::view_of`
//!   (`btview::lemma_view_prop`) with no new program: the class map is the
//!   view's bitmap.
//!
//! No new instruction form, operand, template or checker fact: the
//! property's template is a class's (`btsim::units_insns` over its class
//! sets). In UTF mode `vm::bt::any_no_unit_x` leaves a program with a
//! property to the VM: an attempt that reaches one at a wide character
//! bails and reruns (#1721's cost) until a template decodes it (#1825).
//! The exception (BT-propl, #2093) is a property whose innermost
//! enclosing lookaround is a lookbehind of one length above zero
//! (`vm::bt::behind_guarded`), in a program with no recursion: the
//! lookbehind's wide guard bails before the body reads, so the property
//! reads only units below 0x80. The walks that decide it share
//! `vm::bt::ROUTE_FUEL` instructions; out of fuel, the program keeps the
//! VM.

use vstd::prelude::*;

use crate::vm::prog::{ClassProp, Inst, Program, Property};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{local_item, unit_item};
#[cfg(verus_keep_ghost)]
use crate::vm::spec_prop::{prop_char, prop_local, prop_ok};

verus! {

/// A property layer 1 encodes (`btsim::item_ok`'s arm): the state model's
/// local item (`spec_prop::prop_local`, opaque), its operand converting.
pub(crate) open spec fn prop_item(inst: Inst) -> bool {
    prop_local(inst)
}

/// [`prop_item`] of `inst`, `false` for any instruction but a `Prop`.
pub(crate) fn prop_item_x(inst: Inst) -> (r: bool)
    ensures
        r == (inst is Prop && prop_item(inst)),
        r ==> local_item(inst) && unit_item(inst),
{
    match inst {
        Inst::Prop { prop, .. } => {
            let r = crate::vm::unicode::operand_known(prop);
            proof {
                reveal(prop_local);
                reveal(prop_ok);
            }
            r
        },
        _ => false,
    }
}

/// Whether unit `u` passes `Prop { prop, negated }` as a character
/// (`spec_prop::prop_char`): the VM's own `unicode::prop_holds`.
pub(crate) fn prop_unit_x(prop: Property, negated: bool, u: u32) -> (r: bool)
    requires
        prop_item(Inst::Prop { prop, negated }),
    ensures
        r == prop_char(prop, negated, u),
{
    proof {
        reveal(prop_local);
        reveal(prop_ok);
        reveal(prop_char);
    }
    matches!(crate::vm::unicode::prop_holds(&ClassProp { prop, negated }, u), Ok(true))
}

/// `vm::bt::bt_scan`'s arm for the instruction at `i`, a `Prop` or a
/// `RepeatOne`'s item: a property layer 1 encodes.
pub(crate) fn prop_scan_x<U>(p: &Program<U>, i: usize) -> (r: bool)
    requires
        i < p.insts@.len(),
    ensures
        r ==> p.insts@[i as int] is Prop && local_item(p.insts@[i as int]) && unit_item(p.insts@[i as int]),
{
    prop_item_x(p.insts[i])
}

} // verus!
