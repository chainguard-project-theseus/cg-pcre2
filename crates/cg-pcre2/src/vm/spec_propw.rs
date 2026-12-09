//! The native view's mode-free `\p{..}` (VS-propw, #2094;
//! verus/theorems/JIT-UTF-propw.md).
//!
//! `Inst::PropWide { prop, negated }` is a [`super::spec::local_item`]
//! exactly where its `Prop` is ([`propw_local`], [`lemma_propw_local`]),
//! and steps as `Prop` does in UTF mode, whatever the program's mode:
//! it reads the character at the position as UTF mode does
//! (`char_at_spec(s, true, pos)`) and tests it with the property
//! ([`super::spec_prop::prop_char`]); its give-back is one UTF character
//! back ([`lemma_propw_mode`], [`lemma_propw_utf`]). So the view's program
//! outside UTF mode (the native code's, `btsim::nonutf`) steps it as the
//! program steps its `Prop` in UTF mode. A `RepeatOne` of one is then a
//! [`super::spec::rep_local`] repeat with no new repeat semantics
//! ([`lemma_rep_propw`]).
//!
//! The VM never runs it: `verify` refuses it, and `Machine::step`
//! answers an internal error for it.
//!
//! [`propw_at`] is where the native view holds one over a `Prop` of
//! the program (a lone item or a repeat's item, never a one-step
//! lookaround's body), and [`lemma_propw_step`] its step (BT-propw).
//!
//! BT-propc (#2263; verus/theorems/JIT-UTF-propc.md): in UTF mode a class
//! with no ranges and one property item, every bitmap member of which
//! passes the item ([`propc_ok`]), is that item, negated where the class
//! is ([`propc_of`], [`lemma_propc_member`]), as upstream compiles
//! `[\p{..}]` and `[^\p{..}]` to `OP_PROP` and `OP_NOTPROP`. The view
//! holds its `PropWide` there too ([`propc_at`], one of [`propw_at`]'s
//! cases), with the same step and repeat lemmas.
//!
//! BT-propc-none (#2286): a class that matches no character in UTF mode
//! (`[^\p{Any}]`, [`propc_none`]) is `\P{Any}`'s `PropWide` on every
//! character a UTF-8 read gives, all at most 0x10FFFF
//! ([`lemma_utf8_char_max`]).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::exec::CodeUnit;
#[cfg(verus_keep_ghost)]
use super::prog::{ClassProp, Inst, Program, PropKind, Property, RepeatMode};
#[cfg(verus_keep_ghost)]
use super::spec::{
    char_at_spec, char_ok, give_back_spec, local_item, local_item_spec, rep_back, rep_local,
    rep_quick_fail, rep_start, take_run, unit_item,
};
#[cfg(verus_keep_ghost)]
use vstd::utf8::{codepoint_width_1, codepoint_width_2, codepoint_width_3};

verus! {

/// A `PropWide` the state model takes as a local item
/// ([`super::spec::local_item`]'s arm): its property converts, as
/// [`super::spec_prop::prop_local`]. Opaque, as `prop_local` is.
#[verifier::opaque]
pub(crate) open spec fn propw_local(inst: Inst) -> bool {
    inst matches Inst::PropWide { prop, .. } && super::spec_prop::prop_ok(prop)
}

/// The `Prop` a `PropWide { prop, negated }` stands for.
pub(crate) open spec fn prop_of(prop: Property, negated: bool) -> Inst {
    Inst::Prop { prop, negated }
}

/// L1: a `PropWide` is a local (and unit) item exactly where its `Prop`
/// is.
pub(crate) proof fn lemma_propw_local(prop: Property, negated: bool)
    ensures
        local_item(Inst::PropWide { prop, negated }) == local_item(prop_of(prop, negated)),
        unit_item(Inst::PropWide { prop, negated }) == unit_item(prop_of(prop, negated)),
{
    reveal(propw_local);
    reveal(super::spec_prop::prop_local);
}

/// L2 (mode): a `PropWide`'s step and give-back read no field of the
/// program, its mode included.
pub(crate) proof fn lemma_propw_mode<U: CodeUnit>(
    p: Program<U>,
    q: Program<U>,
    s: Seq<U>,
    pos: int,
    floor: int,
    prop: Property,
    negated: bool,
)
    ensures
        local_item_spec(p, s, pos, Inst::PropWide { prop, negated }) == local_item_spec(
            q,
            s,
            pos,
            Inst::PropWide { prop, negated },
        ),
        give_back_spec(p, s, Inst::PropWide { prop, negated }, pos, floor) == give_back_spec(
            q,
            s,
            Inst::PropWide { prop, negated },
            pos,
            floor,
        ),
{
}

/// L3 (utf): in UTF mode a `PropWide` steps and gives back as its `Prop`.
pub(crate) proof fn lemma_propw_utf<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    pos: int,
    floor: int,
    prop: Property,
    negated: bool,
)
    requires
        prog.utf,
    ensures
        local_item_spec(prog, s, pos, Inst::PropWide { prop, negated }) == local_item_spec(
            prog,
            s,
            pos,
            prop_of(prop, negated),
        ),
        give_back_spec(prog, s, Inst::PropWide { prop, negated }, pos, floor) == give_back_spec(
            prog,
            s,
            prop_of(prop, negated),
            pos,
            floor,
        ),
{
}

/// L4 (moves): where a `PropWide` matches, it moves forward by one to
/// four units, within the window.
pub(crate) proof fn lemma_propw_moves<U: CodeUnit>(prog: Program<U>, s: Seq<U>, pos: int, inst: Inst)
    requires
        inst is PropWide,
    ensures
        local_item_spec(prog, s, pos, inst) matches Some(e) ==> pos < e <= s.len() && e <= pos + 4,
{
    super::spec::lemma_char_len(s, true, pos);
}

/// L5 (run): with `p` in UTF mode, a run of `w`'s `PropWide` is the run
/// of `p`'s `Prop`, whatever `w` is (its mode included).
pub(crate) proof fn lemma_take_propw<U: CodeUnit>(
    p: Program<U>,
    w: Program<U>,
    s: Seq<U>,
    pos: int,
    want: nat,
    prop: Property,
    negated: bool,
)
    requires
        p.utf,
    ensures
        take_run(w, s, Inst::PropWide { prop, negated }, pos, want) == take_run(
            p,
            s,
            prop_of(prop, negated),
            pos,
            want,
        ),
    decreases want,
{
    reveal(take_run);
    lemma_propw_mode(w, p, s, pos, 0, prop, negated);
    lemma_propw_utf(p, s, pos, 0, prop, negated);
    if want > 0 {
        if let Some(e) = local_item_spec(p, s, pos, prop_of(prop, negated)) {
            lemma_take_propw(p, w, s, e, (want - 1) as nat, prop, negated);
        }
    }
}

// ---- A one-property class (BT-propc, #2263) ----

/// The class `i` of `p` is one property item in UTF mode: no ranges,
/// exactly one property item, whose property converts, and every member
/// of its bitmap passes that item. Its members are then the item's
/// ([`lemma_propc_member`]): a member of the bitmap passes the item
/// anyway, and the class adds nothing above 255 but the item.
pub(crate) open spec fn propc_one<U>(p: Program<U>, i: int) -> bool {
    &&& 0 <= i < p.classes@.len()
    &&& p.classes@[i].ranges@.len() == 0
    &&& p.classes@[i].props@.len() == 1
    &&& super::spec_prop::prop_ok(p.classes@[i].props@[0].prop)
    &&& forall|x: u32|
        #[trigger] p.classes@[i].has_bit(x) ==> super::spec_prop::prop_char(
            p.classes@[i].props@[0].prop,
            p.classes@[i].props@[0].negated,
            x,
        )
}

/// BT-propc-none (#2286): the class `i` of `p` matches no character in
/// UTF mode: every bit set, the one range 256 to 0x10FFFF, no property
/// item, negated, as the compiler gives `[^\p{Any}]` and
/// `[^\x{0}-\x{10ffff}]`. It differs from `\P{Any}` only above 0x10FFFF,
/// which no UTF-8 read gives ([`lemma_utf8_char_max`]).
pub(crate) open spec fn propc_none<U>(p: Program<U>, i: int) -> bool {
    &&& 0 <= i < p.classes@.len()
    &&& p.classes@[i].ranges@.len() == 1
    &&& p.classes@[i].ranges@[0] == (256u32, 0x10ffffu32)
    &&& p.classes@[i].props@.len() == 0
    &&& p.classes@[i].negated
    &&& forall|x: u32| x < 256 ==> #[trigger] p.classes@[i].has_bit(x)
}

/// The class `i` of `p` is a `PropWide` in UTF mode: one property item
/// ([`propc_one`]) or no character at all ([`propc_none`]).
pub(crate) open spec fn propc_ok<U>(p: Program<U>, i: int) -> bool {
    propc_one(p, i) || propc_none(p, i)
}

/// The `PropWide` a [`propc_ok`] class stands for: its item's property,
/// negated where exactly one of the item and the class is; with no item
/// ([`propc_none`]), `\P{Any}` as it compiles.
pub(crate) open spec fn propc_of<U>(p: Program<U>, i: int) -> Inst {
    if p.classes@[i].props@.len() == 0 {
        Inst::PropWide { prop: Property { kind: PropKind::Any, value: 0 }, negated: true }
    } else {
        Inst::PropWide {
            prop: p.classes@[i].props@[0].prop,
            negated: p.classes@[i].props@[0].negated != p.classes@[i].negated,
        }
    }
}

/// The greatest values of vstd's one-, two- and three-unit forms, and of
/// an unchecked surrogate's.
proof fn lemma_cw_max(b0: u8, b1: u8, b2: u8)
    by (bit_vector)
    ensures
        codepoint_width_1(b0) <= 0xff,
        codepoint_width_2(b0, b1) <= 0x7ff,
        codepoint_width_3(b0, b1, b2) <= 0xffff,
        0xd000u32 | (((b1 & 0x3f) as u32) << 6) | ((b2 & 0x3f) as u32) <= 0xdfff,
{
}

/// D1 (bound, #2286): a UTF-8 read gives at most 0x10FFFF: a unit below
/// 0x80, a well-formed scalar, or an unchecked surrogate.
pub(crate) proof fn lemma_utf8_char_max(s: Seq<u8>, pos: int)
    ensures
        char_at_spec(s, true, pos) matches Some((c, _)) ==> c <= 0x10ffff,
{
    reveal(char_at_spec);
    if 0 <= pos < s.len() && !s[pos].spec_single() {
        let r = cg_pcre2_syntax::utf::rest(s, pos);
        if cg_pcre2_syntax::utf::char_at(s, pos) {
            if r.len() >= 3 {
                lemma_cw_max(r[0], r[1], r[2]);
            } else if r.len() == 2 {
                lemma_cw_max(r[0], r[1], 0);
            } else {
                lemma_cw_max(r[0], 0, 0);
            }
        } else if <u8 as CodeUnit>::spec_unchecked(s, pos) is Some {
            lemma_cw_max(0, s[pos + 1], s[pos + 2]);
        }
    }
}

/// C1 (members): a [`propc_ok`] class's members are its `PropWide`'s, up
/// to 0x10FFFF.
pub(crate) proof fn lemma_propc_member<U>(p: Program<U>, i: u32)
    requires
        propc_ok(p, i as int),
    ensures
        forall|x: u32|
            x <= 0x10ffff ==> #[trigger] char_ok(p, Inst::Class(i), x) == char_ok(p, propc_of(p, i as int), x),
{
    let c = p.classes@[i as int];
    if propc_none(p, i as int) {
        assert forall|x: u32| x <= 0x10ffff implies #[trigger] char_ok(p, Inst::Class(i), x) == char_ok(
            p,
            propc_of(p, i as int),
            x,
        ) by {
            reveal(super::spec_prop::prop_char);
            cg_pcre2_unicode::props::lemma_has_property_def(x, cg_pcre2_unicode::props::Property::Any);
            if x < 256 {
                assert(c.has_bit(x));
            } else {
                assert(super::verify::in_ranges(c.ranges@, x)) by {
                    assert(c.ranges@[0].0 <= x && x <= c.ranges@[0].1);
                }
            }
        }
    } else {
        let cp = c.props@[0];
        assert forall|x: u32| x <= 0x10ffff implies #[trigger] char_ok(p, Inst::Class(i), x) == char_ok(
            p,
            propc_of(p, i as int),
            x,
        ) by {
            reveal(super::spec_prop::prop_char);
            assert(!super::verify::in_ranges(c.ranges@, x));
            assert(super::verify::in_props(c.props@, x) == super::verify::prop_spec(cp, x)) by {
                if super::verify::prop_spec(cp, x) {
                    assert(super::verify::prop_spec(c.props@[0], x));
                }
            }
            assert(cp == (ClassProp { prop: cp.prop, negated: cp.negated }));
        }
    }
}

/// C2 (utf): in UTF mode a [`propc_ok`] class steps and gives back as its
/// `PropWide`, and both are local (and unit) items: over UTF-8, whose
/// reads are at most 0x10FFFF (D1).
pub(crate) proof fn lemma_propc_utf(prog: Program<u8>, s: Seq<u8>, pos: int, floor: int, i: u32)
    requires
        prog.utf,
        propc_ok(prog, i as int),
    ensures
        local_item(propc_of(prog, i as int)) && local_item(Inst::Class(i)),
        unit_item(propc_of(prog, i as int)) && unit_item(Inst::Class(i)),
        local_item_spec(prog, s, pos, Inst::Class(i)) == local_item_spec(prog, s, pos, propc_of(prog, i as int)),
        give_back_spec(prog, s, Inst::Class(i), pos, floor) == give_back_spec(prog, s, propc_of(prog, i as int), pos, floor),
{
    reveal(propw_local);
    reveal(super::spec_prop::prop_ok);
    lemma_propc_member(prog, i);
    lemma_utf8_char_max(s, pos);
}

/// C3 (run): with `p` in UTF mode, a run of `w`'s `PropWide` over `p`'s
/// [`propc_ok`] class is the run of the class, whatever `w` is.
pub(crate) proof fn lemma_take_propc(p: Program<u8>, w: Program<u8>, s: Seq<u8>, pos: int, want: nat, i: u32)
    requires
        p.utf,
        propc_ok(p, i as int),
    ensures
        take_run(w, s, propc_of(p, i as int), pos, want) == take_run(p, s, Inst::Class(i), pos, want),
    decreases want,
{
    reveal(take_run);
    let pw = propc_of(p, i as int);
    lemma_propw_mode(w, p, s, pos, 0, pw->PropWide_prop, pw->PropWide_negated);
    lemma_propc_utf(p, s, pos, 0, i);
    if want > 0 {
        if let Some(e) = local_item_spec(p, s, pos, Inst::Class(i)) {
            lemma_take_propc(p, w, s, e, (want - 1) as nat, i);
        }
    }
}

/// `w` holds at `k` the `PropWide` over `p`'s [`propc_ok`] class there.
pub(crate) open spec fn propc_at(p: Program<u8>, w: Program<u8>, k: int) -> bool {
    p.insts@[k] matches Inst::Class(i) && propc_ok(p, i as int) && w.insts@[k] == propc_of(p, i as int)
}

// ---- The view's step (BT-propw holds it) ----

/// `w` holds at `k` the `PropWide` over `p`'s `Prop` there, or (BT-propc,
/// #2263) over `p`'s one-property class there ([`propc_at`]): a lone item
/// or a repeat's item, never a lookaround's body.
pub(crate) open spec fn propw_at(p: Program<u8>, w: Program<u8>, k: int) -> bool {
    &&& (p.insts@[k] matches Inst::Prop { prop, negated } && w.insts@[k] == (Inst::PropWide { prop, negated }))
        || propc_at(p, w, k)
    &&& k == 0 || !(p.insts@[k - 1] is LookStart)
}

/// At [`propw_at`], `w`'s `PropWide` is a local item exactly where `p`'s
/// `Prop` (or one-property class, [`propc_at`]) is, and steps as it does
/// in UTF mode, whatever `w.utf` is (so in `btsim::nonutf(w)` too).
pub(crate) proof fn lemma_propw_step(p: Program<u8>, w: Program<u8>, s: Seq<u8>, pos: int, k: int)
    requires
        p.utf,
        0 <= k < p.insts@.len(),
        k < w.insts@.len(),
        propw_at(p, w, k),
    ensures
        local_item(w.insts@[k]) == local_item(p.insts@[k]),
        local_item_spec(w, s, pos, w.insts@[k]) == local_item_spec(p, s, pos, p.insts@[k]),
{
    if let Inst::Class(i) = p.insts@[k] {
        // BT-propc: the class's `PropWide` (C2, L2).
        let pw = propc_of(p, i as int);
        lemma_propc_utf(p, s, pos, 0, i);
        lemma_propw_mode(w, p, s, pos, 0, pw->PropWide_prop, pw->PropWide_negated);
    } else {
        let prop = p.insts@[k]->Prop_prop;
        let negated = p.insts@[k]->Prop_negated;
        lemma_propw_local(prop, negated);
        lemma_propw_mode(w, p, s, pos, 0, prop, negated);
        lemma_propw_utf(p, s, pos, 0, prop, negated);
    }
}

/// A repeat whose item is [`propw_at`] starts and backtracks the same in
/// `w` and `p`, whatever `w`'s mode and other fields are: the repeat's
/// coverage reads only whether its item is local, its quick fail no
/// item that is not `\C`, `.` or a class in UTF mode, and its run and
/// give-back the item's step (L2, L3, L5; for a one-property class C2,
/// C3).
pub(crate) proof fn lemma_rep_propw(
    p: Program<u8>,
    w: Program<u8>,
    s: Seq<u8>,
    pc: int,
    pos: int,
    aux: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
)
    requires
        p.utf,
        0 <= pc,
        pc + 1 < p.insts@.len(),
        w.insts@.len() == p.insts@.len(),
        p.insts@[pc] is RepeatOne,
        w.insts@[pc] == p.insts@[pc],
        propw_at(p, w, pc + 1),
    ensures
        rep_start(w, s, pc, pos, min, max, mode) == rep_start(p, s, pc, pos, min, max, mode),
        rep_back(w, s, pc, pos, aux) == rep_back(p, s, pc, pos, aux),
{
    reveal(rep_local);
    reveal(rep_quick_fail);
    reveal(super::spec::any_unit_spec);
    if let Inst::Class(i) = p.insts@[pc + 1] {
        // BT-propc: the class's `PropWide` (C2, C3, L2).
        let pw = propc_of(p, i as int);
        lemma_propc_utf(p, s, pos, aux, i);
        assert(rep_local(w, pc) == rep_local(p, pc));
        lemma_take_propc(p, w, s, pos, super::spec::rep_want(min, max, mode), i);
        lemma_take_propc(p, w, s, pos, min as nat, i);
        lemma_propw_mode(w, p, s, pos, aux, pw->PropWide_prop, pw->PropWide_negated);
    } else {
        let prop = p.insts@[pc + 1]->Prop_prop;
        let negated = p.insts@[pc + 1]->Prop_negated;
        lemma_propw_local(prop, negated);
        assert(rep_local(w, pc) == rep_local(p, pc));
        lemma_take_propw(p, w, s, pos, super::spec::rep_want(min, max, mode), prop, negated);
        lemma_take_propw(p, w, s, pos, min as nat, prop, negated);
        lemma_propw_mode(w, p, s, pos, aux, prop, negated);
        lemma_propw_utf(p, s, pos, aux, prop, negated);
    }
}

} // verus!
