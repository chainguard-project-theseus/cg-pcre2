//! The compiler's item provenance (verus/theorems/UB1.md, item 3): each
//! item instruction of a program (`vm::spec::local_item`: a character,
//! a caseless pair, a class, `.`, `\C` or a literal run) names the IR
//! node it was emitted for, and consumes only what that node does.
//!
//! - [`item_from`]: the instruction `inst` came from node `n`, per kind.
//!   A `Char` from a `Literal` of that character; a `CharCaseless` from a
//!   caseless literal with one other case (or a caseless repeat's
//!   `Literal`, both cases the character); a `Class` from a `Class` whose
//!   ASCII members are the class's; `.` in dotall mode (`Any`) from `.`,
//!   or from a class or property every ASCII character passes; `\C` from
//!   `\C`; `.` without DOTALL from `.`; a `Literal` run from the node, or
//!   the concatenation, whose literal characters its ASCII units are.
//!   A backreference (`Backref`, `BackrefList`, the two that consume
//!   through `vm::spec::ref_next_c`) from a backreference node.
//! - [`items_from`]: `prov` maps every item instruction and backreference
//!   of `insts` ([`traced`]) to such a node, one [`reached_by`] from the
//!   root (item 4). The compiler keeps one as it emits (its ghost `prov`),
//!   and `compile` ensures one exists for the program it returns.
//! - [`lemma_items_greed`]: auto-possessification changes only a
//!   repeat's greed (`analysis::possess::same_but_greed`), so a map over
//!   the IR after it is one over the IR before it.
//! - [`reached_by`]: node `i` is reached from the IR's root through the
//!   children each node names (`is_child`): it is in every set of nodes
//!   that holds the root and the children of each node in it. The compiler
//!   enters only such nodes: the root, and the children of a node it
//!   entered (a call compiles no body of its own, it jumps to its group's).

#[cfg(verus_keep_ghost)]
use crate::analysis::possess::same_but_greed;
#[cfg(verus_keep_ghost)]
use crate::vm::spec::local_item;
#[cfg(verus_keep_ghost)]
use crate::vm::verify::class_member;
#[cfg(verus_keep_ghost)]
use crate::vm::{Class, Inst};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::{Ir, NodeId, NodeKind, is_child};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::units::CodeUnit;
use vstd::prelude::*;

verus! {

/// The set `s` holds the root of `ir` and every child of each node in it.
pub(crate) open spec fn reach_closed(ir: &Ir, s: ISet<int>) -> bool {
    &&& s.contains(ir.root.spec_index() as int)
    &&& forall|p: int, c: NodeId|
        #![trigger s.contains(p), is_child(&ir.nodes@[p].kind, c)]
        0 <= p < ir.nodes@.len() && s.contains(p) && is_child(&ir.nodes@[p].kind, c) ==> s.contains(c.spec_index() as int)
}

/// Node `i` of `ir` is reached from the root through the children each
/// node names: it is in every [`reach_closed`] set. Read through
/// [`lemma_reached_root`], [`lemma_reached_child`] and
/// [`lemma_reached_in`].
pub(crate) closed spec fn reached_by(ir: &Ir, i: int) -> bool {
    forall|s: ISet<int>| #[trigger] reach_closed(ir, s) ==> s.contains(i)
}

/// The root is reached.
pub(crate) proof fn lemma_reached_root(ir: &Ir)
    ensures
        reached_by(ir, ir.root.spec_index() as int),
{
}

/// A child of a reached node is reached.
pub(crate) proof fn lemma_reached_child(ir: &Ir, p: int, c: NodeId)
    requires
        reached_by(ir, p),
        0 <= p < ir.nodes@.len(),
        is_child(&ir.nodes@[p].kind, c),
    ensures
        reached_by(ir, c.spec_index() as int),
{
    assert forall|s: ISet<int>| #[trigger] reach_closed(ir, s) implies s.contains(c.spec_index() as int) by {
        assert(s.contains(p));
    }
}

/// A reached node is in every [`reach_closed`] set.
pub(crate) proof fn lemma_reached_in(ir: &Ir, s: ISet<int>, i: int)
    requires
        reached_by(ir, i),
        reach_closed(ir, s),
    ensures
        s.contains(i),
{
}

/// Node `m` of `ir` is node `n`, or one of `n`'s items when `n` is a
/// concatenation (a literal run's characters).
pub(crate) open spec fn node_in(ir: &Ir, n: int, m: int) -> bool {
    ||| m == n
    ||| (ir.nodes@[n].kind matches NodeKind::Concat(items) && exists|k: int|
        0 <= k < items@.len() && #[trigger] items@[k].spec_index() == m)
}

/// Some literal node in `n` ([`node_in`]) is the character `c`.
pub(crate) open spec fn lit_in(ir: &Ir, n: int, c: u32) -> bool {
    exists|m: int| 0 <= m < ir.nodes@.len() && #[trigger] node_in(ir, n, m) && ir.nodes@[m].kind == NodeKind::Literal(c)
}

/// The item instruction `inst`, over a program with classes `classes`,
/// literal runs `literals` and caseless sets `sets`, was emitted for node `n` of `ir`, and
/// consumes only what that node does (module documentation). `NotChar`
/// and `NotCharCaseless` are never emitted.
pub(crate) open spec fn item_from<U: CodeUnit>(
    ir: &Ir,
    classes: Seq<Class>,
    literals: Seq<Vec<U>>,
    sets: Seq<Vec<u32>>,
    n: int,
    inst: Inst,
) -> bool {
    &&& 0 <= n < ir.nodes@.len()
    &&& match inst {
        Inst::Char(c) => ir.nodes@[n].kind == NodeKind::Literal(c),
        Inst::CharCaseless(a, b) => match ir.nodes@[n].kind {
            NodeKind::Literal(c) => a == c && b == c,
            NodeKind::CaselessLiteral(cl) => cl.others@.len() > 0 && a == cl.c && b == cl.others@[0],
            _ => false,
        },
        Inst::Class(i) => i < classes.len() && match ir.nodes@[n].kind {
            NodeKind::Class(s) => forall|x: u32| x < 0x80 ==> #[trigger] class_member(classes[i as int], x) == s.spec_contains(x),
            _ => false,
        },
        Inst::Any => match ir.nodes@[n].kind {
            NodeKind::AnyChar => true,
            NodeKind::Class(s) => forall|x: u32| x < 0x80 ==> #[trigger] s.spec_contains(x),
            NodeKind::Property(p) => forall|x: u32| x < 0x80 ==> #[trigger] p.spec_holds(x),
            _ => false,
        },
        Inst::AnyUnit => ir.nodes@[n].kind is AnyCodeUnit,
        Inst::AnyNotNewline => ir.nodes@[n].kind is AnyNotNewline,
        Inst::Literal(i) => i < literals.len() && forall|j: int|
            0 <= j < literals[i as int]@.len() && #[trigger] literals[i as int]@[j].spec_value() < 0x80 ==> lit_in(
                ir,
                n,
                literals[i as int]@[j].spec_value(),
            ),
        Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefCaseless { .. } => ir.nodes@[n].kind is Backref,
        // VS-prop: a property, a local item since #1791.
        Inst::Prop { prop, negated } => match ir.nodes@[n].kind {
            NodeKind::Property(p) => crate::vm::spec_prop::prop_from(prop, negated, p),
            _ => false,
        },
        // VS-cset: a caseless set, a local item since #1825.
        Inst::CaselessSet(i) => i < sets.len() && (ir.nodes@[n].kind is Literal || ir.nodes@[n].kind is CaselessLiteral)
            && crate::vm::spec_cset::cset_from(sets[i as int]@, ir.nodes@[n].kind),
        _ => false,
    }
}

/// The instructions [`items_from`] names a node for: an item, or a
/// backreference that consumes (`vm::spec::ref_next_c`).
pub(crate) open spec fn traced(inst: Inst) -> bool {
    ||| local_item(inst)
    ||| inst is Backref
    ||| inst is BackrefList
    ||| inst is BackrefCaseless
}

/// A control instruction is no [`traced`] item (VS-prop, #1791): for the
/// emitters that hide `local_item`.
pub(crate) proof fn lemma_ctl_untraced(inst: Inst)
    requires
        inst is Split || inst is Jump || inst is Verb,
    ensures
        !traced(inst),
{
}

/// `prov` names, for every item instruction and backreference of `insts`
/// ([`traced`]), the node of `ir` it came from ([`item_from`]), a node
/// [`reached_by`] from the root. Outside this module it is read through
/// [`lemma_items_at`].
pub closed spec fn items_from<U: CodeUnit>(
    ir: &Ir,
    classes: Seq<Class>,
    literals: Seq<Vec<U>>,
    sets: Seq<Vec<u32>>,
    insts: Seq<Inst>,
    prov: Seq<int>,
) -> bool {
    &&& prov.len() == insts.len()
    &&& forall|pc: int|
        0 <= pc < insts.len() && #[trigger] traced(insts[pc]) ==> item_from(ir, classes, literals, sets, prov[pc], insts[pc])
            && reached_by(ir, prov[pc])
}

/// What [`items_from`] says.
pub(crate) proof fn lemma_items_at<U: CodeUnit>(
    ir: &Ir,
    classes: Seq<Class>,
    literals: Seq<Vec<U>>,
    sets: Seq<Vec<u32>>,
    insts: Seq<Inst>,
    prov: Seq<int>,
)
    requires
        items_from(ir, classes, literals, sets, insts, prov),
    ensures
        prov.len() == insts.len(),
        forall|pc: int|
            0 <= pc < insts.len() && #[trigger] traced(insts[pc]) ==> item_from(ir, classes, literals, sets, prov[pc], insts[pc])
                && reached_by(ir, prov[pc]),
{
}

/// No instruction, no provenance.
pub(crate) proof fn lemma_items_empty<U: CodeUnit>(ir: &Ir, classes: Seq<Class>, literals: Seq<Vec<U>>, sets: Seq<Vec<u32>>)
    ensures
        items_from(ir, classes, literals, sets, Seq::empty(), Seq::empty()),
{
}

/// Appending an instruction that is no item, or one from a reached node
/// `n`, with `n` as its entry.
pub(crate) proof fn lemma_items_push<U: CodeUnit>(
    ir: &Ir,
    classes: Seq<Class>,
    literals: Seq<Vec<U>>,
    sets: Seq<Vec<u32>>,
    insts: Seq<Inst>,
    prov: Seq<int>,
    inst: Inst,
    n: int,
)
    requires
        items_from(ir, classes, literals, sets, insts, prov),
        traced(inst) ==> item_from(ir, classes, literals, sets, n, inst) && reached_by(ir, n),
    ensures
        items_from(ir, classes, literals, sets, insts.push(inst), prov.push(n)),
{
    let i2 = insts.push(inst);
    let p2 = prov.push(n);
    assert forall|pc: int| 0 <= pc < i2.len() && #[trigger] traced(i2[pc]) implies item_from(ir, classes, literals, sets, p2[pc], i2[pc])
        && reached_by(ir, p2[pc]) by {
        if pc < insts.len() {
            assert(i2[pc] == insts[pc] && p2[pc] == prov[pc]);
        }
    }
}

/// Replacing an instruction that is no item by another that is none.
pub(crate) proof fn lemma_items_update<U: CodeUnit>(
    ir: &Ir,
    classes: Seq<Class>,
    literals: Seq<Vec<U>>,
    sets: Seq<Vec<u32>>,
    insts: Seq<Inst>,
    prov: Seq<int>,
    at: int,
    inst: Inst,
)
    requires
        items_from(ir, classes, literals, sets, insts, prov),
        0 <= at < insts.len(),
        !traced(insts[at]),
        !traced(inst),
    ensures
        items_from(ir, classes, literals, sets, insts.update(at, inst), prov),
{
    let i2 = insts.update(at, inst);
    assert forall|pc: int| 0 <= pc < i2.len() && #[trigger] traced(i2[pc]) implies item_from(ir, classes, literals, sets, prov[pc], i2[pc])
        && reached_by(ir, prov[pc]) by {
        assert(i2[pc] == insts[pc]);
    }
}

/// [`item_from`] holds as the class, literal and set tables grow.
pub(crate) proof fn lemma_item_grows<U: CodeUnit>(
    ir: &Ir,
    classes: Seq<Class>,
    literals: Seq<Vec<U>>,
    sets: Seq<Vec<u32>>,
    classes2: Seq<Class>,
    literals2: Seq<Vec<U>>,
    sets2: Seq<Vec<u32>>,
    n: int,
    inst: Inst,
)
    requires
        item_from(ir, classes, literals, sets, n, inst),
        classes.len() <= classes2.len(),
        forall|i: int| 0 <= i < classes.len() ==> #[trigger] classes2[i] == classes[i],
        literals.len() <= literals2.len(),
        forall|i: int| 0 <= i < literals.len() ==> #[trigger] literals2[i] == literals[i],
        sets.len() <= sets2.len(),
        forall|i: int| 0 <= i < sets.len() ==> #[trigger] sets2[i] == sets[i],
    ensures
        item_from(ir, classes2, literals2, sets2, n, inst),
{
    match inst {
        Inst::Class(i) => {
            assert(classes2[i as int] == classes[i as int]);
        },
        Inst::Literal(i) => {
            assert(literals2[i as int] == literals[i as int]);
        },
        Inst::CaselessSet(i) => {
            assert(sets2[i as int] == sets[i as int]);
        },
        _ => {},
    }
}

/// [`items_from`] holds as the class, literal and set tables grow.
pub(crate) proof fn lemma_items_grows<U: CodeUnit>(
    ir: &Ir,
    classes: Seq<Class>,
    literals: Seq<Vec<U>>,
    sets: Seq<Vec<u32>>,
    classes2: Seq<Class>,
    literals2: Seq<Vec<U>>,
    sets2: Seq<Vec<u32>>,
    insts: Seq<Inst>,
    prov: Seq<int>,
)
    requires
        items_from(ir, classes, literals, sets, insts, prov),
        classes.len() <= classes2.len(),
        forall|i: int| 0 <= i < classes.len() ==> #[trigger] classes2[i] == classes[i],
        literals.len() <= literals2.len(),
        forall|i: int| 0 <= i < literals.len() ==> #[trigger] literals2[i] == literals[i],
        sets.len() <= sets2.len(),
        forall|i: int| 0 <= i < sets.len() ==> #[trigger] sets2[i] == sets[i],
    ensures
        items_from(ir, classes2, literals2, sets2, insts, prov),
{
    assert forall|pc: int| 0 <= pc < insts.len() && #[trigger] traced(insts[pc]) implies item_from(ir, classes2, literals2, sets2, prov[pc], insts[pc])
        && reached_by(ir, prov[pc]) by {
        lemma_item_grows(ir, classes, literals, sets, classes2, literals2, sets2, prov[pc], insts[pc]);
    }
}

/// A table pushed onto: what [`lemma_items_grows`] asks of it.
pub(crate) proof fn lemma_push_keeps<T>(a: Seq<T>, x: T)
    ensures
        a.len() <= a.push(x).len(),
        forall|i: int| 0 <= i < a.len() ==> #[trigger] a.push(x)[i] == a[i],
{
}

/// A node `b` reaches is one `a` reaches, where the two differ only in
/// repeats' greed: each node names the same children in both.
pub(crate) proof fn lemma_reached_greed(a: &Ir, b: &Ir, i: int)
    requires
        same_but_greed(a, b),
        reached_by(b, i),
    ensures
        reached_by(a, i),
{
    assert forall|s: ISet<int>| #[trigger] reach_closed(a, s) implies s.contains(i) by {
        assert forall|p: int, c: NodeId|
            0 <= p < b.nodes@.len() && #[trigger] s.contains(p) && #[trigger] is_child(&b.nodes@[p].kind, c) implies s.contains(
            c.spec_index() as int,
        ) by {
            if a.nodes@[p].kind is Repeat {
                assert(b.nodes@[p].kind->Repeat_0.child == a.nodes@[p].kind->Repeat_0.child);
            } else {
                assert(b.nodes@[p] == a.nodes@[p]);
            }
            assert(is_child(&a.nodes@[p].kind, c));
        }
        assert(reach_closed(b, s));
    }
}

/// [`item_from`] over `b` is [`item_from`] over `a`, where the two differ
/// only in repeats' greed: no instruction comes from a repeat node, and a
/// literal run's characters are literal nodes, never repeats.
proof fn lemma_item_greed<U: CodeUnit>(a: &Ir, b: &Ir, classes: Seq<Class>, literals: Seq<Vec<U>>, sets: Seq<Vec<u32>>, n: int, inst: Inst)
    requires
        same_but_greed(a, b),
        item_from(b, classes, literals, sets, n, inst),
    ensures
        item_from(a, classes, literals, sets, n, inst),
{
    if !(inst is Literal) {
        assert(b.nodes@[n] == a.nodes@[n]);
    } else {
        let i = inst->Literal_0;
        assert forall|j: int|
            0 <= j < literals[i as int]@.len() && #[trigger] literals[i as int]@[j].spec_value() < 0x80 implies lit_in(
            a,
            n,
            literals[i as int]@[j].spec_value(),
        ) by {
            let c = literals[i as int]@[j].spec_value();
            assert(lit_in(b, n, c));
            let m = choose|m: int| 0 <= m < b.nodes@.len() && #[trigger] node_in(b, n, m) && b.nodes@[m].kind == NodeKind::Literal(c);
            assert(a.nodes@[m] == b.nodes@[m]);
            if m != n {
                assert(a.nodes@[n] == b.nodes@[n]);
                let items = b.nodes@[n].kind->Concat_0;
                let k = choose|k: int| 0 <= k < items@.len() && #[trigger] items@[k].spec_index() == m;
                assert(node_in(a, n, m));
            }
            assert(node_in(a, n, m));
        }
    }
}

/// UB1 item 5: a provenance map over the IR after auto-possessification
/// (`b`, the one `compile` compiles) is one over the IR before it (`a`,
/// the one the linear engine's check lowered), which differs only in
/// repeats' greed (`analysis::possess::same_but_greed`).
pub(crate) proof fn lemma_items_greed<U: CodeUnit>(
    a: &Ir,
    b: &Ir,
    classes: Seq<Class>,
    literals: Seq<Vec<U>>,
    sets: Seq<Vec<u32>>,
    insts: Seq<Inst>,
    prov: Seq<int>,
)
    requires
        same_but_greed(a, b),
        items_from(b, classes, literals, sets, insts, prov),
    ensures
        items_from(a, classes, literals, sets, insts, prov),
{
    assert forall|pc: int| 0 <= pc < insts.len() && #[trigger] traced(insts[pc]) implies item_from(a, classes, literals, sets, prov[pc], insts[pc])
        && reached_by(a, prov[pc]) by {
        lemma_item_greed(a, b, classes, literals, sets, prov[pc], insts[pc]);
        lemma_reached_greed(a, b, prov[pc]);
    }
}

} // verus!
