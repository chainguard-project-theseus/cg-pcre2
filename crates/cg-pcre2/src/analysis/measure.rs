//! Termination measures for the passes that walk the IR with explicit
//! stacks (verus/theorems/AW4.md: the DFA compiler's; CS2: the linear
//! engine's possessive check).
//!
//! In a well-formed arena ([`Ir::wf`]) every child has a smaller index than
//! its node. A node of index `k` weighs `B^k`, where `B` is above every
//! node's fan-out ([`base`]), so the children that replace a node on a
//! stack weigh less together than the node did: the sum of the weights on
//! a stack ([`weights`]) falls with every node expanded.
//!
//! Everything here is ghost code but [`ids_len`], an empty exec function:
//! ordinary builds see only that.

use cg_pcre2_syntax::ir::NodeId;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::{Ir, Node, NodeKind};
use vstd::prelude::*;

verus! {

/// `b` to the power `e`.
pub(crate) open spec fn pw(b: nat, e: nat) -> nat
    decreases e,
{
    if e == 0 {
        1
    } else {
        b * pw(b, (e - 1) as nat)
    }
}

/// Powers of a base of at least 1 grow with the exponent.
pub(crate) proof fn lemma_pw_mono(b: nat, e1: nat, e2: nat)
    requires
        b >= 1,
        e1 <= e2,
    ensures
        pw(b, e1) <= pw(b, e2),
    decreases e2,
{
    if e2 > e1 {
        lemma_pw_mono(b, e1, (e2 - 1) as nat);
        assert(pw(b, e2) == b * pw(b, (e2 - 1) as nat));
        assert(b * pw(b, (e2 - 1) as nat) >= pw(b, (e2 - 1) as nat)) by (nonlinear_arith)
            requires
                b >= 1,
        ;
    }
}

/// The number of children a sequence or an alternation names.
pub(crate) open spec fn items_of(kind: &NodeKind) -> nat {
    match kind {
        NodeKind::Concat(items) => items@.len(),
        NodeKind::Alternation(items) => items@.len(),
        _ => 0,
    }
}

/// The largest [`items_of`] among the first `k` nodes.
pub(crate) open spec fn fan(nodes: Seq<Node>, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        let f = fan(nodes, k - 1);
        let m = items_of(&nodes[k - 1].kind);
        if m > f {
            m
        } else {
            f
        }
    }
}

pub(crate) proof fn lemma_fan(nodes: Seq<Node>, k: int, j: int)
    requires
        0 <= j < k,
    ensures
        items_of(&nodes[j].kind) <= fan(nodes, k),
    decreases k,
{
    if j < k - 1 {
        lemma_fan(nodes, k - 1, j);
    }
}

/// The weight base: above every node's fan-out, and at least 2.
pub(crate) open spec fn base(ir: &Ir) -> nat {
    fan(ir.nodes@, ir.nodes@.len() as int) + 2
}

/// A node's weight: `base^index`, an id past the arena weighing as the
/// arena's length.
pub(crate) open spec fn weight(ir: &Ir, id: NodeId) -> nat {
    let n = ir.nodes@.len();
    let i = id.spec_index();
    pw(base(ir), if 0 <= i < n { i as nat } else { n })
}

/// The weights of a stack of nodes.
pub(crate) open spec fn weights(ir: &Ir, s: Seq<NodeId>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        weights(ir, s.drop_last()) + weight(ir, s.last())
    }
}

/// A node below `k` weighs at most `base^(k - 1)`.
pub(crate) proof fn lemma_weight_below(ir: &Ir, id: NodeId, k: int)
    requires
        0 <= id.spec_index() < k <= ir.nodes@.len(),
    ensures
        weight(ir, id) <= pw(base(ir), (k - 1) as nat),
{
    lemma_pw_mono(base(ir), id.spec_index() as nat, (k - 1) as nat);
}

/// The children of node `k` weigh less together than `k`: there are at
/// most `base - 2` of them, each at most `base^(k - 1)`.
pub(crate) proof fn lemma_children_lighter(ir: &Ir, k: int, total: nat)
    requires
        0 < k < ir.nodes@.len(),
        total <= items_of(&ir.nodes@[k].kind) * pw(base(ir), (k - 1) as nat),
    ensures
        total < pw(base(ir), k as nat),
{
    lemma_fan(ir.nodes@, ir.nodes@.len() as int, k);
    let b = base(ir);
    let p = pw(b, (k - 1) as nat);
    assert(pw(b, k as nat) == b * p);
    assert(p >= 1) by {
        lemma_pw_mono(b, 0, (k - 1) as nat);
    }
    assert(items_of(&ir.nodes@[k].kind) * p < b * p) by (nonlinear_arith)
        requires
            items_of(&ir.nodes@[k].kind) < b,
            p >= 1,
    ;
}

/// The weights of a sequence of nodes.
pub(crate) open spec fn wsum(ir: &Ir, s: Seq<NodeId>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        weight(ir, s[0]) + wsum(ir, s.subrange(1, s.len() as int))
    }
}

/// Nodes below `k` weigh at most `base^(k - 1)` each.
pub(crate) proof fn lemma_wsum_below(ir: &Ir, s: Seq<NodeId>, k: int)
    requires
        0 < k <= ir.nodes@.len(),
        forall|j: int| 0 <= j < s.len() ==> (#[trigger] s[j]).spec_index() < k,
    ensures
        wsum(ir, s) <= s.len() * pw(base(ir), (k - 1) as nat),
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.subrange(1, s.len() as int);
        assert forall|j: int| 0 <= j < t.len() implies (#[trigger] t[j]).spec_index() < k by {
            assert(t[j] == s[j + 1]);
        }
        lemma_wsum_below(ir, t, k);
        lemma_weight_below(ir, s[0], k);
        assert(s.len() * pw(base(ir), (k - 1) as nat) == pw(base(ir), (k - 1) as nat) + t.len() * pw(
            base(ir),
            (k - 1) as nat,
        )) by (nonlinear_arith)
            requires
                s.len() == t.len() + 1,
        ;
    }
}

/// Every node weighs at least one.
pub(crate) proof fn lemma_weight_pos(ir: &Ir, id: NodeId)
    ensures
        weight(ir, id) >= 1,
{
    let n = ir.nodes@.len();
    let i = id.spec_index();
    lemma_pw_mono(base(ir), 0, if 0 <= i < n { i as nat } else { n });
}

/// A node below another weighs less.
pub(crate) proof fn lemma_weight_lt(ir: &Ir, a: NodeId, b: NodeId)
    requires
        a.spec_index() < b.spec_index() < ir.nodes@.len(),
    ensures
        weight(ir, a) < weight(ir, b),
{
    let bb = base(ir);
    let k = b.spec_index();
    lemma_pw_mono(bb, a.spec_index(), (k - 1) as nat);
    lemma_pw_mono(bb, 0, (k - 1) as nat);
    assert(pw(bb, k) == bb * pw(bb, (k - 1) as nat));
    assert(bb * pw(bb, (k - 1) as nat) > pw(bb, (k - 1) as nat)) by (nonlinear_arith)
        requires
            bb >= 2,
            pw(bb, (k - 1) as nat) >= 1,
    ;
}

/// A weight base with `extra` more room: above every node's fan-out plus
/// `extra`, for walks that also push the children outside sequences and
/// alternations (a conditional has up to four: `extra` 3).
pub(crate) open spec fn base_with(ir: &Ir, extra: nat) -> nat {
    fan(ir.nodes@, ir.nodes@.len() as int) + 2 + extra
}

/// A node's weight under [`base_with`]: `base_with^index`, an id past the
/// arena weighing as the arena's length.
pub(crate) open spec fn weight_with(ir: &Ir, extra: nat, id: NodeId) -> nat {
    let n = ir.nodes@.len();
    let i = id.spec_index();
    pw(base_with(ir, extra), if 0 <= i < n { i as nat } else { n })
}

/// The weights of a stack of nodes under [`base_with`].
pub(crate) open spec fn weights_with(ir: &Ir, extra: nat, s: Seq<NodeId>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        weights_with(ir, extra, s.drop_last()) + weight_with(ir, extra, s.last())
    }
}

/// Pushing a node adds its weight.
pub(crate) proof fn lemma_weights_with_push(ir: &Ir, extra: nat, s: Seq<NodeId>, x: NodeId)
    ensures
        weights_with(ir, extra, s.push(x)) == weights_with(ir, extra, s) + weight_with(ir, extra, x),
{
    assert(s.push(x).drop_last() =~= s);
}

/// A node below `k` weighs at most `base_with^(k - 1)`.
pub(crate) proof fn lemma_weight_with_below(ir: &Ir, extra: nat, id: NodeId, k: int)
    requires
        0 <= id.spec_index() < k <= ir.nodes@.len(),
    ensures
        weight_with(ir, extra, id) <= pw(base_with(ir, extra), (k - 1) as nat),
{
    lemma_pw_mono(base_with(ir, extra), id.spec_index() as nat, (k - 1) as nat);
}

/// Every node weighs at least one under [`base_with`].
pub(crate) proof fn lemma_weight_with_pos(ir: &Ir, extra: nat, id: NodeId)
    ensures
        weight_with(ir, extra, id) >= 1,
{
    let n = ir.nodes@.len();
    let i = id.spec_index();
    lemma_pw_mono(base_with(ir, extra), 0, if 0 <= i < n { i as nat } else { n });
}

/// Up to `items_of + extra + 1` children of node `k`, each at most
/// `base_with^(k - 1)`, weigh less together than `k`.
pub(crate) proof fn lemma_children_with_lighter(ir: &Ir, extra: nat, k: int, count: nat, total: nat)
    requires
        0 <= k < ir.nodes@.len(),
        count <= items_of(&ir.nodes@[k].kind) + extra + 1,
        k == 0 ==> count == 0,
        total <= count * pw(base_with(ir, extra), (k - 1) as nat),
    ensures
        total < pw(base_with(ir, extra), k as nat),
{
    lemma_fan(ir.nodes@, ir.nodes@.len() as int, k);
    let b = base_with(ir, extra);
    if k == 0 {
        assert(total == 0) by (nonlinear_arith)
            requires
                count == 0,
                total <= count * pw(b, (k - 1) as nat),
        ;
    } else {
        let p = pw(b, (k - 1) as nat);
        assert(pw(b, k as nat) == b * p);
        lemma_pw_mono(b, 0, (k - 1) as nat);
        assert(count * p < b * p) by (nonlinear_arith)
            requires
                count < b,
                p >= 1,
        ;
    }
}

} // verus!

verus! {

/// A `&[NodeId]` is at most `isize::MAX` bytes (the reference rules, as
/// `slice::from_raw_parts` states them), which vstd's
/// `layout_for_val_is_valid` and `layout_of_slices` state, and an id is at
/// least a byte ([`NodeId::lemma_bytes`]), so it has at most `isize::MAX`
/// items (cg-pcre2-syntax's lookbehind check states the same fact for a
/// `Vec`, and verus/TODO.md's one home for the IR walk's measure would hold
/// both). No code: the vstd call is an empty `inline(always)` function.
// `s` is read only by the ghost argument, which ordinary builds erase.
#[allow(unused_variables)]
#[inline(always)]
pub(crate) fn ids_len(s: &[NodeId])
    ensures
        s@.len() <= isize::MAX,
{
    vstd::layout::layout_for_val_is_valid::<[NodeId]>(Tracked(s));
    proof {
        broadcast use vstd::layout::layout_of_slices;

        NodeId::lemma_bytes();
        let n = s@.len();
        let z = vstd::layout::size_of::<NodeId>();
        assert(n <= n * z) by (nonlinear_arith)
            requires
                z >= 1,
        ;
    }
}

} // verus!
