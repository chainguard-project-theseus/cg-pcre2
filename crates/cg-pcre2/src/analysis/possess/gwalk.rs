//! Auto-possessification of a pattern of alternatives and groups
//! ([`cg_pcre2_syntax::subset::ir_is_cgseq`], capturing groups too), a stage
//! proof the grouped direct emit's statement composes
//! (verus/theorems/DE1.md, items 11, 12 and 22): the
//! tree such an IR is, where each node's elements sit among the
//! pattern's ([`spos`]), and the walk of a repeat read over the elements
//! ([`gwalk`]).

#![cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]

#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(verus_keep_ghost)]
use crate::compile::gseq::{
    at, cskip, gbars, gchosen_at, gcl, gclose, gnext, gopt, gposs, gpossessed, gwalk, lemma_at_one,
    lemma_at_split, lemma_cskip_arest, lemma_cskip_tree, lemma_nrep_cat, nskip, tdepth, wrap,
};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::subset::{
    GTok, apart, carest, cigt, cigts, cigw, cigws, igch, igmid, igopt_at, inode_tok, ir_anc,
    ir_gitem, lemma_cigts_hi, tok_of,
};
use vstd::prelude::*;

verus! {

// ---- The tree ----

/// A node of kind `kind` is a group, capturing or not.
pub(super) open spec fn grp(kind: &NodeKind) -> bool {
    kind is Group || kind is Capture
}

/// Node `y` is a child of node `p` ([`kids`]).
pub(super) open spec fn kid(nodes: Seq<Node>, p: int, y: int) -> bool {
    &&& 0 <= p < nodes.len()
    &&& exists|j: int| 0 <= j < kids(&nodes[p].kind).len() && #[trigger] kids(&nodes[p].kind)[j].spec_index() == y
}

/// The node a child belongs to.
pub(super) open spec fn gpar(nodes: Seq<Node>, y: int) -> int {
    choose|p: int| kid(nodes, p, y)
}

/// Which of `p`'s children `y` is.
pub(super) open spec fn kix(nodes: Seq<Node>, p: int, y: int) -> int {
    choose|j: int| 0 <= j < kids(&nodes[p].kind).len() && #[trigger] kids(&nodes[p].kind)[j].spec_index() == y
}

/// Node `e`'s subtree starts at `lo` or later ([`cigw`], read as a body).
pub(super) open spec fn sub_at(nodes: Seq<Node>, e: int, lo: int) -> bool {
    exists|l: int| lo <= l <= e && #[trigger] cigw(nodes, e, l, 2)
}

/// The class a child of a node of kind `kind` is read as: a sequence's
/// pieces and a repeat's item 0, an alternation's alternatives 1, a
/// group's body 2.
pub(super) open spec fn kcls(kind: &NodeKind) -> int {
    match kind {
        NodeKind::Alternation(_) => 1,
        NodeKind::Group(_) | NodeKind::Capture { .. } => 2,
        _ => 0,
    }
}

/// The nodes `ids`, from `lo`, are in increasing order, below `hi`.
pub(super) open spec fn rising(ids: Seq<NodeId>, lo: int, hi: int) -> bool {
    &&& forall|j: int| 0 <= j < ids.len() ==> lo <= (#[trigger] ids[j]).spec_index() < hi
    &&& forall|a: int, b: int| 0 <= a < b < ids.len() ==> (#[trigger] ids[a]).spec_index() < (#[trigger] ids[b]).spec_index()
}

/// A chain of subtrees ([`cigws`]) is [`rising`] from `lo` to `hi`.
pub(super) proof fn lemma_chain_rising(nodes: Seq<Node>, ids: Seq<NodeId>, lo: int, hi: int, c: int)
    requires
        cigws(nodes, ids, lo, hi, c),
    ensures
        rising(ids, lo, hi),
        lo <= hi,
    decreases ids.len(),
{
    if ids.len() > 0 {
        let d = ids.drop_last();
        let s = igmid(d, lo);
        lemma_chain_rising(nodes, d, lo, s, c);
        assert forall|j: int| 0 <= j < ids.len() implies lo <= (#[trigger] ids[j]).spec_index() < hi by {
            if j < d.len() {
                assert(ids[j] == d[j]);
            }
        }
        assert forall|a: int, b: int| 0 <= a < b < ids.len() implies (#[trigger] ids[a]).spec_index() < (#[trigger] ids[b]).spec_index() by {
            assert(ids[a] == d[a]);
            if b < d.len() {
                assert(ids[b] == d[b]);
            }
        }
    }
}

/// A subtree's node's children are its own nodes, each read at its
/// class ([`kcls`]) from its first node on, in increasing order.
pub(super) proof fn lemma_kids_in(nodes: Seq<Node>, p: int, l: int, c: int)
    requires
        cigw(nodes, p, l, c),
    ensures
        rising(kids(&nodes[p].kind), l, p),
        forall|j: int| 0 <= j < kids(&nodes[p].kind).len() ==> sub_kid(nodes, p, j, l),
        0 <= l <= p < nodes.len(),
    decreases c,
{
    lemma_igw_body(nodes, p, l, c);
    match nodes[p].kind {
        NodeKind::Alternation(bs) => lemma_kids_chain(nodes, p, bs@, l, 1),
        NodeKind::Concat(items) => lemma_kids_chain(nodes, p, items@, l, 0),
        NodeKind::Group(_) | NodeKind::Capture { .. } => {
            if c >= 1 {
                lemma_kids_in(nodes, p, l, c - 1);
            } else {
                assert(kids(&nodes[p].kind)[0].spec_index() == igch(nodes[p].kind));
                lemma_sub_kid(nodes, p, 0, l, l);
            }
        },
        NodeKind::Repeat(r) => {
            if c >= 1 {
                lemma_kids_in(nodes, p, l, c - 1);
            } else {
                assert(kids(&nodes[p].kind)[0] == r.child);
                assert(cigw(nodes, p - 1, l, 0)) by {
                    reveal_with_fuel(cigw, 2);
                }
                lemma_sub_kid(nodes, p, 0, l, l);
            }
        },
        _ => {
            if c >= 1 {
                lemma_kids_in(nodes, p, l, c - 1);
            }
        },
    }
}

/// [`lemma_kids_in`] for a node whose children are a chain.
proof fn lemma_kids_chain(nodes: Seq<Node>, p: int, ids: Seq<NodeId>, l: int, cc: int)
    requires
        0 <= p < nodes.len(),
        kids(&nodes[p].kind) == ids,
        kcls(&nodes[p].kind) == cc,
        cigws(nodes, ids, l, p, cc),
        0 <= l,
    ensures
        rising(kids(&nodes[p].kind), l, p),
        forall|j: int| 0 <= j < kids(&nodes[p].kind).len() ==> sub_kid(nodes, p, j, l),
        l <= p,
{
    lemma_chain_rising(nodes, ids, l, p, cc);
    cg_pcre2_syntax::subset::lemma_cigws_each(nodes, ids, l, p, cc);
    assert forall|j: int| 0 <= j < ids.len() implies sub_kid(nodes, p, j, l) by {
        let s = igmid(ids.subrange(0, j), l);
        assert(cigw(nodes, ids[j].spec_index() as int, s, cc));
        lemma_mid_ge(nodes, ids, l, p, cc, j);
        lemma_sub_kid(nodes, p, j, l, s);
    }
}

/// [`sub_kid`] from its witness.
proof fn lemma_sub_kid(nodes: Seq<Node>, p: int, j: int, l: int, s: int)
    requires
        0 <= p < nodes.len(),
        0 <= j < kids(&nodes[p].kind).len(),
        l <= s,
        cigw(nodes, kids(&nodes[p].kind)[j].spec_index() as int, s, kcls(&nodes[p].kind)),
    ensures
        sub_kid(nodes, p, j, l),
{
    let y = kids(&nodes[p].kind)[j].spec_index() as int;
    assert(s <= y);
}

/// Child `j` of `p` is a subtree read at its class from `l` or later.
pub(super) open spec fn sub_kid(nodes: Seq<Node>, p: int, j: int, l: int) -> bool {
    let y = kids(&nodes[p].kind)[j].spec_index() as int;
    exists|s: int| l <= s <= y && #[trigger] cigw(nodes, y, s, kcls(&nodes[p].kind))
}

/// The start of subtree `j` of a chain is at or after the chain's.
proof fn lemma_mid_ge(nodes: Seq<Node>, ids: Seq<NodeId>, lo: int, hi: int, c: int, j: int)
    requires
        cigws(nodes, ids, lo, hi, c),
        0 <= j < ids.len(),
    ensures
        lo <= igmid(ids.subrange(0, j), lo),
{
    lemma_chain_rising(nodes, ids, lo, hi, c);
    if j > 0 {
        assert(ids.subrange(0, j).last() == ids[j - 1]);
    }
}

/// A subtree read at any class it is one of is one read as a body.
pub(super) proof fn lemma_igw_body(nodes: Seq<Node>, k: int, lo: int, c: int)
    requires
        cigw(nodes, k, lo, c),
    ensures
        cigw(nodes, k, lo, 2),
        c == 0 ==> !(nodes[k].kind is Concat) && !(nodes[k].kind is Alternation),
        c <= 1 ==> !(nodes[k].kind is Alternation),
    decreases c,
{
    reveal_with_fuel(cigw, 3);
}

/// What the tree of subtree `k` (class `c`, nodes `lo` to `k`) says of
/// its nodes: each is a subtree from `lo` on ([`sub_at`]), each but `k` a
/// child of a later node of it, and no node a child of two of its nodes.
pub(super) open spec fn tree_facts(nodes: Seq<Node>, lo: int, k: int) -> bool {
    &&& forall|e: int| lo <= e <= k ==> #[trigger] sub_at(nodes, e, lo)
    &&& forall|e: int| lo <= e < k ==> #[trigger] parented(nodes, e, k)
    &&& forall|p1: int, p2: int, y: int|
        lo <= p1 <= k && lo <= p2 <= k && #[trigger] kid(nodes, p1, y) && #[trigger] kid(nodes, p2, y) ==> p1 == p2
}

/// Node `e` is a child of a node after it, up to `k`.
pub(super) open spec fn parented(nodes: Seq<Node>, e: int, k: int) -> bool {
    exists|p: int| e < p <= k && #[trigger] kid(nodes, p, e)
}

/// Node `e` is one of `ids`.
pub(super) open spec fn is_root(ids: Seq<NodeId>, e: int) -> bool {
    exists|j: int| 0 <= j < ids.len() && #[trigger] ids[j].spec_index() == e
}

/// A child is below its node, from its node's first node on.
proof fn lemma_kid_below(nodes: Seq<Node>, p: int, y: int, lo: int)
    requires
        kid(nodes, p, y),
        sub_at(nodes, p, lo),
    ensures
        lo <= y < p,
{
    let l = choose|l: int| lo <= l <= p && #[trigger] cigw(nodes, p, l, 2);
    lemma_kids_in(nodes, p, l, 2);
    let j = choose|j: int| 0 <= j < kids(&nodes[p].kind).len() && #[trigger] kids(&nodes[p].kind)[j].spec_index() == y;
}

/// [`tree_facts`] of subtree `k`.
pub(super) proof fn lemma_gt(nodes: Seq<Node>, k: int, lo: int, c: int)
    requires
        cigw(nodes, k, lo, c),
    ensures
        tree_facts(nodes, lo, k),
    decreases k, c, 0int,
{
    lemma_igw_body(nodes, k, lo, c);
    assert(sub_at(nodes, k, lo));
    match nodes[k].kind {
        NodeKind::Alternation(bs) => {
            if c == 2 {
                lemma_gts(nodes, bs@, lo, k, 1);
                lemma_gt_chain(nodes, bs@, lo, k, 1);
            } else {
                reveal_with_fuel(cigw, 3);
            }
        },
        NodeKind::Concat(items) => {
            if c >= 1 {
                lemma_gts(nodes, items@, lo, k, 0);
                lemma_gt_chain(nodes, items@, lo, k, 0);
            } else {
                reveal_with_fuel(cigw, 3);
            }
        },
        NodeKind::Group(_) | NodeKind::Capture { .. } => {
            if c >= 1 {
                lemma_gt(nodes, k, lo, c - 1);
            } else {
                let b = k - 1;
                lemma_gt(nodes, b, lo, 2);
                assert(kid(nodes, k, b)) by {
                    assert(kids(&nodes[k].kind)[0].spec_index() == b);
                }
                assert forall|e: int| lo <= e <= k implies #[trigger] sub_at(nodes, e, lo) by {}
                assert forall|e: int| lo <= e < k implies #[trigger] parented(nodes, e, k) by {
                    if e < b {
                        assert(parented(nodes, e, b));
                        let p = choose|p: int| e < p <= b && #[trigger] kid(nodes, p, e);
                    }
                }
                assert forall|p1: int, p2: int, y: int|
                    lo <= p1 <= k && lo <= p2 <= k && #[trigger] kid(nodes, p1, y) && #[trigger] kid(nodes, p2, y) implies p1 == p2 by {
                    if p1 == k && p2 < k {
                        lemma_kid_y(nodes, k, y);
                        lemma_kid_below(nodes, p2, y, lo);
                    } else if p2 == k && p1 < k {
                        lemma_kid_y(nodes, k, y);
                        lemma_kid_below(nodes, p1, y, lo);
                    }
                }
            }
        },
        NodeKind::Repeat(r) => {
            if c >= 1 {
                lemma_gt(nodes, k, lo, c - 1);
            } else {
                // The repeated piece: an item, or an optional group.
                let b = k - 1;
                assert(kid(nodes, k, b)) by {
                    assert(kids(&nodes[k].kind)[0].spec_index() == b);
                }
                assert(cigw(nodes, b, lo, 0)) by {
                    reveal_with_fuel(cigw, 2);
                }
                lemma_gt(nodes, b, lo, 0);
                assert forall|e: int| lo <= e <= k implies #[trigger] sub_at(nodes, e, lo) by {}
                assert forall|e: int| lo <= e < k implies #[trigger] parented(nodes, e, k) by {
                    if e < b {
                        assert(parented(nodes, e, b));
                        let p = choose|p: int| e < p <= b && #[trigger] kid(nodes, p, e);
                    }
                }
                assert forall|p1: int, p2: int, y: int|
                    lo <= p1 <= k && lo <= p2 <= k && #[trigger] kid(nodes, p1, y) && #[trigger] kid(nodes, p2, y) implies p1 == p2 by {
                    if p1 == k && p2 < k {
                        lemma_kid_y(nodes, k, y);
                        lemma_kid_below(nodes, p2, y, lo);
                    } else if p2 == k && p1 < k {
                        lemma_kid_y(nodes, k, y);
                        lemma_kid_below(nodes, p1, y, lo);
                    }
                }
            }
        },
        _ => {
            if c >= 1 {
                lemma_gt(nodes, k, lo, c - 1);
            } else {
                assert forall|p1: int, p2: int, y: int|
                    lo <= p1 <= k && lo <= p2 <= k && #[trigger] kid(nodes, p1, y) && #[trigger] kid(nodes, p2, y) implies p1 == p2 by {
                    lemma_kids_in(nodes, k, lo, 0);
                }
            }
        },
    }
}

/// A child of `k` is one of its children.
proof fn lemma_kid_y(nodes: Seq<Node>, k: int, y: int)
    requires
        kid(nodes, k, y),
    ensures
        exists|j: int| 0 <= j < kids(&nodes[k].kind).len() && #[trigger] kids(&nodes[k].kind)[j].spec_index() == y,
{
}

/// [`tree_facts`] of a node whose subtrees `ids` (from `lo`) are its
/// children, from what [`lemma_gts`] says of them.
proof fn lemma_gt_chain(nodes: Seq<Node>, ids: Seq<NodeId>, lo: int, k: int, c: int)
    requires
        0 <= k < nodes.len(),
        kids(&nodes[k].kind) == ids,
        sub_at(nodes, k, lo),
        chain_facts(nodes, ids, lo, k),
    ensures
        tree_facts(nodes, lo, k),
{
    assert forall|e: int| lo <= e <= k implies #[trigger] sub_at(nodes, e, lo) by {}
    assert forall|e: int| lo <= e < k implies #[trigger] parented(nodes, e, k) by {
        if is_root(ids, e) {
            let j = choose|j: int| 0 <= j < ids.len() && #[trigger] ids[j].spec_index() == e;
            assert(kids(&nodes[k].kind)[j].spec_index() == e);
            assert(kid(nodes, k, e));
        } else {
            assert(parented(nodes, e, k - 1));
            let p = choose|p: int| e < p <= k - 1 && #[trigger] kid(nodes, p, e);
        }
    }
    assert forall|p1: int, p2: int, y: int|
        lo <= p1 <= k && lo <= p2 <= k && #[trigger] kid(nodes, p1, y) && #[trigger] kid(nodes, p2, y) implies p1 == p2 by {
        if p1 == k && p2 < k {
            let j = choose|j: int| 0 <= j < kids(&nodes[k].kind).len() && #[trigger] kids(&nodes[k].kind)[j].spec_index() == y;
            assert(!kid(nodes, p2, ids[j].spec_index() as int));
        } else if p2 == k && p1 < k {
            let j = choose|j: int| 0 <= j < kids(&nodes[k].kind).len() && #[trigger] kids(&nodes[k].kind)[j].spec_index() == y;
            assert(!kid(nodes, p1, ids[j].spec_index() as int));
        }
    }
}

/// What [`lemma_gts`] says of a chain of subtrees `ids` from `lo` to
/// just before `hi`: [`tree_facts`] but that a chain's subtree's root is a
/// child of none of the chain's nodes.
pub(super) open spec fn chain_facts(nodes: Seq<Node>, ids: Seq<NodeId>, lo: int, hi: int) -> bool {
    &&& forall|e: int| lo <= e < hi ==> #[trigger] sub_at(nodes, e, lo)
    &&& forall|e: int| lo <= e < hi && !is_root(ids, e) ==> #[trigger] parented(nodes, e, hi - 1)
    &&& forall|p1: int, p2: int, y: int|
        lo <= p1 < hi && lo <= p2 < hi && #[trigger] kid(nodes, p1, y) && #[trigger] kid(nodes, p2, y) ==> p1 == p2
    &&& forall|p: int, j: int| lo <= p < hi && 0 <= j < ids.len() ==> !#[trigger] kid(nodes, p, (#[trigger] ids[j]).spec_index() as int)
}

/// [`chain_facts`] of a chain of subtrees.
pub(super) proof fn lemma_gts(nodes: Seq<Node>, ids: Seq<NodeId>, lo: int, hi: int, c: int)
    requires
        cigws(nodes, ids, lo, hi, c),
    ensures
        chain_facts(nodes, ids, lo, hi),
    decreases hi, c, ids.len(),
{
    if ids.len() == 0 {
        return;
    }
    let d = ids.drop_last();
    let x = ids.last().spec_index() as int;
    let s = igmid(d, lo);
    lemma_gts(nodes, d, lo, s, c);
    lemma_gt(nodes, x, s, c);
    lemma_chain_rising(nodes, d, lo, s, c);
    assert(ids.last() == ids[ids.len() - 1]);
    assert forall|e: int| lo <= e < hi implies #[trigger] sub_at(nodes, e, lo) by {
        if e >= s {
            assert(sub_at(nodes, e, s));
            let l = choose|l: int| s <= l <= e && #[trigger] cigw(nodes, e, l, 2);
        }
    }
    assert forall|e: int| lo <= e < hi && !is_root(ids, e) implies #[trigger] parented(nodes, e, hi - 1) by {
        if e < s {
            if is_root(d, e) {
                let j = choose|j: int| 0 <= j < d.len() && #[trigger] d[j].spec_index() == e;
                assert(ids[j] == d[j]);
            }
            assert(parented(nodes, e, s - 1));
            let p = choose|p: int| e < p <= s - 1 && #[trigger] kid(nodes, p, e);
        } else if e < x {
            assert(parented(nodes, e, x));
            let p = choose|p: int| e < p <= x && #[trigger] kid(nodes, p, e);
        } else {
            assert(ids[ids.len() - 1].spec_index() == e);
        }
    }
    assert forall|p1: int, p2: int, y: int|
        lo <= p1 < hi && lo <= p2 < hi && #[trigger] kid(nodes, p1, y) && #[trigger] kid(nodes, p2, y) implies p1 == p2 by {
        if p1 < s && p2 >= s {
            lemma_kid_below(nodes, p1, y, lo);
            lemma_kid_below(nodes, p2, y, s);
        } else if p2 < s && p1 >= s {
            lemma_kid_below(nodes, p2, y, lo);
            lemma_kid_below(nodes, p1, y, s);
        }
    }
    assert forall|p: int, j: int| lo <= p < hi && 0 <= j < ids.len() implies !#[trigger] kid(nodes, p, (#[trigger] ids[j]).spec_index() as int) by {
        let y = ids[j].spec_index() as int;
        if kid(nodes, p, y) {
            if p < s {
                lemma_kid_below(nodes, p, y, lo);
                if j < d.len() {
                    assert(ids[j] == d[j]);
                    assert(!kid(nodes, p, d[j].spec_index() as int));
                }
            } else {
                lemma_kid_below(nodes, p, y, s);
                if j < d.len() {
                    assert(ids[j] == d[j]);
                }
            }
        }
    }
}


// ---- The whole pattern ----

/// The tree of a pattern of alternatives and groups whose root is the
/// last of its `nodes` ([`cg_pcre2_syntax::subset::ir_is_cgseq`]): each node
/// but the root a child of one later node ([`gpar`]), no node a child of
/// two, and each a subtree ([`sub_at`]).
#[verifier::opaque]
pub(super) open spec fn gtree(nodes: Seq<Node>) -> bool {
    let r = nodes.len() - 1;
    &&& nodes.len() >= 1
    &&& cigw(nodes, r, 0, 2)
    &&& forall|y: int| 0 <= y < r ==> y < #[trigger] gpar(nodes, y) <= r && kid(nodes, gpar(nodes, y), y)
    &&& forall|p1: int, p2: int, y: int| #[trigger] kid(nodes, p1, y) && #[trigger] kid(nodes, p2, y) ==> p1 == p2
    &&& forall|e: int| 0 <= e <= r ==> #[trigger] sub_at(nodes, e, 0)
}

/// A pattern of alternatives and groups is such a tree.
pub(super) proof fn lemma_gtree(nodes: Seq<Node>)
    requires
        nodes.len() >= 1,
        cigw(nodes, nodes.len() - 1, 0, 2),
    ensures
        gtree(nodes),
{
    reveal(gtree);
    let r = nodes.len() - 1;
    lemma_gt(nodes, r, 0, 2);
    assert forall|y: int| 0 <= y < r implies y < #[trigger] gpar(nodes, y) <= r && kid(nodes, gpar(nodes, y), y) by {
        assert(parented(nodes, y, r));
        let p = choose|p: int| y < p <= r && #[trigger] kid(nodes, p, y);
        let q = gpar(nodes, y);
        assert(kid(nodes, q, y));
    }
}

/// What [`gtree`] says of node `y` and its node.
pub(super) proof fn lemma_gtree_par(nodes: Seq<Node>, y: int)
    requires
        gtree(nodes),
        0 <= y < nodes.len() - 1,
    ensures
        y < gpar(nodes, y) <= nodes.len() - 1,
        kid(nodes, gpar(nodes, y), y),
        kids(&nodes[gpar(nodes, y)].kind)[kix(nodes, gpar(nodes, y), y)].spec_index() == y,
        0 <= kix(nodes, gpar(nodes, y), y) < kids(&nodes[gpar(nodes, y)].kind).len(),
        forall|p: int| #[trigger] kid(nodes, p, y) ==> p == gpar(nodes, y),
        forall|j: int| 0 <= j < kids(&nodes[gpar(nodes, y)].kind).len() && #[trigger] kids(&nodes[gpar(nodes, y)].kind)[j].spec_index() == y
            ==> j == kix(nodes, gpar(nodes, y), y),
{
    reveal(gtree);
    let p = gpar(nodes, y);
    assert(kid(nodes, p, y));
    let j = kix(nodes, p, y);
    lemma_gtree_sub(nodes, p);
    let l = choose|l: int| 0 <= l <= p && #[trigger] cigw(nodes, p, l, 2);
    lemma_kids_in(nodes, p, l, 2);
    let ks = kids(&nodes[p].kind);
    assert forall|i: int| 0 <= i < ks.len() && #[trigger] ks[i].spec_index() == y implies i == j by {
        if i < j {
            assert(ks[i].spec_index() < ks[j].spec_index());
        } else if j < i {
            assert(ks[j].spec_index() < ks[i].spec_index());
        }
    }
}

/// Node `e` of such a tree is a subtree.
pub(super) proof fn lemma_gtree_sub(nodes: Seq<Node>, e: int)
    requires
        gtree(nodes),
        0 <= e < nodes.len(),
    ensures
        sub_at(nodes, e, 0),
{
    reveal(gtree);
}

/// What [`kids`] child `j` of node `p` of such a tree is: a subtree read
/// at its class ([`kcls`]) from `s` on.
pub(super) proof fn lemma_gtree_kid(nodes: Seq<Node>, p: int, j: int) -> (s: int)
    requires
        gtree(nodes),
        0 <= p < nodes.len(),
        0 <= j < kids(&nodes[p].kind).len(),
    ensures
        0 <= s <= kids(&nodes[p].kind)[j].spec_index(),
        cigw(nodes, kids(&nodes[p].kind)[j].spec_index() as int, s, kcls(&nodes[p].kind)),
        kids(&nodes[p].kind)[j].spec_index() < p,
        rising(kids(&nodes[p].kind), 0, p),
{
    lemma_gtree_sub(nodes, p);
    let l = choose|l: int| 0 <= l <= p && #[trigger] cigw(nodes, p, l, 2);
    lemma_kids_in(nodes, p, l, 2);
    assert(sub_kid(nodes, p, j, l));
    let y = kids(&nodes[p].kind)[j].spec_index() as int;
    choose|s: int| l <= s <= y && #[trigger] cigw(nodes, y, s, kcls(&nodes[p].kind))
}

/// The kind of node `p` of such a tree with a child: a sequence or an
/// alternation of its children, a group of the node before it, or a
/// repeat of it, an item or an optional group.
pub(super) proof fn lemma_gtree_kind(nodes: Seq<Node>, p: int)
    requires
        gtree(nodes),
        0 <= p < nodes.len(),
    ensures
        kids(&nodes[p].kind).len() > 0 ==> nodes[p].kind is Concat || nodes[p].kind is Alternation || grp(&nodes[p].kind)
            || nodes[p].kind is Repeat,
        grp(&nodes[p].kind) ==> igch(nodes[p].kind) == p - 1,
        nodes[p].kind is Repeat ==> cg_pcre2_syntax::subset::inodes_rep_at(nodes, p) || igopt_at(nodes, p),
        nodes[p].kind is Repeat ==> nodes[p].kind->Repeat_0.child.spec_index() == p - 1,
        nodes[p].kind is Concat ==> kids(&nodes[p].kind).len() >= 2,
        nodes[p].kind is Alternation ==> kids(&nodes[p].kind).len() >= 2,
{
    lemma_gtree_sub(nodes, p);
    let l = choose|l: int| 0 <= l <= p && #[trigger] cigw(nodes, p, l, 2);
    reveal_with_fuel(cigw, 3);
}

/// A node before a repeat is what it repeats: an item, which has no
/// children, or the group of an optional group.
pub(super) proof fn lemma_repchild(nodes: Seq<Node>, y: int)
    requires
        gtree(nodes),
        repchild(nodes, y),
    ensures
        igopt_at(nodes, y + 1) || (ir_gitem(&nodes[y]) && kids(&nodes[y].kind).len() == 0),
        nodes[y + 1].kind->Repeat_0.child.spec_index() == y,
{
    lemma_gtree_sub(nodes, y + 1);
    let l = choose|l: int| 0 <= l <= y + 1 && #[trigger] cigw(nodes, y + 1, l, 2);
    reveal_with_fuel(cigw, 3);
}

/// Where node `p`'s child `j`'s elements start, past `p`'s start: past
/// the elements of the children before it, each alternative after a `|`,
/// a group's body after its `(`.
pub(super) open spec fn koff(nodes: Seq<Node>, p: int, j: int) -> int {
    match nodes[p].kind {
        NodeKind::Concat(items) => cigts(nodes, items@.subrange(0, j), p, 0).len() as int,
        NodeKind::Alternation(bs) => cigts(nodes, bs@.subrange(0, j), p, 1).len() + if j > 0 {
            1int
        } else {
            0int
        },
        NodeKind::Group(_) | NodeKind::Capture { .. } => 1,
        _ => 0,
    }
}

/// Where node `y`'s elements ([`cigt`], read as a body) start among the
/// pattern's read as one outer group ([`gel`]): the root's at 1, a
/// child's [`koff`] past its node's.
pub(super) open spec fn spos(nodes: Seq<Node>, y: int) -> int
    decreases nodes.len() - y,
{
    let r = nodes.len() - 1;
    if 0 <= y < r {
        let p = gpar(nodes, y);
        if y < p <= r {
            spos(nodes, p) + koff(nodes, p, kix(nodes, p, y))
        } else {
            1
        }
    } else {
        1
    }
}

/// Where node `y`'s elements end.
pub(super) open spec fn gend(nodes: Seq<Node>, y: int) -> int {
    spos(nodes, y) + cigt(nodes, y, 2).len()
}

/// Node `y` is a repeat's item, which has no elements of its own.
pub(super) open spec fn repchild(nodes: Seq<Node>, y: int) -> bool {
    0 <= y && y + 1 < nodes.len() && nodes[y + 1].kind is Repeat
}

/// The pattern's elements, read as one outer group ([`wrap`]).
pub(super) open spec fn gel(nodes: Seq<Node>) -> Seq<GTok> {
    wrap(cigt(nodes, nodes.len() - 1, 2))
}

/// The `|` before alternative `j` of a chain, if any.
pub(super) open spec fn cbar(c: int, j: int) -> int {
    if c == 1 && j > 0 {
        1
    } else {
        0
    }
}

/// The elements of the first `j + 1` subtrees of a chain are the first
/// `j`'s, the `|` before it and its own.
pub(super) proof fn lemma_igts_next(nodes: Seq<Node>, ids: Seq<NodeId>, hi: int, c: int, j: int)
    requires
        0 <= j < ids.len(),
        ids[j].spec_index() < hi,
    ensures
        cigts(nodes, ids.subrange(0, j + 1), hi, c) == cigts(nodes, ids.subrange(0, j), hi, c) + (if cbar(c, j) == 1 {
            seq![GTok::Bar]
        } else {
            Seq::empty()
        }) + cigt(nodes, ids[j].spec_index() as int, c),
{
    let s = ids.subrange(0, j + 1);
    assert(s.drop_last() =~= ids.subrange(0, j));
    assert(s.last() == ids[j]);
}

/// Where a chain's elements are, its subtree `j`'s are past the ones
/// before it and the `|` before it.
pub(super) proof fn lemma_chain_at(nodes: Seq<Node>, es: Seq<GTok>, ids: Seq<NodeId>, hi: int, c: int, s: int, j: int)
    requires
        at(es, s, cigts(nodes, ids, hi, c)),
        0 <= j < ids.len(),
        ids[j].spec_index() < hi,
    ensures
        at(es, s + cigts(nodes, ids.subrange(0, j), hi, c).len() + cbar(c, j), cigt(nodes, ids[j].spec_index() as int, c)),
        cbar(c, j) == 1 ==> es[s + cigts(nodes, ids.subrange(0, j), hi, c).len()] == GTok::Bar,
        at(es, s, cigts(nodes, ids.subrange(0, j + 1), hi, c)),
    decreases ids.len(),
{
    let d = ids.drop_last();
    let x = ids.last().spec_index() as int;
    let bar: Seq<GTok> = if c == 1 && ids.len() > 1 { seq![GTok::Bar] } else { Seq::empty() };
    let g: Seq<GTok> = if x < hi { cigt(nodes, x, c) } else { Seq::empty() };
    assert(cigts(nodes, ids, hi, c) == cigts(nodes, d, hi, c) + bar + g);
    lemma_at_split(es, s, cigts(nodes, d, hi, c) + bar, g);
    lemma_at_split(es, s, cigts(nodes, d, hi, c), bar);
    lemma_igts_next(nodes, ids, hi, c, j);
    if j == ids.len() - 1 {
        assert(d =~= ids.subrange(0, j));
        assert(ids.subrange(0, j + 1) =~= ids);
        assert(ids.last() == ids[j]);
        if cbar(c, j) == 1 {
            lemma_at_one(es, s + cigts(nodes, d, hi, c).len(), GTok::Bar);
        }
    } else {
        assert(d.subrange(0, j) =~= ids.subrange(0, j));
        assert(d.subrange(0, j + 1) =~= ids.subrange(0, j + 1));
        assert(d[j] == ids[j]);
        lemma_chain_at(nodes, es, d, hi, c, s, j);
    }
}

/// Each node of such a tree but a repeat's item has its elements where
/// [`spos`] says.
pub(super) proof fn lemma_gplace(nodes: Seq<Node>, y: int)
    requires
        gtree(nodes),
        0 <= y < nodes.len(),
        !repchild(nodes, y),
    ensures
        at(gel(nodes), spos(nodes, y), cigt(nodes, y, 2)),
        1 <= spos(nodes, y),
        gend(nodes, y) <= gel(nodes).len(),
    decreases nodes.len() - y, 1int,
{
    let r = nodes.len() - 1;
    let es = gel(nodes);
    if y == r {
        let t = cigt(nodes, r, 2);
        assert(es.subrange(1, 1 + t.len() as int) =~= t);
    } else {
        lemma_gtree_par(nodes, y);
        let p = gpar(nodes, y);
        let j = kix(nodes, p, y);
        lemma_gtree_kind(nodes, p);
        if repchild(nodes, p) {
            // `y` is the body of an optional group: its elements are the
            // repeat's but its `(` and `)?`.
            lemma_repchild(nodes, p);
            lemma_gplace_opt(nodes, y, p);
            return;
        }
        lemma_gplace(nodes, p);
        let s = lemma_gtree_kid(nodes, p, j);
        let sp = spos(nodes, p);
        assert(spos(nodes, y) == sp + koff(nodes, p, j));
        match nodes[p].kind {
            NodeKind::Concat(items) => {
                assert(cigt(nodes, p, 2) == cigts(nodes, items@, p, 0));
                lemma_chain_at(nodes, es, items@, p, 0, sp, j);
                lemma_igw_body(nodes, y, s, 0);
                cg_pcre2_syntax::subset::lemma_cigt_class(nodes, y);
            },
            NodeKind::Alternation(bs) => {
                assert(cigt(nodes, p, 2) == cigts(nodes, bs@, p, 1));
                lemma_chain_at(nodes, es, bs@, p, 1, sp, j);
                lemma_igw_body(nodes, y, s, 1);
                cg_pcre2_syntax::subset::lemma_cigt_class(nodes, y);
            },
            NodeKind::Group(_) | NodeKind::Capture { .. } => {
                reveal_with_fuel(cigt, 3);
                let o = GTok::Open(nodes[p].kind is Capture);
                let b = cigt(nodes, y, 2);
                assert(cigt(nodes, p, 2) == seq![o] + b + seq![GTok::Close(false)]);
                lemma_at_split(es, sp, seq![o] + b, seq![GTok::Close(false)]);
                lemma_at_split(es, sp, seq![o], b);
            },
            _ => {
                assert(nodes[y + 1].kind is Repeat);
            },
        }
    }
}

/// [`lemma_gplace`] for the body `y` of an optional group `p`, the child
/// of the repeat `p + 1`: the body sits between the repeat's `(` and
/// `)?`, and the group starts where the repeat does.
proof fn lemma_gplace_opt(nodes: Seq<Node>, y: int, p: int)
    requires
        gtree(nodes),
        0 <= y < nodes.len() - 1,
        p == gpar(nodes, y),
        kid(nodes, p, y),
        y < p < nodes.len() - 1,
        igopt_at(nodes, p + 1),
    ensures
        at(gel(nodes), spos(nodes, y), cigt(nodes, y, 2)),
        1 <= spos(nodes, y),
        gend(nodes, y) <= gel(nodes).len(),
        y == p - 1,
        gpar(nodes, p) == p + 1,
        spos(nodes, p) == spos(nodes, p + 1),
        spos(nodes, y) == spos(nodes, p + 1) + 1,
        cigt(nodes, p + 1, 2) == seq![GTok::Open(nodes[p].kind is Capture)] + cigt(nodes, y, 2) + seq![GTok::Close(true)],
        at(gel(nodes), spos(nodes, p + 1), cigt(nodes, p + 1, 2)),
    decreases nodes.len() - y, 0int,
{
    let k = p + 1;
    lemma_gtree_kind(nodes, p);
    lemma_gtree_kind(nodes, k);
    lemma_gtree_par(nodes, y);
    assert(kids(&nodes[p].kind)[0].spec_index() == p - 1);
    assert(kids(&nodes[k].kind)[0].spec_index() == p);
    assert(kid(nodes, k, p));
    lemma_gtree_par(nodes, p);
    if repchild(nodes, k) {
        lemma_repchild(nodes, k);
    }
    lemma_gplace(nodes, k);
    reveal_with_fuel(cigt, 4);
    let es = gel(nodes);
    let b = cigt(nodes, y, 2);
    assert(cigt(nodes, k, 2) == seq![GTok::Open(nodes[p].kind is Capture)] + b + seq![GTok::Close(true)]);
    lemma_at_split(es, spos(nodes, k), seq![GTok::Open(nodes[p].kind is Capture)] + b, seq![GTok::Close(true)]);
    lemma_at_split(es, spos(nodes, k), seq![GTok::Open(nodes[p].kind is Capture)], b);
    assert(spos(nodes, p) == spos(nodes, k) + koff(nodes, k, kix(nodes, k, p)));
    assert(spos(nodes, y) == spos(nodes, p) + koff(nodes, p, kix(nodes, p, y)));
}

/// An optional group, the repeat `k` of the group `k - 1` of the body
/// `k - 2`: the repeat's elements are the body's between `(` and `)?`,
/// the group's but its `)`; the group starts where the repeat does, and
/// it, not the body, is the repeat's child.
proof fn lemma_opt_kid(nodes: Seq<Node>, k: int)
    requires
        gtree(nodes),
        0 <= k < nodes.len(),
        igopt_at(nodes, k),
    ensures
        ({
            let ch = k - 2;
            let es = gel(nodes);
            &&& 0 <= ch
            &&& igch(nodes[k - 1].kind) == ch
            &&& kid(nodes, k, k - 1)
            &&& kid(nodes, k - 1, ch)
            &&& gpar(nodes, k - 1) == k
            &&& gpar(nodes, ch) == k - 1
            &&& repchild(nodes, k - 1)
            &&& !repchild(nodes, ch)
            &&& !repchild(nodes, k)
            &&& spos(nodes, k - 1) == spos(nodes, k)
            &&& spos(nodes, ch) == spos(nodes, k) + 1
            &&& cigt(nodes, k, 2) == seq![GTok::Open(nodes[k - 1].kind is Capture)] + cigt(nodes, ch, 2) + seq![GTok::Close(true)]
            &&& at(es, spos(nodes, k), cigt(nodes, k, 2))
            &&& at(es, spos(nodes, ch), cigt(nodes, ch, 2))
            &&& es[spos(nodes, k)] == GTok::Open(nodes[k - 1].kind is Capture)
            &&& gend(nodes, ch) < es.len()
            &&& es[gend(nodes, ch)] == GTok::Close(true)
            &&& gend(nodes, k) == gend(nodes, ch) + 1
            &&& gend(nodes, k) <= es.len()
        }),
{
    let g = k - 1;
    let ch = k - 2;
    lemma_gtree_kind(nodes, g);
    lemma_gtree_kind(nodes, k);
    assert(kids(&nodes[k].kind)[0].spec_index() == g);
    assert(kid(nodes, k, g));
    assert(kids(&nodes[g].kind)[0].spec_index() == ch);
    assert(kid(nodes, g, ch));
    lemma_gtree_sub(nodes, g);
    lemma_kid_below(nodes, g, ch, 0);
    lemma_gtree_par(nodes, ch);
    lemma_gplace_opt(nodes, ch, g);
    if repchild(nodes, k) {
        lemma_repchild(nodes, k);
    }
    lemma_gplace(nodes, k);
    let es = gel(nodes);
    let b = cigt(nodes, ch, 2);
    lemma_at_split(es, spos(nodes, k), seq![GTok::Open(nodes[k - 1].kind is Capture)] + b, seq![GTok::Close(true)]);
    lemma_at_split(es, spos(nodes, k), seq![GTok::Open(nodes[k - 1].kind is Capture)], b);
    lemma_at_one(es, spos(nodes, k), GTok::Open(nodes[k - 1].kind is Capture));
    lemma_at_one(es, spos(nodes, k) + 1 + b.len(), GTok::Close(true));
    assert(0 <= ch);
    assert(gpar(nodes, g) == k);
    assert(gpar(nodes, ch) == g);
    assert(repchild(nodes, g));
    assert(!repchild(nodes, ch));
    assert(!repchild(nodes, k));
    assert(spos(nodes, g) == spos(nodes, k));
    assert(spos(nodes, ch) == spos(nodes, k) + 1);
    assert(at(es, spos(nodes, ch), b));
    assert(gend(nodes, ch) == spos(nodes, k) + 1 + b.len());
    assert(gend(nodes, k) == gend(nodes, ch) + 1);
}

// ---- The walk's tree ----

/// The walker's pattern is such a tree ([`gtree`]), its links every
/// node's node ([`gpar`]), the root's none, and every node reachable.
pub(super) open spec fn glinked(ir: &Ir, t: &Tree) -> bool {
    let n = ir.nodes@.len();
    &&& ir.wf()
    &&& gtree(ir.nodes@)
    &&& n < usize::MAX
    &&& t.inv(ir)
    &&& forall|y: int| 0 <= y < n ==> #[trigger] t.reachable@[y]
    &&& forall|y: int| 0 <= y < n - 1 ==> #[trigger] t.parent@[y] == gpar(ir.nodes@, y)
    &&& t.parent@[n - 1] == usize::MAX
}

/// A tree that reaches the root of a pattern of alternatives and groups
/// links it as [`glinked`] says.
pub(super) proof fn lemma_glinked(ir: &Ir, t: &Tree)
    requires
        ir.wf(),
        ir.nodes@.len() < usize::MAX,
        cg_pcre2_syntax::subset::ir_is_cgseq(ir),
        t.inv(ir),
        t.reachable@[ir.nodes@.len() - 1],
    ensures
        glinked(ir, t),
{
    let n = ir.nodes@.len();
    lemma_gtree(ir.nodes@);
    assert forall|y: int| 0 <= y < n implies #[trigger] t.reachable@[y] by {
        lemma_greach(ir, t, y);
    }
    assert forall|y: int| 0 <= y < n - 1 implies #[trigger] t.parent@[y] == gpar(ir.nodes@, y) by {
        lemma_greach(ir, t, y);
    }
    if t.parent@[n - 1] != usize::MAX {
        assert(n - 1 < t.parent@[n - 1]);
    }
}

/// Node `y` is reachable, linked to its node.
proof fn lemma_greach(ir: &Ir, t: &Tree, y: int)
    requires
        ir.wf(),
        gtree(ir.nodes@),
        t.inv(ir),
        t.reachable@[ir.nodes@.len() - 1],
        0 <= y < ir.nodes@.len(),
    ensures
        t.reachable@[y],
        y < ir.nodes@.len() - 1 ==> t.parent@[y] == gpar(ir.nodes@, y),
    decreases ir.nodes@.len() - y,
{
    if y < ir.nodes@.len() - 1 {
        lemma_gtree_par(ir.nodes@, y);
        let p = gpar(ir.nodes@, y);
        lemma_greach(ir, t, p);
        assert(kids_linked(t.parent@, t.reachable@, t.pos@, ir, p));
        let j = kix(ir.nodes@, p, y);
        let ks = kids(&ir.nodes@[p].kind);
        assert(ks[j].spec_index() == y);
    }
}


// ---- The walk over the elements ----

/// Where a state of the walk stands among the elements ([`gel`]): at a
/// node's start, or just past its end.
pub(super) open spec fn gpos(nodes: Seq<Node>, s: Spot) -> int {
    match s {
        Spot::Enter(y) => spos(nodes, y),
        Spot::Leave(y) => gend(nodes, y),
        Spot::Done(_) => 0,
    }
}

/// A state the walk of a repeat of such a pattern stands at: the start of
/// a node that is no alternation, or the end of a node, but a repeat's
/// item's.
pub(super) open spec fn gvalid(nodes: Seq<Node>, s: Spot) -> bool {
    match s {
        Spot::Enter(y) => 0 <= y < nodes.len() && !(nodes[y].kind is Alternation) && !repchild(nodes, y),
        Spot::Leave(y) => 0 <= y < nodes.len() && !repchild(nodes, y),
        Spot::Done(_) => false,
    }
}

/// The step from state `s` passes, for a repeat of `bt`, greedy (`g`)
/// or not: at the start of a sequence, a group or an optional group; at
/// an item apart from `bt`, a repeat's by its item; at the end of a
/// group's body or of the root, a greedy repeat; at the end of any other
/// node.
pub(super) open spec fn gok(ir: &Ir, t: &Tree, bt: Tok, g: bool, s: Spot) -> bool {
    match s {
        Spot::Enter(y) => match ir.nodes@[y].kind {
            NodeKind::Concat(_) => true,
            NodeKind::Group(_) => true,
            NodeKind::Capture { .. } => true,
            NodeKind::Alternation(_) => false,
            NodeKind::Repeat(r) => igopt_at(ir.nodes@, y) || apart(
                bt,
                cg_pcre2_syntax::subset::rep_tok(
                    cg_pcre2_syntax::subset::ntok(ir.nodes@[r.child.spec_index() as int]),
                    ir.nodes@[r.child.spec_index() as int].options.compile,
                ),
            ),
            NodeKind::Assertion(a) => a is Dollar && crate::compile::gseq::doll_apart(bt),
            _ => apart(bt, cg_pcre2_syntax::subset::ntok(ir.nodes@[y])),
        },
        Spot::Leave(y) => if t.parent@[y] == usize::MAX || grp(&ir.nodes@[t.parent@[y] as int].kind) {
            g
        } else {
            true
        },
        Spot::Done(_) => false,
    }
}

/// A measure of a state within its position: a start before an end, and
/// a node's start after its children's, its end before theirs.
pub(super) open spec fn gsm(nodes: Seq<Node>, s: Spot) -> int {
    match s {
        Spot::Enter(y) => y + 1,
        Spot::Leave(y) => 2 * nodes.len() + 1 - y,
        Spot::Done(_) => 0,
    }
}

/// State `v` is further on than `s`: further among the elements, or as
/// far and lower in [`gsm`].
pub(super) open spec fn gdown(nodes: Seq<Node>, s: Spot, v: Spot) -> bool {
    &&& gpos(nodes, v) <= gel(nodes).len()
    &&& 0 <= gsm(nodes, v)
    &&& (gpos(nodes, s) < gpos(nodes, v) || (gpos(nodes, s) == gpos(nodes, v) && gsm(nodes, v) < gsm(nodes, s)))
}

/// Every state one step on from `(s, e)` is valid and further on.
pub(super) open spec fn gnext_down(ir: &Ir, t: &Tree, s: Spot, e: bool) -> bool {
    forall|v: (Spot, bool)| #[trigger] succ(ir, t, (s, e), v) ==> gvalid(ir.nodes@, v.0) && gdown(ir.nodes@, s, v.0)
}

/// The walk from every state one step on from `(s, e)` passes.
pub(super) open spec fn gnext_ok(ir: &Ir, t: &Tree, bt: Tok, g: bool, s: Spot, e: bool) -> bool {
    forall|v: (Spot, bool)| #[trigger] succ(ir, t, (s, e), v) ==> gwalk(gel(ir.nodes@), bt, g, gpos(ir.nodes@, v.0))
}

/// A child of a node that is no repeat is no repeat's item.
proof fn lemma_not_repchild(nodes: Seq<Node>, p: int, x: int)
    requires
        gtree(nodes),
        kid(nodes, p, x),
        !(nodes[p].kind is Repeat),
    ensures
        !repchild(nodes, x),
        0 <= x < p,
{
    lemma_gtree_sub(nodes, p);
    lemma_kid_below(nodes, p, x, 0);
    lemma_gtree_par(nodes, x);
    if repchild(nodes, x) {
        lemma_repchild(nodes, x);
        assert(kids(&nodes[x + 1].kind)[0].spec_index() == x);
        assert(kid(nodes, x + 1, x));
    }
    reveal(gtree);
}

/// The children of `p`, a sequence or an alternation of `ids`: child `j`
/// is node `ids[j]`'s, its own child `j`, below `p`.
proof fn lemma_chain_kid(nodes: Seq<Node>, p: int, ids: Seq<NodeId>, j: int)
    requires
        gtree(nodes),
        0 <= p < nodes.len(),
        kids(&nodes[p].kind) == ids,
        0 <= j < ids.len(),
    ensures
        kid(nodes, p, ids[j].spec_index() as int),
        ids[j].spec_index() < p,
        ids[j].spec_index() < nodes.len() - 1,
        gpar(nodes, ids[j].spec_index() as int) == p,
        kix(nodes, p, ids[j].spec_index() as int) == j,
        spos(nodes, ids[j].spec_index() as int) == spos(nodes, p) + koff(nodes, p, j),
{
    let y = ids[j].spec_index() as int;
    assert(kids(&nodes[p].kind)[j].spec_index() == y);
    assert(kid(nodes, p, y));
    lemma_gtree_kid(nodes, p, j);
    reveal(gtree);
    lemma_gtree_par(nodes, y);
}

/// The step from the start of a sequence, to the start of its first
/// piece, at the same element.
#[verifier::spinoff_prover]
proof fn lemma_genter_concat(ir: &Ir, t: &Tree, bt: Tok, g: bool, y: int, e: bool)
    requires
        glinked(ir, t),
        0 <= y < ir.nodes@.len(),
        ir.nodes@[y].kind is Concat,
        !repchild(ir.nodes@, y),
    ensures
        gwalk(gel(ir.nodes@), bt, g, gpos(ir.nodes@, Spot::Enter(y))) == (gok(ir, t, bt, g, Spot::Enter(y)) && gnext_ok(ir, t, bt, g, Spot::Enter(y), e)),
        gnext_down(ir, t, Spot::Enter(y), e),
{
    reveal(next);
    let nodes = ir.nodes@;
    let items = nodes[y].kind->Concat_0@;
    lemma_gtree_kind(nodes, y);
    let x = items[0].spec_index() as int;
    lemma_chain_kid(nodes, y, items, 0);
    assert(items.subrange(0, 0) =~= Seq::<NodeId>::empty());
    lemma_not_repchild(nodes, y, x);
    let s = lemma_gtree_kid(nodes, y, 0);
    lemma_igw_body(nodes, x, s, 0);
    lemma_gplace(nodes, x);
    lemma_gplace(nodes, y);
    assert(next(ir, t, Spot::Enter(y), e) == Next::To(seq![(Spot::Enter(x), e)]));
    assert forall|v: (Spot, bool)| #[trigger] succ(ir, t, (Spot::Enter(y), e), v) implies v == (Spot::Enter(x), e) by {}
    assert(seq![(Spot::Enter(x), e)][0] == (Spot::Enter(x), e));
    assert(succ(ir, t, (Spot::Enter(y), e), (Spot::Enter(x), e)));
}


/// A group's body: its node's child, one element past its start.
proof fn lemma_group_kid(nodes: Seq<Node>, y: int)
    requires
        gtree(nodes),
        0 <= y < nodes.len(),
        grp(&nodes[y].kind),
        !repchild(nodes, y),
    ensures
        ({
            let ch = y - 1;
            &&& 0 <= ch
            &&& igch(nodes[y].kind) == ch
            &&& kid(nodes, y, ch)
            &&& gpar(nodes, ch) == y
            &&& spos(nodes, ch) == spos(nodes, y) + 1
            &&& !repchild(nodes, ch)
            &&& cigt(nodes, y, 2) == seq![GTok::Open(nodes[y].kind is Capture)] + cigt(nodes, ch, 2) + seq![GTok::Close(false)]
            &&& at(gel(nodes), spos(nodes, y), cigt(nodes, y, 2))
            &&& at(gel(nodes), spos(nodes, ch), cigt(nodes, ch, 2))
            &&& gel(nodes)[gend(nodes, ch)] == GTok::Close(false)
            &&& gend(nodes, ch) < gel(nodes).len()
            &&& gend(nodes, y) == gend(nodes, ch) + 1
            &&& gel(nodes)[spos(nodes, y)] == GTok::Open(nodes[y].kind is Capture)
        }),
{
    lemma_gtree_kind(nodes, y);
    let ch = y - 1;
    assert(kids(&nodes[y].kind)[0].spec_index() == ch);
    lemma_chain_kid_one(nodes, y);
    lemma_not_repchild(nodes, y, ch);
    reveal_with_fuel(cigt, 3);
    lemma_gplace(nodes, y);
    let es = gel(nodes);
    let b = cigt(nodes, ch, 2);
    lemma_at_split(es, spos(nodes, y), seq![GTok::Open(nodes[y].kind is Capture)] + b, seq![GTok::Close(false)]);
    lemma_at_split(es, spos(nodes, y), seq![GTok::Open(nodes[y].kind is Capture)], b);
    lemma_at_one(es, spos(nodes, y), GTok::Open(nodes[y].kind is Capture));
    lemma_at_one(es, spos(nodes, y) + 1 + b.len(), GTok::Close(false));
}

/// The one child of a group: its node's, child 0, one element past its
/// node's start.
proof fn lemma_chain_kid_one(nodes: Seq<Node>, y: int)
    requires
        gtree(nodes),
        0 <= y < nodes.len(),
        grp(&nodes[y].kind),
        igch(nodes[y].kind) == y - 1,
    ensures
        0 <= y - 1,
        kid(nodes, y, y - 1),
        gpar(nodes, y - 1) == y,
        kix(nodes, y, y - 1) == 0,
        spos(nodes, y - 1) == spos(nodes, y) + 1,
{
    assert(kids(&nodes[y].kind)[0].spec_index() == y - 1);
    assert(kid(nodes, y, y - 1));
    lemma_gtree_sub(nodes, y);
    lemma_kid_below(nodes, y, y - 1, 0);
    lemma_gtree_par(nodes, y - 1);
}

/// The alternatives of an alternation `ch`, a group's body, from `j` on:
/// [`gbars`] from the start of alternative `j` passes when the walk from
/// each later alternative's start does.
proof fn lemma_gbars_alt(nodes: Seq<Node>, bt: Tok, g: bool, ch: int, j: int)
    requires
        gtree(nodes),
        0 <= ch < nodes.len(),
        nodes[ch].kind is Alternation,
        !repchild(nodes, ch),
        gel(nodes)[gend(nodes, ch)] is Close,
        gend(nodes, ch) < gel(nodes).len(),
        0 <= j < nodes[ch].kind->Alternation_0@.len(),
    ensures
        gbars(gel(nodes), bt, g, spos(nodes, nodes[ch].kind->Alternation_0@[j].spec_index() as int)) == forall|i: int|
            j < i < nodes[ch].kind->Alternation_0@.len() ==> #[trigger] gwalk(
                gel(nodes),
                bt,
                g,
                spos(nodes, nodes[ch].kind->Alternation_0@[i].spec_index() as int),
            ),
    decreases nodes[ch].kind->Alternation_0@.len() - j,
{
    let es = gel(nodes);
    let bs = nodes[ch].kind->Alternation_0@;
    let sx = spos(nodes, bs[j].spec_index() as int);
    lemma_alt_scan(nodes, ch, j);
    let m = gnext(es, sx, 0);
    if j + 1 < bs.len() {
        lemma_gbars_alt(nodes, bt, g, ch, j + 1);
        assert(gbars(es, bt, g, sx) == (gwalk(es, bt, g, m + 1) && gbars(es, bt, g, m + 1)));
        if gbars(es, bt, g, sx) {
            assert forall|i: int| j < i < bs.len() implies #[trigger] gwalk(es, bt, g, spos(nodes, bs[i].spec_index() as int)) by {
                if i > j + 1 {
                    assert(j + 1 < i < bs.len());
                }
            }
        }
        if forall|i: int| j < i < bs.len() ==> #[trigger] gwalk(es, bt, g, spos(nodes, bs[i].spec_index() as int)) {
            assert(gwalk(es, bt, g, spos(nodes, bs[j + 1].spec_index() as int)));
            assert forall|i: int| j + 1 < i < bs.len() implies #[trigger] gwalk(es, bt, g, spos(nodes, bs[i].spec_index() as int)) by {
                assert(j < i < bs.len());
            }
        }
    }
}

/// Alternative `j` of an alternation `ch`, a group's body: a scan for a
/// separator from its start ([`gnext`]) stops just past it, at the `|`
/// before the next alternative, or at the `)` after the last.
#[verifier::spinoff_prover]
proof fn lemma_alt_scan(nodes: Seq<Node>, ch: int, j: int)
    requires
        gtree(nodes),
        0 <= ch < nodes.len(),
        nodes[ch].kind is Alternation,
        !repchild(nodes, ch),
        gel(nodes)[gend(nodes, ch)] is Close,
        gend(nodes, ch) < gel(nodes).len(),
        0 <= j < nodes[ch].kind->Alternation_0@.len(),
    ensures
        ({
            let es = gel(nodes);
            let bs = nodes[ch].kind->Alternation_0@;
            let sx = spos(nodes, bs[j].spec_index() as int);
            let m = gnext(es, sx, 0);
            &&& 1 <= sx <= m < es.len()
            &&& j + 1 < bs.len() ==> es[m] is Bar && spos(nodes, bs[j + 1].spec_index() as int) == m + 1
            &&& j + 1 >= bs.len() ==> !(es[m] is Bar)
        }),
{
    let es = gel(nodes);
    let bs = nodes[ch].kind->Alternation_0@;
    let x = bs[j].spec_index() as int;
    let sc = spos(nodes, ch);
    lemma_gplace(nodes, ch);
    assert(cigt(nodes, ch, 2) == cigts(nodes, bs, ch, 1));
    lemma_chain_kid(nodes, ch, bs, j);
    lemma_chain_at(nodes, es, bs, ch, 1, sc, j);
    let gx = cigt(nodes, x, 1);
    let sx = spos(nodes, x);
    lemma_cskip_tree(nodes, es, x, 1, sx);
    let s0 = lemma_gtree_kid(nodes, ch, j);
    lemma_igw_body(nodes, x, s0, 1);
    assert(tdepth(nodes, x, 1) == 0);
    let m = sx + gx.len();
    assert(gnext(es, sx, 0) == gnext(es, m, 0));
    cg_pcre2_syntax::subset::lemma_cigt_class(nodes, x);
    lemma_igts_next(nodes, bs, ch, 1, j);
    if j + 1 < bs.len() {
        lemma_chain_kid(nodes, ch, bs, j + 1);
        lemma_chain_at(nodes, es, bs, ch, 1, sc, j + 1);
        assert(es[m] == GTok::Bar);
        assert(gnext(es, m, 0) == m);
        assert(spos(nodes, bs[j + 1].spec_index() as int) == m + 1);
    } else {
        lemma_gtree_kind(nodes, ch);
        assert(bs.subrange(0, j + 1) =~= bs);
        assert(m == gend(nodes, ch));
        assert(gnext(es, m, 0) == m);
    }
}

/// Entering group `y` ([`group_entry`]), whose body `y - 1` is followed
/// by a `)`: each state it goes on to is the valid start of one of the
/// body's alternatives, and the walk from all of them passes exactly when
/// the walk from the body's start and its later alternatives' does; the
/// body's elements hide no `)`.
#[verifier::spinoff_prover]
proof fn lemma_gentry(ir: &Ir, t: &Tree, bt: Tok, g: bool, y: int, e: bool)
    requires
        glinked(ir, t),
        0 < y < ir.nodes@.len(),
        grp(&ir.nodes@[y].kind),
        igch(ir.nodes@[y].kind) == y - 1,
        gpar(ir.nodes@, y - 1) == y,
        !repchild(ir.nodes@, y - 1),
        at(gel(ir.nodes@), spos(ir.nodes@, y - 1), cigt(ir.nodes@, y - 1, 2)),
        gend(ir.nodes@, y - 1) < gel(ir.nodes@).len(),
        gel(ir.nodes@)[gend(ir.nodes@, y - 1)] is Close,
    ensures
        forall|v: (Spot, bool)| #[trigger] group_entry(ir, y, e).contains(v) ==> gvalid(ir.nodes@, v.0) && spos(ir.nodes@, y - 1) <= gpos(ir.nodes@, v.0) <= gel(ir.nodes@).len()
            && 0 <= gsm(ir.nodes@, v.0),
        (gwalk(gel(ir.nodes@), bt, g, spos(ir.nodes@, y - 1)) && gbars(gel(ir.nodes@), bt, g, spos(ir.nodes@, y - 1))) == forall|v: (Spot, bool)|
            #[trigger] group_entry(ir, y, e).contains(v) ==> gwalk(gel(ir.nodes@), bt, g, gpos(ir.nodes@, v.0)),
        gcl(gel(ir.nodes@), spos(ir.nodes@, y - 1), 0) == gend(ir.nodes@, y - 1),
{
    let nodes = ir.nodes@;
    let es = gel(nodes);
    let ch = y - 1;
    let sc = spos(nodes, ch);
    let ge = group_entry(ir, y, e);
    lemma_cskip_tree(nodes, es, ch, 2, sc);
    assert(gcl(es, sc, 0) == gcl(es, gend(nodes, ch), 0));
    assert(gcl(es, gend(nodes, ch), 0) == gend(nodes, ch));
    let bs = branches(ir, body(&nodes[y].kind));
    assert(body(&nodes[y].kind).spec_index() == ch);
    if nodes[ch].kind is Alternation {
        let items = nodes[ch].kind->Alternation_0@;
        assert(bs == items);
        lemma_gtree_kind(nodes, ch);
        lemma_gbars_alt(nodes, bt, g, ch, 0);
        lemma_chain_kid(nodes, ch, items, 0);
        assert(items.subrange(0, 0) =~= Seq::<NodeId>::empty());
        // Each state the group's entry goes on to is an alternative's start.
        assert forall|v: (Spot, bool)| #[trigger] ge.contains(v) implies exists|i: int|
            0 <= i < items.len() && v == (Spot::Enter(items[i].spec_index() as int), true) by {
            let k = choose|k: int| 0 <= k < ge.len() && ge[k] == v;
            if k == 0 {
                assert(items.last() == items[items.len() - 1]);
            } else {
                assert(ge[k] == (Spot::Enter(items[k - 1].spec_index() as int), true));
            }
        }
        assert forall|i: int| 0 <= i < items.len() implies #[trigger] ge.contains((Spot::Enter(items[i].spec_index() as int), true)) by {
            if i == items.len() - 1 {
                assert(items.last() == items[i]);
                assert(ge[0] == (Spot::Enter(items[i].spec_index() as int), true));
            } else {
                assert(ge[i + 1] == (Spot::Enter(items[i].spec_index() as int), true));
            }
        }
        assert forall|i: int| 0 <= i < items.len() implies gvalid(nodes, Spot::Enter(#[trigger] items[i].spec_index() as int)) && sc <= spos(
            nodes,
            items[i].spec_index() as int,
        ) <= es.len() by {
            lemma_chain_kid(nodes, ch, items, i);
            let s = lemma_gtree_kid(nodes, ch, i);
            lemma_igw_body(nodes, items[i].spec_index() as int, s, 1);
            lemma_not_repchild(nodes, ch, items[i].spec_index() as int);
            lemma_gplace(nodes, items[i].spec_index() as int);
            lemma_gplace(nodes, ch);
            assert(cigt(nodes, ch, 2) == cigts(nodes, items, ch, 1));
            lemma_chain_at(nodes, es, items, ch, 1, sc, i);
        }
        if gwalk(es, bt, g, sc) && gbars(es, bt, g, sc) {
            assert forall|v: (Spot, bool)| #[trigger] ge.contains(v) implies gwalk(es, bt, g, gpos(nodes, v.0)) by {
                let i = choose|i: int| 0 <= i < items.len() && v == (Spot::Enter(items[i].spec_index() as int), true);
                if i > 0 {
                    assert(gwalk(es, bt, g, spos(nodes, items[i].spec_index() as int)));
                }
            }
        }
        if forall|v: (Spot, bool)| #[trigger] ge.contains(v) ==> gwalk(es, bt, g, gpos(nodes, v.0)) {
            assert(ge.contains((Spot::Enter(items[0].spec_index() as int), true)));
            assert forall|i: int| 0 < i < items.len() implies #[trigger] gwalk(es, bt, g, spos(nodes, items[i].spec_index() as int)) by {
                assert(ge.contains((Spot::Enter(items[i].spec_index() as int), true)));
            }
        }
    } else {
        assert(bs == seq![body(&nodes[y].kind)]);
        assert(ge =~= seq![(Spot::Enter(ch), true)]);
        assert(tdepth(nodes, ch, 2) == 0);
        assert(gnext(es, sc, 0) == gnext(es, gend(nodes, ch), 0));
        assert(gnext(es, gend(nodes, ch), 0) == gend(nodes, ch));
        assert(ge[0] == (Spot::Enter(ch), true));
        assert(ge.contains((Spot::Enter(ch), true)));
        assert forall|v: (Spot, bool)| #[trigger] ge.contains(v) implies v == (Spot::Enter(ch), true) by {}
    }
}

/// The step from the start of a group, to the start of each alternative
/// of its body.
#[verifier::spinoff_prover]
proof fn lemma_genter_group(ir: &Ir, t: &Tree, bt: Tok, g: bool, y: int, e: bool)
    requires
        glinked(ir, t),
        0 <= y < ir.nodes@.len(),
        grp(&ir.nodes@[y].kind),
        !repchild(ir.nodes@, y),
    ensures
        gwalk(gel(ir.nodes@), bt, g, gpos(ir.nodes@, Spot::Enter(y))) == (gok(ir, t, bt, g, Spot::Enter(y)) && gnext_ok(ir, t, bt, g, Spot::Enter(y), e)),
        gnext_down(ir, t, Spot::Enter(y), e),
{
    reveal(next);
    let nodes = ir.nodes@;
    let es = gel(nodes);
    lemma_group_kid(nodes, y);
    let sp = spos(nodes, y);
    let ge = group_entry(ir, y, e);
    lemma_gentry(ir, t, bt, g, y, e);
    assert(next(ir, t, Spot::Enter(y), e) == Next::To(ge));
    // Its `)` is no `)?`.
    assert(gclose(es, sp) == gend(nodes, y - 1));
    assert(!gopt(es, sp));
    assert(gwalk(es, bt, g, sp) == (gwalk(es, bt, g, sp + 1) && gbars(es, bt, g, sp + 1)));
    assert forall|v: (Spot, bool)| #[trigger] succ(ir, t, (Spot::Enter(y), e), v) implies ge.contains(v) && gvalid(nodes, v.0) && gdown(nodes, Spot::Enter(y), v.0) by {}
    if gnext_ok(ir, t, bt, g, Spot::Enter(y), e) {
        assert forall|v: (Spot, bool)| #[trigger] ge.contains(v) implies gwalk(es, bt, g, gpos(nodes, v.0)) by {
            assert(succ(ir, t, (Spot::Enter(y), e), v));
        }
    }
}

/// The step from the start of an optional group, the repeat `y`: to the
/// start of each alternative of the group's body, and past the group
/// (upstream's `OP_BRAZERO`).
#[verifier::spinoff_prover]
proof fn lemma_genter_opt(ir: &Ir, t: &Tree, bt: Tok, g: bool, y: int, e: bool)
    requires
        glinked(ir, t),
        0 <= y < ir.nodes@.len(),
        igopt_at(ir.nodes@, y),
    ensures
        gwalk(gel(ir.nodes@), bt, g, gpos(ir.nodes@, Spot::Enter(y))) == (gok(ir, t, bt, g, Spot::Enter(y)) && gnext_ok(ir, t, bt, g, Spot::Enter(y), e)),
        gnext_down(ir, t, Spot::Enter(y), e),
{
    reveal(next);
    let nodes = ir.nodes@;
    let es = gel(nodes);
    lemma_opt_kid(nodes, y);
    let ch = y - 2;
    let sp = spos(nodes, y);
    let ge = group_entry(ir, y - 1, e);
    let after = (Spot::Leave(y), e);
    let ts = ge.push(after);
    lemma_gentry(ir, t, bt, g, y - 1, e);
    assert(!char_kind(&nodes[y - 1].kind));
    assert(next(ir, t, Spot::Enter(y), e) == Next::To(ts));
    // Its `)` is a `)?`, just before the repeat's end.
    assert(gclose(es, sp) == gend(nodes, ch));
    assert(gopt(es, sp));
    assert(gwalk(es, bt, g, sp) == (gwalk(es, bt, g, sp + 1) && gbars(es, bt, g, sp + 1) && gwalk(es, bt, g, gend(nodes, y))));
    assert forall|v: (Spot, bool)| #[trigger] ts.contains(v) <==> (ge.contains(v) || v == after) by {
        if ts.contains(v) {
            let i = choose|i: int| 0 <= i < ts.len() && ts[i] == v;
            if i < ge.len() {
                assert(ge[i] == ts[i]);
            }
        }
        if ge.contains(v) {
            let i = choose|i: int| 0 <= i < ge.len() && ge[i] == v;
            assert(ts[i] == ge[i]);
        }
        if v == after {
            assert(ts[ge.len() as int] == after);
        }
    }
    assert(ts.contains(after));
    assert forall|v: (Spot, bool)| #[trigger] succ(ir, t, (Spot::Enter(y), e), v) implies gvalid(nodes, v.0) && gdown(nodes, Spot::Enter(y), v.0) by {
        assert(ts.contains(v));
    }
    if gwalk(es, bt, g, sp) {
        assert forall|v: (Spot, bool)| #[trigger] succ(ir, t, (Spot::Enter(y), e), v) implies gwalk(es, bt, g, gpos(nodes, v.0)) by {
            assert(ts.contains(v));
        }
    }
    if gnext_ok(ir, t, bt, g, Spot::Enter(y), e) {
        assert forall|v: (Spot, bool)| #[trigger] ge.contains(v) implies gwalk(es, bt, g, gpos(nodes, v.0)) by {
            assert(ts.contains(v));
            assert(succ(ir, t, (Spot::Enter(y), e), v));
        }
        assert(succ(ir, t, (Spot::Enter(y), e), after));
    }
}

/// The step from the start of a repeat of an item: its item compared,
/// and when it may repeat no time, on past it.
#[verifier::spinoff_prover]
proof fn lemma_genter_rep(ir: &Ir, t: &Tree, bt: Tok, g: bool, y: int, e: bool)
    requires
        glinked(ir, t),
        0 <= y < ir.nodes@.len(),
        ir.nodes@[y].kind is Repeat,
        !igopt_at(ir.nodes@, y),
    ensures
        gwalk(gel(ir.nodes@), bt, g, gpos(ir.nodes@, Spot::Enter(y))) == (gok(ir, t, bt, g, Spot::Enter(y)) && gnext_ok(ir, t, bt, g, Spot::Enter(y), e)),
        gnext_down(ir, t, Spot::Enter(y), e),
        !repchild(ir.nodes@, y),
{
    reveal(next);
    let nodes = ir.nodes@;
    let es = gel(nodes);
    lemma_gtree_kind(nodes, y);
    let r = nodes[y].kind->Repeat_0;
    if repchild(nodes, y) {
        lemma_repchild(nodes, y);
    }
    lemma_gplace(nodes, y);
    reveal_with_fuel(cigt, 3);
    assert(cigt(nodes, y, 2) == seq![GTok::P(inode_tok(nodes, y))]);
    lemma_at_one(es, spos(nodes, y), GTok::P(inode_tok(nodes, y)));
    assert(char_kind(&nodes[r.child.spec_index() as int].kind));
    assert(next(ir, t, Spot::Enter(y), e) == Next::Compare(r.child.spec_index() as int, r.min == 0, Spot::Leave(y), e));
    assert(gend(nodes, y) == spos(nodes, y) + 1);
    assert forall|v: (Spot, bool)| #[trigger] succ(ir, t, (Spot::Enter(y), e), v) implies v == (Spot::Leave(y), e) && r.min == 0 by {}
    if r.min == 0 {
        assert(succ(ir, t, (Spot::Enter(y), e), (Spot::Leave(y), e)));
    }
}

/// The step from the start of an item: it is compared, and the walk
/// stops.
#[verifier::spinoff_prover]
proof fn lemma_genter_item(ir: &Ir, t: &Tree, bt: Tok, g: bool, y: int, e: bool)
    requires
        glinked(ir, t),
        0 <= y < ir.nodes@.len(),
        !(ir.nodes@[y].kind is Repeat),
        !(ir.nodes@[y].kind is Concat),
        !(ir.nodes@[y].kind is Group),
        !(ir.nodes@[y].kind is Capture),
        !(ir.nodes@[y].kind is Alternation),
        !repchild(ir.nodes@, y),
    ensures
        gwalk(gel(ir.nodes@), bt, g, gpos(ir.nodes@, Spot::Enter(y))) == (gok(ir, t, bt, g, Spot::Enter(y)) && gnext_ok(ir, t, bt, g, Spot::Enter(y), e)),
        gnext_down(ir, t, Spot::Enter(y), e),
{
    reveal(next);
    let nodes = ir.nodes@;
    let es = gel(nodes);
    lemma_gtree_sub(nodes, y);
    let l = choose|l: int| 0 <= l <= y && #[trigger] cigw(nodes, y, l, 2);
    reveal_with_fuel(cigw, 3);
    lemma_gplace(nodes, y);
    reveal_with_fuel(cigt, 3);
    if nodes[y].kind is Assertion {
        // An anchor: `^` refutes, `$` passes as `doll_apart` says.
        assert(cigt(nodes, y, 2) == seq![GTok::A(nodes[y].kind->Assertion_0)]);
        lemma_at_one(es, spos(nodes, y), GTok::A(nodes[y].kind->Assertion_0));
    } else {
        assert(ir_gitem(&nodes[y]));
        cg_pcre2_syntax::subset::lemma_gitem_item(&nodes[y]);
        assert(cigt(nodes, y, 2) == seq![GTok::P(inode_tok(nodes, y))]);
        lemma_at_one(es, spos(nodes, y), GTok::P(inode_tok(nodes, y)));
    }
    assert(next(ir, t, Spot::Enter(y), e) == Next::Compare(y, false, Spot::Leave(y), e));
}


/// A chain of alternatives' elements are its first `m`'s, then each
/// later one's after a `|` ([`carest`]).
proof fn lemma_igts_arest(nodes: Seq<Node>, bs: Seq<NodeId>, hi: int, m: int)
    requires
        1 <= m <= bs.len(),
        forall|j: int| 0 <= j < bs.len() ==> (#[trigger] bs[j]).spec_index() < hi,
    ensures
        cigts(nodes, bs, hi, 1) == cigts(nodes, bs.subrange(0, m), hi, 1) + carest(nodes, bs, m, hi),
    decreases bs.len() - m,
{
    if m == bs.len() {
        assert(bs.subrange(0, m) =~= bs);
        assert(carest(nodes, bs, m, hi) =~= Seq::<GTok>::empty());
        assert(cigts(nodes, bs, hi, 1) + Seq::<GTok>::empty() =~= cigts(nodes, bs, hi, 1));
    } else {
        lemma_igts_arest(nodes, bs, hi, m + 1);
        lemma_igts_next(nodes, bs, hi, 1, m);
        let a = cigts(nodes, bs.subrange(0, m), hi, 1);
        let g = cigt(nodes, bs[m].spec_index() as int, 1);
        let rest = carest(nodes, bs, m + 1, hi);
        assert(carest(nodes, bs, m, hi) == seq![GTok::Bar] + g + rest);
        assert(a + seq![GTok::Bar] + g + rest =~= a + (seq![GTok::Bar] + g + rest));
    }
}

/// An alternation's node is a group, unless it is the root.
proof fn lemma_alt_parent(nodes: Seq<Node>, p: int)
    requires
        gtree(nodes),
        0 <= p < nodes.len() - 1,
        nodes[p].kind is Alternation,
    ensures
        grp(&nodes[gpar(nodes, p)].kind),
{
    lemma_gtree_par(nodes, p);
    let q = gpar(nodes, p);
    let s = lemma_gtree_kid(nodes, q, kix(nodes, q, p));
    if !grp(&nodes[q].kind) {
        lemma_igw_body(nodes, p, s, kcls(&nodes[q].kind));
    }
}

/// A group's node is no repeat, unless the group is an optional one's.
proof fn lemma_group_parent(nodes: Seq<Node>, p: int)
    requires
        gtree(nodes),
        0 <= p < nodes.len() - 1,
        grp(&nodes[p].kind),
        !repchild(nodes, p),
    ensures
        !(nodes[gpar(nodes, p)].kind is Repeat),
{
    lemma_gtree_par(nodes, p);
    let q = gpar(nodes, p);
    lemma_gtree_kind(nodes, q);
    if nodes[q].kind is Repeat {
        assert(kids(&nodes[q].kind)[0].spec_index() == q - 1);
    }
}

/// The end of a node is just before a `)`, with the end of its group or
/// of the pattern after it, when the node is a body: the root, or a
/// group's body.
proof fn lemma_body_end(nodes: Seq<Node>, p: int)
    requires
        gtree(nodes),
        0 <= p < nodes.len(),
        !repchild(nodes, p),
        p == nodes.len() - 1 || grp(&nodes[gpar(nodes, p)].kind),
    ensures
        gend(nodes, p) < gel(nodes).len(),
        gel(nodes)[gend(nodes, p)] is Close,
{
    if p == nodes.len() - 1 {
        lemma_gplace(nodes, p);
    } else {
        lemma_gtree_par(nodes, p);
        let q = gpar(nodes, p);
        lemma_gtree_kind(nodes, q);
        assert(kids(&nodes[q].kind)[0].spec_index() == q - 1);
        if repchild(nodes, q) {
            lemma_repchild(nodes, q);
            lemma_opt_kid(nodes, q + 1);
        } else {
            lemma_group_kid(nodes, q);
        }
    }
}

/// The step from the end of a member of a sequence: to the start of the
/// next, at the same element, or to the end of the sequence. Each case is
/// proved on its own prover.
proof fn lemma_gleave_concat(ir: &Ir, t: &Tree, bt: Tok, g: bool, y: int, e: bool)
    requires
        glinked(ir, t),
        0 <= y < ir.nodes@.len() - 1,
        !repchild(ir.nodes@, y),
        ir.nodes@[gpar(ir.nodes@, y)].kind is Concat,
    ensures
        gwalk(gel(ir.nodes@), bt, g, gpos(ir.nodes@, Spot::Leave(y))) == (gok(ir, t, bt, g, Spot::Leave(y)) && gnext_ok(ir, t, bt, g, Spot::Leave(y), e)),
        gnext_down(ir, t, Spot::Leave(y), e),
{
    let nodes = ir.nodes@;
    lemma_gtree_par(nodes, y);
    let p = gpar(nodes, y);
    let j = kix(nodes, p, y);
    if j + 1 < nodes[p].kind->Concat_0@.len() {
        lemma_gleave_concat_next(ir, t, bt, g, y, e);
    } else {
        lemma_gleave_concat_last(ir, t, bt, g, y, e);
    }
}

/// [`lemma_gleave_concat`] for a member with another after it: to the
/// start of the next.
#[verifier::spinoff_prover]
proof fn lemma_gleave_concat_next(ir: &Ir, t: &Tree, bt: Tok, g: bool, y: int, e: bool)
    requires
        glinked(ir, t),
        0 <= y < ir.nodes@.len() - 1,
        !repchild(ir.nodes@, y),
        ir.nodes@[gpar(ir.nodes@, y)].kind is Concat,
        kix(ir.nodes@, gpar(ir.nodes@, y), y) + 1 < ir.nodes@[gpar(ir.nodes@, y)].kind->Concat_0@.len(),
    ensures
        gwalk(gel(ir.nodes@), bt, g, gpos(ir.nodes@, Spot::Leave(y))) == (gok(ir, t, bt, g, Spot::Leave(y)) && gnext_ok(ir, t, bt, g, Spot::Leave(y), e)),
        gnext_down(ir, t, Spot::Leave(y), e),
{
    reveal(next);
    let nodes = ir.nodes@;
    lemma_gtree_par(nodes, y);
    let p = gpar(nodes, y);
    let j = kix(nodes, p, y);
    let items = nodes[p].kind->Concat_0@;
    assert(t.parent@[y] == p);
    assert(t.parent@[y] != usize::MAX);
    assert(links_ok(t.parent@, t.next@, t.reachable@, t.pos@, ir, 0));
    assert(linked(t.pos@, t.next@, items, y));
    assert(t.pos@[y] == j);
    lemma_chain_kid(nodes, p, items, j);
    let s = lemma_gtree_kid(nodes, p, j);
    lemma_igw_body(nodes, y, s, 0);
    cg_pcre2_syntax::subset::lemma_cigt_class(nodes, y);
    lemma_igts_next(nodes, items, p, 0, j);
    lemma_gplace(nodes, y);
    let x = items[j + 1].spec_index() as int;
    lemma_chain_kid(nodes, p, items, j + 1);
    lemma_not_repchild(nodes, p, x);
    let s1 = lemma_gtree_kid(nodes, p, j + 1);
    lemma_igw_body(nodes, x, s1, 0);
    lemma_gplace(nodes, x);
    // The next member's elements start where this one's end.
    assert(spos(nodes, y) == spos(nodes, p) + koff(nodes, p, j));
    assert(kix(nodes, p, x) == j + 1);
    assert(spos(nodes, x) == spos(nodes, p) + koff(nodes, p, j + 1));
    assert(gend(nodes, y) == spos(nodes, x));
    assert(next(ir, t, Spot::Leave(y), e) == Next::To(seq![(Spot::Enter(x), e)]));
    assert(seq![(Spot::Enter(x), e)][0] == (Spot::Enter(x), e));
    assert(succ(ir, t, (Spot::Leave(y), e), (Spot::Enter(x), e)));
    assert forall|v: (Spot, bool)| #[trigger] succ(ir, t, (Spot::Leave(y), e), v) implies v == (Spot::Enter(x), e) by {}
}

/// [`lemma_gleave_concat`] for the last member: to the end of the
/// sequence.
#[verifier::spinoff_prover]
proof fn lemma_gleave_concat_last(ir: &Ir, t: &Tree, bt: Tok, g: bool, y: int, e: bool)
    requires
        glinked(ir, t),
        0 <= y < ir.nodes@.len() - 1,
        !repchild(ir.nodes@, y),
        ir.nodes@[gpar(ir.nodes@, y)].kind is Concat,
        kix(ir.nodes@, gpar(ir.nodes@, y), y) + 1 >= ir.nodes@[gpar(ir.nodes@, y)].kind->Concat_0@.len(),
    ensures
        gwalk(gel(ir.nodes@), bt, g, gpos(ir.nodes@, Spot::Leave(y))) == (gok(ir, t, bt, g, Spot::Leave(y)) && gnext_ok(ir, t, bt, g, Spot::Leave(y), e)),
        gnext_down(ir, t, Spot::Leave(y), e),
{
    reveal(next);
    let nodes = ir.nodes@;
    lemma_gtree_par(nodes, y);
    let p = gpar(nodes, y);
    let j = kix(nodes, p, y);
    let items = nodes[p].kind->Concat_0@;
    assert(t.parent@[y] == p);
    assert(t.parent@[y] != usize::MAX);
    assert(links_ok(t.parent@, t.next@, t.reachable@, t.pos@, ir, 0));
    assert(linked(t.pos@, t.next@, items, y));
    assert(t.pos@[y] == j);
    lemma_chain_kid(nodes, p, items, j);
    let s = lemma_gtree_kid(nodes, p, j);
    lemma_igw_body(nodes, y, s, 0);
    cg_pcre2_syntax::subset::lemma_cigt_class(nodes, y);
    lemma_igts_next(nodes, items, p, 0, j);
    lemma_gplace(nodes, y);
    lemma_gtree_kind(nodes, p);
    assert(items.subrange(0, j + 1) =~= items);
    assert(cigt(nodes, p, 2) == cigts(nodes, items, p, 0));
    if repchild(nodes, p) {
        lemma_repchild(nodes, p);
    }
    lemma_gplace(nodes, p);
    assert(next(ir, t, Spot::Leave(y), e) == Next::To(seq![(Spot::Leave(p), e)]));
    assert(seq![(Spot::Leave(p), e)][0] == (Spot::Leave(p), e));
    assert(succ(ir, t, (Spot::Leave(y), e), (Spot::Leave(p), e)));
    assert forall|v: (Spot, bool)| #[trigger] succ(ir, t, (Spot::Leave(y), e), v) implies v == (Spot::Leave(p), e) by {}
}

/// The step from the end of an alternative: to the end of the
/// alternation, at the next `)` of its group.
#[verifier::spinoff_prover]
proof fn lemma_gleave_alt(ir: &Ir, t: &Tree, bt: Tok, g: bool, y: int, e: bool)
    requires
        glinked(ir, t),
        0 <= y < ir.nodes@.len() - 1,
        !repchild(ir.nodes@, y),
        ir.nodes@[gpar(ir.nodes@, y)].kind is Alternation,
    ensures
        gwalk(gel(ir.nodes@), bt, g, gpos(ir.nodes@, Spot::Leave(y))) == (gok(ir, t, bt, g, Spot::Leave(y)) && gnext_ok(ir, t, bt, g, Spot::Leave(y), e)),
        gnext_down(ir, t, Spot::Leave(y), e),
{
    reveal(next);
    let nodes = ir.nodes@;
    let es = gel(nodes);
    lemma_gtree_par(nodes, y);
    let p = gpar(nodes, y);
    let j = kix(nodes, p, y);
    let bs = nodes[p].kind->Alternation_0@;
    assert(t.parent@[y] == p);
    assert(t.parent@[y] != usize::MAX);
    lemma_gtree_kind(nodes, p);
    lemma_chain_kid(nodes, p, bs, j);
    let s = lemma_gtree_kid(nodes, p, j);
    lemma_igw_body(nodes, y, s, 1);
    cg_pcre2_syntax::subset::lemma_cigt_class(nodes, y);
    lemma_igts_next(nodes, bs, p, 1, j);
    lemma_gplace(nodes, y);
    if repchild(nodes, p) {
        lemma_repchild(nodes, p);
    }
    lemma_gplace(nodes, p);
    assert(cigt(nodes, p, 2) == cigts(nodes, bs, p, 1));
    assert(next(ir, t, Spot::Leave(y), e) == Next::To(seq![(Spot::Leave(p), e)]));
    assert(seq![(Spot::Leave(p), e)][0] == (Spot::Leave(p), e));
    assert(succ(ir, t, (Spot::Leave(y), e), (Spot::Leave(p), e)));
    assert forall|v: (Spot, bool)| #[trigger] succ(ir, t, (Spot::Leave(y), e), v) implies v == (Spot::Leave(p), e) by {}
    if j + 1 == bs.len() {
        assert(bs.subrange(0, j + 1) =~= bs);
    } else {
        let sp = spos(nodes, p);
        let a = cigts(nodes, bs.subrange(0, j + 1), p, 1);
        let rest = carest(nodes, bs, j + 1, p);
        lemma_igts_arest(nodes, bs, p, j + 1);
        lemma_at_split(es, sp, a, rest);
        let m = gend(nodes, y);
        assert(m == sp + a.len());
        lemma_cskip_arest(nodes, es, bs, j + 1, p, m);
        let g1 = cigt(nodes, bs[j + 1].spec_index() as int, 1);
        let r2 = carest(nodes, bs, j + 2, p);
        assert(rest == seq![GTok::Bar] + g1 + r2);
        lemma_at_split(es, m, seq![GTok::Bar] + g1, r2);
        lemma_at_split(es, m, seq![GTok::Bar], g1);
        lemma_at_one(es, m, GTok::Bar);
        assert(gend(nodes, p) == m + rest.len());
        if p < nodes.len() - 1 {
            lemma_alt_parent(nodes, p);
        }
        lemma_body_end(nodes, p);
        assert(gcl(es, m, 0) == gcl(es, m + 1, 0));
        assert(gcl(es, m, 0) == gcl(es, gend(nodes, p), 0));
        assert(gcl(es, gend(nodes, p), 0) == gend(nodes, p));
    }
}

/// The step from the end of a group's body: a greedy repeat, and on from
/// the end of the group, past its `)`.
#[verifier::spinoff_prover]
proof fn lemma_gleave_group(ir: &Ir, t: &Tree, bt: Tok, g: bool, y: int, e: bool)
    requires
        glinked(ir, t),
        0 <= y < ir.nodes@.len() - 1,
        !repchild(ir.nodes@, y),
        grp(&ir.nodes@[gpar(ir.nodes@, y)].kind),
        !repchild(ir.nodes@, gpar(ir.nodes@, y)),
    ensures
        gwalk(gel(ir.nodes@), bt, g, gpos(ir.nodes@, Spot::Leave(y))) == (gok(ir, t, bt, g, Spot::Leave(y)) && gnext_ok(ir, t, bt, g, Spot::Leave(y), e)),
        gnext_down(ir, t, Spot::Leave(y), e),
{
    reveal(next);
    let nodes = ir.nodes@;
    let es = gel(nodes);
    lemma_gtree_par(nodes, y);
    let p = gpar(nodes, y);
    assert(t.parent@[y] == p);
    assert(t.parent@[y] != usize::MAX);
    lemma_gtree_kind(nodes, p);
    assert(kids(&nodes[p].kind)[0].spec_index() == p - 1);
    assert(y == p - 1);
    lemma_group_kid(nodes, p);
    lemma_gplace(nodes, p);
    if p < nodes.len() - 1 {
        lemma_group_parent(nodes, p);
        assert(t.parent@[p] == gpar(nodes, p));
    } else {
        assert(t.parent@[p] == usize::MAX);
    }
    assert(close_next(ir, t, p, e) == Next::To(seq![(Spot::Leave(p), e)]));
    assert(next(ir, t, Spot::Leave(y), e) == Next::To(seq![(Spot::Leave(p), e)]));
    assert(seq![(Spot::Leave(p), e)][0] == (Spot::Leave(p), e));
    assert(succ(ir, t, (Spot::Leave(y), e), (Spot::Leave(p), e)));
    assert forall|v: (Spot, bool)| #[trigger] succ(ir, t, (Spot::Leave(y), e), v) implies v == (Spot::Leave(p), e) by {}
}

/// The step from the end of an optional group's body, at its `)?`: a
/// greedy repeat, and on from the end of the optional group's repeat.
#[verifier::spinoff_prover]
proof fn lemma_gleave_opt(ir: &Ir, t: &Tree, bt: Tok, g: bool, y: int, e: bool)
    requires
        glinked(ir, t),
        0 <= y < ir.nodes@.len() - 1,
        !repchild(ir.nodes@, y),
        grp(&ir.nodes@[gpar(ir.nodes@, y)].kind),
        repchild(ir.nodes@, gpar(ir.nodes@, y)),
    ensures
        gwalk(gel(ir.nodes@), bt, g, gpos(ir.nodes@, Spot::Leave(y))) == (gok(ir, t, bt, g, Spot::Leave(y)) && gnext_ok(ir, t, bt, g, Spot::Leave(y), e)),
        gnext_down(ir, t, Spot::Leave(y), e),
{
    reveal(next);
    let nodes = ir.nodes@;
    lemma_gtree_par(nodes, y);
    let p = gpar(nodes, y);
    let k = p + 1;
    lemma_gtree_kind(nodes, p);
    assert(kids(&nodes[p].kind)[0].spec_index() == p - 1);
    lemma_repchild(nodes, p);
    assert(kid(nodes, p, y));
    lemma_opt_kid(nodes, k);
    assert(t.parent@[y] == p);
    assert(t.parent@[p] == k);
    let then = (Spot::Leave(k), e);
    assert(close_next(ir, t, p, e) == Next::To(seq![then]));
    assert(next(ir, t, Spot::Leave(y), e) == Next::To(seq![then]));
    assert(seq![then][0] == then);
    assert(succ(ir, t, (Spot::Leave(y), e), then));
    assert forall|v: (Spot, bool)| #[trigger] succ(ir, t, (Spot::Leave(y), e), v) implies v == then by {}
}

/// The step from the end of the pattern: a greedy repeat.
proof fn lemma_gleave_root(ir: &Ir, t: &Tree, bt: Tok, g: bool, e: bool)
    requires
        glinked(ir, t),
    ensures
        gwalk(gel(ir.nodes@), bt, g, gpos(ir.nodes@, Spot::Leave(ir.nodes@.len() - 1))) == (gok(ir, t, bt, g, Spot::Leave(ir.nodes@.len() - 1))
            && gnext_ok(ir, t, bt, g, Spot::Leave(ir.nodes@.len() - 1), e)),
        gnext_down(ir, t, Spot::Leave(ir.nodes@.len() - 1), e),
{
    reveal(next);
    let nodes = ir.nodes@;
    let r = nodes.len() - 1;
    let es = gel(nodes);
    assert(!repchild(nodes, r));
    lemma_body_end(nodes, r);
    lemma_gplace(nodes, r);
    assert(gend(nodes, r) + 1 == es.len());
    assert(gwalk(es, bt, g, es.len() as int) == g);
    assert(next(ir, t, Spot::Leave(r), e) == Next::Stop);
}

/// One step of the walk of a repeat of such a pattern, from a valid state
/// ([`gvalid`]): the walk over the elements from its position passes
/// exactly when the step passes ([`gok`]) and the walk from each state it
/// goes on to does; each is valid and further on ([`gdown`]).
pub(super) proof fn lemma_gstep(ir: &Ir, t: &Tree, bt: Tok, g: bool, s: Spot, e: bool)
    requires
        glinked(ir, t),
        gvalid(ir.nodes@, s),
    ensures
        gwalk(gel(ir.nodes@), bt, g, gpos(ir.nodes@, s)) == (gok(ir, t, bt, g, s) && gnext_ok(ir, t, bt, g, s, e)),
        gnext_down(ir, t, s, e),
{
    let nodes = ir.nodes@;
    match s {
        Spot::Enter(y) => match nodes[y].kind {
            NodeKind::Concat(_) => lemma_genter_concat(ir, t, bt, g, y, e),
            NodeKind::Group(_) | NodeKind::Capture { .. } => lemma_genter_group(ir, t, bt, g, y, e),
            NodeKind::Repeat(_) => if igopt_at(nodes, y) {
                lemma_genter_opt(ir, t, bt, g, y, e)
            } else {
                lemma_genter_rep(ir, t, bt, g, y, e)
            },
            _ => lemma_genter_item(ir, t, bt, g, y, e),
        },
        Spot::Leave(y) => {
            if y == nodes.len() - 1 {
                lemma_gleave_root(ir, t, bt, g, e);
            } else {
                lemma_gtree_par(nodes, y);
                let p = gpar(nodes, y);
                lemma_gtree_kind(nodes, p);
                if nodes[p].kind is Repeat {
                    assert(kids(&nodes[p].kind)[0].spec_index() == p - 1);
                } else if nodes[p].kind is Concat {
                    lemma_gleave_concat(ir, t, bt, g, y, e);
                } else if nodes[p].kind is Alternation {
                    lemma_gleave_alt(ir, t, bt, g, y, e);
                } else if repchild(nodes, p) {
                    lemma_gleave_opt(ir, t, bt, g, y, e);
                } else {
                    lemma_gleave_group(ir, t, bt, g, y, e);
                }
            }
        },
        Spot::Done(_) => {},
    }
}

/// A set of states closed under the walk's steps (each passed, with
/// every state it goes on to in the set), each valid and passing
/// ([`gok`]): the walk over the elements from each passes.
pub(super) proof fn lemma_gdone(
    ir: &Ir,
    t: &Tree,
    width: Width,
    b: Item,
    bt: Tok,
    g: bool,
    done: Set<(Spot, bool)>,
    d: (Spot, bool),
)
    requires
        glinked(ir, t),
        done.contains(d),
        forall|x: (Spot, bool)| #[trigger]
            done.contains(x) ==> ok_from(ir, t, width, b, x, done, Seq::<Frame>::empty()) && gvalid(ir.nodes@, x.0) && gok(
                ir,
                t,
                bt,
                g,
                x.0,
            ),
    ensures
        gwalk(gel(ir.nodes@), bt, g, gpos(ir.nodes@, d.0)),
    decreases gel(ir.nodes@).len() - gpos(ir.nodes@, d.0), gsm(ir.nodes@, d.0),
{
    lemma_gstep(ir, t, bt, g, d.0, d.1);
    lemma_gpos_le(ir.nodes@, d.0);
    assert forall|v: (Spot, bool)| #[trigger] succ(ir, t, (d.0, d.1), v) implies gwalk(gel(ir.nodes@), bt, g, gpos(ir.nodes@, v.0)) by {
        assert(ok_from(ir, t, Width::W8, b, d, done, Seq::<Frame>::empty()) || true);
        assert(ok_from(ir, t, width, b, d, done, Seq::<Frame>::empty()));
        match next(ir, t, d.0, d.1) {
            Next::Compare(_, _, s1, e1) => {
                assert(known(done, Seq::<Frame>::empty(), (s1, e1)));
            },
            Next::To(ts) => {
                let k = choose|k: int| 0 <= k < ts.len() && ts[k] == v;
                assert(known(done, Seq::<Frame>::empty(), ts[k]));
            },
            Next::Stop => {},
        }
        assert(done.contains(v));
        lemma_gdone(ir, t, width, b, bt, g, done, v);
    }
}

/// A valid state stands within the elements.
pub(super) proof fn lemma_gpos_le(nodes: Seq<Node>, s: Spot)
    requires
        gtree(nodes),
        gvalid(nodes, s),
    ensures
        0 <= gpos(nodes, s) <= gel(nodes).len(),
        0 <= gsm(nodes, s),
{
    match s {
        Spot::Enter(y) => lemma_gplace(nodes, y),
        Spot::Leave(y) => lemma_gplace(nodes, y),
        Spot::Done(_) => {},
    }
}


// ---- Auto-possessification of such a pattern ----

/// Node `e` of `a` after auto-possessification, when it is `on`: a
/// repeat it chooses ([`gchosen_at`] of the repeat's element, the
/// pattern's [`spos`]` - 1`) made possessive.
pub(super) open spec fn gmod(a: Seq<Node>, on: bool, e: int) -> Node {
    if on && a[e].kind is Repeat && gchosen_at(cigt(a, a.len() - 1, 2), spos(a, e) - 1) {
        pnode(a[e])
    } else {
        a[e]
    }
}

/// The elements `q`, from element `s` of `ts` on, after
/// auto-possessification of `ts`: each chosen repeat possessive.
pub(super) open spec fn pm(ts: Seq<GTok>, on: bool, s: int, q: Seq<GTok>) -> Seq<GTok> {
    Seq::new(q.len(), |i: int| if on && gchosen_at(ts, s + i) { gposs(q[i]) } else { q[i] })
}

/// [`pm`] of two runs one after the other.
proof fn lemma_pm_cat(ts: Seq<GTok>, on: bool, s: int, x: Seq<GTok>, y: Seq<GTok>)
    ensures
        pm(ts, on, s, x + y) == pm(ts, on, s, x) + pm(ts, on, s + x.len(), y),
{
    assert(pm(ts, on, s, x + y) =~= pm(ts, on, s, x) + pm(ts, on, s + x.len(), y));
}

/// [`pm`] leaves an element that is no repeat as it is.
proof fn lemma_pm_one(ts: Seq<GTok>, on: bool, s: int, x: GTok)
    requires
        !(x matches GTok::P(Tok::Rep(..))),
    ensures
        pm(ts, on, s, seq![x]) == seq![x],
{
    assert(gposs(x) == x);
    assert(pm(ts, on, s, seq![x]) =~= seq![x]);
}

/// `b` is `a` with repeats' greed changed alone, an optional group's
/// never.
pub(super) open spec fn greed_only(a: Seq<Node>, b: Seq<Node>) -> bool {
    &&& b.len() == a.len()
    &&& forall|e: int| 0 <= e < a.len() ==> #[trigger] b[e] == a[e] || (a[e].kind is Repeat && !igopt_at(a, e) && b[e] == pnode(a[e]))
}

/// A subtree is one of `b` as of `a` when only repeats' greed differs.
proof fn lemma_igw_greed(a: Seq<Node>, b: Seq<Node>, k: int, lo: int, c: int)
    requires
        greed_only(a, b),
        cigw(a, k, lo, c),
    ensures
        cigw(b, k, lo, c),
    decreases k, c, 0int,
{
    assert(b[k] == a[k] || (a[k].kind is Repeat && !igopt_at(a, k) && b[k] == pnode(a[k])));
    match a[k].kind {
        NodeKind::Alternation(bs) => {
            if c == 2 {
                lemma_igws_greed(a, b, bs@, lo, k, 1);
            } else {
                lemma_igw_body(a, k, lo, c);
            }
        },
        NodeKind::Concat(items) => {
            if c >= 1 {
                lemma_igws_greed(a, b, items@, lo, k, 0);
            } else {
                lemma_igw_body(a, k, lo, c);
            }
        },
        NodeKind::Group(_) | NodeKind::Capture { .. } => {
            if c >= 1 {
                lemma_igw_greed(a, b, k, lo, c - 1);
            } else {
                lemma_igw_greed(a, b, k - 1, lo, 2);
            }
        },
        NodeKind::Repeat(_) => {
            if c >= 1 {
                lemma_igw_greed(a, b, k, lo, c - 1);
            } else if igopt_at(a, k) {
                assert(b[k] == a[k]);
                assert(b[k - 1] == a[k - 1]);
                lemma_igw_greed(a, b, k - 1, lo, 0);
            } else {
                assert(b[k - 1] == a[k - 1]);
            }
        },
        _ => {
            if c >= 1 {
                lemma_igw_greed(a, b, k, lo, c - 1);
            }
        },
    }
}

/// [`lemma_igw_greed`] for a chain.
proof fn lemma_igws_greed(a: Seq<Node>, b: Seq<Node>, ids: Seq<NodeId>, lo: int, hi: int, c: int)
    requires
        greed_only(a, b),
        cigws(a, ids, lo, hi, c),
    ensures
        cigws(b, ids, lo, hi, c),
    decreases hi, c, ids.len(),
{
    if ids.len() > 0 {
        let x = ids.last().spec_index() as int;
        let s = igmid(ids.drop_last(), lo);
        lemma_igw_greed(a, b, x, s, c);
        lemma_igws_greed(a, b, ids.drop_last(), lo, s, c);
    }
}

/// The elements of subtree `k` after auto-possessification are its
/// elements with each chosen repeat possessive ([`pm`], from where they
/// are, [`spos`]).
proof fn lemma_gmod_t(a: Seq<Node>, b: Seq<Node>, on: bool, k: int, lo: int, c: int)
    requires
        gtree(a),
        cigw(a, k, lo, c),
        !repchild(a, k),
        b.len() == a.len(),
        forall|e: int| 0 <= e < a.len() ==> #[trigger] b[e] == gmod(a, on, e),
    ensures
        cigt(b, k, c) == pm(cigt(a, a.len() - 1, 2), on, spos(a, k) - 1, cigt(a, k, c)),
    decreases k, c, 0int,
{
    let ts = cigt(a, a.len() - 1, 2);
    let s = spos(a, k) - 1;
    assert(b[k] == gmod(a, on, k));
    match a[k].kind {
        NodeKind::Alternation(bs) => {
            if c == 2 {
                lemma_gmod_ts(a, b, on, k, 1, bs@.len() as int);
                assert(bs@.subrange(0, bs@.len() as int) =~= bs@);
            } else {
                lemma_igw_body(a, k, lo, c);
            }
        },
        NodeKind::Concat(items) => {
            if c >= 1 {
                lemma_gmod_ts(a, b, on, k, 0, items@.len() as int);
                assert(items@.subrange(0, items@.len() as int) =~= items@);
            } else {
                lemma_igw_body(a, k, lo, c);
            }
        },
        NodeKind::Group(_) | NodeKind::Capture { .. } => {
            if c >= 1 {
                lemma_gmod_t(a, b, on, k, lo, c - 1);
            } else {
                lemma_gtree_kind(a, k);
                lemma_chain_kid_one(a, k);
                lemma_not_repchild(a, k, k - 1);
                lemma_gmod_t(a, b, on, k - 1, lo, 2);
                let g = cigt(a, k - 1, 2);
                lemma_pm_cat(ts, on, s, seq![GTok::Open(a[k].kind is Capture)] + g, seq![GTok::Close(false)]);
                lemma_pm_cat(ts, on, s, seq![GTok::Open(a[k].kind is Capture)], g);
                lemma_pm_one(ts, on, s, GTok::Open(a[k].kind is Capture));
                lemma_pm_one(ts, on, s + 1 + g.len(), GTok::Close(false));
            }
        },
        NodeKind::Repeat(r) => {
            if c >= 1 {
                lemma_gmod_t(a, b, on, k, lo, c - 1);
            } else if igopt_at(a, k) {
                // An optional group: no candidate, its body's repeats
                // chosen as they are.
                lemma_gdec(a, k);
                lemma_opt_kid(a, k);
                assert(b[k] == a[k]);
                assert(b[k - 1] == gmod(a, on, k - 1));
                reveal_with_fuel(cigw, 2);
                lemma_gmod_t(a, b, on, k - 2, lo, 2);
                let g = cigt(a, k - 2, 2);
                reveal_with_fuel(cigt, 4);
                assert(cigt(a, k, 0) == seq![GTok::Open(a[k - 1].kind is Capture)] + g + seq![GTok::Close(true)]);
                lemma_pm_cat(ts, on, s, seq![GTok::Open(a[k - 1].kind is Capture)] + g, seq![GTok::Close(true)]);
                lemma_pm_cat(ts, on, s, seq![GTok::Open(a[k - 1].kind is Capture)], g);
                lemma_pm_one(ts, on, s, GTok::Open(a[k - 1].kind is Capture));
                lemma_pm_one(ts, on, s + 1 + g.len(), GTok::Close(true));
            } else {
                assert(b[k - 1] == gmod(a, on, k - 1));
                assert(pm(ts, on, s, seq![GTok::P(inode_tok(a, k))]) =~= seq![GTok::P(inode_tok(b, k))]);
            }
        },
        _ => {
            if c >= 1 {
                lemma_gmod_t(a, b, on, k, lo, c - 1);
            } else if a[k].kind is Assertion {
                lemma_pm_one(ts, on, s, GTok::A(a[k].kind->Assertion_0));
            } else {
                cg_pcre2_syntax::subset::lemma_gitem_item(&a[k]);
                lemma_pm_one(ts, on, s, GTok::P(inode_tok(a, k)));
            }
        },
    }
}

/// [`lemma_gmod_t`] for the first `m` children of `p`, read at class
/// `c`.
proof fn lemma_gmod_ts(a: Seq<Node>, b: Seq<Node>, on: bool, p: int, c: int, m: int)
    requires
        gtree(a),
        0 <= p < a.len(),
        a[p].kind is Concat || a[p].kind is Alternation,
        c == kcls(&a[p].kind),
        0 <= m <= kids(&a[p].kind).len(),
        b.len() == a.len(),
        forall|e: int| 0 <= e < a.len() ==> #[trigger] b[e] == gmod(a, on, e),
    ensures
        cigts(b, kids(&a[p].kind).subrange(0, m), p, c) == pm(
            cigt(a, a.len() - 1, 2),
            on,
            spos(a, p) - 1,
            cigts(a, kids(&a[p].kind).subrange(0, m), p, c),
        ),
    decreases p, c, m,
{
    let ts = cigt(a, a.len() - 1, 2);
    let ids = kids(&a[p].kind);
    let s = spos(a, p) - 1;
    if m == 0 {
        assert(ids.subrange(0, 0) =~= Seq::<NodeId>::empty());
        assert(pm(ts, on, s, Seq::empty()) =~= Seq::<GTok>::empty());
    } else {
        let j = m - 1;
        let x = ids[j].spec_index() as int;
        lemma_chain_kid(a, p, ids, j);
        let sx = lemma_gtree_kid(a, p, j);
        lemma_not_repchild(a, p, x);
        lemma_gmod_ts(a, b, on, p, c, j);
        lemma_gmod_t(a, b, on, x, sx, c);
        lemma_igts_next(a, ids, p, c, j);
        lemma_igts_next(b, ids, p, c, j);
        let pa = cigts(a, ids.subrange(0, j), p, c);
        let bar: Seq<GTok> = if cbar(c, j) == 1 { seq![GTok::Bar] } else { Seq::empty() };
        let g = cigt(a, x, c);
        lemma_pm_cat(ts, on, s, pa + bar, g);
        lemma_pm_cat(ts, on, s, pa, bar);
        if cbar(c, j) == 1 {
            lemma_pm_one(ts, on, s + pa.len(), GTok::Bar);
        } else {
            assert(pm(ts, on, s + pa.len(), bar) =~= bar);
        }
    }
}

/// Auto-possessification of such a pattern: changing the chosen repeats'
/// greed ([`gmod`]) leaves such a pattern, of the possessed elements
/// ([`gpossessed`]).
pub(super) proof fn lemma_gmod(a: Seq<Node>, b: Seq<Node>, on: bool)
    requires
        gtree(a),
        b.len() == a.len(),
        forall|e: int| 0 <= e < a.len() ==> #[trigger] b[e] == gmod(a, on, e),
    ensures
        cigw(b, b.len() - 1, 0, 2),
        cigt(b, b.len() - 1, 2) == gpossessed(cigt(a, a.len() - 1, 2), on),
{
    reveal(gtree);
    let r = a.len() - 1;
    let ts = cigt(a, r, 2);
    assert(greed_only(a, b)) by {
        assert forall|e: int| 0 <= e < a.len() implies #[trigger] b[e] == a[e] || (a[e].kind is Repeat && !igopt_at(a, e) && b[e] == pnode(a[e])) by {
            assert(b[e] == gmod(a, on, e));
            if a[e].kind is Repeat {
                lemma_gdec(a, e);
            }
        }
    }
    lemma_igw_greed(a, b, r, 0, 2);
    assert(!repchild(a, r));
    lemma_gmod_t(a, b, on, r, 0, 2);
    assert(spos(a, r) == 1);
    assert(pm(ts, on, 0, ts) =~= gpossessed(ts, on));
}

// ---- A mask of such a pattern's repeated pieces ----

/// How many repeated pieces the elements `q` have, an optional group's
/// `)?` none ([`crate::direct::grp::gmask_toks`]).
pub(super) open spec fn gnr(q: Seq<GTok>) -> int {
    crate::direct::reps_before(crate::direct::grp::gmask_toks(q), q.len() as int)
}

/// The elements `q`, their repeated pieces ranked from `r` on: each whose
/// bit of `m` is set at its rank made possessive.
pub(super) open spec fn gmk(q: Seq<GTok>, m: u64, r: int) -> Seq<GTok> {
    Seq::new(
        q.len(),
        |i: int|
            if crate::direct::grp::gmask_toks(q)[i] is Rep && crate::direct::bit(m, r + crate::direct::reps_before(crate::direct::grp::gmask_toks(q), i)) {
                gposs(q[i])
            } else {
                q[i]
            },
    )
}

/// The repeats among the first `i` of `x + y`, `i` within `x`, are `x`'s.
proof fn lemma_reps_cat_l(x: Seq<Tok>, y: Seq<Tok>, i: int)
    requires
        0 <= i <= x.len(),
    ensures
        crate::direct::reps_before(x + y, i) == crate::direct::reps_before(x, i),
    decreases i,
{
    if i > 0 {
        lemma_reps_cat_l(x, y, i - 1);
        assert((x + y)[i - 1] == x[i - 1]);
    }
}

/// The repeats among the first `x.len() + i` of `x + y` are `x`'s and
/// those among the first `i` of `y`.
proof fn lemma_reps_cat_r(x: Seq<Tok>, y: Seq<Tok>, i: int)
    requires
        0 <= i <= y.len(),
    ensures
        crate::direct::reps_before(x + y, x.len() + i) == crate::direct::reps_before(x, x.len() as int)
            + crate::direct::reps_before(y, i),
    decreases i,
{
    if i > 0 {
        lemma_reps_cat_r(x, y, i - 1);
        assert((x + y)[x.len() + i - 1] == y[i - 1]);
    } else {
        lemma_reps_cat_l(x, y, x.len() as int);
    }
}

/// [`gmk`] and [`gnr`] of two runs one after the other.
proof fn lemma_gmk_cat(x: Seq<GTok>, y: Seq<GTok>, m: u64, r: int)
    ensures
        gmk(x + y, m, r) == gmk(x, m, r) + gmk(y, m, r + gnr(x)),
        gnr(x + y) == gnr(x) + gnr(y),
{
    let tx = crate::direct::grp::gmask_toks(x);
    let ty = crate::direct::grp::gmask_toks(y);
    assert(crate::direct::grp::gmask_toks(x + y) =~= tx + ty);
    assert forall|i: int| 0 <= i < x.len() + y.len() implies #[trigger] gmk(x + y, m, r)[i] == (gmk(x, m, r) + gmk(y, m, r + gnr(x)))[i] by {
        if i < x.len() {
            lemma_reps_cat_l(tx, ty, i);
        } else {
            lemma_reps_cat_r(tx, ty, i - x.len());
        }
    }
    assert(gmk(x + y, m, r) =~= gmk(x, m, r) + gmk(y, m, r + gnr(x)));
    lemma_reps_cat_r(tx, ty, y.len() as int);
}

/// [`gmk`] and [`gnr`] of one element: a repeated piece, made possessive
/// when bit `r` is set, or any other, as it is.
proof fn lemma_gmk_one(x: GTok, m: u64, r: int)
    ensures
        gmk(seq![x], m, r) == seq![
            if crate::direct::grp::gmask_toks(seq![x])[0] is Rep && crate::direct::bit(m, r) {
                gposs(x)
            } else {
                x
            },
        ],
        gnr(seq![x]) == if crate::direct::grp::gmask_toks(seq![x])[0] is Rep {
            1int
        } else {
            0int
        },
{
    reveal_with_fuel(crate::direct::reps_before, 2);
    assert(gmk(seq![x], m, r) =~= seq![
        if crate::direct::grp::gmask_toks(seq![x])[0] is Rep && crate::direct::bit(m, r) {
            gposs(x)
        } else {
            x
        },
    ]);
}

/// [`gmk`] of no element.
proof fn lemma_gmk_none(m: u64, r: int)
    ensures
        gmk(Seq::empty(), m, r) == Seq::<GTok>::empty(),
        gnr(Seq::empty()) == 0,
{
    assert(gmk(Seq::empty(), m, r) =~= Seq::<GTok>::empty());
}

/// `b` is `a` with the item repeats [`super::gmark`] marks made
/// possessive.
pub(super) open spec fn gmarked(a: Seq<Node>, b: Seq<Node>, m: u64) -> bool {
    &&& b.len() == a.len()
    &&& forall|e: int| 0 <= e < a.len() ==> #[trigger] b[e] == super::gmark(a, m, e)
}

/// The elements of subtree `k` (class `c`, nodes `lo` to `k`) of `a`
/// marked by `m` ([`gmarked`]) are its elements with the repeated pieces
/// whose bits are set made possessive, ranked from the item repeats
/// before `lo` ([`super::icount`]), as many of them as it has nodes that
/// repeat an item.
proof fn lemma_gmark_t(a: Seq<Node>, b: Seq<Node>, m: u64, k: int, lo: int, c: int)
    requires
        cigw(a, k, lo, c),
        gmarked(a, b, m),
    ensures
        cigt(b, k, c) == gmk(cigt(a, k, c), m, super::icount(a, lo)),
        super::icount(a, k + 1) - super::icount(a, lo) == gnr(cigt(a, k, c)),
    decreases k, c, 0int,
{
    lemma_igw_body(a, k, lo, c);
    let r = super::icount(a, lo);
    assert(b[k] == super::gmark(a, m, k));
    match a[k].kind {
        NodeKind::Alternation(bs) => {
            lemma_gmark_ts(a, b, m, bs@, lo, k, 1);
        },
        NodeKind::Concat(items) => {
            lemma_gmark_ts(a, b, m, items@, lo, k, 0);
        },
        NodeKind::Group(_) | NodeKind::Capture { .. } => {
            if c >= 1 {
                lemma_gmark_t(a, b, m, k, lo, c - 1);
            } else {
                lemma_gmark_t(a, b, m, k - 1, lo, 2);
                reveal_with_fuel(cigt, 2);
                lemma_gmk_wrap(GTok::Open(a[k].kind is Capture), cigt(a, k - 1, 2), GTok::Close(false), m, r);
            }
        },
        NodeKind::Repeat(_) => {
            if c >= 1 {
                lemma_gmark_t(a, b, m, k, lo, c - 1);
            } else if cg_pcre2_syntax::subset::igopt_at(a, k) {
                // An optional group: its `)?` takes no bit, its body's
                // repeated pieces theirs.
                reveal_with_fuel(cigw, 2);
                lemma_gmark_t(a, b, m, k - 2, lo, 2);
                lemma_gmark_opt(a, b, m, k, r);
            } else {
                lemma_gmark_item(a, b, m, k, r);
            }
        },
        _ => {
            if c >= 1 {
                lemma_gmark_t(a, b, m, k, lo, c - 1);
            } else if a[k].kind is Assertion {
                reveal_with_fuel(cigt, 3);
                lemma_gmk_one(GTok::A(a[k].kind->Assertion_0), m, r);
            } else {
                reveal_with_fuel(cigt, 3);
                cg_pcre2_syntax::subset::lemma_gitem_item(&a[k]);
                lemma_gmk_one(GTok::P(inode_tok(a, k)), m, r);
            }
        },
    }
}

/// [`gmk`] and [`gnr`] of a body between an opening and a closing element,
/// neither a piece: the body's, between them.
proof fn lemma_gmk_wrap(o: GTok, g: Seq<GTok>, cl: GTok, m: u64, r: int)
    requires
        !(o is P),
        !(cl is P),
    ensures
        gmk(seq![o] + g + seq![cl], m, r) == seq![o] + gmk(g, m, r) + seq![cl],
        gnr(seq![o] + g + seq![cl]) == gnr(g),
{
    lemma_gmk_cat(seq![o] + g, seq![cl], m, r);
    lemma_gmk_cat(seq![o], g, m, r);
    lemma_gmk_one(o, m, r);
    lemma_gmk_one(cl, m, r + gnr(g));
}

/// [`lemma_gmark_t`]'s optional group at `k`, its body's elements marked
/// from rank `r`: its `)?` takes no bit and is no item repeat.
proof fn lemma_gmark_opt(a: Seq<Node>, b: Seq<Node>, m: u64, k: int, r: int)
    requires
        cg_pcre2_syntax::subset::igopt_at(a, k),
        gmarked(a, b, m),
        k >= 2,
        a[k - 1].kind is Group || a[k - 1].kind is Capture,
        cg_pcre2_syntax::subset::igch(a[k - 1].kind) == k - 2,
        cigt(b, k - 2, 2) == gmk(cigt(a, k - 2, 2), m, r),
    ensures
        cigt(b, k, 0) == gmk(cigt(a, k, 0), m, r),
        gnr(cigt(a, k, 0)) == gnr(cigt(a, k - 2, 2)),
        super::icount(a, k + 1) == super::icount(a, k - 1),
{
    assert(b[k] == super::gmark(a, m, k));
    assert(b[k] == a[k]);
    assert(b[k - 1] == super::gmark(a, m, k - 1));
    assert(b[k - 1] == a[k - 1]);
    assert(cg_pcre2_syntax::subset::igopt_at(b, k));
    let g = cigt(a, k - 2, 2);
    reveal_with_fuel(cigt, 4);
    assert(cigt(a, k, 0) == seq![GTok::Open(a[k - 1].kind is Capture)] + g + seq![GTok::Close(true)]);
    assert(cigt(b, k, 0) == seq![GTok::Open(a[k - 1].kind is Capture)] + cigt(b, k - 2, 2) + seq![GTok::Close(true)]);
    lemma_gmk_wrap(GTok::Open(a[k - 1].kind is Capture), g, GTok::Close(true), m, r);
    reveal_with_fuel(super::icount, 2);
}

/// [`lemma_gmark_t`]'s repeat of an item at `k`, ranked `r`: one repeated
/// piece, made possessive when bit `r` is set.
proof fn lemma_gmark_item(a: Seq<Node>, b: Seq<Node>, m: u64, k: int, r: int)
    requires
        cigw(a, k, k - 1, 0),
        a[k].kind is Repeat,
        !cg_pcre2_syntax::subset::igopt_at(a, k),
        gmarked(a, b, m),
        r == super::icount(a, k - 1),
    ensures
        cigt(b, k, 0) == gmk(cigt(a, k, 0), m, r),
        super::icount(a, k + 1) - r == gnr(cigt(a, k, 0)),
{
    assert(cg_pcre2_syntax::subset::inodes_rep_at(a, k));
    assert(!(a[k - 1].kind is Repeat));
    assert(b[k - 1] == super::gmark(a, m, k - 1));
    assert(b[k - 1] == a[k - 1]);
    assert(b[k] == super::gmark(a, m, k));
    reveal_with_fuel(cigt, 3);
    let x = GTok::P(inode_tok(a, k));
    lemma_gmk_one(x, m, r);
    assert(crate::direct::grp::gmask_toks(seq![x])[0] is Rep);
    reveal_with_fuel(super::icount, 2);
    assert(super::icount(a, k) == r);
    assert(cigt(b, k, 0) =~= gmk(seq![x], m, r));
}

/// [`lemma_gmark_t`] for a chain of subtrees, nodes `lo` to just before
/// `hi`.
proof fn lemma_gmark_ts(a: Seq<Node>, b: Seq<Node>, m: u64, ids: Seq<NodeId>, lo: int, hi: int, c: int)
    requires
        cigws(a, ids, lo, hi, c),
        gmarked(a, b, m),
    ensures
        cigts(b, ids, hi, c) == gmk(cigts(a, ids, hi, c), m, super::icount(a, lo)),
        super::icount(a, hi) - super::icount(a, lo) == gnr(cigts(a, ids, hi, c)),
    decreases hi, c, ids.len(),
{
    let r = super::icount(a, lo);
    if ids.len() > 0 {
        let d = ids.drop_last();
        let x = ids.last().spec_index() as int;
        let s = igmid(d, lo);
        lemma_gmark_ts(a, b, m, d, lo, s, c);
        lemma_gmark_t(a, b, m, x, s, c);
        lemma_chain_rising(a, d, lo, s, c);
        lemma_cigts_hi(a, d, s, hi, c);
        lemma_cigts_hi(b, d, s, hi, c);
        let pa = cigts(a, d, hi, c);
        let bar: Seq<GTok> = if c == 1 && ids.len() > 1 { seq![GTok::Bar] } else { Seq::empty() };
        let g = cigt(a, x, c);
        assert(cigts(a, ids, hi, c) == pa + bar + g);
        assert(cigts(b, ids, hi, c) == cigts(b, d, hi, c) + bar + cigt(b, x, c));
        lemma_gmk_cat(pa + bar, g, m, r);
        lemma_gmk_cat(pa, bar, m, r);
        if bar.len() == 1 {
            lemma_gmk_one(GTok::Bar, m, r + gnr(pa));
        } else {
            assert(bar =~= Seq::<GTok>::empty());
            lemma_gmk_none(m, r + gnr(pa));
        }
    } else {
        lemma_gmk_none(m, r);
    }
}

/// Two runs of tokens, repeats at the same places, have as many repeats
/// before each place.
proof fn lemma_reps_same(x: Seq<Tok>, y: Seq<Tok>, i: int)
    requires
        0 <= i <= x.len(),
        y.len() == x.len(),
        forall|j: int| 0 <= j < x.len() ==> (#[trigger] x[j] is Rep) == (y[j] is Rep),
    ensures
        crate::direct::reps_before(x, i) == crate::direct::reps_before(y, i),
    decreases i,
{
    if i > 0 {
        lemma_reps_same(x, y, i - 1);
        assert((x[i - 1] is Rep) == (y[i - 1] is Rep));
    }
}

/// Such a pattern has as many item repeats ([`super::icount`]) as the
/// mask of its possessed elements' repeated pieces counts
/// ([`crate::direct::grp::gmask_is`]), so the setter takes that mask.
pub(super) proof fn lemma_gcount(a: Seq<Node>, m: u64, n: u32, on: bool)
    requires
        a.len() >= 1,
        cigw(a, a.len() - 1, 0, 2),
        crate::direct::grp::gmask_is(gpossessed(cigt(a, a.len() - 1, 2), on), Some((m, n))),
    ensures
        super::icount(a, a.len() as int) == n,
{
    let b = Seq::new(a.len(), |e: int| super::gmark(a, m, e));
    lemma_gmark_t(a, b, m, a.len() - 1, 0, 2);
    let ts = cigt(a, a.len() - 1, 2);
    let tt = crate::direct::grp::gmask_toks(ts);
    let tp = crate::direct::grp::gmask_toks(gpossessed(ts, on));
    assert forall|j: int| 0 <= j < tt.len() implies (#[trigger] tt[j] is Rep) == (tp[j] is Rep) by {}
    lemma_reps_same(tt, tp, tt.len() as int);
    assert(super::icount(a, 0) == 0);
}

/// Such a pattern marked by the mask of its possessed elements' repeated
/// pieces ([`crate::direct::grp::gmask_is`]) is one of the possessed elements:
/// a bit set is a repeat auto-possessification chooses or one written
/// possessive, a bit clear one it leaves.
pub(super) proof fn lemma_gmark(a: Seq<Node>, b: Seq<Node>, m: u64, n: u32, on: bool)
    requires
        a.len() >= 1,
        cigw(a, a.len() - 1, 0, 2),
        gmarked(a, b, m),
        crate::direct::grp::gmask_is(gpossessed(cigt(a, a.len() - 1, 2), on), Some((m, n))),
    ensures
        cigw(b, b.len() - 1, 0, 2),
        cigt(b, b.len() - 1, 2) == gpossessed(cigt(a, a.len() - 1, 2), on),
{
    let r = a.len() - 1;
    let ts = cigt(a, r, 2);
    let ps = gpossessed(ts, on);
    let tt = crate::direct::grp::gmask_toks(ts);
    let tp = crate::direct::grp::gmask_toks(ps);
    assert(greed_only(a, b)) by {
        assert forall|e: int| 0 <= e < a.len() implies #[trigger] b[e] == a[e] || (a[e].kind is Repeat && !igopt_at(a, e) && b[e]
            == pnode(a[e])) by {
            assert(b[e] == super::gmark(a, m, e));
        }
    }
    lemma_igw_greed(a, b, r, 0, 2);
    lemma_gmark_t(a, b, m, r, 0, 2);
    assert(super::icount(a, 0) == 0);
    assert forall|j: int| 0 <= j < tt.len() implies (#[trigger] tt[j] is Rep) == (tp[j] is Rep) by {}
    assert forall|i: int| 0 <= i < ts.len() implies #[trigger] gmk(ts, m, 0)[i] == ps[i] by {
        if tt[i] is Rep {
            lemma_reps_same(tt, tp, i);
            assert(tp[i] is Rep);
            assert(crate::direct::reps_before(tp, i) < 64 && crate::direct::bit(m, crate::direct::reps_before(tp, i))
                == crate::direct::rep_poss(tp[i]));
        }
    }
    assert(gmk(ts, m, 0) =~= ps);
}

/// Repeats in increasing order below `k` number at most [`rep_count`].
pub(super) proof fn lemma_rep_count(nodes: Seq<Node>, c: Seq<NodeId>, k: int)
    requires
        0 <= k,
        forall|i: int, j: int| 0 <= i < j < c.len() ==> (#[trigger] c[i]).spec_index() < (#[trigger] c[j]).spec_index(),
        forall|i: int| 0 <= i < c.len() ==> (#[trigger] c[i]).spec_index() < k && nodes[c[i].spec_index() as int].kind is Repeat,
    ensures
        c.len() <= rep_count(nodes, k),
        0 <= rep_count(nodes, k) <= k,
    decreases k,
{
    if k > 0 {
        if c.len() > 0 && c.last().spec_index() == k - 1 {
            let d = c.drop_last();
            assert forall|i: int| 0 <= i < d.len() implies (#[trigger] d[i]).spec_index() < k - 1 && nodes[d[i].spec_index() as int].kind is Repeat by {
                assert(d[i] == c[i]);
                assert(c[i].spec_index() < c[c.len() - 1].spec_index());
            }
            assert forall|i: int, j: int| 0 <= i < j < d.len() implies (#[trigger] d[i]).spec_index() < (#[trigger] d[j]).spec_index() by {
                assert(d[i] == c[i] && d[j] == c[j]);
            }
            lemma_rep_count(nodes, d, k - 1);
            assert(nodes[c[c.len() - 1].spec_index() as int].kind is Repeat);
        } else {
            assert forall|i: int| 0 <= i < c.len() implies (#[trigger] c[i]).spec_index() < k - 1 && nodes[c[i].spec_index() as int].kind is Repeat by {
                if c[i].spec_index() == k - 1 {
                    if i < c.len() - 1 {
                        assert(c[i].spec_index() < c[c.len() - 1].spec_index());
                    }
                }
            }
            lemma_rep_count(nodes, c, k - 1);
        }
    }
}


// ---- What the walker meets ----

/// Every node of such a tree is a sequence, an alternation, a group, a
/// repeat (of an item, or an optional group), an item ([`ir_gitem`]) or
/// an anchor ([`ir_anc`]).
pub(super) proof fn lemma_gkind(nodes: Seq<Node>, y: int)
    requires
        gtree(nodes),
        0 <= y < nodes.len(),
    ensures
        nodes[y].kind is Concat || nodes[y].kind is Alternation || grp(&nodes[y].kind) || nodes[y].kind is Repeat
            || ir_gitem(&nodes[y]) || ir_anc(&nodes[y]),
        nodes[y].kind is Assertion ==> ir_anc(&nodes[y]),
        nodes[y].kind is Repeat ==> (cg_pcre2_syntax::subset::inodes_rep_at(nodes, y) || igopt_at(nodes, y)) && !repchild(nodes, y),
        grp(&nodes[y].kind) ==> igch(nodes[y].kind) == y - 1,
{
    lemma_gtree_sub(nodes, y);
    let l = choose|l: int| 0 <= l <= y && #[trigger] cigw(nodes, y, l, 2);
    reveal_with_fuel(cigw, 3);
    if nodes[y].kind is Repeat && repchild(nodes, y) {
        lemma_repchild(nodes, y);
    }
}

/// The node of a node that is no repeat's item: a sequence, an
/// alternation or a group, and a group's own node no repeat but an
/// optional group's, of at most one.
pub(super) proof fn lemma_gpar_kind(nodes: Seq<Node>, y: int)
    requires
        gtree(nodes),
        0 <= y < nodes.len() - 1,
        !repchild(nodes, y),
    ensures
        nodes[gpar(nodes, y)].kind is Concat || nodes[gpar(nodes, y)].kind is Alternation || grp(&nodes[gpar(nodes, y)].kind),
        grp(&nodes[gpar(nodes, y)].kind) && gpar(nodes, y) < nodes.len() - 1 && nodes[gpar(nodes, gpar(nodes, y))].kind is Repeat
            ==> nodes[gpar(nodes, gpar(nodes, y))].kind->Repeat_0.max == Some(1u32),
{
    lemma_gtree_par(nodes, y);
    let p = gpar(nodes, y);
    lemma_gtree_kind(nodes, p);
    if nodes[p].kind is Repeat {
        assert(kids(&nodes[p].kind)[0].spec_index() == p - 1);
    }
    if grp(&nodes[p].kind) && p < nodes.len() - 1 {
        if repchild(nodes, p) {
            assert(kid(nodes, p, y));
            lemma_repchild(nodes, p);
            lemma_opt_kid(nodes, p + 1);
        } else {
            lemma_group_parent(nodes, p);
        }
    }
}

/// A repeat of such a tree chosen by auto-possessification
/// ([`gchosen_at`] of its element): one of an item, no possessive one nor
/// of a fixed count, whose walk from its end passes for its item's token;
/// an optional group never.
pub(super) proof fn lemma_gdec(nodes: Seq<Node>, x: int)
    requires
        gtree(nodes),
        0 <= x < nodes.len(),
        nodes[x].kind is Repeat,
    ensures
        igopt_at(nodes, x) ==> !gchosen_at(cigt(nodes, nodes.len() - 1, 2), spos(nodes, x) - 1),
        !igopt_at(nodes, x) ==> gchosen_at(cigt(nodes, nodes.len() - 1, 2), spos(nodes, x) - 1) == (rep_cand(inode_tok(nodes, x))
            && gwalk(gel(nodes), child_tok_of(nodes, x), nodes[x].kind->Repeat_0.greed == Greed::Greedy, gend(nodes, x))),
        !igopt_at(nodes, x) ==> gend(nodes, x) == spos(nodes, x) + 1,
        nodes[x].kind->Repeat_0.child.spec_index() == x - 1,
        !repchild(nodes, x),
{
    lemma_gkind(nodes, x);
    lemma_gtree_kind(nodes, x);
    lemma_gplace(nodes, x);
    let ts = cigt(nodes, nodes.len() - 1, 2);
    let es = gel(nodes);
    if igopt_at(nodes, x) {
        lemma_opt_kid(nodes, x);
        assert(ts[spos(nodes, x) - 1] == es[spos(nodes, x)]);
    } else {
        reveal_with_fuel(cigt, 3);
        assert(cigt(nodes, x, 2) == seq![GTok::P(inode_tok(nodes, x))]);
        lemma_at_one(es, spos(nodes, x), GTok::P(inode_tok(nodes, x)));
        assert(ts[spos(nodes, x) - 1] == es[spos(nodes, x)]);
    }
}

/// The token a repeat at `x` repeats ([`cg_pcre2_syntax::subset::rep_tok`]
/// of its item's).
pub(super) open spec fn child_tok_of(nodes: Seq<Node>, x: int) -> Tok {
    let c = nodes[x].kind->Repeat_0.child.spec_index() as int;
    cg_pcre2_syntax::subset::rep_tok(cg_pcre2_syntax::subset::ntok(nodes[c]), nodes[c].options.compile)
}


// ---- Linking the tree ----

/// Every node linked so far is linked to a node it is a child of.
#[verifier::opaque]
pub(super) open spec fn links_kids(nodes: Seq<Node>, parent: Seq<usize>) -> bool {
    forall|x: int| 0 <= x < parent.len() && #[trigger] parent[x] != usize::MAX ==> kid(nodes, parent[x] as int, x)
}

/// At node `i` of such a tree, every node linked to a later one: `i`'s
/// children are not linked yet, below it and in increasing order, and it
/// is a sequence, an alternation, a group, a repeat, an item or an
/// anchor.
pub(super) proof fn lemma_glink_pre(nodes: Seq<Node>, parent: Seq<usize>, i: int)
    requires
        gtree(nodes),
        0 <= i < nodes.len(),
        parent.len() == nodes.len(),
        links_kids(nodes, parent),
        forall|x: int| 0 <= x < parent.len() && #[trigger] parent[x] != usize::MAX ==> i < parent[x],
    ensures
        forall|j: int| 0 <= j < kids(&nodes[i].kind).len() ==> (#[trigger] kids(&nodes[i].kind)[j]).spec_index() < i
            && parent[kids(&nodes[i].kind)[j].spec_index() as int] == usize::MAX,
        forall|j1: int, j2: int| 0 <= j1 < j2 < kids(&nodes[i].kind).len() ==> (#[trigger] kids(&nodes[i].kind)[j1]).spec_index() < (
            #[trigger] kids(&nodes[i].kind)[j2]).spec_index(),
        nodes[i].kind is Concat || nodes[i].kind is Alternation || grp(&nodes[i].kind) || nodes[i].kind is Repeat
            || ir_gitem(&nodes[i]) || ir_anc(&nodes[i]),
{
    reveal(links_kids);
    lemma_gkind(nodes, i);
    lemma_gtree_sub(nodes, i);
    let l = choose|l: int| 0 <= l <= i && #[trigger] cigw(nodes, i, l, 2);
    lemma_kids_in(nodes, i, l, 2);
    let ks = kids(&nodes[i].kind);
    assert forall|j: int| 0 <= j < ks.len() implies (#[trigger] ks[j]).spec_index() < i && parent[ks[j].spec_index() as int] == usize::MAX by {
        let y = ks[j].spec_index() as int;
        assert(kid(nodes, i, y));
        if parent[y] != usize::MAX {
            reveal(gtree);
            assert(kid(nodes, parent[y] as int, y));
        }
    }
}

/// Linking children of `i` to it keeps [`links_kids`].
pub(super) proof fn lemma_glink_post(nodes: Seq<Node>, p0: Seq<usize>, p1: Seq<usize>, i: int)
    requires
        0 <= i < nodes.len(),
        p1.len() == p0.len(),
        links_kids(nodes, p0),
        forall|x: int| 0 <= x < p0.len() && #[trigger] p1[x] != p0[x] ==> p1[x] == i && kid(nodes, i, x),
    ensures
        links_kids(nodes, p1),
{
    reveal(links_kids);
    assert forall|x: int| 0 <= x < p1.len() && #[trigger] p1[x] != usize::MAX implies kid(nodes, p1[x] as int, x) by {
        if p1[x] == p0[x] {
            assert(p0[x] != usize::MAX);
        }
    }
}


/// Linking the members `items` of node `i` to it keeps [`links_kids`].
pub(super) proof fn lemma_glink_items(nodes: Seq<Node>, p0: Seq<usize>, p1: Seq<usize>, i: int, items: Seq<NodeId>)
    requires
        0 <= i < nodes.len(),
        kids(&nodes[i].kind) == items,
        p1.len() == p0.len(),
        links_kids(nodes, p0),
        forall|j: int| 0 <= j < items.len() ==> p1[(#[trigger] items[j]).spec_index() as int] == i,
        forall|x: int| 0 <= x < p0.len() && #[trigger] p1[x] != p0[x] ==> exists|j: int| 0 <= j < items.len() && items[j].spec_index() == x,
    ensures
        links_kids(nodes, p1),
{
    assert forall|x: int| 0 <= x < p0.len() && #[trigger] p1[x] != p0[x] implies p1[x] == i && kid(nodes, i, x) by {
        let j = choose|j: int| 0 <= j < items.len() && items[j].spec_index() == x;
        assert(kids(&nodes[i].kind)[j].spec_index() == x);
    }
    lemma_glink_post(nodes, p0, p1, i);
}

/// Linking the one child `c` of node `i` to it keeps [`links_kids`].
pub(super) proof fn lemma_glink_one(nodes: Seq<Node>, p0: Seq<usize>, p1: Seq<usize>, i: int, c: int)
    requires
        0 <= i < nodes.len(),
        kids(&nodes[i].kind).len() > 0,
        kids(&nodes[i].kind)[0].spec_index() == c,
        p1.len() == p0.len(),
        links_kids(nodes, p0),
        0 <= c < p1.len(),
        p1[c] == i,
        forall|x: int| 0 <= x < p0.len() && #[trigger] p1[x] != p0[x] ==> x == c,
    ensures
        links_kids(nodes, p1),
{
    assert(kid(nodes, i, c));
    lemma_glink_post(nodes, p0, p1, i);
}


/// Nothing linked yet: [`links_kids`] holds.
pub(super) proof fn lemma_glink_init(nodes: Seq<Node>, parent: Seq<usize>)
    requires
        forall|x: int| 0 <= x < parent.len() ==> #[trigger] parent[x] == usize::MAX,
    ensures
        links_kids(nodes, parent),
{
    reveal(links_kids);
}


/// Linking node `i`'s children ([`super::link_node`]) keeps
/// [`links_kids`].
pub(super) proof fn lemma_glink_kids(nodes: Seq<Node>, p0: Seq<usize>, p1: Seq<usize>, i: int)
    requires
        0 <= i < nodes.len(),
        p1.len() == p0.len(),
        links_kids(nodes, p0),
        forall|j: int|
            #![trigger kids(&nodes[i].kind)[j]]
            0 <= j < kids(&nodes[i].kind).len() ==> p1[kids(&nodes[i].kind)[j].spec_index() as int] == i,
        forall|x: int|
            #![trigger p1[x]]
            0 <= x < p0.len() && p1[x] != p0[x] ==> exists|j: int| 0 <= j < kids(&nodes[i].kind).len() && kids(&nodes[i].kind)[j].spec_index() == x,
    ensures
        links_kids(nodes, p1),
{
    assert forall|x: int| 0 <= x < p0.len() && #[trigger] p1[x] != p0[x] implies p1[x] == i && kid(nodes, i, x) by {
        let j = choose|j: int| 0 <= j < kids(&nodes[i].kind).len() && kids(&nodes[i].kind)[j].spec_index() == x;
    }
    lemma_glink_post(nodes, p0, p1, i);
}


// ---- How big such a pattern is ----

/// One element.
proof fn lemma_nrep_one(x: GTok)
    ensures
        crate::compile::gseq::nrep(seq![x]) == if (x matches GTok::P(Tok::Rep(..))) || x == GTok::Close(true) {
            1int
        } else {
            0int
        },
{
    reveal_with_fuel(crate::compile::gseq::nrep, 2);
    assert(seq![x].drop_last() =~= Seq::<GTok>::empty());
    assert(seq![x].last() == x);
}

/// Subtree `k` (nodes `lo` to `k`) has at most two nodes an element, one
/// more for an alternative or a body, and as many repeats as its elements
/// do. A piece's group or repeat node is paid for by its own elements (a
/// group's `(` and `)`, a repeated item's one element), a sequence adds
/// one `Concat`, and an alternation's `Alternation` and its branches'
/// extra `Concat`s are paid for by its `|`s.
pub(super) proof fn lemma_gsize(nodes: Seq<Node>, k: int, lo: int, c: int)
    requires
        cigw(nodes, k, lo, c),
    ensures
        k - lo + 1 <= 2 * cigt(nodes, k, c).len() + (if c == 0 {
            0int
        } else {
            1int
        }),
        super::rep_count(nodes, k + 1) - super::rep_count(nodes, lo) == crate::compile::gseq::nrep(cigt(nodes, k, c)),
    decreases k, c, 0int,
{
    lemma_igw_body(nodes, k, lo, c);
    reveal_with_fuel(super::rep_count, 3);
    match nodes[k].kind {
        NodeKind::Alternation(bs) => {
            lemma_gsizes(nodes, bs@, lo, k, 1);
            lemma_chain_rising(nodes, bs@, lo, k, 1);
        },
        NodeKind::Concat(items) => {
            lemma_gsizes(nodes, items@, lo, k, 0);
            lemma_chain_rising(nodes, items@, lo, k, 0);
        },
        NodeKind::Group(_) | NodeKind::Capture { .. } => {
            if c >= 1 {
                lemma_gsize(nodes, k, lo, c - 1);
            } else {
                lemma_gsize(nodes, k - 1, lo, 2);
                let b = cigt(nodes, k - 1, 2);
                reveal_with_fuel(cigt, 3);
                lemma_nrep_cat(seq![GTok::Open(nodes[k].kind is Capture)] + b, seq![GTok::Close(false)]);
                lemma_nrep_cat(seq![GTok::Open(nodes[k].kind is Capture)], b);
                lemma_nrep_one(GTok::Open(nodes[k].kind is Capture));
                lemma_nrep_one(GTok::Close(false));
            }
        },
        NodeKind::Repeat(_) => {
            if c >= 1 {
                lemma_gsize(nodes, k, lo, c - 1);
            } else if igopt_at(nodes, k) {
                // The group's body, then the group and the repeat for its
                // `(` and `)?`, one repeat.
                reveal_with_fuel(cigw, 2);
                lemma_gsize(nodes, k - 2, lo, 2);
                let b = cigt(nodes, k - 2, 2);
                reveal_with_fuel(cigt, 4);
                assert(cigt(nodes, k, 0) == seq![GTok::Open(nodes[k - 1].kind is Capture)] + b + seq![GTok::Close(true)]);
                lemma_nrep_cat(seq![GTok::Open(nodes[k - 1].kind is Capture)] + b, seq![GTok::Close(true)]);
                lemma_nrep_cat(seq![GTok::Open(nodes[k - 1].kind is Capture)], b);
                lemma_nrep_one(GTok::Open(nodes[k - 1].kind is Capture));
                lemma_nrep_one(GTok::Close(true));
                assert(super::rep_count(nodes, k + 1) == super::rep_count(nodes, k - 1) + 1);
            } else {
                reveal_with_fuel(cigt, 3);
                lemma_nrep_one(GTok::P(inode_tok(nodes, k)));
                assert(!(nodes[k - 1].kind is Repeat));
            }
        },
        _ => {
            if c >= 1 {
                lemma_gsize(nodes, k, lo, c - 1);
            } else if nodes[k].kind is Assertion {
                reveal_with_fuel(cigt, 3);
                lemma_nrep_one(GTok::A(nodes[k].kind->Assertion_0));
            } else {
                reveal_with_fuel(cigt, 3);
                cg_pcre2_syntax::subset::lemma_gitem_item(&nodes[k]);
                lemma_nrep_one(GTok::P(inode_tok(nodes, k)));
            }
        },
    }
}

/// [`lemma_gsize`] for a chain of `m` subtrees: pieces at most two nodes
/// an element; alternatives one more each, less one for each of the `m -
/// 1` `|`s between them, two elements a node.
proof fn lemma_gsizes(nodes: Seq<Node>, ids: Seq<NodeId>, lo: int, hi: int, c: int)
    requires
        cigws(nodes, ids, lo, hi, c),
    ensures
        ids.len() == 0 ==> hi == lo,
        c == 0 ==> hi - lo <= 2 * cigts(nodes, ids, hi, c).len(),
        c == 1 && ids.len() >= 1 ==> hi - lo <= 2 * cigts(nodes, ids, hi, c).len() + 2 - ids.len(),
        super::rep_count(nodes, hi) - super::rep_count(nodes, lo) == crate::compile::gseq::nrep(cigts(nodes, ids, hi, c)),
    decreases hi, c, ids.len(),
{
    if ids.len() > 0 {
        let d = ids.drop_last();
        let x = ids.last().spec_index() as int;
        let s = igmid(d, lo);
        lemma_gsizes(nodes, d, lo, s, c);
        lemma_gsize(nodes, x, s, c);
        lemma_chain_rising(nodes, d, lo, s, c);
        lemma_cigts_hi(nodes, d, s, hi, c);
        let a = cigts(nodes, d, hi, c);
        let bar: Seq<GTok> = if c == 1 && ids.len() > 1 { seq![GTok::Bar] } else { Seq::empty() };
        let g = cigt(nodes, x, c);
        assert(cigts(nodes, ids, hi, c) == a + bar + g);
        lemma_nrep_cat(a + bar, g);
        lemma_nrep_cat(a, bar);
        if bar.len() == 1 {
            lemma_nrep_one(GTok::Bar);
        } else {
            assert(bar =~= Seq::<GTok>::empty());
        }
        assert(cigts(nodes, d, s, c) == a);
    }
}

/// A pattern of alternatives and groups none of whose elements is an
/// anchor has no anchor node: an anchor node's element sits among the
/// pattern's ([`lemma_gplace`]).
pub(crate) proof fn lemma_no_anc_node(ir: &Ir)
    requires
        cg_pcre2_syntax::subset::ir_is_cgseq(ir),
        forall|t: int|
            0 <= t < cg_pcre2_syntax::subset::ir_cgtoks(ir).len() ==> !(#[trigger] cg_pcre2_syntax::subset::ir_cgtoks(ir)[t] is A),
    ensures
        forall|k: int| 0 <= k < ir.nodes@.len() ==> !(#[trigger] ir.nodes@[k].kind is Assertion),
{
    let nodes = ir.nodes@;
    let ts = cg_pcre2_syntax::subset::ir_cgtoks(ir);
    lemma_gtree(nodes);
    assert forall|k: int| 0 <= k < nodes.len() implies !(#[trigger] nodes[k].kind is Assertion) by {
        if nodes[k].kind is Assertion {
            lemma_gkind(nodes, k);
            if k + 1 < nodes.len() && nodes[k + 1].kind is Repeat {
                lemma_gkind(nodes, k + 1);
                lemma_repchild(nodes, k);
            }
            lemma_gplace(nodes, k);
            lemma_gtree_sub(nodes, k);
            reveal_with_fuel(cigw, 3);
            reveal_with_fuel(cigt, 3);
            let x = GTok::A(nodes[k].kind->Assertion_0);
            assert(cigt(nodes, k, 2) == seq![x]);
            lemma_at_one(gel(nodes), spos(nodes, k), x);
            let j = spos(nodes, k);
            assert(gel(nodes)[j] == ts[j - 1]);
        }
    }
}

/// The IR of a pattern of alternatives and groups has at most two nodes
/// an element, and one more, and as many repeat nodes as repeat elements.
pub(super) proof fn lemma_gseq_size(ir: &Ir)
    requires
        cg_pcre2_syntax::subset::ir_is_cgseq(ir),
    ensures
        ir.nodes@.len() <= 2 * cg_pcre2_syntax::subset::ir_cgtoks(ir).len() + 1,
        super::rep_count(ir.nodes@, ir.nodes@.len() as int) == crate::compile::gseq::nrep(cg_pcre2_syntax::subset::ir_cgtoks(ir)),
{
    let n = ir.nodes@.len() as int;
    lemma_gsize(ir.nodes@, n - 1, 0, 2);
}

} // verus!
