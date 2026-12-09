//! The sizes of a forest (PW5, PW7, PW9, PW10; #1168).
//!
//! In an arena where no node has two parents ([`super::tree`]), any size
//! that adds a node's own weight to its children's sizes, each plus one
//! ([`sized`]), is at most the weights of the nodes up to it, each plus
//! one ([`lemma_forest_size`]): the roots of the first `m` nodes (those no
//! node among them names) have sizes plus one that add up to exactly the
//! first `m` weights plus one each, since node `m` turns the roots it
//! names into one root of its own. PW5's lookbehind check uses it with
//! weight one (`lookbehind.rs`, `lemma_sz_tree`), the compile passes in
//! `cg-pcre2` with each node's own work ([`lemma_forest_size`]), and the
//! links themselves follow from it ([`lemma_forest_links`]: a forest of
//! `N` nodes has at most `N - 1`).
//!
//! The argument is over any child lists `ks` that name children below
//! their node and no child twice ([`ks_below`], [`ks_tree`]): the arena's
//! own ([`kids`], [`ir_ks`]), or a pass's that leaves some of them out
//! (auto-possessification's walk, [`lemma_sub_tree`]).
//!
//! Proof only: nothing here is compiled.

#[cfg(verus_keep_ghost)]
use super::{Node, NodeId, below_all, children_below, kids, lemma_kids_below, tree};
use vstd::prelude::*;

verus! {

/// The children `s[..t]`, each its size `f` plus one.
pub open spec fn ksum(f: spec_fn(int) -> int, s: Seq<NodeId>, t: int) -> int
    decreases t,
{
    if 0 < t <= s.len() {
        ksum(f, s, t - 1) + f(s[t - 1].spec_index() as int) + 1
    } else {
        0
    }
}

/// The children of `x + y` are `x`'s and then `y`'s.
pub proof fn lemma_ksum_concat(f: spec_fn(int) -> int, x: Seq<NodeId>, y: Seq<NodeId>, t: int)
    requires
        0 <= t <= y.len(),
    ensures
        ksum(f, x + y, x.len() + t) == ksum(f, x, x.len() as int) + ksum(f, y, t),
    decreases t,
{
    if t > 0 {
        lemma_ksum_concat(f, x, y, t - 1);
        assert((x + y)[x.len() + t - 1] == y[t - 1]);
    } else {
        lemma_ksum_prefix(f, x, y, x.len() as int);
    }
}

/// The first `t` children of `x + y`, within `x`, are `x`'s.
proof fn lemma_ksum_prefix(f: spec_fn(int) -> int, x: Seq<NodeId>, y: Seq<NodeId>, t: int)
    requires
        0 <= t <= x.len(),
    ensures
        ksum(f, x + y, t) == ksum(f, x, t),
    decreases t,
{
    if t > 0 {
        lemma_ksum_prefix(f, x, y, t - 1);
        assert((x + y)[t - 1] == x[t - 1]);
    }
}

/// The arena's child lists, as [`kids`] gives them.
pub open spec fn ir_ks(nodes: Seq<Node>) -> spec_fn(int) -> Seq<NodeId> {
    |k: int| kids(&nodes[k].kind)
}

/// Each of the first `n` lists names only nodes below its own.
pub open spec fn ks_below(ks: spec_fn(int) -> Seq<NodeId>, n: int) -> bool {
    forall|k: int, j: int|
        #![trigger ks(k)[j]]
        0 <= k < n && 0 <= j < ks(k).len() ==> ks(k)[j].spec_index() < k
}

/// No node is named twice among the first `n` lists.
pub open spec fn ks_tree(ks: spec_fn(int) -> Seq<NodeId>, n: int) -> bool {
    forall|k1: int, j1: int, k2: int, j2: int|
        #![trigger ks(k1)[j1], ks(k2)[j2]]
        0 <= k1 < n && 0 <= k2 < n && 0 <= j1 < ks(k1).len() && 0 <= j2 < ks(k2).len() && ks(k1)[j1].spec_index()
            == ks(k2)[j2].spec_index() ==> k1 == k2 && j1 == j2
}

/// `f` is a size over the first `n` lists with own weights `w`: node
/// `k`'s size is `w(k)` and its children's, each plus one.
pub open spec fn ks_sized(ks: spec_fn(int) -> Seq<NodeId>, n: int, f: spec_fn(int) -> int, w: spec_fn(int) -> int) -> bool {
    forall|k: int| 0 <= k < n ==> #[trigger] f(k) == w(k) + ksum(f, ks(k), ks(k).len() as int)
}

/// `f` is a size over `nodes` with own weights `w`: node `k`'s size is
/// `w(k)` and its children's ([`kids`]), each plus one.
pub open spec fn sized(nodes: Seq<Node>, f: spec_fn(int) -> int, w: spec_fn(int) -> int) -> bool {
    forall|k: int|
        0 <= k < nodes.len() ==> #[trigger] f(k) == w(k) + ksum(f, kids(&nodes[k].kind), kids(&nodes[k].kind).len() as int)
}

/// No size of the first `n` nodes is below minus one.
pub open spec fn sizes_ge_n(n: int, f: spec_fn(int) -> int) -> bool {
    forall|c: int| 0 <= c < n ==> #[trigger] f(c) >= -1
}

/// No size of `nodes` is below minus one.
pub open spec fn sizes_ge(nodes: Seq<Node>, f: spec_fn(int) -> int) -> bool {
    forall|c: int| 0 <= c < nodes.len() ==> #[trigger] f(c) >= -1
}

/// The first `m` weights, each plus one.
pub open spec fn wsum(w: spec_fn(int) -> int, m: int) -> int
    decreases m,
{
    if m <= 0 {
        0
    } else {
        wsum(w, m - 1) + w(m - 1) + 1
    }
}

/// The links of the first `m` nodes, as [`kids`] lists them.
pub open spec fn links(nodes: Seq<Node>, m: int) -> int
    decreases m,
{
    if 0 < m <= nodes.len() {
        links(nodes, m - 1) + kids(&nodes[m - 1].kind).len()
    } else {
        0
    }
}

/// No list among the first `m` names index `c` as a child.
spec fn free_in(ks: spec_fn(int) -> Seq<NodeId>, m: int, c: int) -> bool {
    forall|q: int, j: int| #![trigger ks(q)[j]] 0 <= q < m && 0 <= j < ks(q).len() ==> ks(q)[j].spec_index() != c
}

/// One of `s` has index `c`.
spec fn named(s: Seq<NodeId>, c: int) -> bool {
    exists|j: int| 0 <= j < s.len() && (#[trigger] s[j]).spec_index() == c
}

/// The first `p` nodes that no list among the first `m` names and none of
/// `ex` is, each its size plus one.
spec fn hsum(ks: spec_fn(int) -> Seq<NodeId>, f: spec_fn(int) -> int, m: int, ex: Seq<NodeId>, p: int) -> int
    decreases p,
{
    if p <= 0 {
        0
    } else {
        hsum(ks, f, m, ex, p - 1) + if free_in(ks, m, p - 1) && !named(ex, p - 1) {
            f(p - 1) + 1
        } else {
            0
        }
    }
}

/// Two sums whose terms are kept for the same nodes are equal.
proof fn lemma_hsum_eq(
    ks: spec_fn(int) -> Seq<NodeId>,
    f: spec_fn(int) -> int,
    m1: int,
    e1: Seq<NodeId>,
    m2: int,
    e2: Seq<NodeId>,
    p: int,
)
    requires
        forall|c: int| 0 <= c < p ==> (free_in(ks, m1, c) && !named(e1, c)) == (free_in(ks, m2, c) && !named(e2, c)),
    ensures
        hsum(ks, f, m1, e1, p) == hsum(ks, f, m2, e2, p),
    decreases p,
{
    if p > 0 {
        lemma_hsum_eq(ks, f, m1, e1, m2, e2, p - 1);
        assert((free_in(ks, m1, p - 1) && !named(e1, p - 1)) == (free_in(ks, m2, p - 1) && !named(e2, p - 1)));
    }
}

/// Leaving out one more kept node `d` takes its term out of the sum.
proof fn lemma_hsum_remove(ks: spec_fn(int) -> Seq<NodeId>, f: spec_fn(int) -> int, m: int, ex: Seq<NodeId>, d: NodeId, p: int)
    requires
        free_in(ks, m, d.spec_index() as int),
        !named(ex, d.spec_index() as int),
    ensures
        hsum(ks, f, m, ex.push(d), p) == hsum(ks, f, m, ex, p) - if d.spec_index() < p {
            f(d.spec_index() as int) + 1
        } else {
            0
        },
    decreases p,
{
    if p > 0 {
        lemma_hsum_remove(ks, f, m, ex, d, p - 1);
        let c = p - 1;
        let e2 = ex.push(d);
        if c == d.spec_index() {
            assert(e2[ex.len() as int] == d);
            assert(named(e2, c));
        } else {
            if named(e2, c) {
                let j = choose|j: int| 0 <= j < e2.len() && (#[trigger] e2[j]).spec_index() == c;
                assert(j < ex.len());
                assert(e2[j] == ex[j]);
                assert(named(ex, c));
            }
            if named(ex, c) {
                let j = choose|j: int| 0 <= j < ex.len() && (#[trigger] ex[j]).spec_index() == c;
                assert(e2[j] == ex[j]);
                assert(named(e2, c));
            }
        }
    }
}

/// Every term of the sum is at least zero, and a kept node's is in it.
proof fn lemma_hsum_term(ks: spec_fn(int) -> Seq<NodeId>, f: spec_fn(int) -> int, n: int, m: int, ex: Seq<NodeId>, p: int, c: int)
    requires
        sizes_ge_n(n, f),
        p <= n,
    ensures
        hsum(ks, f, m, ex, p) >= 0,
        0 <= c < p && free_in(ks, m, c) && !named(ex, c) ==> hsum(ks, f, m, ex, p) >= f(c) + 1,
    decreases p,
{
    if p > 0 {
        lemma_hsum_term(ks, f, n, m, ex, p - 1, c);
        assert(f(p - 1) >= -1);
    }
}

/// Leaving out the first `t` children of node `m`, roots of the first `m`
/// nodes in a forest, takes their sizes plus one out of the sum.
proof fn lemma_hsum_kids(ks: spec_fn(int) -> Seq<NodeId>, n: int, f: spec_fn(int) -> int, m: int, t: int)
    requires
        0 <= m < n,
        ks_below(ks, n),
        ks_tree(ks, n),
        0 <= t <= ks(m).len(),
    ensures
        hsum(ks, f, m, ks(m).take(t), m) == hsum(ks, f, m, Seq::<NodeId>::empty(), m) - ksum(f, ks(m), t),
    decreases t,
{
    let s = ks(m);
    if t == 0 {
        assert(s.take(0) =~= Seq::<NodeId>::empty());
    } else {
        lemma_hsum_kids(ks, n, f, m, t - 1);
        let d = s[t - 1];
        assert(ks(m)[t - 1] == d);
        assert(d.spec_index() < m);
        assert forall|q: int, j: int| 0 <= q < m && 0 <= j < ks(q).len() implies #[trigger] ks(q)[j].spec_index()
            != d.spec_index() by {
            if ks(q)[j].spec_index() == d.spec_index() {
                assert(ks(m)[t - 1] == d);
            }
        }
        let pre = s.take(t - 1);
        if named(pre, d.spec_index() as int) {
            let j = choose|j: int| 0 <= j < pre.len() && (#[trigger] pre[j]).spec_index() == d.spec_index();
            assert(pre[j] == s[j]);
            assert(ks(m)[j] == s[j]);
            assert(ks(m)[t - 1] == d);
        }
        lemma_hsum_remove(ks, f, m, pre, d, m);
        assert(s.take(t) =~= pre.push(d));
    }
}

/// The roots of the first `m` nodes of a forest, each its size plus one,
/// add up to the first `m` weights, each plus one.
proof fn lemma_forest_sum(ks: spec_fn(int) -> Seq<NodeId>, n: int, f: spec_fn(int) -> int, w: spec_fn(int) -> int, m: int)
    requires
        ks_below(ks, n),
        ks_tree(ks, n),
        ks_sized(ks, n, f, w),
        0 <= m <= n,
    ensures
        hsum(ks, f, m, Seq::<NodeId>::empty(), m) == wsum(w, m),
    decreases m,
{
    if m > 0 {
        let k = m - 1;
        lemma_forest_sum(ks, n, f, w, k);
        let s = ks(k);
        let e = Seq::<NodeId>::empty();
        // Node `k` is a root of the first `m`: its parents come after it.
        assert forall|q: int, j: int| 0 <= q < m && 0 <= j < ks(q).len() implies #[trigger] ks(q)[j].spec_index() != k by {}
        assert(free_in(ks, m, k));
        assert(!named(e, k));
        // The other roots of the first `m` are those of the first `k` that
        // node `k` does not name.
        assert forall|c: int| 0 <= c < k implies (free_in(ks, m, c) && !named(e, c)) == (free_in(ks, k, c) && !named(
            s,
            c,
        )) by {
            if free_in(ks, m, c) {
                if named(s, c) {
                    let j = choose|j: int| 0 <= j < s.len() && (#[trigger] s[j]).spec_index() == c;
                    assert(ks(k)[j] == s[j]);
                }
            }
            if free_in(ks, k, c) && !named(s, c) {
                assert forall|q: int, j: int| 0 <= q < m && 0 <= j < ks(q).len() implies #[trigger] ks(q)[j].spec_index()
                    != c by {
                    if q == k && ks(q)[j].spec_index() == c {
                        assert(s[j] == ks(q)[j]);
                    }
                }
            }
        }
        lemma_hsum_eq(ks, f, m, e, k, s, k);
        lemma_hsum_kids(ks, n, f, k, s.len() as int);
        assert(s.take(s.len() as int) =~= s);
        assert(f(k) == w(k) + ksum(f, s, s.len() as int));
    }
}

/// In a forest of child lists, node `k`'s size plus one is at most the
/// weights of the nodes up to it, each plus one.
pub proof fn lemma_ks_size(ks: spec_fn(int) -> Seq<NodeId>, n: int, f: spec_fn(int) -> int, w: spec_fn(int) -> int, k: int)
    requires
        ks_below(ks, n),
        ks_tree(ks, n),
        ks_sized(ks, n, f, w),
        sizes_ge_n(n, f),
        0 <= k < n,
    ensures
        f(k) + 1 <= wsum(w, k + 1),
{
    lemma_forest_sum(ks, n, f, w, k + 1);
    assert forall|q: int, j: int| 0 <= q < k + 1 && 0 <= j < ks(q).len() implies #[trigger] ks(q)[j].spec_index() != k by {}
    lemma_hsum_term(ks, f, n, k + 1, Seq::<NodeId>::empty(), k + 1, k);
}

/// The arena's own child lists name children below their node, and, in
/// a forest, no child twice.
pub proof fn lemma_ir_ks(nodes: Seq<Node>)
    requires
        below_all(nodes),
    ensures
        ks_below(ir_ks(nodes), nodes.len() as int),
        tree(nodes) ==> ks_tree(ir_ks(nodes), nodes.len() as int),
{
    let ks = ir_ks(nodes);
    assert forall|k: int, j: int| 0 <= k < nodes.len() && 0 <= j < ks(k).len() implies #[trigger] ks(k)[j].spec_index()
        < k by {
        assert(children_below(&nodes[k].kind, k));
        lemma_kids_below(&nodes[k].kind, k);
        assert(ks(k) == kids(&nodes[k].kind));
    }
    if tree(nodes) {
        assert forall|k1: int, j1: int, k2: int, j2: int|
            0 <= k1 < nodes.len() && 0 <= k2 < nodes.len() && 0 <= j1 < ks(k1).len() && 0 <= j2 < ks(k2).len() && #[trigger] ks(
                k1,
            )[j1].spec_index() == #[trigger] ks(k2)[j2].spec_index() implies k1 == k2 && j1 == j2 by {
            assert(ks(k1) == kids(&nodes[k1].kind));
            assert(ks(k2) == kids(&nodes[k2].kind));
            assert(kids(&nodes[k1].kind)[j1] == ks(k1)[j1]);
            assert(kids(&nodes[k2].kind)[j2] == ks(k2)[j2]);
        }
    }
}

/// Lists that are each the arena's own or empty make a forest when the
/// arena does.
pub proof fn lemma_sub_tree(nodes: Seq<Node>, ks: spec_fn(int) -> Seq<NodeId>)
    requires
        below_all(nodes),
        tree(nodes),
        forall|k: int| 0 <= k < nodes.len() ==> #[trigger] ks(k) == kids(&nodes[k].kind) || ks(k).len() == 0,
    ensures
        ks_below(ks, nodes.len() as int),
        ks_tree(ks, nodes.len() as int),
{
    let n = nodes.len() as int;
    let g = ir_ks(nodes);
    lemma_ir_ks(nodes);
    assert forall|k: int, j: int| 0 <= k < n && 0 <= j < ks(k).len() implies #[trigger] ks(k)[j].spec_index() < k by {
        assert(ks(k) == kids(&nodes[k].kind));
        assert(g(k) == ks(k));
        assert(g(k)[j] == ks(k)[j]);
    }
    assert forall|k1: int, j1: int, k2: int, j2: int|
        0 <= k1 < n && 0 <= k2 < n && 0 <= j1 < ks(k1).len() && 0 <= j2 < ks(k2).len() && #[trigger] ks(k1)[j1].spec_index()
            == #[trigger] ks(k2)[j2].spec_index() implies k1 == k2 && j1 == j2 by {
        assert(ks(k1) == kids(&nodes[k1].kind));
        assert(ks(k2) == kids(&nodes[k2].kind));
        assert(g(k1) == ks(k1));
        assert(g(k2) == ks(k2));
        assert(g(k1)[j1] == ks(k1)[j1]);
        assert(g(k2)[j2] == ks(k2)[j2]);
    }
}

/// In a forest, node `k`'s size plus one is at most the weights of the
/// nodes up to it, each plus one.
pub proof fn lemma_forest_size(nodes: Seq<Node>, f: spec_fn(int) -> int, w: spec_fn(int) -> int, k: int)
    requires
        below_all(nodes),
        tree(nodes),
        sized(nodes, f, w),
        sizes_ge(nodes, f),
        0 <= k < nodes.len(),
    ensures
        f(k) + 1 <= wsum(w, k + 1),
{
    let ks = ir_ks(nodes);
    let n = nodes.len() as int;
    lemma_ir_ks(nodes);
    assert forall|q: int| 0 <= q < n implies #[trigger] f(q) == w(q) + ksum(f, ks(q), ks(q).len() as int) by {
        assert(ks(q) == kids(&nodes[q].kind));
    }
    assert forall|c: int| 0 <= c < n implies #[trigger] f(c) >= -1 by {}
    lemma_ks_size(ks, n, f, w, k);
}

/// Weights of at least minus one add up to more the more of them there
/// are.
pub proof fn lemma_wsum_mono(w: spec_fn(int) -> int, a: int, b: int)
    requires
        0 <= a <= b,
        forall|k: int| a <= k < b ==> #[trigger] w(k) >= -1,
    ensures
        wsum(w, a) <= wsum(w, b),
    decreases b - a,
{
    if a < b {
        lemma_wsum_mono(w, a, b - 1);
        assert(w(b - 1) >= -1);
    }
}

/// Minus each node's links, as weights.
spec fn neg_links(nodes: Seq<Node>) -> spec_fn(int) -> int {
    |k: int| -(kids(&nodes[k].kind).len() as int)
}

proof fn lemma_wsum_links(nodes: Seq<Node>, m: int)
    requires
        0 <= m <= nodes.len(),
    ensures
        wsum(neg_links(nodes), m) == m - links(nodes, m),
    decreases m,
{
    if m > 0 {
        lemma_wsum_links(nodes, m - 1);
    }
}

/// A forest of `N` nodes has at most `N - 1` links: each names a node of
/// its own, and the last node is named by none.
pub proof fn lemma_forest_links(nodes: Seq<Node>)
    requires
        below_all(nodes),
        tree(nodes),
        nodes.len() > 0,
    ensures
        links(nodes, nodes.len() as int) + 1 <= nodes.len(),
{
    let z = |k: int| 0int;
    let w = neg_links(nodes);
    assert forall|k: int| 0 <= k < nodes.len() implies #[trigger] z(k) == w(k) + ksum(
        z,
        kids(&nodes[k].kind),
        kids(&nodes[k].kind).len() as int,
    ) by {
        lemma_ksum_zero(kids(&nodes[k].kind), kids(&nodes[k].kind).len() as int);
    }
    assert(sized(nodes, z, w));
    lemma_forest_size(nodes, z, w, nodes.len() - 1);
    lemma_wsum_links(nodes, nodes.len() as int);
}

/// A node's links are among the first `m` nodes' links, for a node
/// among them.
pub proof fn lemma_links_ge(nodes: Seq<Node>, m: int, k: int)
    requires
        0 <= k < m <= nodes.len(),
    ensures
        kids(&nodes[k].kind).len() <= links(nodes, m),
        links(nodes, m) >= 0,
    decreases m,
{
    lemma_links_nonneg(nodes, m - 1);
    if k < m - 1 {
        lemma_links_ge(nodes, m - 1, k);
    }
}

proof fn lemma_links_nonneg(nodes: Seq<Node>, m: int)
    ensures
        links(nodes, m) >= 0,
    decreases m,
{
    if 0 < m <= nodes.len() {
        lemma_links_nonneg(nodes, m - 1);
    }
}

/// With every size zero, the children's sizes plus one are their count.
proof fn lemma_ksum_zero(s: Seq<NodeId>, t: int)
    requires
        0 <= t <= s.len(),
    ensures
        ksum(|k: int| 0int, s, t) == t,
    decreases t,
{
    if t > 0 {
        lemma_ksum_zero(s, t - 1);
    }
}

} // verus!
