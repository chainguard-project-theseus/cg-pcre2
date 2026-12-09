//! PW9: the DFA program builder's work bound (verus/theorems/PW9.md).
//! Everything here is ghost; ordinary builds see an empty module.
//!
//! A step is one round of a loop in `dfa/prog.rs`. The work stack's
//! rounds are paid from a potential (`prog.rs`): a node task carries
//! twice the node's DFA size ([`dsz`]), and every op the program may
//! still take ([`super::prog::MAX_OPS`] less the ops so far) carries
//! [`acost`], which pays what a task does once it has emitted its op.

#[cfg(verus_keep_ghost)]
use crate::compile::measure::child_seq;
#[cfg(verus_keep_ghost)]
use crate::compile::work::callout_text;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::forest::{
    ksum, lemma_forest_size, lemma_wsum_mono, sized, sizes_ge, wsum,
};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::{Ir, Node, NodeId, NodeKind, below_all, children_below, kids, tree};
use vstd::prelude::*;

verus! {

/// A lookaround's branches (none for another node, or an index outside
/// the arena).
pub(crate) open spec fn lbr(nodes: Seq<Node>, c: int) -> nat {
    if 0 <= c < nodes.len() {
        match nodes[c].kind {
            NodeKind::Lookaround(l) => l.branches@.len(),
            _ => 0,
        }
    } else {
        0
    }
}

/// What a repeat's copy loops may run: twice its minimum and its maximum
/// (one more than the minimum when unbounded, as an assertion's is), and
/// two. `x{n,m}` runs `m - n - 1`, `m - n` and `n` rounds.
pub(crate) open spec fn reps(min: u32, max: Option<u32>) -> nat {
    2 * (min as nat + match max {
        Some(m) => m as nat,
        None => min as nat + 1,
    }) + 2
}

/// A repeat's copy loops: [`reps`] rounds, each with at most six for the
/// round and the tasks it schedules and the child's branch scan
/// ([`lbr`]), and four for the tasks around them.
pub(crate) open spec fn rcost(nodes: Seq<Node>, min: u32, max: Option<u32>, child: NodeId) -> nat {
    reps(min, max) * (6 + lbr(nodes, child.spec_index() as int)) + 4
}

/// The rounds the builder spends on node `k` itself, apart from its
/// children: a lookaround's branches (the scan for a variable length),
/// a callout's text, a call's entry in the list of called groups, and a
/// repeat's copy loops, each round with what it schedules and, for a
/// repeated lookaround, its branch scan.
pub(crate) closed spec fn own(nodes: Seq<Node>, k: int) -> nat {
    own_of(nodes, k)
}

/// [`own`], unfolded (through [`lemma_own`] where a proof reads it).
pub(crate) open spec fn own_of(nodes: Seq<Node>, k: int) -> nat {
    if 0 <= k < nodes.len() {
        match nodes[k].kind {
            NodeKind::Lookaround(l) => l.branches@.len(),
            NodeKind::Callout(co) => callout_text(*co),
            NodeKind::Recurse(_) => 1,
            NodeKind::Repeat(r) => rcost(nodes, r.min, r.max, r.child),
            _ => 0,
        }
    } else {
        0
    }
}

pub(crate) proof fn lemma_own(nodes: Seq<Node>, k: int)
    ensures
        own(nodes, k) == own_of(nodes, k),
{
}

/// The DFA size of node `k`: one, its own rounds ([`own`]), and for each
/// child one and its size ([`dcsz`]). An index outside the arena counts
/// one.
pub(crate) closed spec fn dsz(nodes: Seq<Node>, k: int) -> nat
    decreases k, 2int,
{
    if 0 <= k < nodes.len() {
        1 + own(nodes, k) + drsum(nodes, k, child_seq(&nodes[k].kind), 0)
    } else {
        1
    }
}

/// Child `c` of node `k`: one and its size. A child not below `k`, which
/// a well-formed arena has none of, counts one.
pub(crate) closed spec fn dcsz(nodes: Seq<Node>, k: int, c: NodeId) -> nat
    decreases k, 0int,
{
    if c.spec_index() < k {
        1 + dsz(nodes, c.spec_index() as int)
    } else {
        1
    }
}

/// The children `s[from..]` of node `k`, each [`dcsz`].
pub(crate) closed spec fn drsum(nodes: Seq<Node>, k: int, s: Seq<NodeId>, from: int) -> nat
    decreases k, 1int, s.len() - from,
{
    if 0 <= from < s.len() {
        dcsz(nodes, k, s[from]) + drsum(nodes, k, s, from + 1)
    } else {
        0
    }
}

/// A node's size, unfolded one level.
pub(crate) proof fn lemma_dsz(nodes: Seq<Node>, k: int)
    ensures
        dsz(nodes, k) >= 1,
        0 <= k < nodes.len() ==> dsz(nodes, k) == 1 + own(nodes, k) + drsum(nodes, k, child_seq(&nodes[k].kind), 0),
{
}

/// A child's share, unfolded.
pub(crate) proof fn lemma_dcsz(nodes: Seq<Node>, k: int, c: NodeId)
    ensures
        dcsz(nodes, k, c) >= 1,
        c.spec_index() < k ==> dcsz(nodes, k, c) == 1 + dsz(nodes, c.spec_index() as int),
{
    lemma_dsz(nodes, c.spec_index() as int);
}

/// A suffix of the children, one step.
pub(crate) proof fn lemma_drsum(nodes: Seq<Node>, k: int, s: Seq<NodeId>, from: int)
    ensures
        0 <= from < s.len() ==> drsum(nodes, k, s, from) == dcsz(nodes, k, s[from]) + drsum(nodes, k, s, from + 1),
        from >= s.len() ==> drsum(nodes, k, s, from) == 0,
{
}

/// A longer suffix of the children weighs more.
pub(crate) proof fn lemma_drsum_mono(nodes: Seq<Node>, k: int, s: Seq<NodeId>, a: int, b: int)
    requires
        0 <= a <= b,
    ensures
        drsum(nodes, k, s, b) <= drsum(nodes, k, s, a),
    decreases b - a,
{
    if a < b {
        lemma_drsum_mono(nodes, k, s, a + 1, b);
        lemma_drsum(nodes, k, s, a);
    }
}

/// The children of a one-child node.
pub(crate) proof fn lemma_drsum_one(nodes: Seq<Node>, k: int, c: NodeId)
    ensures
        drsum(nodes, k, seq![c], 0) == dcsz(nodes, k, c),
{
    lemma_drsum(nodes, k, seq![c], 0);
    lemma_drsum(nodes, k, seq![c], 1);
}

/// A one-child node `k` of a well-formed arena: its size is one, its own
/// rounds, and one more than its child's.
pub(crate) proof fn lemma_one_child(ir: &Ir, k: int, c: NodeId)
    requires
        ir.wf(),
        0 <= k < ir.nodes@.len(),
        child_seq(&ir.nodes@[k].kind) == seq![c],
    ensures
        dsz(ir.nodes@, k) == 2 + own(ir.nodes@, k) + dsz(ir.nodes@, c.spec_index() as int),
        c.spec_index() < k,
{
    crate::compile::work::lemma_kids_below(ir, k);
    assert(child_seq(&ir.nodes@[k].kind)[0] == c);
    lemma_dsz(ir.nodes@, k);
    lemma_drsum_one(ir.nodes@, k, c);
    lemma_dcsz(ir.nodes@, k, c);
}

/// What one alternative of a group costs the group's task: the round that
/// schedules it, its node's share (twice its size), its start (two) and
/// the `Alt` before it (one).
pub(crate) open spec fn asum(nodes: Seq<Node>, s: Seq<NodeId>, from: int) -> nat
    decreases s.len() - from,
{
    if 0 <= from < s.len() {
        4 + 2 * dsz(nodes, s[from].spec_index() as int) + asum(nodes, s, from + 1)
    } else {
        0
    }
}

/// A longer suffix costs more.
pub(crate) proof fn lemma_asum_mono(nodes: Seq<Node>, s: Seq<NodeId>, a: int, b: int)
    requires
        0 <= a <= b,
    ensures
        asum(nodes, s, b) <= asum(nodes, s, a),
    decreases b - a,
{
    if a < b {
        lemma_asum_mono(nodes, s, a + 1, b);
    }
}

/// Children below `k` cost at most four times their shares.
pub(crate) proof fn lemma_asum_le(nodes: Seq<Node>, k: int, s: Seq<NodeId>, from: int)
    requires
        0 <= from,
        forall|j: int| 0 <= j < s.len() ==> (#[trigger] s[j]).spec_index() < k,
    ensures
        asum(nodes, s, from) <= 4 * drsum(nodes, k, s, from),
    decreases s.len() - from,
{
    lemma_drsum(nodes, k, s, from);
    if from < s.len() {
        lemma_asum_le(nodes, k, s, from + 1);
        lemma_dcsz(nodes, k, s[from]);
    }
}

/// The largest [`dsz`] among the first `j` nodes, and at least one.
pub(crate) open spec fn dmax(nodes: Seq<Node>, j: int) -> nat
    decreases j,
{
    if j <= 0 {
        1
    } else {
        let a = dmax(nodes, j - 1);
        let b = dsz(nodes, j - 1);
        if a >= b {
            a
        } else {
            b
        }
    }
}

proof fn lemma_dmax(nodes: Seq<Node>, j: int, k: int)
    requires
        0 <= k < j,
    ensures
        dsz(nodes, k) <= dmax(nodes, j),
    decreases j,
{
    if k < j - 1 {
        lemma_dmax(nodes, j - 1, k);
    }
}

proof fn lemma_dmax_pos(nodes: Seq<Node>, j: int)
    ensures
        dmax(nodes, j) >= 1,
    decreases j,
{
    if j > 0 {
        lemma_dmax_pos(nodes, j - 1);
    }
}

/// The largest node's size (read through [`lemma_dtop`]).
pub(crate) closed spec fn dtop(ir: &Ir) -> nat {
    dmax(ir.nodes@, ir.nodes@.len() as int)
}

/// Every node, and every id, is at most [`dtop`].
pub(crate) proof fn lemma_dtop(ir: &Ir, k: int)
    ensures
        dsz(ir.nodes@, k) <= dtop(ir),
        dtop(ir) >= 1,
{
    lemma_dmax_pos(ir.nodes@, ir.nodes@.len() as int);
    if 0 <= k < ir.nodes@.len() {
        lemma_dmax(ir.nodes@, ir.nodes@.len() as int, k);
    } else {
        lemma_dsz(ir.nodes@, k);
    }
}

/// A node's own rounds, and a lookaround's branches, are below its size,
/// and so below [`dtop`].
pub(crate) proof fn lemma_own_le(ir: &Ir, k: int)
    ensures
        own(ir.nodes@, k) + 1 <= dsz(ir.nodes@, k),
        lbr(ir.nodes@, k) <= own(ir.nodes@, k),
        dsz(ir.nodes@, k) <= dtop(ir),
        dtop(ir) >= 1,
{
    lemma_dsz(ir.nodes@, k);
    lemma_own(ir.nodes@, k);
    lemma_dtop(ir, k);
}

/// What every op the program may still take carries: enough for what a
/// task does once it has emitted its op (a group's alternatives, a
/// conditional's branches and callout, a lookbehind's lengths), eight
/// times the largest node's size and eight.
pub(crate) open spec fn acost(ir: &Ir) -> nat {
    8 * dtop(ir) + 8
}

/// `a` for each of the ops from `n` to [`super::prog::MAX_OPS`].
pub(crate) closed spec fn ops_pot(a: nat, n: nat) -> nat {
    if n <= super::prog::MAX_OPS {
        a * ((super::prog::MAX_OPS - n) as nat)
    } else {
        0
    }
}

/// One more op frees its `a`.
pub(crate) proof fn lemma_ops_pot_emit(a: nat, n: nat)
    requires
        n < super::prog::MAX_OPS,
    ensures
        ops_pot(a, n) == ops_pot(a, n + 1) + a,
{
    let r = (super::prog::MAX_OPS - n - 1) as nat;
    assert(a * (r + 1) == a * r + a) by (nonlinear_arith);
}

/// The empty program's.
pub(crate) proof fn lemma_ops_pot_start(a: nat)
    ensures
        ops_pot(a, 0) == a * (super::prog::MAX_OPS as nat),
{
}

/// The lookarounds' branches and the nodes, among the first `j`: what
/// `max_lookbehind` reads.
pub(crate) open spec fn lb_work(nodes: Seq<Node>, j: int) -> nat
    decreases j,
{
    if 0 < j <= nodes.len() {
        lb_work(nodes, j - 1) + 1 + lbr(nodes, j - 1)
    } else {
        0
    }
}

pub(crate) proof fn lemma_lb_work_mono(nodes: Seq<Node>, a: int, b: int)
    requires
        0 <= a <= b <= nodes.len(),
    ensures
        lb_work(nodes, a) <= lb_work(nodes, b),
    decreases b - a,
{
    if a < b {
        lemma_lb_work_mono(nodes, a, b - 1);
    }
}

/// A sequence's items (none for another node, or an index outside the
/// arena).
pub(crate) open spec fn cat_len(nodes: Seq<Node>, k: int) -> nat {
    if 0 <= k < nodes.len() {
        match nodes[k].kind {
            NodeKind::Concat(v) => v@.len(),
            _ => 0,
        }
    } else {
        0
    }
}

/// What `tables` asks of node `k` in UTF mode, `compile::utf_allany`'s
/// rounds: a class's shape, ranges and bitmap (PW7's
/// [`crate::compile::work::allany_work`], #1168).
pub(crate) open spec fn allany_of_work(nodes: Seq<Node>, k: int) -> nat {
    if 0 <= k < nodes.len() {
        crate::compile::work::allany_work(&nodes[k].kind)
    } else {
        0
    }
}

/// The nodes and the sequences' items, among the first `j`, and the
/// classes' `utf_allany` rounds: what `tables` reads (#1419, #1168).
pub(crate) open spec fn pre_work(nodes: Seq<Node>, j: int) -> nat
    decreases j,
{
    if 0 < j <= nodes.len() {
        pre_work(nodes, j - 1) + 1 + cat_len(nodes, j - 1) + allany_of_work(nodes, j - 1)
    } else {
        0
    }
}

pub(crate) proof fn lemma_pre_work_mono(nodes: Seq<Node>, a: int, b: int)
    requires
        0 <= a <= b <= nodes.len(),
    ensures
        pre_work(nodes, a) <= pre_work(nodes, b),
    decreases b - a,
{
    if a < b {
        lemma_pre_work_mono(nodes, a, b - 1);
    }
}

/// PW9: the most steps one build takes, for every well-formed IR: the
/// work stack's rounds and every task's loops, paid by [`acost`] for
/// each op up to [`super::prog::MAX_OPS`] and one more (a task that
/// fails), the round that finds the stack empty and the first task's,
/// `tables`' pass and `max_lookbehind`'s.
pub(crate) open spec fn build_bound(ir: &Ir) -> nat {
    acost(ir) * (super::prog::MAX_OPS as nat) + acost(ir) + pre_work(ir.nodes@, ir.nodes@.len() as int)
        + lb_work(ir.nodes@, ir.nodes@.len() as int) + 2
}

// ---- PW9 in the arena's length (#1168) ----
//
// In an arena where no node has two parents (`tree`, which lowering
// ensures and the passes after it keep), a node's DFA size is its
// subtree's nodes, links and own rounds, so [`build_bound`] is within
// [`build_len_bound`].

/// [`dsz`] as a size over the arena (`cg_pcre2_syntax::ir::forest`).
pub(crate) open spec fn dsz_f(nodes: Seq<Node>) -> spec_fn(int) -> int {
    |k: int| dsz(nodes, k) as int
}

/// A node's own weight in [`dsz`]: one and its own rounds.
pub(crate) open spec fn down_w(nodes: Seq<Node>) -> spec_fn(int) -> int {
    |k: int| 1 + own(nodes, k) as int
}

/// The builder's own rounds on the first `m` nodes ([`own`]; `O` in
/// PW9).
pub(crate) open spec fn down_total(nodes: Seq<Node>, m: int) -> nat
    decreases m,
{
    if 0 < m <= nodes.len() {
        down_total(nodes, m - 1) + own(nodes, m - 1)
    } else {
        0
    }
}

/// [`acost`] with `2 N + O` for `dtop + 1`.
pub(crate) open spec fn acost_len(ir: &Ir) -> nat {
    8 * (2 * ir.nodes@.len() + down_total(ir.nodes@, ir.nodes@.len() as int))
}

/// PW9 in the arena's length (#1168): [`build_bound`] for an arena in
/// which no node has two parents, `A MAX_OPS + A + PRE + LB + 2` with
/// `A = 8 (2 N + O)`, for `O` the builder's own rounds on the nodes.
pub(crate) open spec fn build_len_bound(ir: &Ir) -> nat {
    acost_len(ir) * (super::prog::MAX_OPS as nat) + acost_len(ir) + pre_work(ir.nodes@, ir.nodes@.len() as int)
        + lb_work(ir.nodes@, ir.nodes@.len() as int) + 2
}

/// The children `s[from..]` of node `k`, all below it, are the sizes
/// plus one that `ksum` adds after `s[..from]`.
proof fn lemma_drsum_ksum(nodes: Seq<Node>, k: int, s: Seq<NodeId>, from: int)
    requires
        0 <= from <= s.len(),
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).spec_index() < k,
    ensures
        drsum(nodes, k, s, from) + ksum(dsz_f(nodes), s, from) == ksum(dsz_f(nodes), s, s.len() as int),
    decreases s.len() - from,
{
    lemma_drsum(nodes, k, s, from);
    if from < s.len() {
        lemma_drsum_ksum(nodes, k, s, from + 1);
        lemma_dcsz(nodes, k, s[from]);
    }
}

/// The own weights of the first `m` nodes, each plus one, are two per
/// node and their own rounds.
proof fn lemma_wsum_down(nodes: Seq<Node>, m: int)
    requires
        0 <= m <= nodes.len(),
    ensures
        wsum(down_w(nodes), m) == 2 * m + down_total(nodes, m),
    decreases m,
{
    if m > 0 {
        lemma_wsum_down(nodes, m - 1);
    }
}

/// The largest of the first `j` sizes is within a bound on each, and
/// one.
proof fn lemma_dmax_le(nodes: Seq<Node>, j: int, b: nat)
    requires
        b >= 1,
        forall|k: int| 0 <= k < j ==> #[trigger] dsz(nodes, k) <= b,
    ensures
        dmax(nodes, j) <= b,
    decreases j,
{
    if j > 0 {
        lemma_dmax_le(nodes, j - 1, b);
        assert(dsz(nodes, j - 1) <= b);
    }
}

/// PW9 in the arena's length (#1168): in an arena in which no node has
/// two parents, the largest DFA size is less than twice the arena's
/// length and the builder's own rounds on its nodes, so [`build_bound`]
/// is within [`build_len_bound`].
pub(crate) proof fn lemma_build_len(ir: &Ir)
    requires
        ir.wf(),
        tree(ir.nodes@),
    ensures
        dtop(ir) + 1 <= 2 * ir.nodes@.len() + down_total(ir.nodes@, ir.nodes@.len() as int),
        build_bound(ir) <= build_len_bound(ir),
{
    let nodes = ir.nodes@;
    let n = nodes.len() as int;
    let f = dsz_f(nodes);
    let w = down_w(nodes);
    assert(below_all(nodes));
    assert forall|k: int| 0 <= k < nodes.len() implies #[trigger] f(k) == w(k) + ksum(
        f,
        kids(&nodes[k].kind),
        kids(&nodes[k].kind).len() as int,
    ) by {
        lemma_dsz(nodes, k);
        assert(children_below(&nodes[k].kind, k));
        crate::compile::measure::lemma_child_seq_below(&nodes[k].kind, k);
        lemma_drsum_ksum(nodes, k, child_seq(&nodes[k].kind), 0);
        crate::compile::work::lemma_kids_child_seq(f, &nodes[k].kind);
    }
    assert(sized(nodes, f, w));
    assert(sizes_ge(nodes, f));
    lemma_wsum_down(nodes, n);
    let b = (2 * n + down_total(nodes, n) - 1) as nat;
    assert forall|k: int| 0 <= k < n implies #[trigger] dsz(nodes, k) <= b by {
        lemma_forest_size(nodes, f, w, k);
        assert forall|j: int| k + 1 <= j < n implies #[trigger] w(j) >= -1 by {}
        lemma_wsum_mono(w, k + 1, n);
    }
    lemma_dmax_le(nodes, n, b);
    let a = acost(ir) as int;
    let al = acost_len(ir) as int;
    assert(a <= al);
    lemma_mul_le(a, al, super::prog::MAX_OPS as int);
}

/// `(k + 1) c == k c + c`.
pub(crate) proof fn lemma_mul_succ(k: int, c: int)
    ensures
        (k + 1) * c == k * c + c,
{
    assert((k + 1) * c == k * c + c) by (nonlinear_arith);
}

/// `a c <= b c` for `a <= b` and `c >= 0`.
pub(crate) proof fn lemma_mul_le(a: int, b: int, c: int)
    requires
        0 <= a <= b,
        0 <= c,
    ensures
        a * c <= b * c,
{
    assert(a * c <= b * c) by (nonlinear_arith)
        requires
            0 <= a <= b,
            0 <= c,
    ;
}

} // verus!
