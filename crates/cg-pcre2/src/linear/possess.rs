//! Checking auto-possessification against the linear program (design 4.4).
//!
//! The linear program is lowered before auto-possessification
//! (`analysis/possess.rs`), so it matches with the repeats as written. A
//! repeat the pass makes possessive matches the same as written only when
//! nothing that can follow it can match a character it gives back.
//! Upstream decides that with tables that are not always exact (its
//! `autoposstab` and property checks: `\S+\v` cannot match "a\x85"), and
//! cg-pcre2 keeps upstream's results. So for every repeat the pass changed,
//! the items that can come next are found here and compared with exact
//! sets; if any can match one of the repeat's characters, or the walk
//! meets something it does not follow, the pattern stays on the VM.
//!
//! What can come next: the following items of each enclosing sequence up
//! to one that must consume a character, through groups and alternations,
//! and the body again where a repeat loops. A `$`, `\Z` or multiline `$`
//! on the way can match before a newline the repeat gave back, so the
//! newline must not be one of its characters. The end of the pattern is
//! safe for a greedy repeat (its first, longest try already succeeds) but
//! not for a lazy one.

// Verus does not support `while let` or let chains, so the verified code
// here writes them as `loop` with `let`-`else` and as nested `if`s.
#![allow(clippy::while_let_loop, clippy::collapsible_if)]

#[cfg(verus_keep_ghost)]
use super::class::norm_bound;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::children_below;
use cg_pcre2_syntax::ir::{
    Anchor, ClassSet, Condition, Greed, Ir, NodeId, NodeKind, normalize_counted,
};

#[cfg(verus_keep_ghost)]
use crate::analysis::measure::{
    base, items_of, lemma_children_lighter, lemma_pw_mono, lemma_weight_below, pw, weight, weights,
};

#[cfg(verus_keep_ghost)]
use crate::compile::measure::child_seq;
#[cfg(verus_keep_ghost)]
use crate::compile::work::{
    kids_total, lemma_csz, lemma_kids_below, lemma_kids_total_mono, lemma_one_share, lemma_rsum,
    lemma_rsum_range, lemma_usz, lemma_usz_tree, own_total, rsum, usz,
};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::{Node, tree};

use super::class;
use crate::compile::work::Meter;
use vstd::prelude::*;

/// Normalized inclusive ranges.
type Ranges = Vec<(u32, u32)>;

verus! {

/// PW10: the most steps [`item_set`] takes on an item of kind `kind`: a
/// caseless literal's other cases and their normalize
/// ([`norm_bound`]), a class's or a property's [`class::ranges_cost`].
pub(crate) open spec fn icost(kind: NodeKind, utf: bool) -> int {
    match kind {
        NodeKind::CaselessLiteral(cl) => cl.others@.len() as int + norm_bound(cl.others@.len() as int + 1),
        NodeKind::Class(set) => class::ranges_cost(set.ranges@.len() as int, set.props@.len() as int, utf),
        NodeKind::Property(_) => class::ranges_cost(0, 1, utf),
        _ => 0,
    }
}

/// PW10: the most ranges [`item_set`] returns for an item of kind
/// `kind`: a caseless literal's characters, a class's or a property's
/// [`class::list_max`], and two for any other.
pub(crate) open spec fn ilen(kind: NodeKind) -> int {
    match kind {
        NodeKind::CaselessLiteral(cl) => cl.others@.len() as int + 1,
        NodeKind::Class(_) | NodeKind::Property(_) => class::list_max() as int,
        _ => 2,
    }
}

/// [`icost`] is not negative.
proof fn lemma_icost(kind: NodeKind, utf: bool)
    ensures
        icost(kind, utf) >= 0,
        ilen(kind) >= 0,
{
    match kind {
        NodeKind::CaselessLiteral(cl) => {
            cg_pcre2_syntax::sort::lemma_sort_bound_mono(0, cl.others@.len() as int + 1);
        },
        NodeKind::Class(set) => {
            class::lemma_ranges_cost(set.ranges@.len() as int, set.props@.len() as int);
        },
        NodeKind::Property(_) => {
            class::lemma_ranges_cost(0, 1);
        },
        _ => {},
    }
}

/// The characters a single-character item matches, or `None` for any
/// other node. PW10: at most [`icost`] steps and [`ilen`] ranges.
fn item_set(kind: &NodeKind, utf: bool, newline: u8, Tracked(m): Tracked<&mut Meter>) -> (r: Option<Ranges>)
    requires
        newline < 0xff,
    ensures
        r matches Some(v) ==> class::ok(v@),
        r matches Some(v) ==> v@.len() <= ilen(*kind),
        final(m).n <= old(m).n + icost(*kind, utf),
{
    let max = if utf { 0x10_ffff } else { 0xff };
    match kind {
        NodeKind::Literal(c) => Some(vec![(*c, *c)]),
        NodeKind::CaselessLiteral(cl) => {
            let mut v: Vec<(u32, u32)> = Vec::with_capacity(cl.others.len());
            let mut k: usize = 0;
            while k < cl.others.len()
                invariant_except_break
                    m.n <= old(m).n + k,
                invariant
                    v@.len() == k,
                    k <= cl.others@.len(),
                ensures
                    m.n <= old(m).n + cl.others@.len(),
                decreases cl.others@.len() - k,
            {
                proof {
                    m.n = m.n + 1;
                }
                let Some(&o) = cl.others.get(k) else {
                    break;
                };
                v.push((o, o));
                k += 1;
            }
            v.push((cl.c, cl.c));
            // `ClassSet::from_ranges(v).ranges`, which is this normalize.
            let tracked mut st = cg_pcre2_syntax::sort::Steps { n: 0 };
            normalize_counted(&mut v, u32::MAX, Tracked(&mut st));
            proof {
                m.n = m.n + st.n;
                cg_pcre2_syntax::sort::lemma_sort_bound_mono(k as int + 1, cl.others@.len() as int + 1);
            }
            Some(v)
        },
        NodeKind::Class(set) => class::ranges_counted(set, utf, Tracked(m)),
        NodeKind::Property(p) => {
            let set = ClassSet { ranges: Vec::new(), props: vec![*p], negated: false };
            proof {
                assert(set.ranges@.len() == 0);
                assert(set.props@.len() == 1);
            }
            class::ranges_counted(&set, utf, Tracked(m))
        },
        NodeKind::AnyChar => Some(vec![(0, max)]),
        NodeKind::AnyNotNewline => {
            let nl = u32::from(newline);
            let mut v = vec![(nl + 1, max)];
            if let Some(below) = nl.checked_sub(1) {
                v.insert(0, (0, below));
            }
            Some(v)
        },
        NodeKind::AnyCodeUnit if !utf => Some(vec![(0, max)]),
        _ => None,
    }
}

} // verus!

verus! {

/// Two inclusive ranges share a character.
spec fn meet(x: (u32, u32), y: (u32, u32)) -> bool {
    x.0 <= y.1 && y.0 <= x.1 && x.0 <= x.1 && y.0 <= y.1
}

/// Whether two normalized range lists share a character: `true` only
/// with a character in a range of each. PW10: one step per round, each
/// moving past a range of one list.
fn overlap(a: &[(u32, u32)], b: &[(u32, u32)], Tracked(m): Tracked<&mut Meter>) -> (r: bool)
    requires
        forall|i: int| 0 <= i < a@.len() ==> #[trigger] a@[i].0 <= a@[i].1,
        forall|j: int| 0 <= j < b@.len() ==> #[trigger] b@[j].0 <= b@[j].1,
    ensures
        r ==> exists|i: int, j: int| 0 <= i < a@.len() && 0 <= j < b@.len() && #[trigger] meet(a@[i], b@[j]),
        final(m).n <= old(m).n + a@.len() + b@.len(),
{
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len()
        invariant
            forall|i: int| 0 <= i < a@.len() ==> #[trigger] a@[i].0 <= a@[i].1,
            forall|j: int| 0 <= j < b@.len() ==> #[trigger] b@[j].0 <= b@[j].1,
            i <= a@.len(),
            j <= b@.len(),
            m.n <= old(m).n + i + j,
        decreases a@.len() - i + b@.len() - j,
    {
        proof {
            m.n = m.n + 1;
        }
        let (alo, ahi) = a[i];
        let (blo, bhi) = b[j];
        if ahi < blo {
            i += 1;
        } else if bhi < alo {
            j += 1;
        } else {
            proof {
                assert(meet(a@[i as int], b@[j as int]));
            }
            return true;
        }
    }
    false
}

/// [`overlap`] with a meter of its own, for the tests.
#[cfg(test)]
fn overlap_of(a: &[(u32, u32)], b: &[(u32, u32)]) -> (r: bool)
    requires
        forall|i: int| 0 <= i < a@.len() ==> #[trigger] a@[i].0 <= a@[i].1,
        forall|j: int| 0 <= j < b@.len() ==> #[trigger] b@[j].0 <= b@[j].1,
{
    let tracked mut m = Meter { n: 0 };
    overlap(a, b, Tracked(&mut m))
}


/// The shortest match of node `c` found so far (0 for a node not seen).
fn min_of(min: &[u32], c: NodeId) -> u32 {
    match min.get(c.index()) {
        Some(m) => *m,
        None => 0,
    }
}

/// The shortest match of each node, in characters (saturating), for the
/// node kinds the linear engine accepts: one entry per node. PW10: one
/// step per node and one per item of a sequence or an alternation.
fn minimums(ir: &Ir, Tracked(mt): Tracked<&mut Meter>) -> (r: Vec<u32>)
    ensures
        r@.len() == ir.nodes@.len(),
        final(mt).n <= old(mt).n + ir.nodes@.len() + kids_total(ir.nodes@, ir.nodes@.len() as int),
{
    let mut min = vec![0u32; ir.nodes.len()];
    let mut i = 0;
    while i < ir.nodes.len()
        invariant
            min@.len() == ir.nodes@.len(),
            i <= ir.nodes@.len(),
            mt.n <= old(mt).n + i + kids_total(ir.nodes@, i as int),
        decreases ir.nodes@.len() - i,
    {
        proof {
            mt.n = mt.n + 1;
        }
        let ghost mi = mt.n;
        let m = match &ir.nodes[i].kind {
            NodeKind::Concat(items) => {
                let mut a = 0u32;
                let mut k = 0;
                while k < items.len()
                    invariant
                        k <= items@.len(),
                        mt.n == mi + k,
                    decreases items@.len() - k,
                {
                    proof {
                        mt.n = mt.n + 1;
                    }
                    a = a.saturating_add(min_of(&min, items[k]));
                    k += 1;
                }
                a
            },
            NodeKind::Alternation(items) => {
                let mut best: Option<u32> = None;
                let mut k = 0;
                while k < items.len()
                    invariant
                        k <= items@.len(),
                        mt.n == mi + k,
                    decreases items@.len() - k,
                {
                    proof {
                        mt.n = mt.n + 1;
                    }
                    let m = min_of(&min, items[k]);
                    best = match best {
                        Some(b) if b <= m => Some(b),
                        _ => Some(m),
                    };
                    k += 1;
                }
                best.unwrap_or(0)
            },
            NodeKind::Group(c) => min_of(&min, *c),
            NodeKind::Capture { child: c, .. } => min_of(&min, *c),
            NodeKind::Repeat(r) => min_of(&min, r.child).saturating_mul(r.min),
            NodeKind::Literal(_)
            | NodeKind::CaselessLiteral(_)
            | NodeKind::Class(_)
            | NodeKind::Property(_)
            | NodeKind::AnyChar
            | NodeKind::AnyNotNewline
            | NodeKind::AnyCodeUnit => 1,
            _ => 0,
        };
        min.set(i, m);
        i += 1;
    }
    min
}

} // verus!

verus! {

/// One child of node `k` weighs less than `k`.
proof fn lemma_one_child_lighter(ir: &Ir, k: int, c: NodeId)
    requires
        0 <= c.spec_index() < k < ir.nodes@.len(),
    ensures
        weight(ir, c) < pw(base(ir), k as nat),
{
    lemma_weight_below(ir, c, k);
    let b = base(ir);
    let p = pw(b, (k - 1) as nat);
    assert(pw(b, k as nat) == b * p);
    lemma_pw_mono(b, 0, (k - 1) as nat);
    assert(p < b * p) by (nonlinear_arith)
        requires
            b >= 2,
            p >= 1,
    ;
}

/// The items of a sequence or an alternation at node `k` weigh less
/// together than `k` (none at node 0).
proof fn lemma_children_lighter_or_none(ir: &Ir, k: int, total: nat)
    requires
        0 <= k < ir.nodes@.len(),
        total <= items_of(&ir.nodes@[k].kind) * pw(base(ir), (k - 1) as nat),
        k == 0 ==> items_of(&ir.nodes@[k].kind) == 0,
    ensures
        total < pw(base(ir), k as nat),
{
    if k == 0 {
        assert(total == 0) by (nonlinear_arith)
            requires
                total <= 0 * pw(base(ir), (k - 1) as nat),
        ;
    } else {
        lemma_children_lighter(ir, k, total);
    }
}

/// Every recorded parent is above its child and inside the arena.
spec fn parents_ok(parent: Seq<Option<NodeId>>, n: int) -> bool {
    forall|c: int|
        0 <= c < parent.len() ==> (#[trigger] parent[c] matches Some(p) ==> c < p.spec_index() < n)
}

/// Records `p` as the parent of child `c`.
fn set_parent(parent: &mut [Option<NodeId>], c: NodeId, p: NodeId, Ghost(n): Ghost<int>)
    requires
        parents_ok(old(parent)@, n),
        c.spec_index() < p.spec_index() < n,
    ensures
        parents_ok(final(parent)@, n),
        final(parent)@.len() == old(parent)@.len(),
{
    if let Some(slot) = parent.get_mut(c.index()) {
        *slot = Some(p);
    }
}

/// Records node `p` (of kind `kind`) as the parent of each of its
/// children (`for_each_child`). PW10: one step per item of a sequence or
/// an alternation.
fn set_parents(
    parent: &mut [Option<NodeId>],
    kind: &NodeKind,
    p: NodeId,
    Ghost(n): Ghost<int>,
    Tracked(m): Tracked<&mut Meter>,
)
    requires
        parents_ok(old(parent)@, n),
        p.spec_index() < n,
        children_below(kind, p.spec_index() as int),
    ensures
        parents_ok(final(parent)@, n),
        final(parent)@.len() == old(parent)@.len(),
        final(m).n <= old(m).n + child_seq(kind).len(),
{
    let ghost len = parent@.len();
    match kind {
        NodeKind::Concat(items) | NodeKind::Alternation(items) => {
            let mut k: usize = 0;
            while k < items.len()
                invariant
                    parents_ok(parent@, n),
                    parent@.len() == len,
                    p.spec_index() < n,
                    forall|i: int| 0 <= i < items@.len() ==> (#[trigger] items@[i]).spec_index() < p.spec_index(),
                    k <= items@.len(),
                    m.n == old(m).n + k,
                decreases items@.len() - k,
            {
                proof {
                    m.n = m.n + 1;
                }
                let Some(&c) = items.get(k) else {
                    break;
                };
                set_parent(parent, c, p, Ghost(n));
                k += 1;
            }
        },
        NodeKind::Group(child)
        | NodeKind::Atomic(child)
        | NodeKind::Capture { child, .. }
        | NodeKind::ScanSubstring { child, .. }
        | NodeKind::ScriptRun { child, .. } => set_parent(parent, *child, p, Ghost(n)),
        NodeKind::Lookaround(l) => set_parent(parent, l.child, p, Ghost(n)),
        NodeKind::Repeat(r) => set_parent(parent, r.child, p, Ghost(n)),
        NodeKind::Conditional(c) => {
            if let Condition::Assertion { callout, assertion } = &c.cond {
                if let Some(id) = callout {
                    set_parent(parent, *id, p, Ghost(n));
                }
                set_parent(parent, *assertion, p, Ghost(n));
            }
            set_parent(parent, c.yes, p, Ghost(n));
            if let Some(no) = c.no {
                set_parent(parent, no, p, Ghost(n));
            }
        },
        // The leaves, listed so that a new variant with children has to
        // be handled here (as in `NodeKind::for_each_child`).
        NodeKind::Empty
        | NodeKind::Literal(_)
        | NodeKind::CaselessLiteral(_)
        | NodeKind::Class(_)
        | NodeKind::Property(_)
        | NodeKind::AnyChar
        | NodeKind::AnyNotNewline
        | NodeKind::AnyCodeUnit
        | NodeKind::AnyNewline
        | NodeKind::ExtendedGrapheme
        | NodeKind::Assertion(_)
        | NodeKind::ResetMatchStart
        | NodeKind::Backref(_)
        | NodeKind::Recurse(_)
        | NodeKind::Verb(_)
        | NodeKind::Callout(_) => {},
    }
}

/// PW10: the sizes ([`usz`], PW7's unfolded size) of the nodes on a
/// stack, what expanding it may still cost.
pub(crate) open spec fn ssum(nodes: Seq<Node>, s: Seq<NodeId>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        ssum(nodes, s.drop_last()) + usz(nodes, s.last().spec_index() as int)
    }
}

/// [`expand`]'s account of its item sets: `xs` steps so far in item sets
/// and overlaps, at most `x` for each of its `pops` rounds, which are
/// among the meter's other steps (`n - xs`, from `n0`) and at most the
/// stack's sizes `s0` and one.
pub(crate) open spec fn xok(n: nat, xs: int, pops: int, x: int, s0: int, n0: int) -> bool {
    &&& 0 <= pops
    &&& 0 <= x
    &&& xs <= x * pops
    &&& pops <= n - xs - n0
    &&& x * pops <= x * (s0 + 1)
}

/// A push adds the node's size.
proof fn lemma_ssum_push(nodes: Seq<Node>, s: Seq<NodeId>, x: NodeId)
    ensures
        ssum(nodes, s.push(x)) == ssum(nodes, s) + usz(nodes, x.spec_index() as int),
{
    assert(s.push(x).drop_last() =~= s);
}

/// The largest [`usz`] among the first `j` nodes, and at least one.
pub(crate) open spec fn umax(nodes: Seq<Node>, j: int) -> nat
    decreases j,
{
    if j <= 0 {
        1
    } else {
        let a = umax(nodes, j - 1);
        let b = usz(nodes, j - 1);
        if a >= b {
            a
        } else {
            b
        }
    }
}

proof fn lemma_umax(nodes: Seq<Node>, j: int, k: int)
    requires
        0 <= k < j,
    ensures
        usz(nodes, k) <= umax(nodes, j),
    decreases j,
{
    if k < j - 1 {
        lemma_umax(nodes, j - 1, k);
    }
}

/// The largest node's size (read through [`lemma_utop`]).
pub(crate) closed spec fn utop(ir: &Ir) -> nat {
    umax(ir.nodes@, ir.nodes@.len() as int)
}

/// Every node is at most [`utop`].
proof fn lemma_utop(ir: &Ir, k: int)
    requires
        0 <= k < ir.nodes@.len(),
    ensures
        usz(ir.nodes@, k) <= utop(ir),
{
    lemma_umax(ir.nodes@, ir.nodes@.len() as int, k);
}

/// PW10: what [`item_set`] may spend on node `k` and the ranges it may
/// return ([`icost`] and [`ilen`]).
pub(crate) open spec fn iw(nodes: Seq<Node>, k: int, utf: bool) -> nat {
    if 0 <= k < nodes.len() {
        (icost(nodes[k].kind, utf) + ilen(nodes[k].kind)) as nat
    } else {
        0
    }
}

/// The largest [`iw`] among the first `j` nodes, and at least one.
pub(crate) open spec fn imax(nodes: Seq<Node>, j: int, utf: bool) -> nat
    decreases j,
{
    if j <= 0 {
        1
    } else {
        let a = imax(nodes, j - 1, utf);
        let b = iw(nodes, j - 1, utf);
        if a >= b {
            a
        } else {
            b
        }
    }
}

proof fn lemma_imax(nodes: Seq<Node>, j: int, k: int, utf: bool)
    requires
        0 <= k < j,
    ensures
        iw(nodes, k, utf) <= imax(nodes, j, utf),
    decreases j,
{
    if k < j - 1 {
        lemma_imax(nodes, j - 1, k, utf);
    }
}

proof fn lemma_imax_one(nodes: Seq<Node>, j: int, utf: bool)
    ensures
        imax(nodes, j, utf) >= 1,
    decreases j,
{
    if j > 0 {
        lemma_imax_one(nodes, j - 1, utf);
    }
}

/// PW10: the most any single-character item of the arena costs
/// [`item_set`] with the ranges it returns (read through
/// [`lemma_itop`]).
pub(crate) closed spec fn itop(ir: &Ir, utf: bool) -> nat {
    imax(ir.nodes@, ir.nodes@.len() as int, utf)
}

/// Node `k`'s [`item_set`] costs at most [`itop`] steps and returns at
/// most [`itop`] ranges, and [`itop`] is at least one.
proof fn lemma_itop(ir: &Ir, utf: bool, k: int)
    requires
        0 <= k < ir.nodes@.len(),
    ensures
        icost(ir.nodes@[k].kind, utf) + ilen(ir.nodes@[k].kind) <= itop(ir, utf),
        0 <= icost(ir.nodes@[k].kind, utf),
        0 <= ilen(ir.nodes@[k].kind),
        itop(ir, utf) >= 1,
{
    lemma_icost(ir.nodes@[k].kind, utf);
    lemma_imax(ir.nodes@, ir.nodes@.len() as int, k, utf);
    lemma_imax_one(ir.nodes@, ir.nodes@.len() as int, utf);
}

/// [`itop`] is at least one.
proof fn lemma_itop_one(ir: &Ir, utf: bool)
    ensures
        itop(ir, utf) >= 1,
{
    lemma_imax_one(ir.nodes@, ir.nodes@.len() as int, utf);
}

/// PW10: what [`expand`] may spend on the item sets of one node it pops:
/// the node's [`item_set`] and an [`overlap`] with the repeat's own set,
/// each list at most [`itop`] long.
pub(crate) open spec fn xcost(ir: &Ir, utf: bool) -> nat {
    2 * itop(ir, utf)
}

/// PW10: what [`follow`] may spend on one parent, with the sizes of the
/// nodes it collects there: twice the largest node's size and one.
pub(crate) open spec fn walk_cost(ir: &Ir) -> nat {
    2 * utop(ir) + 1
}

/// PW10: what the walk ([`follow`]) may spend with the sizes of what it
/// collects: at most every node and the root's parent, [`walk_cost`]
/// each.
pub(crate) open spec fn walk_bound(ir: &Ir) -> nat {
    (ir.nodes@.len() + 1) * walk_cost(ir)
}

/// PW10: the most steps one changed repeat takes: its round, its own
/// item set ([`itop`]), the walk ([`walk_bound`]), and the expansion:
/// what the walk collected and its empty round, with [`xcost`] for each
/// of those rounds.
pub(crate) open spec fn repeat_bound(ir: &Ir, utf: bool) -> nat {
    walk_bound(ir) + 2 + itop(ir, utf) + xcost(ir, utf) * (walk_bound(ir) + 1)
}

/// PW10: the most steps [`check`] takes for `c` changed repeats: the
/// parents and the minimums (each node and each child once), then
/// [`repeat_bound`] per repeat.
pub(crate) open spec fn check_bound(ir: &Ir, c: nat, utf: bool) -> nat {
    2 * ir.nodes@.len() + 2 * kids_total(ir.nodes@, ir.nodes@.len() as int) + c * repeat_bound(ir, utf)
}

/// PW10 in the arena's length (#1168): what [`usz`] is below for an arena
/// in which no node has two parents, twice the arena's length and its
/// nodes' own rounds (PW7's [`own_total`]).
pub(crate) open spec fn utop_len(ir: &Ir) -> nat {
    2 * ir.nodes@.len() + own_total(ir.nodes@, ir.nodes@.len() as int)
}

/// [`walk_bound`] with [`utop_len`] for [`utop`].
pub(crate) open spec fn walk_len_bound(ir: &Ir) -> nat {
    (ir.nodes@.len() + 1) * (2 * utop_len(ir) + 1)
}

/// [`repeat_bound`] with [`walk_len_bound`] for [`walk_bound`].
pub(crate) open spec fn repeat_len_bound(ir: &Ir, utf: bool) -> nat {
    walk_len_bound(ir) + 2 + itop(ir, utf) + xcost(ir, utf) * (walk_len_bound(ir) + 1)
}

/// PW10 in the arena's length (#1168): [`check_bound`] for an arena in
/// which no node has two parents, `4 N + C (W + 2 + T + 2 T (W + 1))`
/// with `W = (N + 1) (2 (2 N + O) + 1)`, for `O` the nodes' own rounds.
pub(crate) open spec fn check_len_bound(ir: &Ir, c: nat, utf: bool) -> nat {
    4 * ir.nodes@.len() + c * repeat_len_bound(ir, utf)
}

/// The largest of the first `j` sizes is within a bound on each, and
/// one.
proof fn lemma_umax_le(nodes: Seq<Node>, j: int, b: nat)
    requires
        b >= 1,
        forall|k: int| 0 <= k < j ==> #[trigger] usz(nodes, k) <= b,
    ensures
        umax(nodes, j) <= b,
    decreases j,
{
    if j > 0 {
        lemma_umax_le(nodes, j - 1, b);
        assert(usz(nodes, j - 1) <= b);
    }
}

/// PW10 in the arena's length (#1168): for an arena in which no node has
/// two parents, [`check_bound`] is within [`check_len_bound`].
pub(crate) proof fn lemma_check_len(ir: &Ir, c: nat, utf: bool)
    requires
        ir.wf(),
        tree(ir.nodes@),
    ensures
        check_bound(ir, c, utf) <= check_len_bound(ir, c, utf),
{
    let nodes = ir.nodes@;
    let n = nodes.len() as int;
    let b = utop_len(ir);
    assert forall|k: int| 0 <= k < n implies #[trigger] usz(nodes, k) <= b by {
        lemma_usz_tree(ir, k);
    }
    lemma_usz_tree(ir, 0);
    lemma_umax_le(nodes, n, b);
    assert(utop(ir) <= b);
    let w = walk_bound(ir) as int;
    let wl = walk_len_bound(ir) as int;
    let u = utop(ir) as int;
    assert((n + 1) * (2 * u + 1) <= (n + 1) * (2 * (b as int) + 1)) by (nonlinear_arith)
        requires
            u <= b,
            n >= 0,
    ;
    assert(w <= wl);
    let x = xcost(ir, utf) as int;
    assert(x * (w + 1) <= x * (wl + 1)) by (nonlinear_arith)
        requires
            w <= wl,
            x >= 0,
    ;
    let r = repeat_bound(ir, utf) as int;
    let rl = repeat_len_bound(ir, utf) as int;
    assert(r <= rl);
    assert(c * r <= c * rl) by (nonlinear_arith)
        requires
            r <= rl,
            c >= 0,
    ;
}

/// Whether node `id` can match the empty string (no minimum recorded
/// counts as yes).
fn nullable(min: &[u32], id: NodeId) -> bool {
    min.get(id.index()).is_none_or(|&m: &u32| m == 0)
}

/// Whether every repeat in `changed` (made possessive by the pass) matches
/// as written: see the module comment. PW10: at most [`check_bound`]
/// steps ([`check_counted`]).
pub(super) fn check(ir: &Ir, changed: &[NodeId], utf: bool, newline: u8) -> Option<()>
    requires
        ir.wf(),
        newline < 0xff,
{
    let tracked mut m = Meter { n: 0 };
    let r = check_counted(ir, changed, utf, newline, Tracked(&mut m));
    proof {
        assert(m.n <= check_bound(ir, changed@.len(), utf));
        // In the arena's length (#1168), for an arena in which no node
        // has two parents, as lowering's is.
        if tree(ir.nodes@) {
            lemma_check_len(ir, changed@.len(), utf);
            assert(m.n <= check_len_bound(ir, changed@.len(), utf));
        }
    }
    r
}

/// The parent of each node (`None` for the root and for a node no node
/// names). PW10: one step per node, and [`set_parents`]'.
fn parents(ir: &Ir, Tracked(m): Tracked<&mut Meter>) -> (parent: Vec<Option<NodeId>>)
    requires
        ir.wf(),
    ensures
        parent@.len() == ir.nodes@.len(),
        parents_ok(parent@, ir.nodes@.len() as int),
        final(m).n <= old(m).n + ir.nodes@.len() + kids_total(ir.nodes@, ir.nodes@.len() as int),
{
    let n = ir.nodes.len();
    let mut parent: Vec<Option<NodeId>> = vec![None; n];
    let mut i: usize = 0;
    while i < n
        invariant
            parent@.len() == n,
            n == ir.nodes@.len(),
            parents_ok(parent@, n as int),
            ir.wf(),
            i <= n,
            m.n <= old(m).n + i + kids_total(ir.nodes@, i as int),
        decreases n - i,
    {
        proof {
            m.n = m.n + 1;
        }
        let Some(node) = ir.nodes.get(i) else {
            break;
        };
        proof {
            assert(children_below(&ir.nodes@[i as int].kind, i as int));
        }
        set_parents(&mut parent, &node.kind, NodeId::new(i), Ghost(n as int), Tracked(m));
        i += 1;
    }
    proof {
        lemma_kids_total_mono(ir.nodes@, i as int, n as int);
    }
    parent
}

/// [`check`], its rounds counted (PW10): the parents and the minimums
/// once, then for each changed repeat at most [`repeat_bound`] steps.
fn check_counted(ir: &Ir, changed: &[NodeId], utf: bool, newline: u8, Tracked(m): Tracked<&mut Meter>) -> (r: Option<
    (),
>)
    requires
        ir.wf(),
        newline < 0xff,
    ensures
        final(m).n <= old(m).n + check_bound(ir, changed@.len(), utf),
{
    if changed.is_empty() {
        return Some(());
    }
    let ghost n = ir.nodes@.len();
    let parent = parents(ir, Tracked(m));
    let min = minimums(ir, Tracked(m));
    let ghost start = old(m).n + 2 * n + 2 * kids_total(ir.nodes@, n as int);
    let ghost rb = repeat_bound(ir, utf);
    let ghost w = walk_bound(ir);
    let ghost x = xcost(ir, utf);
    let mut ci: usize = 0;
    while ci < changed.len()
        invariant
            parent@.len() == n,
            n == ir.nodes@.len(),
            parents_ok(parent@, n as int),
            ir.wf(),
            newline < 0xff,
            ci <= changed@.len(),
            rb == repeat_bound(ir, utf),
            w == walk_bound(ir),
            x == xcost(ir, utf),
            start == old(m).n + 2 * n + 2 * kids_total(ir.nodes@, n as int),
            m.n <= start + ci * rb,
        decreases changed@.len() - ci,
    {
        let ghost m0 = m.n;
        proof {
            m.n = m.n + 1;
            assert((ci + 1) * rb == ci * rb + rb) by (nonlinear_arith);
            assert((ci + 1) * rb <= changed@.len() * rb) by (nonlinear_arith)
                requires
                    ci < changed@.len(),
            ;
        }
        let Some(&r) = changed.get(ci) else {
            break;
        };
        ci += 1;
        let NodeKind::Repeat(rep) = &ir.get(r)?.kind else {
            return None;
        };
        let lazy = rep.greed == Greed::Lazy;
        let child = ir.get(rep.child)?;
        proof {
            lemma_itop(ir, utf, rep.child.spec_index() as int);
        }
        let own = item_set(&child.kind, utf, newline, Tracked(m))?;
        let ghost m1 = m.n;
        // The walk counts into its own meter, which starts at zero: what
        // it collects is then at most `w` in size.
        let tracked mut fm = Meter { n: 0 };
        let f = follow(ir, &parent, &min, r, Tracked(&mut fm));
        proof {
            m.n = m.n + fm.n;
        }
        let (firsts, reached_end) = f?;
        let ghost s = ssum(ir.nodes@, firsts@);
        if reached_end && lazy {
            return None;
        }
        proof {
            assert(x * (s + 1) <= x * (w + 1)) by (nonlinear_arith)
                requires
                    s <= w,
            ;
        }
        expand(ir, &min, &own, firsts, utf, newline, Tracked(m))?;
        proof {
            assert(m.n <= m0 + rb);
        }
    }
    proof {
        assert(ci * rb <= changed@.len() * rb) by (nonlinear_arith)
            requires
                ci <= changed@.len(),
        ;
    }
    Some(())
}

/// What can follow repeat `r`: walking up from it, the nodes whose first
/// items can come next (to expand with [`expand`]), and whether the walk
/// reached the end of the pattern. Each parent is above its child, so the
/// walk ends. PW10: one step per parent and [`follow_concat`]'s, at most
/// [`walk_cost`] per parent, of which the nodes collected take their
/// sizes.
fn follow(ir: &Ir, parent: &[Option<NodeId>], min: &[u32], r: NodeId, Tracked(m): Tracked<&mut Meter>) -> (res:
    Option<(Vec<NodeId>, bool)>)
    requires
        ir.wf(),
        parent@.len() == ir.nodes@.len(),
        parents_ok(parent@, ir.nodes@.len() as int),
    ensures
        final(m).n <= old(m).n + (ir.nodes@.len() + 1) * walk_cost(ir),
        res matches Some((s, _)) ==> final(m).n + ssum(ir.nodes@, s@) <= old(m).n + (ir.nodes@.len() + 1)
            * walk_cost(ir),
{
    let ghost n = ir.nodes@.len() as int;
    let ghost wc = walk_cost(ir);
    // The first items of a node: pushed on `stack`, checked by `expand`.
    let mut firsts: Vec<NodeId> = Vec::new();
    let mut cursor = r;
    let mut reached_end = true;
    // The parents met so far.
    let ghost mut t: nat = 0;
    loop
        invariant_except_break
            m.n + ssum(ir.nodes@, firsts@) <= old(m).n + t * wc,
        invariant
            parent@.len() == n,
            n == ir.nodes@.len(),
            parents_ok(parent@, n as int),
            ir.wf(),
            wc == walk_cost(ir),
            t == 0 || (cursor.spec_index() < n && t <= cursor.spec_index() + 1),
            t <= n,
        ensures
            m.n + ssum(ir.nodes@, firsts@) <= old(m).n + (n + 1) * wc,
        decreases (if cursor.spec_index() < n { n - cursor.spec_index() } else { n + 1 }),
    {
        proof {
            m.n = m.n + 1;
            assert((t + 1) * wc == t * wc + wc) by (nonlinear_arith);
            assert((t + 1) * wc <= (n + 1) * wc) by (nonlinear_arith)
                requires
                    t <= n,
            ;
        }
        let Some(p) = *parent.get(cursor.index())? else {
            break;
        };
        let mut stop = false;
        let ghost k = p.spec_index() as int;
        let ghost before = m.n + ssum(ir.nodes@, firsts@);
        proof {
            lemma_utop(ir, k);
        }
        match &ir.get(p)?.kind {
            NodeKind::Concat(items) => {
                if follow_concat(Ghost(ir), items, cursor, min, &mut firsts, Ghost(k), Tracked(m))? {
                    reached_end = false;
                    stop = true;
                }
            },
            NodeKind::Alternation(_) | NodeKind::Group(_) | NodeKind::Capture { .. } => {},
            // The body again, where the repeat can loop.
            NodeKind::Repeat(outer) => {
                if outer.max.is_none_or(|max: u32| max > 1) {
                    let ghost b = firsts@;
                    firsts.push(outer.child);
                    proof {
                        lemma_ssum_push(ir.nodes@, b, outer.child);
                        lemma_one_share(ir, k, outer.child);
                    }
                }
            },
            _ => return None,
        }
        proof {
            assert(m.n + ssum(ir.nodes@, firsts@) <= before + 2 * usz(ir.nodes@, k));
            t = t + 1;
        }
        // (Moved before the `stop` test, which ends the walk: the cursor
        // is not read after it.)
        cursor = p;
        if stop {
            break;
        }
    }
    Some((firsts, reached_end))
}

/// A sequence's part of [`follow`], for the sequence `items` (node `k`)
/// that holds `cursor`: the items after the cursor, pushed on `firsts` up
/// to one that cannot match the empty string, and `Some(true)` when there
/// is one (the walk stops at it); `None` when the cursor is not an item.
/// PW10: one step per item looked at, at most twice the sequence's size
/// with the sizes of the items pushed. (`items` is the node's own `Vec`,
/// which the precondition names.)
#[allow(clippy::ptr_arg)]
fn follow_concat(
    Ghost(ir): Ghost<&Ir>,
    items: &Vec<NodeId>,
    cursor: NodeId,
    min: &[u32],
    firsts: &mut Vec<NodeId>,
    Ghost(k): Ghost<int>,
    Tracked(m): Tracked<&mut Meter>,
) -> (stop: Option<bool>)
    requires
        ir.wf(),
        0 <= k < ir.nodes@.len(),
        ir.nodes@[k].kind == NodeKind::Concat(*items),
    ensures
        final(m).n + ssum(ir.nodes@, final(firsts)@) <= old(m).n + ssum(ir.nodes@, old(firsts)@) + 2 * usz(
            ir.nodes@,
            k,
        ),
{
    let ghost nodes = ir.nodes@;
    let ghost m0 = m.n;
    let ghost s0 = ssum(nodes, firsts@);
    let ghost len = items@.len() as int;
    proof {
        lemma_usz(nodes, k);
        lemma_kids_below(ir, k);
        assert(child_seq(&nodes[k].kind) == items@);
        lemma_rsum_range(nodes, k, items@, 0, len);
        lemma_rsum(nodes, k, items@, len);
    }
    // Where the cursor is among the items (`position`).
    let mut at: Option<usize> = None;
    let mut q: usize = 0;
    while q < items.len()
        invariant_except_break
            at is None,
            q <= len,
            m.n == m0 + q,
        invariant
            len == items@.len(),
        ensures
            at matches Some(a) ==> a < items@.len() && a < usize::MAX && m.n == m0 + a + 1,
            at is None ==> m.n == m0 + len,
        decreases items@.len() - q,
    {
        proof {
            m.n = m.n + 1;
        }
        if let Some(&c) = items.get(q) {
            if c == cursor {
                at = Some(q);
                break;
            }
        }
        q += 1;
    }
    let at = at?;
    proof {
        lemma_rsum_range(nodes, k, items@, 0, at + 1);
        assert(m0 + at + 1 + s0 + rsum(nodes, k, items@, at + 1) <= m0 + s0 + 2 * usz(nodes, k));
    }
    // The items after it (`items.get(at + 1..)`, which cannot fail).
    let mut q: usize = at + 1;
    while q < items.len()
        invariant
            nodes == ir.nodes@,
            0 <= k < nodes.len(),
            ir.nodes@[k].kind == NodeKind::Concat(*items),
            forall|i: int| 0 <= i < items@.len() ==> (#[trigger] items@[i]).spec_index() < k,
            at + 1 <= q <= items@.len(),
            m.n + ssum(nodes, firsts@) + rsum(nodes, k, items@, q as int) <= m0 + at + 1 + s0 + rsum(
                nodes,
                k,
                items@,
                at + 1,
            ),
            m0 + at + 1 + s0 + rsum(nodes, k, items@, at + 1) <= m0 + s0 + 2 * usz(nodes, k),
            m0 == old(m).n,
            s0 == ssum(nodes, old(firsts)@),
        decreases items@.len() - q,
    {
        proof {
            m.n = m.n + 1;
        }
        let Some(&y) = items.get(q) else {
            break;
        };
        let ghost b = firsts@;
        firsts.push(y);
        proof {
            lemma_ssum_push(nodes, b, y);
            lemma_rsum(nodes, k, items@, q as int);
            lemma_csz(nodes, k, y);
        }
        if !nullable(min, y) {
            return Some(true);
        }
        q += 1;
    }
    Some(false)
}

/// Expands the nodes on `stack` to their first single-character items,
/// each checked against `own`: `None` when one can match a character of
/// `own` (or the newline before a `$`), or is not followed. Each node
/// gives way to its children, which weigh less together
/// (`analysis::measure`), so the expansion ends. PW10: one step per node
/// popped and per item pushed, at most the stack's sizes ([`ssum`]) and
/// the round that finds it empty; and for each of those rounds at most
/// [`xcost`] for the item sets and their overlap.
fn expand(
    ir: &Ir,
    min: &[u32],
    own: &Ranges,
    firsts: Vec<NodeId>,
    utf: bool,
    newline: u8,
    Tracked(mt): Tracked<&mut Meter>,
) -> (r: Option<()>)
    requires
        ir.wf(),
        newline < 0xff,
        class::ok(own@),
        own@.len() <= itop(ir, utf),
    ensures
        final(mt).n <= old(mt).n + ssum(ir.nodes@, firsts@) + 1 + xcost(ir, utf) * (ssum(ir.nodes@, firsts@) + 1),
{
    let ghost nodes = ir.nodes@;
    let ghost e = mt.n + ssum(nodes, firsts@);
    // The item sets' and overlaps' steps so far (`xs`), at most `xc` for
    // each round (`pops`).
    let ghost mut xs: int = 0;
    let ghost mut pops: int = 0;
    let ghost xc: int = xcost(ir, utf) as int;
    let ghost s0: int = ssum(nodes, firsts@) as int;
    let ghost mt0: int = mt.n as int;
    proof {
        lemma_itop_one(ir, utf);
        assert(0 <= xc * (s0 + 1) && xc * 0 == 0) by (nonlinear_arith)
            requires
                0 <= xc,
                0 <= s0,
        ;
    }
    let mut stack = firsts;
    loop
        invariant_except_break
            mt.n - xs + ssum(nodes, stack@) <= e,
        invariant
            ir.wf(),
            newline < 0xff,
            class::ok(own@),
            own@.len() <= itop(ir, utf),
            itop(ir, utf) >= 1,
            nodes == ir.nodes@,
            e == old(mt).n + ssum(nodes, firsts@),
            xc == xcost(ir, utf),
            s0 == ssum(nodes, firsts@),
            mt0 == old(mt).n,
            xok(mt.n, xs, pops, xc, s0, mt0),
        ensures
            mt.n - xs <= e + 1,
            xok(mt.n, xs, pops, xc, s0, mt0),
        decreases weights(ir, stack@),
    {
        proof {
            mt.n = mt.n + 1;
            pops = pops + 1;
            assert(xc * pops == xc * (pops - 1) + xc) by (nonlinear_arith);
            assert(xc * pops <= xc * (s0 + 1)) by (nonlinear_arith)
                requires
                    0 <= xc,
                    pops <= s0 + 1,
            ;
        }
        // This round's item sets may take `xc` more.
        let ghost xb = xs;
        proof {
            assert(xb + xc <= xc * pops);
        }
        let ghost before = stack@;
        let Some(id) = stack.pop() else {
            break;
        };
        let ghost rest = stack@;
        proof {
            assert(before =~= rest.push(id));
            lemma_ssum_push(nodes, rest, id);
        }
        let node = ir.get(id)?;
        let ghost k = id.spec_index() as int;
        let ghost p = pw(base(ir), (k - 1) as nat);
        let ghost m1 = mt.n;
        proof {
            assert(children_below(&ir.nodes@[k].kind, k));
            lemma_pw_mono(base(ir), 0, k as nat);
            lemma_usz(nodes, k);
            lemma_kids_below(ir, k);
        }
        match &node.kind {
                NodeKind::Concat(items) => {
                    let mut q: usize = 0;
                    while q < items.len()
                        invariant
                            ir.wf(),
                            0 <= k < ir.nodes@.len(),
                            ir.nodes@[k].kind == NodeKind::Concat(*items),
                            q <= items@.len(),
                            p == pw(base(ir), (k - 1) as nat),
                            weights(ir, stack@) <= weights(ir, rest) + q * p,
                            weights(ir, stack@) >= weights(ir, rest),
                            forall|i: int| 0 <= i < items@.len() ==> (#[trigger] items@[i]).spec_index() < k,
                            nodes == ir.nodes@,
                            mt.n + ssum(nodes, stack@) + rsum(nodes, k, items@, q as int) <= m1 + ssum(nodes, rest)
                                + rsum(nodes, k, items@, 0),
                            pops <= mt.n - xs - mt0,
                        ensures
                            q <= items@.len(),
                            weights(ir, stack@) <= weights(ir, rest) + q * p,
                            weights(ir, stack@) >= weights(ir, rest),
                            mt.n + ssum(nodes, stack@) + rsum(nodes, k, items@, q as int) <= m1 + ssum(nodes, rest)
                                + rsum(nodes, k, items@, 0),
                            pops <= mt.n - xs - mt0,
                        decreases items@.len() - q,
                    {
                        proof {
                            mt.n = mt.n + 1;
                        }
                        let Some(&c) = items.get(q) else {
                            break;
                        };
                        let ghost b = stack@;
                        stack.push(c);
                        proof {
                            assert(stack@.drop_last() =~= b);
                            lemma_weight_below(ir, c, k);
                            assert((q + 1) * p == q * p + p) by (nonlinear_arith);
                            lemma_ssum_push(nodes, b, c);
                            lemma_rsum(nodes, k, items@, q as int);
                            lemma_csz(nodes, k, c);
                        }
                        q += 1;
                        if !nullable(min, c) {
                            break;
                        }
                    }
                    proof {
                        if k == 0 && items@.len() > 0 {
                            assert(items@[0].spec_index() < k);
                        }
                        assert(q * p <= items@.len() * p) by (nonlinear_arith)
                            requires
                                q <= items@.len(),
                        ;
                        lemma_children_lighter_or_none(ir, k, (weights(ir, stack@) - weights(ir, rest)) as nat);
                    }
                },
                NodeKind::Alternation(items) => {
                    let mut q: usize = 0;
                    while q < items.len()
                        invariant
                            ir.wf(),
                            0 <= k < ir.nodes@.len(),
                            ir.nodes@[k].kind == NodeKind::Alternation(*items),
                            q <= items@.len(),
                            p == pw(base(ir), (k - 1) as nat),
                            weights(ir, stack@) <= weights(ir, rest) + q * p,
                            weights(ir, stack@) >= weights(ir, rest),
                            forall|i: int| 0 <= i < items@.len() ==> (#[trigger] items@[i]).spec_index() < k,
                            nodes == ir.nodes@,
                            mt.n + ssum(nodes, stack@) + rsum(nodes, k, items@, q as int) <= m1 + ssum(nodes, rest)
                                + rsum(nodes, k, items@, 0),
                            pops <= mt.n - xs - mt0,
                        decreases items@.len() - q,
                    {
                        proof {
                            mt.n = mt.n + 1;
                        }
                        let Some(&c) = items.get(q) else {
                            break;
                        };
                        let ghost b = stack@;
                        stack.push(c);
                        proof {
                            assert(stack@.drop_last() =~= b);
                            lemma_weight_below(ir, c, k);
                            assert((q + 1) * p == q * p + p) by (nonlinear_arith);
                            lemma_ssum_push(nodes, b, c);
                            lemma_rsum(nodes, k, items@, q as int);
                            lemma_csz(nodes, k, c);
                        }
                        q += 1;
                    }
                    proof {
                        if k == 0 && items@.len() > 0 {
                            assert(items@[0].spec_index() < k);
                        }
                        assert(q * p <= items@.len() * p) by (nonlinear_arith)
                            requires
                                q <= items@.len(),
                        ;
                        lemma_children_lighter_or_none(ir, k, (weights(ir, stack@) - weights(ir, rest)) as nat);
                    }
                },
                NodeKind::Group(c) | NodeKind::Capture { child: c, .. } => {
                    let ghost b = stack@;
                    stack.push(*c);
                    proof {
                        assert(stack@.drop_last() =~= b);
                        lemma_one_child_lighter(ir, k, *c);
                        lemma_ssum_push(nodes, b, *c);
                        lemma_one_share(ir, k, *c);
                    }
                },
                NodeKind::Repeat(x) => {
                    if x.max != Some(0) {
                        let ghost b = stack@;
                        stack.push(x.child);
                        proof {
                            assert(stack@.drop_last() =~= b);
                            lemma_one_child_lighter(ir, k, x.child);
                            lemma_ssum_push(nodes, b, x.child);
                            lemma_one_share(ir, k, x.child);
                        }
                    }
                },
                NodeKind::Empty => {},
                NodeKind::Assertion(a) => {
                    let before_newline = matches!(
                        a,
                        Anchor::Dollar { .. } | Anchor::DollarMultiline | Anchor::SubjectEndOrNewline
                    );
                    if before_newline {
                        let ghost i0 = mt.n;
                        let hit = overlap(own, &[(u32::from(newline), u32::from(newline))], Tracked(mt));
                        proof {
                            xs = xs + (mt.n - i0);
                        }
                        if hit {
                            return None;
                        }
                    }
                },
                kind => {
                    let ghost i0 = mt.n;
                    proof {
                        lemma_itop(ir, utf, k);
                    }
                    let other = item_set(kind, utf, newline, Tracked(mt));
                    proof {
                        xs = xs + (mt.n - i0);
                    }
                    let other = other?;
                    let ghost i1 = mt.n;
                    let hit = overlap(own, &other, Tracked(mt));
                    proof {
                        xs = xs + (mt.n - i1);
                    }
                    if hit {
                        return None;
                    }
                },
            }
    }
    Some(())
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn overlap_of_ranges() {
        assert!(overlap_of(&[(1, 3)], &[(3, 4)]));
        assert!(!overlap_of(&[(1, 3), (8, 9)], &[(4, 7), (10, 12)]));
        assert!(!overlap_of(&[], &[(0, 10)]));
    }
}
