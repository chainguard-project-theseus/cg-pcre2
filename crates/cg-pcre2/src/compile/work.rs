//! PW7: the compiler's work bound (verus/theorems/PW7.md). Every count
//! here is ghost: a [`Meter`] passed as `Tracked<&mut Meter>`, erased from
//! the shipped build.
//!
//! A step is one round of a loop in `compile/`. The work stack's rounds
//! are paid from a potential: a task carries what it may still cost
//! ([`tcost`]), a node its unfolded size ([`usz`]) times eight, and the
//! exit jumps and calls waiting to be patched one each
//! ([`super::cpot`]).

#[cfg(verus_keep_ghost)]
use super::adv::AdvTask;
#[cfg(verus_keep_ghost)]
use super::measure::child_seq;
#[cfg(verus_keep_ghost)]
use super::{Task, alts, look_alts};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::forest::{
    ksum, lemma_forest_links, lemma_forest_size, lemma_ksum_concat, lemma_wsum_mono, links, sized,
    sizes_ge, wsum,
};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::{
    CalloutKind, Condition, Ir, Node, NodeId, NodeKind, below_all, kids, tree,
};
use vstd::prelude::*;

verus! {

/// The steps taken so far.
// Ghost: ordinary builds keep the type but erase the code that reads it.
#[allow(dead_code)]
pub(crate) tracked struct Meter {
    pub ghost n: nat,
}

/// The rounds the compiler spends on node `k` itself, apart from its
/// children: a class's ranges (each with [`super::set_bits`]'s at most 32
/// bytes) and properties, with the search for its shape in
/// [`super::in_place`] ([`shape_work`]) and the check for `.`
/// ([`allany_work`]), a group list's groups ([`super::adv::list`]; its
/// copy and its check, two per group, are within the node's eight per
/// unit), a caseless character's set (its other cases and itself, the
/// fill in `one_item`), a verb's name (each character with
/// [`super::push_char`]'s at most four units), a callout's text, a
/// lookbehind's branch lengths ([`super::adv::per_branch`]), and for a
/// repeated back reference, the list its `Cond` reads
/// ([`super::adv::repeat`]).
pub(crate) closed spec fn own(nodes: Seq<Node>, k: int) -> nat {
    own_of(nodes, k)
}

/// [`own`], unfolded (through [`lemma_own`] where a proof reads it).
pub(crate) open spec fn own_of(nodes: Seq<Node>, k: int) -> nat {
    if 0 <= k < nodes.len() {
        match nodes[k].kind {
            NodeKind::Class(set) => 33 * set.ranges@.len() + set.props@.len() + allany_work(&nodes[k].kind)
                + shape_work(),
            NodeKind::CaselessLiteral(cc) => cc.others@.len() + 1,
            NodeKind::Backref(groups) => groups@.len(),
            NodeKind::Recurse(r) => ret_groups(*r),
            NodeKind::Verb(v) => 5 * verb_chars(v),
            NodeKind::Callout(co) => callout_text(*co),
            NodeKind::ScanSubstring { groups, .. } => groups@.len(),
            NodeKind::Lookaround(l) => l.branches@.len(),
            NodeKind::Conditional(c) => cond_groups(c.cond),
            NodeKind::Repeat(r) => if r.child.spec_index() < k {
                bref(nodes, r.child.spec_index() as int)
            } else {
                0
            },
            _ => 0,
        }
    } else {
        0
    }
}

/// The most rounds [`cg_pcre2_syntax::ir::Ir::class_shape_counted`]'s
/// binary search takes: each halves the range searched, which starts
/// below `2^64` (PW7, #1168).
pub(crate) open spec fn shape_work() -> nat {
    64
}

/// What [`super::allany_upto_counted`] may spend on a node of kind
/// `kind` (PW7 and PW9, #1168): for a class, the search for its shape
/// ([`shape_work`]), the scan of its ranges for one that holds every
/// character from 256 up (`analysis::study::covers_from_256_counted`)
/// and its bitmap below 256 (`ClassSet::bitmap_below_256_counted`, at
/// most `bitmap_bound` of its ranges and properties); nothing for any
/// other kind, which has no loop.
pub(crate) open spec fn allany_work(kind: &NodeKind) -> nat {
    match *kind {
        NodeKind::Class(set) => (shape_work() + set.ranges@.len() + cg_pcre2_syntax::ir::bitmap_bound(
            set.ranges@.len() as int,
            set.props@.len() as int,
        )) as nat,
        _ => 0,
    }
}

pub(crate) proof fn lemma_own(nodes: Seq<Node>, k: int)
    ensures
        own(nodes, k) == own_of(nodes, k),
{
}

/// The groups a condition lists ([`super::adv::cond_site`] reads them).
pub(crate) open spec fn cond_groups(c: Condition) -> nat {
    match c {
        Condition::Group(g) => g@.len(),
        Condition::Recursion(g) => g@.len(),
        _ => 0,
    }
}

/// A call's return list.
pub(crate) open spec fn ret_groups(r: cg_pcre2_syntax::ir::Recurse) -> nat {
    match r.returns {
        Some(g) => g@.len(),
        None => 0,
    }
}

/// A verb's name.
pub(crate) open spec fn verb_chars(v: cg_pcre2_syntax::ir::Verb) -> nat {
    match v.name {
        Some(c) => c@.len(),
        None => 0,
    }
}

/// The text a callout copies.
pub(crate) open spec fn callout_text(co: cg_pcre2_syntax::ir::Callout) -> nat {
    match co.kind {
        CalloutKind::String { text, .. } => text@.len(),
        _ => 0,
    }
}

/// A back reference's groups (none for another node): what
/// [`super::adv::repeat`] reads again for a reference repeated from zero.
pub(crate) open spec fn bref(nodes: Seq<Node>, c: int) -> nat {
    if 0 <= c < nodes.len() {
        match nodes[c].kind {
            NodeKind::Backref(g) => g@.len(),
            _ => 0,
        }
    } else {
        0
    }
}

/// The unfolded size of node `k`: one, its own rounds ([`own`]), and for
/// each child one and its size ([`csz`]). An index outside the arena
/// counts one.
pub(crate) closed spec fn usz(nodes: Seq<Node>, k: int) -> nat
    decreases k, 2int,
{
    if 0 <= k < nodes.len() {
        1 + own(nodes, k) + rsum(nodes, k, child_seq(&nodes[k].kind), 0)
    } else {
        1
    }
}

/// Child `c` of node `k`: one and its size. A child not below `k`, which
/// a well-formed arena has none of, counts one.
pub(crate) closed spec fn csz(nodes: Seq<Node>, k: int, c: NodeId) -> nat
    decreases k, 0int,
{
    if c.spec_index() < k {
        1 + usz(nodes, c.spec_index() as int)
    } else {
        1
    }
}

/// The children `s[from..]` of node `k`, each [`csz`].
pub(crate) closed spec fn rsum(nodes: Seq<Node>, k: int, s: Seq<NodeId>, from: int) -> nat
    decreases k, 1int, s.len() - from,
{
    if 0 <= from < s.len() {
        csz(nodes, k, s[from]) + rsum(nodes, k, s, from + 1)
    } else {
        0
    }
}

/// A node's size, unfolded one level.
pub(crate) proof fn lemma_usz(nodes: Seq<Node>, k: int)
    ensures
        usz(nodes, k) >= 1,
        0 <= k < nodes.len() ==> usz(nodes, k) == 1 + own(nodes, k) + rsum(nodes, k, child_seq(&nodes[k].kind), 0),
{
}

/// A child's share, unfolded.
pub(crate) proof fn lemma_csz(nodes: Seq<Node>, k: int, c: NodeId)
    ensures
        csz(nodes, k, c) >= 1,
        c.spec_index() < k ==> csz(nodes, k, c) == 1 + usz(nodes, c.spec_index() as int),
{
    lemma_usz(nodes, c.spec_index() as int);
}

/// A suffix of the children, one step.
pub(crate) proof fn lemma_rsum(nodes: Seq<Node>, k: int, s: Seq<NodeId>, from: int)
    ensures
        0 <= from < s.len() ==> rsum(nodes, k, s, from) == csz(nodes, k, s[from]) + rsum(nodes, k, s, from + 1),
        from >= s.len() ==> rsum(nodes, k, s, from) == 0,
{
}

/// The children `s[a..b]` weigh at least two each when they lie below
/// `k`.
pub(crate) proof fn lemma_rsum_range(nodes: Seq<Node>, k: int, s: Seq<NodeId>, a: int, b: int)
    requires
        0 <= a <= b <= s.len(),
        forall|i: int| a <= i < b ==> (#[trigger] s[i]).spec_index() < k,
    ensures
        rsum(nodes, k, s, a) >= rsum(nodes, k, s, b) + 2 * (b - a),
    decreases b - a,
{
    if a < b {
        lemma_rsum_range(nodes, k, s, a + 1, b);
        lemma_rsum(nodes, k, s, a);
        lemma_csz(nodes, k, s[a]);
        lemma_usz(nodes, s[a].spec_index() as int);
    }
}

/// The children of a one-child node.
pub(crate) proof fn lemma_rsum_one(nodes: Seq<Node>, k: int, c: NodeId)
    ensures
        rsum(nodes, k, seq![c], 0) == csz(nodes, k, c),
{
    lemma_rsum(nodes, k, seq![c], 0);
    lemma_rsum(nodes, k, seq![c], 1);
}

/// A sequence's suffix sums split at `mid`: the suffix from `a + b.len()`
/// of `a + b` is `b`'s.
pub(crate) proof fn lemma_rsum_concat(nodes: Seq<Node>, k: int, x: Seq<NodeId>, y: Seq<NodeId>, from: int)
    requires
        0 <= from <= x.len(),
    ensures
        rsum(nodes, k, x + y, from) == rsum(nodes, k, x, from) + rsum(nodes, k, y, 0),
    decreases x.len() - from,
{
    let s = x + y;
    if from < x.len() {
        lemma_rsum_concat(nodes, k, x, y, from + 1);
        lemma_rsum(nodes, k, s, from);
        lemma_rsum(nodes, k, x, from);
        assert(s[from] == x[from]);
    } else {
        lemma_rsum_shift(nodes, k, x, y, 0);
        lemma_rsum(nodes, k, x, from);
    }
}

/// [`lemma_rsum_concat`]'s second part: `(x + y)[x.len() + j..]` is
/// `y[j..]`.
proof fn lemma_rsum_shift(nodes: Seq<Node>, k: int, x: Seq<NodeId>, y: Seq<NodeId>, j: int)
    requires
        0 <= j <= y.len(),
    ensures
        rsum(nodes, k, x + y, x.len() + j) == rsum(nodes, k, y, j),
    decreases y.len() - j,
{
    let s = x + y;
    if j < y.len() {
        lemma_rsum_shift(nodes, k, x, y, j + 1);
        lemma_rsum(nodes, k, s, x.len() + j);
        lemma_rsum(nodes, k, y, j);
        assert(s[x.len() + j] == y[j]);
    } else {
        lemma_rsum(nodes, k, s, x.len() + j);
        lemma_rsum(nodes, k, y, j);
    }
}

/// A well-formed arena's node `k`, its children below it.
pub(crate) proof fn lemma_children_below(ir: &Ir, k: int)
    requires
        ir.wf(),
        0 <= k < ir.nodes@.len(),
    ensures
        cg_pcre2_syntax::ir::children_below(&ir.nodes@[k].kind, k),
{
}

/// In a well-formed arena, node `k`'s children lie below it.
pub(crate) proof fn lemma_kids_below(ir: &Ir, k: int)
    requires
        ir.wf(),
        0 <= k < ir.nodes@.len(),
    ensures
        forall|j: int|
            0 <= j < child_seq(&ir.nodes@[k].kind).len() ==> (#[trigger] child_seq(&ir.nodes@[k].kind)[j]).spec_index() < k,
{
    assert(cg_pcre2_syntax::ir::children_below(&ir.nodes@[k].kind, k));
    super::measure::lemma_child_seq_below(&ir.nodes@[k].kind, k);
}

/// A node's share, split into its own and its children's
/// ([`lemma_usz`] times eight), its children below it.
pub(crate) proof fn lemma_node_share(ir: &Ir, k: int)
    requires
        ir.wf(),
        0 <= k < ir.nodes@.len(),
    ensures
        8 * usz(ir.nodes@, k) == 8 + 8 * own(ir.nodes@, k) + 8 * rsum(ir.nodes@, k, child_seq(&ir.nodes@[k].kind), 0),
        forall|j: int|
            0 <= j < child_seq(&ir.nodes@[k].kind).len() ==> (#[trigger] child_seq(&ir.nodes@[k].kind)[j]).spec_index() < k,
{
    lemma_usz(ir.nodes@, k);
    lemma_kids_below(ir, k);
}

/// A one-child node's share: sixteen and eight times its own rounds
/// more than its child's.
pub(crate) proof fn lemma_one_share(ir: &Ir, k: int, c: NodeId)
    requires
        ir.wf(),
        0 <= k < ir.nodes@.len(),
        child_seq(&ir.nodes@[k].kind) == seq![c],
    ensures
        8 * usz(ir.nodes@, k) == 2 * 8 + 8 * own(ir.nodes@, k) + 8 * usz(ir.nodes@, c.spec_index() as int),
        c.spec_index() < k,
{
    lemma_node_share(ir, k);
    assert(child_seq(&ir.nodes@[k].kind)[0] == c);
    lemma_rsum_one(ir.nodes@, k, c);
    lemma_csz(ir.nodes@, k, c);
}

/// What a task may still cost: one for the round that runs it, and what it
/// will push. A node is eight times its size; a literal run eight per
/// character; an alternation's next step, a conditional's assertion and
/// "no" steps and a per-branch lookbehind's next step their children
/// still to come, eight times [`csz`] each.
pub(crate) open spec fn tcost(ir: &Ir, t: Task) -> nat {
    let nodes = ir.nodes@;
    match t {
        Task::Node(id) => 8 * usz(nodes, id.spec_index() as int),
        Task::LiteralRun { start, end, .. } => 1 + if start <= end {
            8 * ((end - start) as nat)
        } else {
            0
        },
        Task::AltNext { node, index, .. } => 1 + 8 * rsum(nodes, node.spec_index() as int, alts(ir, node), index + 1),
        Task::Adv(a) => match a {
            AdvTask::CondAssertion { cond } => 1 + 8 * cond_rest(ir, cond),
            AdvTask::CondNo { cond, .. } => 1 + 8 * no_rest(ir, cond),
            AdvTask::BehindNext { look, index, .. } => 1 + 8 * rsum(nodes, look_child(ir, look), look_alts(ir, look), index + 1),
            _ => 1,
        },
        _ => 1,
    }
}

/// A lookaround's body's index (none for another node).
pub(crate) open spec fn look_child(ir: &Ir, id: NodeId) -> int {
    if id.spec_index() < ir.nodes@.len() {
        match ir.nodes@[id.spec_index() as int].kind {
            NodeKind::Lookaround(l) => l.child.spec_index() as int,
            _ => -1,
        }
    } else {
        -1
    }
}

/// A conditional's "no" branch share.
pub(crate) open spec fn no_rest(ir: &Ir, id: NodeId) -> nat {
    if id.spec_index() < ir.nodes@.len() {
        match ir.nodes@[id.spec_index() as int].kind {
            NodeKind::Conditional(c) => match c.no {
                Some(n) => csz(ir.nodes@, id.spec_index() as int, n),
                None => 0,
            },
            _ => 0,
        }
    } else {
        0
    }
}

/// A conditional's assertion share (none for another condition).
pub(crate) open spec fn assert_rest(ir: &Ir, id: NodeId) -> nat {
    if id.spec_index() < ir.nodes@.len() {
        match ir.nodes@[id.spec_index() as int].kind {
            NodeKind::Conditional(c) => match c.cond {
                Condition::Assertion { assertion, .. } => csz(ir.nodes@, id.spec_index() as int, assertion),
                _ => 0,
            },
            _ => 0,
        }
    } else {
        0
    }
}

/// A conditional's callout share (none without one).
pub(crate) open spec fn callout_rest(ir: &Ir, id: NodeId) -> nat {
    if id.spec_index() < ir.nodes@.len() {
        match ir.nodes@[id.spec_index() as int].kind {
            NodeKind::Conditional(c) => match c.cond {
                Condition::Assertion { callout: Some(co), .. } => csz(ir.nodes@, id.spec_index() as int, co),
                _ => 0,
            },
            _ => 0,
        }
    } else {
        0
    }
}

/// A conditional's "yes" share.
pub(crate) open spec fn yes_rest(ir: &Ir, id: NodeId) -> nat {
    if id.spec_index() < ir.nodes@.len() {
        match ir.nodes@[id.spec_index() as int].kind {
            NodeKind::Conditional(c) => csz(ir.nodes@, id.spec_index() as int, c.yes),
            _ => 0,
        }
    } else {
        0
    }
}

/// A conditional's assertion, "yes" and "no" shares.
pub(crate) open spec fn cond_rest(ir: &Ir, id: NodeId) -> nat {
    assert_rest(ir, id) + yes_rest(ir, id) + no_rest(ir, id)
}

/// A conditional's share: its own rounds, its callout's and the rest
/// ([`cond_rest`]), its children below it.
pub(crate) proof fn lemma_cond_share(ir: &Ir, id: NodeId)
    requires
        ir.wf(),
        id.spec_index() < ir.nodes@.len(),
        ir.nodes@[id.spec_index() as int].kind is Conditional,
    ensures
        8 * usz(ir.nodes@, id.spec_index() as int) == 8 + 8 * own(ir.nodes@, id.spec_index() as int) + 8 * callout_rest(ir, id)
            + 8 * cond_rest(ir, id),
        forall|j: int|
            0 <= j < child_seq(&ir.nodes@[id.spec_index() as int].kind).len() ==> (#[trigger] child_seq(
                &ir.nodes@[id.spec_index() as int].kind,
            )[j]).spec_index() < id.spec_index(),
{
    let k = id.spec_index() as int;
    let nodes = ir.nodes@;
    lemma_node_share(ir, k);
    let c = nodes[k].kind->Conditional_0;
    let a: Seq<NodeId> = match c.cond {
        Condition::Assertion { callout, assertion } => (match callout {
            Some(x) => seq![x],
            None => Seq::empty(),
        }) + seq![assertion],
        _ => Seq::empty(),
    };
    let y: Seq<NodeId> = seq![c.yes];
    let n: Seq<NodeId> = match c.no {
        Some(x) => seq![x],
        None => Seq::empty(),
    };
    assert(child_seq(&nodes[k].kind) == a + y + n);
    lemma_rsum_concat(nodes, k, a + y, n, 0);
    lemma_rsum_concat(nodes, k, a, y, 0);
    lemma_rsum_one(nodes, k, c.yes);
    match c.no {
        Some(x) => lemma_rsum_one(nodes, k, x),
        None => lemma_rsum(nodes, k, n, 0),
    }
    match c.cond {
        Condition::Assertion { callout, assertion } => {
            let o: Seq<NodeId> = match callout {
                Some(x) => seq![x],
                None => Seq::empty(),
            };
            assert(a == o + seq![assertion]);
            lemma_rsum_concat(nodes, k, o, seq![assertion], 0);
            lemma_rsum_one(nodes, k, assertion);
            match callout {
                Some(x) => lemma_rsum_one(nodes, k, x),
                None => lemma_rsum(nodes, k, o, 0),
            }
        },
        _ => lemma_rsum(nodes, k, a, 0),
    }
}

/// The children of the first `j` nodes, as [`child_seq`] lists them.
pub(crate) open spec fn kids_total(nodes: Seq<Node>, j: int) -> nat
    decreases j,
{
    if 0 < j <= nodes.len() {
        kids_total(nodes, j - 1) + child_seq(&nodes[j - 1].kind).len()
    } else {
        0
    }
}

pub(crate) proof fn lemma_kids_total_mono(nodes: Seq<Node>, a: int, b: int)
    requires
        0 <= a <= b <= nodes.len(),
    ensures
        kids_total(nodes, a) <= kids_total(nodes, b),
    decreases b - a,
{
    if a < b {
        lemma_kids_total_mono(nodes, a, b - 1);
    }
}

/// The first `j` names, one for each and one per code unit.
pub(crate) open spec fn names_work(s: Seq<cg_pcre2_syntax::ir::NameEntry>, j: int) -> nat
    decreases j,
{
    if 0 < j <= s.len() {
        names_work(s, j - 1) + 1 + s[j - 1].name@.len()
    } else {
        0
    }
}

pub(crate) proof fn lemma_names_work_mono(s: Seq<cg_pcre2_syntax::ir::NameEntry>, a: int, b: int)
    requires
        0 <= a <= b <= s.len(),
    ensures
        names_work(s, a) <= names_work(s, b),
    decreases b - a,
{
    if a < b {
        lemma_names_work_mono(s, a, b - 1);
    }
}

/// PW7: the most steps [`super::Compiler::new`] takes: the names, the
/// two passes over the nodes and their children (`nullable`,
/// `adv::State::new`), the walk that finds the alternations a `(*THEN)`
/// is in, the two per-node tables `adv::State::new` fills (the
/// called targets and the `(*THEN)` marks, one step per entry, #1168),
/// and its two per-group tables (the groups called and the group
/// starts, `ir.captures + 1` entries each, one step per entry, #1168).
pub(crate) open spec fn new_bound(ir: &Ir) -> nat {
    names_work(ir.names.spec_entries(), ir.names.spec_entries().len() as int) + 5 * ir.nodes@.len() + 2 * kids_total(
        ir.nodes@,
        ir.nodes@.len() as int,
    ) + 2 * usz(ir.nodes@, ir.root.spec_index() as int) + 2 * (ir.captures as nat + 1) + 1
}

/// PW7: the most steps one compile takes, for every IR and setting:
/// [`new_bound`], then the work stack's rounds and every task's loops,
/// paid by the root's share (eight times its unfolded size), and the
/// round that finds the stack empty.
pub(crate) open spec fn compile_bound(ir: &Ir) -> nat {
    new_bound(ir) + 8 * usz(ir.nodes@, ir.root.spec_index() as int) + 1
}

/// The potential of [`super::adv`]'s `(*THEN)` walk: twice each waiting
/// node's size.
pub(crate) open spec fn spot(nodes: Seq<Node>, s: Seq<(NodeId, Option<NodeId>)>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        spot(nodes, s.drop_last()) + 2 * usz(nodes, s.last().0.spec_index() as int)
    }
}

pub(crate) proof fn lemma_spot_push(nodes: Seq<Node>, s: Seq<(NodeId, Option<NodeId>)>, x: (NodeId, Option<NodeId>))
    ensures
        spot(nodes, s.push(x)) == spot(nodes, s) + 2 * usz(nodes, x.0.spec_index() as int),
{
    assert(s.push(x).drop_last() =~= s);
}

/// The stack's potential: its tasks' [`tcost`].
pub(crate) closed spec fn phi(ir: &Ir, s: Seq<Task>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        phi(ir, s.drop_last()) + tcost(ir, s.last())
    }
}

pub(crate) proof fn lemma_phi_push(ir: &Ir, s: Seq<Task>, t: Task)
    ensures
        phi(ir, s.push(t)) == phi(ir, s) + tcost(ir, t),
{
    assert(s.push(t).drop_last() =~= s);
}

pub(crate) proof fn lemma_phi_empty(ir: &Ir, s: Seq<Task>)
    requires
        s.len() == 0,
    ensures
        phi(ir, s) == 0,
{
}

// ---- PW7 in the arena's length (#1168) ----
//
// In an arena where no node has two parents (`tree`, which lowering
// ensures and the passes after it keep), a node's unfolded size is its
// subtree's nodes, links and own rounds, so [`compile_bound`] is within
// [`compile_len_bound`]: linear in the arena's length, its nodes' own
// rounds, the names and the groups.

/// [`usz`] as a size over the arena (`cg_pcre2_syntax::ir::forest`).
pub(crate) open spec fn usz_f(nodes: Seq<Node>) -> spec_fn(int) -> int {
    |k: int| usz(nodes, k) as int
}

/// A node's own weight in [`usz`]: one and its own rounds.
pub(crate) open spec fn own_w(nodes: Seq<Node>) -> spec_fn(int) -> int {
    |k: int| 1 + own(nodes, k) as int
}

/// The own rounds of the first `m` nodes ([`own`]; `O` in PW7).
pub(crate) open spec fn own_total(nodes: Seq<Node>, m: int) -> nat
    decreases m,
{
    if 0 < m <= nodes.len() {
        own_total(nodes, m - 1) + own(nodes, m - 1)
    } else {
        0
    }
}

/// PW7 in the arena's length (#1168): [`compile_bound`] for an arena in
/// which no node has two parents, `NW + 27 N + 10 O + 2 C`, for `O` the
/// nodes' own rounds ([`own_total`]).
pub(crate) open spec fn compile_len_bound(ir: &Ir) -> nat {
    names_work(ir.names.spec_entries(), ir.names.spec_entries().len() as int) + 27 * ir.nodes@.len() + 10 * own_total(
        ir.nodes@,
        ir.nodes@.len() as int,
    ) + 2 * ir.captures as nat
}

/// The children `s[from..]` of node `k`, all below it, are the sizes
/// plus one that [`cg_pcre2_syntax::ir::forest::ksum`] adds after
/// `s[..from]`.
proof fn lemma_rsum_ksum(nodes: Seq<Node>, k: int, s: Seq<NodeId>, from: int)
    requires
        0 <= from <= s.len(),
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).spec_index() < k,
    ensures
        rsum(nodes, k, s, from) + ksum(usz_f(nodes), s, from) == ksum(usz_f(nodes), s, s.len() as int),
    decreases s.len() - from,
{
    lemma_rsum(nodes, k, s, from);
    if from < s.len() {
        lemma_rsum_ksum(nodes, k, s, from + 1);
        lemma_csz(nodes, k, s[from]);
    }
}

/// [`child_seq`] lists the children [`kids`] does, in another order for a
/// conditional group: the same sizes, as many.
pub(crate) proof fn lemma_kids_child_seq(f: spec_fn(int) -> int, kind: &NodeKind)
    ensures
        kids(kind).len() == child_seq(kind).len(),
        ksum(f, kids(kind), kids(kind).len() as int) == ksum(f, child_seq(kind), child_seq(kind).len() as int),
{
    match kind {
        NodeKind::Conditional(c) => {
            let o: Seq<NodeId> = match c.cond {
                Condition::Assertion { callout, .. } => match callout {
                    Some(x) => seq![x],
                    None => Seq::empty(),
                },
                _ => Seq::empty(),
            };
            let s: Seq<NodeId> = match c.cond {
                Condition::Assertion { assertion, .. } => seq![assertion],
                _ => Seq::empty(),
            };
            let y: Seq<NodeId> = seq![c.yes];
            let n: Seq<NodeId> = match c.no {
                Some(x) => seq![x],
                None => Seq::empty(),
            };
            assert(child_seq(kind) == ((o + s) + y) + n);
            assert(kids(kind) == (y + n) + (s + o));
            lemma_ksum_concat(f, (o + s) + y, n, n.len() as int);
            lemma_ksum_concat(f, o + s, y, 1);
            lemma_ksum_concat(f, o, s, s.len() as int);
            lemma_ksum_concat(f, y + n, s + o, (s + o).len() as int);
            lemma_ksum_concat(f, y, n, n.len() as int);
            lemma_ksum_concat(f, s, o, o.len() as int);
        },
        _ => {},
    }
}

/// [`usz`] is a size over a well-formed arena, with own weights
/// [`own_w`].
proof fn lemma_usz_sized(ir: &Ir)
    requires
        ir.wf(),
    ensures
        sized(ir.nodes@, usz_f(ir.nodes@), own_w(ir.nodes@)),
{
    let nodes = ir.nodes@;
    let f = usz_f(nodes);
    assert forall|k: int| 0 <= k < nodes.len() implies #[trigger] f(k) == own_w(nodes)(k) + ksum(
        f,
        kids(&nodes[k].kind),
        kids(&nodes[k].kind).len() as int,
    ) by {
        lemma_usz(nodes, k);
        lemma_kids_below(ir, k);
        lemma_rsum_ksum(nodes, k, child_seq(&nodes[k].kind), 0);
        lemma_kids_child_seq(f, &nodes[k].kind);
    }
}

/// The own weights of the first `m` nodes, each plus one, are two per
/// node and their own rounds.
proof fn lemma_wsum_own(nodes: Seq<Node>, m: int)
    requires
        0 <= m <= nodes.len(),
    ensures
        wsum(own_w(nodes), m) == 2 * m + own_total(nodes, m),
    decreases m,
{
    if m > 0 {
        lemma_wsum_own(nodes, m - 1);
    }
}

/// [`kids_total`] counts the links [`links`] does.
proof fn lemma_links_total(nodes: Seq<Node>, m: int)
    requires
        0 <= m <= nodes.len(),
    ensures
        links(nodes, m) == kids_total(nodes, m),
    decreases m,
{
    if m > 0 {
        lemma_links_total(nodes, m - 1);
        lemma_kids_child_seq(|k: int| 0int, &nodes[m - 1].kind);
    }
}

/// PW7 in the arena's length (#1168): in an arena in which no node has
/// two parents, every node's unfolded size is less than twice the
/// arena's length and its nodes' own rounds, and its links are fewer
/// than its nodes.
pub(crate) proof fn lemma_usz_tree(ir: &Ir, k: int)
    requires
        ir.wf(),
        tree(ir.nodes@),
        0 <= k < ir.nodes@.len(),
    ensures
        usz(ir.nodes@, k) + 1 <= 2 * ir.nodes@.len() + own_total(ir.nodes@, ir.nodes@.len() as int),
        kids_total(ir.nodes@, ir.nodes@.len() as int) + 1 <= ir.nodes@.len(),
{
    let nodes = ir.nodes@;
    let n = nodes.len() as int;
    let w = own_w(nodes);
    assert(below_all(nodes));
    lemma_usz_sized(ir);
    assert(sizes_ge(nodes, usz_f(nodes)));
    lemma_forest_size(nodes, usz_f(nodes), w, k);
    assert forall|j: int| k + 1 <= j < n implies #[trigger] w(j) >= -1 by {}
    lemma_wsum_mono(w, k + 1, n);
    lemma_wsum_own(nodes, n);
    lemma_forest_links(nodes);
    lemma_links_total(nodes, n);
}

/// PW7 in the arena's length (#1168): for an arena in which no node has
/// two parents, [`compile_bound`] is within [`compile_len_bound`].
pub(crate) proof fn lemma_compile_len(ir: &Ir)
    requires
        ir.wf(),
        tree(ir.nodes@),
    ensures
        compile_bound(ir) <= compile_len_bound(ir),
{
    lemma_usz_tree(ir, ir.root.spec_index() as int);
}

/// PW7 at the compile's exits (#1168): `n` steps within
/// [`compile_bound`] and `k` more are, when the arena is a forest,
/// within [`compile_len_bound`] and `k` more. Its own lemma, to keep
/// `compile`'s query small.
pub(crate) proof fn lemma_compile_exit(ir: &Ir, n: nat, k: nat)
    requires
        ir.wf(),
        n <= compile_bound(ir) + k,
    ensures
        tree(ir.nodes@) ==> n <= compile_len_bound(ir) + k,
{
    if tree(ir.nodes@) {
        lemma_compile_len(ir);
    }
}

} // verus!
