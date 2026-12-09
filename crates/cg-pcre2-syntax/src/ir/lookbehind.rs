//! Lookbehind lengths (design 4.1, design 7, cves.md LB).
//!
//! [`check`] is upstream's `check_lookbehinds()` with
//! `set_lookbehind_lengths()`, `get_branchlength()` and
//! `get_grouplength()`, run on the IR. It visits the pattern in order and
//! measures every branch of every lookbehind, in characters, then fills in
//! [`Lookaround::length`](super::Lookaround::length) and
//! [`Lookaround::branches`](super::Lookaround::branches). Which patterns
//! compile, and the error and offset a bad one gets, follow upstream's rules
//! exactly, quirks included:
//!
//! - A character, class, property, `.` or `\N` is 1, `\R` is 1 to 2, `\X`
//!   is not fixed, and `\C` is `ERROR_LOOKBEHIND_INVALID_BACKSLASH_C` in
//!   UTF-8 and UTF-16 mode (1 otherwise, UTF-32 included: one code unit,
//!   which lengths count as one character). A class written `[]`
//!   (`PCRE2_ALLOW_EMPTY_CLASS`, upstream's `META_CLASS_EMPTY`) is not
//!   fixed; `[^]` is 1. Assertions, `\K`, verbs and callouts are 0.
//!   `(*ACCEPT)` and `(*FAIL)` end their branch: the rest of it is not
//!   looked at.
//! - A quantifier needs an upper bound and multiplies the item's range by
//!   its own. A quantifier on a lookahead is ignored.
//! - A lookahead or `(*scan_substring:` adds nothing, but the lookbehinds
//!   inside it are measured. A nested lookbehind adds nothing but is
//!   measured itself.
//! - `(?(DEFINE)` adds nothing and is not looked into. A conditional group
//!   without a "no" branch has the length of its "yes" branch.
//! - A backreference is not fixed under `PCRE2_MATCH_UNSET_BACKREF`, and a
//!   numbered one also when the pattern has a `(?|` group, before the group
//!   is looked up. Then a backreference or subroutine call to a group that
//!   does not exist is `ERROR_BAD_SUBPATTERN_REFERENCE`, at the reference
//!   (lowering hands these over). Otherwise it has the length of the first
//!   group with that number. It is not fixed if it is inside that group, if
//!   that group is already being measured through a call (mutual
//!   recursion), for `(?R)` and for a 10.47 return list; a backreference
//!   also to a duplicated name, or by name when the pattern has a `(?|`
//!   group.
//! - A numbered group's length is measured once and reused, unless the
//!   pattern has a `(?|` group.
//! - A branch longer than 65535 is `ERROR_LOOKBEHIND_TOO_LONG`. A
//!   lookbehind is variable when some branch's shortest and longest differ;
//!   then its longest branch must be at most `max_varlookbehind`
//!   (`ERROR_MAX_VAR_LOOKBEHIND_EXCEEDED`). Anything not fixed is
//!   `ERROR_LOOKBEHIND_NOT_FIXED_LENGTH`.
//! - Every branch measured, in the whole pattern, counts towards a limit of
//!   2000; the next one is `ERROR_LOOKBEHIND_TOO_COMPLICATED`. Calls can
//!   make the work exponential otherwise.
//! - Every error is at the offset of the innermost lookbehind being
//!   measured, which is upstream's: the `(` of `(?<=`, three before the
//!   colon of `(*plb:`, and 0 for the lookbehind `[[:>:]]` stands for.
//!
//! Upstream recurses. This pass keeps its state in an explicit stack of
//! frames (design 6), and the 2000-branch limit with the call-chain check
//! bounds both the work and the stack.
//!
//! Upstream runs this check between its parse and compile phases. cg-pcre2
//! runs it at the end of [`lower`](super::lower()), which holds back the
//! errors of upstream's compile phase until it has run.
//!
//! A conditional group with too many branches (an error lowering holds
//! back) has its third and later branches in an alternation as its "no"
//! branch; they are measured as branches of the group, as upstream does.
//!
//! A lookbehind that upstream never measures keeps `length: None`: one
//! inside a `(?(DEFINE)` group within another lookbehind, or after
//! `(*ACCEPT)` or `(*FAIL)` in a lookbehind's branch. Upstream compiles it
//! with no step back, so its body matches forwards from the current
//! position.

// Verus does not support `while let` or let chains, so the verified code
// here writes them as `loop` with `let`-`else` and as nested `if`s.
#![allow(clippy::while_let_loop, clippy::collapsible_if)]

use alloc::{boxed::Box, vec::Vec};

#[cfg(verus_keep_ghost)]
use super::forest::{ksum, lemma_forest_size, sized, sizes_ge, wsum as fwsum};
use super::lower::{heap_failed, internal, try_filled};
use super::{Condition, Ir, Length, LookDirection, LowerOptions, NodeId, NodeKind, VerbKind};
use crate::Width;
use crate::ast::Span;
use crate::codes;
use crate::parse::{ParseError, opt, try_push};
use vstd::prelude::*;

verus! {

/// The longest branch upstream allows (`LOOKBEHIND_MAX`).
const LOOKBEHIND_MAX: u32 = 65535;

/// How many branches upstream measures in one pattern before it gives up.
const MAX_BRANCHES: u32 = 2000;

/// Computes and checks the lengths of every lookbehind in `ir` and records
/// them on its nodes (module documentation).
///
/// `bad_refs` are the backreferences and calls whose group does not exist,
/// with the error each is, in node order. `empty_classes` are the class
/// nodes written `[]`, in node order.
pub(crate) fn check(
    ir: &mut Ir,
    opts: &LowerOptions<'_>,
    bad_refs: &[(NodeId, ParseError)],
    empty_classes: &[NodeId],
) -> (r: Result<(), ParseError>)
    requires
        old(ir).wf(),
        super::tree(old(ir).nodes@),
    ensures
        final(ir).wf(),
        super::tree(final(ir).nodes@),
        super::sets_wf(old(ir).nodes@) ==> super::sets_wf(final(ir).nodes@),
        !old(ir).facts.has_lookbehind ==> r is Ok && *final(ir) == *old(ir),
{
    if !ir.facts.has_lookbehind {
        return Ok(());
    }
    let (pass, Ghost(w0)) = Pass::new(ir, opts, bad_refs, empty_classes);
    let pass = match pass {
        Ok(pass) => pass,
        Err(e) => {
            // PW5: a failed `Pass::new` is within the bound too.
            assert(w0 <= work_bound(&*old(ir)));
            return Err(e);
        },
    };
    let (found, Ghost(work)) = pass.run(Ghost(w0));
    // PW5: the pass's work, failed or not, is linear in the unfolded size.
    assert(work <= work_bound(&*old(ir)));
    proof {
        // PW5 in the arena's length: lowering's arena gives no node two
        // parents.
        lemma_top_sz_tree(&*old(ir));
        assert(work <= len_bound(&*old(ir)));
    }
    let found = found?;
    proof {
        super::lemma_tree_kids(old(ir).nodes@, ir.nodes@);
    }
    for (id, length, branches) in found
        invariant
            ir.wf(),
            old(ir).facts.has_lookbehind,
            ir.nodes@.len() == old(ir).nodes@.len(),
            forall|k: int| 0 <= k < ir.nodes@.len() ==> #[trigger] super::kids(&ir.nodes@[k].kind) == super::kids(&old(ir).nodes@[k].kind),
            super::tree(old(ir).nodes@),
            super::tree(ir.nodes@),
            super::sets_wf(old(ir).nodes@) ==> super::sets_wf(ir.nodes@),
    {
        let ghost before = ir.nodes@;
        let ghost i = id.spec_index() as int;
        let ghost c0: NodeId;
        {
            let node = ir.nodes.get_mut(id.index()).ok_or_else(internal)?;
            let NodeKind::Lookaround(look) = &mut node.kind else {
                return Err(internal());
            };
            proof {
                c0 = look.child;
            }
            look.length = Some(length);
            look.branches = branches;
        }
        proof {
            assert(before[i].kind matches NodeKind::Lookaround(l) && l.child == c0);
            assert(ir.nodes@[i].kind matches NodeKind::Lookaround(l) && l.child == c0);
            assert(super::kids(&ir.nodes@[i].kind) =~= super::kids(&before[i].kind));
            assert forall|k: int| 0 <= k < ir.nodes@.len() implies #[trigger] super::kids(&ir.nodes@[k].kind)
                == super::kids(&old(ir).nodes@[k].kind) by {
                if k != i {
                    assert(ir.nodes@[k] == before[k]);
                }
            }
            if super::sets_wf(old(ir).nodes@) {
                assert forall|k: int| 0 <= k < ir.nodes@.len() implies super::kind_sets_wf(&(#[trigger] ir.nodes@[k]).kind) by {
                    if k != i {
                        assert(ir.nodes@[k] == before[k]);
                    }
                }
            }
            super::lemma_tree_kids(old(ir).nodes@, ir.nodes@);
        }
    }
    Ok(())
}

/// Three before the first ":" from `start` (`position`), else `start`.
fn colon_offset(pattern: &[u8], start: usize) -> usize {
    let mut i = start;
    while i < pattern.len()
        invariant
            start <= i,
        decreases pattern@.len() - i,
    {
        if pattern[i] == b':' {
            return start.saturating_add(i - start).saturating_sub(3);
        }
        i += 1;
    }
    start
}

/// Upstream's error offset for a lookbehind at `span` (module
/// documentation).
fn look_offset(pattern: &[u8], span: Span) -> usize {
    let start = span.start;
    match (pattern.get(start), pattern.get(start.saturating_add(1))) {
        (Some(b'['), _) => 0,
        (Some(b'('), Some(b'*')) => colon_offset(pattern, start),
        _ => start,
    }
}

} // verus!

verus! {

/// A measured lookbehind: its node, its length and its branches' lengths.
type Found = (NodeId, Length, Box<[Length]>);

/// A branch and the items before it (a condition's callout and assertion).
type BranchAt = (NodeId, [Option<NodeId>; 2]);

/// The branches of a group being measured.
#[derive(Clone, Copy, Debug)]
enum Branches {
    /// The alternatives of this node, or the node itself if it is not an
    /// alternation.
    Body(NodeId),
    /// A conditional group: "yes" (after the condition's assertion, if
    /// any) and "no".
    Cond(NodeId),
}

/// What happens to the next item's range once it is known.
#[derive(Clone, Copy, Debug)]
enum After {
    /// It is added to the branch.
    Add,
    /// It is added, then repeated (upstream's `REPETITION`).
    Repeat { min: u32, max: Option<u32> },
    /// It is added, then the return list that follows is not fixed.
    Returns,
}

#[derive(Debug)]
enum Frame {
    /// `check_lookbehinds()`: nodes still to visit, the next on top.
    Scan(Vec<NodeId>),
    /// `set_lookbehind_lengths()`.
    Look(LookFrame),
    /// `get_grouplength()`.
    Group(GroupFrame),
    /// `get_branchlength()`.
    Branch(BranchFrame),
}

#[derive(Debug)]
struct LookFrame {
    id: NodeId,
    offset: usize,
    body: NodeId,
    next: usize,
    /// (longest, shortest) of each branch measured so far.
    lengths: Vec<(u32, u32)>,
}

#[derive(Debug)]
struct GroupFrame {
    branches: Branches,
    next: usize,
    max: u32,
    min: u32,
    /// The group number when its length may be cached, else 0.
    cache: u32,
    /// The group is being measured through a call: its number is on the
    /// call chain until it is done.
    call: Option<u32>,
}

#[derive(Debug)]
struct BranchFrame {
    items: Vec<NodeId>,
    pos: usize,
    max: u32,
    min: u32,
    after: After,
}

/// The outcome of looking at one item of a branch.
enum Item {
    /// Its range is known.
    Len(u32, u32, After),
    /// Its range comes from a frame.
    Frame(Frame, After),
    /// `(*ACCEPT)` or `(*FAIL)`: the branch ends here.
    End,
}

// ---- The termination measure ----
//
// In a well-formed IR every child has a smaller index than its node. A
// node of index `k` weighs `B^k`, with `B` above every node's number of
// children, so a node's children weigh less together than it does.
//
// `run` ends because `(branches left before the limit, frame weights)`
// goes down lexicographically on every frame it pops. Every step that
// starts a branch counts it (`count_branch`, at most `MAX_BRANCHES + 1`);
// every other step replaces the frame it popped with lighter ones. A
// scan weighs twice its nodes and one more, a lookbehind or group frame
// one (its next step starts a branch or ends it), and a branch frame one
// more than twice each item left and two: the frame an item hands over
// (a scan of a descendant, or a fresh lookbehind or group) weighs less
// than that.

/// `b` to the power `e`.
spec fn pw(b: nat, e: nat) -> nat
    decreases e,
{
    if e == 0 {
        1
    } else {
        b * pw(b, (e - 1) as nat)
    }
}

/// Powers of a base of at least 1 grow with the exponent.
proof fn lemma_pw_mono(b: nat, e1: nat, e2: nat)
    requires
        b >= 1,
        e1 <= e2,
    ensures
        pw(b, e1) <= pw(b, e2),
    decreases e2,
{
    if e2 > e1 {
        lemma_pw_mono(b, e1, (e2 - 1) as nat);
        assert(b * pw(b, (e2 - 1) as nat) >= pw(b, (e2 - 1) as nat)) by (nonlinear_arith)
            requires
                b >= 1,
        ;
    }
}

/// The number of items of a sequence or an alternation.
spec fn items_of(kind: &NodeKind) -> nat {
    match kind {
        NodeKind::Concat(items) => items@.len(),
        NodeKind::Alternation(items) => items@.len(),
        _ => 0,
    }
}

/// The largest [`items_of`] among the first `k` nodes.
spec fn fan(nodes: Seq<super::Node>, k: int) -> nat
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

proof fn lemma_fan(nodes: Seq<super::Node>, k: int, j: int)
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

/// The weight base: above every node's number of children (a
/// conditional group has up to four).
spec fn base(ir: &Ir) -> nat {
    fan(ir.nodes@, ir.nodes@.len() as int) + 5
}

/// A node's weight: `base^index`, an id past the arena weighing as the
/// arena's length.
spec fn weight(ir: &Ir, id: NodeId) -> nat {
    let n = ir.nodes@.len();
    let i = id.spec_index();
    pw(base(ir), if i < n { i } else { n })
}

/// The weights of a stack of nodes.
spec fn weights(ir: &Ir, s: Seq<NodeId>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        weights(ir, s.drop_last()) + weight(ir, s.last())
    }
}

/// A node below `k` weighs at most `base^(k - 1)`.
proof fn lemma_weight_below(ir: &Ir, id: NodeId, k: int)
    requires
        id.spec_index() < k <= ir.nodes@.len(),
    ensures
        weight(ir, id) <= pw(base(ir), (k - 1) as nat),
{
    lemma_pw_mono(base(ir), id.spec_index(), (k - 1) as nat);
}

/// A node below `b` weighs at most as much as `b`.
proof fn lemma_lighter(ir: &Ir, a: NodeId, b: NodeId)
    requires
        a.spec_index() <= b.spec_index() < ir.nodes@.len(),
    ensures
        weight(ir, a) <= weight(ir, b),
{
    lemma_pw_mono(base(ir), a.spec_index(), b.spec_index());
}

/// Up to `items_of + 4` children of node `k`, each below it, weigh less
/// together than `k`.
proof fn lemma_children_lighter(ir: &Ir, k: int, count: nat, total: nat)
    requires
        0 <= k < ir.nodes@.len(),
        count <= items_of(&ir.nodes@[k].kind) + 4,
        k == 0 ==> count == 0,
        total <= count * pw(base(ir), (k - 1) as nat),
    ensures
        total < pw(base(ir), k as nat),
{
    lemma_fan(ir.nodes@, ir.nodes@.len() as int, k);
    let b = base(ir);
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

/// The weight of each item left in a branch, from `pos` on.
spec fn items_left(ir: &Ir, items: Seq<NodeId>, pos: int) -> nat
    decreases items.len() - pos,
{
    if pos < 0 || pos >= items.len() {
        0
    } else {
        2 * weight(ir, items[pos]) + 2 + items_left(ir, items, pos + 1)
    }
}

proof fn lemma_items_left_mono(ir: &Ir, items: Seq<NodeId>, a: int, b: int)
    requires
        0 <= a <= b,
    ensures
        items_left(ir, items, a) >= items_left(ir, items, b),
    decreases b - a,
{
    if a < b {
        lemma_items_left_mono(ir, items, a + 1, b);
    }
}

/// A frame's weight.
spec fn frame_weight(ir: &Ir, f: Frame) -> nat {
    match f {
        Frame::Scan(todo) => 2 * weights(ir, todo@) + 1,
        Frame::Look(_) => 1,
        Frame::Group(_) => 1,
        Frame::Branch(b) => 1 + items_left(ir, b.items@, b.pos as int),
    }
}

/// The weight of a stack of frames.
spec fn stack_weight(ir: &Ir, s: Seq<Frame>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        stack_weight(ir, s.drop_last()) + frame_weight(ir, s.last())
    }
}

// ---- The work bound (PW5) ----
//
// `Pass::work` counts the pass's steps: one per frame `run` pops, one per
// node a scan or a branch's flattening takes off its stack, one per child a
// list pushes, one per item a branch looks at, and, when a lookbehind is
// done, one per branch in each of its two loops and one for its record.
// `phi` is what is left to pay: `kb` for each branch not yet counted, and
// a potential for each frame (`fpot`), measured in unfolded sizes (`sz`).
// Every step pays for itself out of `phi`, so `work + phi` never grows,
// and the work is at most the starting `phi`: linear in the largest
// unfolded size `T`, with the branch limit as the factor.

/// The unfolded size of node `k` of `nodes`: one, plus one and the unfolded
/// size of each child it names (`kids_sz`). A node that two parents name
/// counts under each; in an arena where no node has two parents it is at
/// most the nodes and the links below `k`. An index outside the arena
/// counts one.
spec fn sz(nodes: Seq<super::Node>, k: int) -> nat
    decreases k, 2int,
{
    if 0 <= k < nodes.len() {
        1 + kids_sz(nodes, k)
    } else {
        1
    }
}

/// One child `c` of node `k`: one and its size. A child not below `k`,
/// which a well-formed arena has none of, counts one.
spec fn csz(nodes: Seq<super::Node>, k: int, c: NodeId) -> nat
    decreases k, 0int,
{
    if c.spec_index() < k {
        1 + sz(nodes, c.spec_index() as int)
    } else {
        1
    }
}

/// The first `j` of `items`, children of node `k`, each one and its size.
spec fn list_sz(nodes: Seq<super::Node>, k: int, items: Seq<NodeId>, j: int) -> nat
    decreases k, 0int, j,
{
    if j <= 0 || j > items.len() {
        0
    } else {
        let c = items[j - 1];
        list_sz(nodes, k, items, j - 1) + 1 + if c.spec_index() < k {
            sz(nodes, c.spec_index() as int)
        } else {
            1
        }
    }
}

/// Each child counts at least one.
proof fn lemma_list_sz_ge(nodes: Seq<super::Node>, k: int, items: Seq<NodeId>, j: int)
    requires
        0 <= j <= items.len(),
    ensures
        list_sz(nodes, k, items, j) >= j,
    decreases j,
{
    if j > 0 {
        lemma_list_sz_ge(nodes, k, items, j - 1);
    }
}

/// A node's items, and one for the node, are at most its size.
proof fn lemma_items_le_sz(nodes: Seq<super::Node>, k: int)
    requires
        0 <= k < nodes.len(),
    ensures
        1 + items_of(&nodes[k].kind) <= sz(nodes, k),
{
    match nodes[k].kind {
        NodeKind::Concat(items) => lemma_list_sz_ge(nodes, k, items@, items@.len() as int),
        NodeKind::Alternation(items) => lemma_list_sz_ge(nodes, k, items@, items@.len() as int),
        _ => {},
    }
}

/// The children of node `k`, as [`push_children`] pushes them, each one and
/// its size.
spec fn kids_sz(nodes: Seq<super::Node>, k: int) -> nat
    decreases k, 1int,
{
    if 0 <= k < nodes.len() {
        match nodes[k].kind {
            NodeKind::Concat(items) => list_sz(nodes, k, items@, items@.len() as int),
            NodeKind::Alternation(items) => list_sz(nodes, k, items@, items@.len() as int),
            NodeKind::Group(c) => csz(nodes, k, c),
            NodeKind::Atomic(c) => csz(nodes, k, c),
            NodeKind::Capture { child, .. } => csz(nodes, k, child),
            NodeKind::ScanSubstring { child, .. } => csz(nodes, k, child),
            NodeKind::ScriptRun { child, .. } => csz(nodes, k, child),
            NodeKind::Lookaround(l) => csz(nodes, k, l.child),
            NodeKind::Repeat(r) => csz(nodes, k, r.child),
            NodeKind::Conditional(c) => csz(nodes, k, c.yes) + match c.no {
                Some(n) => csz(nodes, k, n),
                None => 0,
            } + match c.cond {
                Condition::Assertion { callout, assertion } => csz(nodes, k, assertion) + match callout {
                    Some(id) => csz(nodes, k, id),
                    None => 0,
                },
                _ => 0,
            },
            _ => 0,
        }
    } else {
        0
    }
}

/// The largest [`sz`] among the first `k` nodes.
spec fn smax(nodes: Seq<super::Node>, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        let m = smax(nodes, k - 1);
        let s = sz(nodes, k - 1);
        if s > m {
            s
        } else {
            m
        }
    }
}

proof fn lemma_smax(nodes: Seq<super::Node>, k: int, j: int)
    requires
        0 <= j < k,
    ensures
        sz(nodes, j) <= smax(nodes, k),
    decreases k,
{
    if j < k - 1 {
        lemma_smax(nodes, k - 1, j);
    }
}

/// The largest unfolded size in `ir`'s arena (`T` in PW5).
spec fn top_sz(ir: &Ir) -> nat {
    smax(ir.nodes@, ir.nodes@.len() as int)
}

/// Every id's size is at most [`top_sz`] (one outside the arena).
proof fn lemma_sz_top(ir: &Ir, id: NodeId)
    requires
        ir.nodes@.len() > 0,
    ensures
        1 <= sz(ir.nodes@, id.spec_index() as int) <= top_sz(ir),
{
    lemma_smax(ir.nodes@, ir.nodes@.len() as int, 0);
    if id.spec_index() < ir.nodes@.len() {
        lemma_smax(ir.nodes@, ir.nodes@.len() as int, id.spec_index() as int);
    }
}

// ---- The bound in the arena's length (PW5, TODO(#1168) discharged) ----
//
// In an arena where no node has two parents ([`super::tree`]), the
// unfolded size of node `k` is at most `2 k + 1`: the roots of the first
// `m` nodes (those no node among them names) have sizes plus one that add
// up to exactly `2 m`, since node `m` turns the roots it names, whose
// sizes plus one add up to its own size less one, into one root of its
// own. That is `super::forest`'s argument, with `sz` the size and one
// the weight of every node ([`lemma_sz_tree`]).

/// A node's children's sizes ([`kids_sz`]) are [`list_sz`] over the
/// children [`super::kids`] lists.
proof fn lemma_kids_sz(nodes: Seq<super::Node>, k: int)
    requires
        0 <= k < nodes.len(),
        super::children_below(&nodes[k].kind, k),
    ensures
        kids_sz(nodes, k) == list_sz(nodes, k, super::kids(&nodes[k].kind), super::kids(&nodes[k].kind).len() as int),
{
    let ks = super::kids(&nodes[k].kind);
    match nodes[k].kind {
        NodeKind::Concat(items) => {},
        NodeKind::Alternation(items) => {},
        NodeKind::Conditional(c) => {
            reveal_with_fuel(list_sz, 5);
            let b = match c.no {
                Some(n) => seq![n],
                None => Seq::<NodeId>::empty(),
            };
            let d = match c.cond {
                Condition::Assertion { callout, assertion } => seq![assertion] + match callout {
                    Some(id) => seq![id],
                    None => Seq::<NodeId>::empty(),
                },
                _ => Seq::<NodeId>::empty(),
            };
            assert(ks == seq![c.yes] + b + d);
            match c.no {
                Some(n) => assert(ks[1] == n),
                None => {},
            }
            match c.cond {
                Condition::Assertion { callout, assertion } => {
                    assert(ks[1 + b.len() as int] == assertion);
                    match callout {
                        Some(id) => assert(ks[2 + b.len() as int] == id),
                        None => {},
                    }
                },
                _ => {},
            }
        },
        NodeKind::Group(_) | NodeKind::Atomic(_) | NodeKind::Capture { .. } | NodeKind::ScanSubstring { .. }
        | NodeKind::ScriptRun { .. } | NodeKind::Lookaround(_) | NodeKind::Repeat(_) => {
            reveal_with_fuel(list_sz, 2);
        },
        _ => {},
    }
}

/// In a forest, node `k`'s unfolded size is at most `2 k + 1`.
proof fn lemma_sz_tree(nodes: Seq<super::Node>, k: int)
    requires
        super::below_all(nodes),
        super::tree(nodes),
        0 <= k < nodes.len(),
    ensures
        sz(nodes, k) <= 2 * k + 1,
{
    let f = sz_f(nodes);
    let w = |j: int| 1int;
    assert forall|q: int| 0 <= q < nodes.len() implies #[trigger] f(q) == w(q) + ksum(
        f,
        super::kids(&nodes[q].kind),
        super::kids(&nodes[q].kind).len() as int,
    ) by {
        let ks = super::kids(&nodes[q].kind);
        assert(super::children_below(&nodes[q].kind, q));
        super::lemma_kids_below(&nodes[q].kind, q);
        lemma_kids_sz(nodes, q);
        lemma_list_ksum(nodes, q, ks, ks.len() as int);
    }
    assert(sized(nodes, f, w));
    assert(sizes_ge(nodes, f));
    lemma_forest_size(nodes, f, w, k);
    lemma_wsum_two(k + 1);
}

/// [`sz`] as a size over the arena (`super::forest`).
spec fn sz_f(nodes: Seq<super::Node>) -> spec_fn(int) -> int {
    |k: int| sz(nodes, k) as int
}

/// A node's first `j` children, all below it, are the sizes plus one
/// that `forest::ksum` adds.
proof fn lemma_list_ksum(nodes: Seq<super::Node>, k: int, s: Seq<NodeId>, j: int)
    requires
        0 <= j <= s.len(),
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).spec_index() < k,
    ensures
        list_sz(nodes, k, s, j) == ksum(sz_f(nodes), s, j),
    decreases j,
{
    if j > 0 {
        lemma_list_ksum(nodes, k, s, j - 1);
        assert(s[j - 1].spec_index() < k);
    }
}

/// One per node, each plus one.
proof fn lemma_wsum_two(m: int)
    requires
        m >= 0,
    ensures
        fwsum(|j: int| 1int, m) == 2 * m,
    decreases m,
{
    if m > 0 {
        lemma_wsum_two(m - 1);
    }
}

/// In a forest, the largest size among the first `p` nodes is at most
/// `2 p - 1`. The step is written out, on a prover of its own: CI's run
/// of the bare induction (#1587) did not find it.
#[verifier::spinoff_prover]
proof fn lemma_smax_tree(nodes: Seq<super::Node>, p: int)
    requires
        super::below_all(nodes),
        super::tree(nodes),
        1 <= p <= nodes.len(),
    ensures
        smax(nodes, p) + 1 <= 2 * p,
    decreases p,
{
    let s = sz(nodes, p - 1);
    lemma_sz_tree(nodes, p - 1);
    assert(s + 1 <= 2 * p);
    let m = smax(nodes, p - 1);
    if p > 1 {
        lemma_smax_tree(nodes, p - 1);
        assert(m + 1 <= 2 * (p - 1));
    } else {
        assert(m == 0);
    }
    assert(smax(nodes, p) == if s > m {
        s
    } else {
        m
    });
}

/// PW5 in the arena's length: for an arena in which no node has two
/// parents, the largest unfolded size `T` is less than twice the arena's
/// length `N`, so the work bound is at most `52035 N + 3 C + 40030`.
proof fn lemma_top_sz_tree(ir: &Ir)
    requires
        ir.wf(),
        super::tree(ir.nodes@),
    ensures
        top_sz(ir) + 1 <= 2 * ir.nodes@.len(),
        work_bound(ir) <= len_bound(ir),
{
    assert(super::below_all(ir.nodes@));
    lemma_smax_tree(ir.nodes@, ir.nodes@.len() as int);
    let t = top_sz(ir) as int;
    let n = ir.nodes@.len() as int;
    assert(kb(ir) == 10 * t + 16);
    assert(depth_bound(ir) == 2001 * (3 * t + 4) + t + 2);
    assert(work_bound(ir) == 2001 * (10 * t + 16) + 3 * t + 5 + n + 3 * (ir.captures + 1) + 2001 * (3 * t + 4) + t + 2);
    assert(work_bound(ir) == 26017 * t + n + 3 * ir.captures + 40030);
}

/// PW5's bound in the arena's length `N` and the groups `C`: [`work_bound`]
/// with `T` at most `2 N`.
spec fn len_bound(ir: &Ir) -> int {
    52035 * ir.nodes@.len() + 3 * ir.captures + 40030
}

/// What one branch costs, paid when it is counted: its flattening, the
/// potential of its frame, and one for the frame it starts from.
spec fn kb(ir: &Ir) -> nat {
    10 * top_sz(ir) + 16
}

/// PW5: the steps [`Pass::new`] takes: one per node of its pass over the
/// arena and one per entry of its three tables of `captures + 1` entries.
spec fn new_work(ir: &Ir) -> nat {
    ir.nodes@.len() + 3 * (ir.captures as nat + 1)
}

/// PW5: the deepest the frame stack is when [`Pass::fail`] walks it: a
/// quarter of the run's budget (each frame's potential is at least four)
/// and the frame a failing step may push beyond the one it popped.
spec fn depth_bound(ir: &Ir) -> nat {
    ((MAX_BRANCHES + 1) as nat) * (3 * top_sz(ir) + 4) + top_sz(ir) + 2
}

/// PW5: the most work one run of the pass does over `ir`: `2001 (10 T +
/// 16) + 3 T + 5` for the run, `N + 3 (C + 1)` for [`Pass::new`] and
/// `2001 (3 T + 4) + T + 2` for [`Pass::fail`]'s walk, for `T` the largest
/// unfolded size ([`top_sz`]), `N` the arena's length and `C` the groups.
spec fn work_bound(ir: &Ir) -> int {
    (MAX_BRANCHES + 1) * kb(ir) + 3 * top_sz(ir) + 5 + new_work(ir) + depth_bound(ir)
}

/// The sizes of a stack of nodes.
spec fn wsum(nodes: Seq<super::Node>, s: Seq<NodeId>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        wsum(nodes, s.drop_last()) + sz(nodes, s.last().spec_index() as int)
    }
}

proof fn lemma_wsum_push(nodes: Seq<super::Node>, s: Seq<NodeId>, x: NodeId)
    ensures
        wsum(nodes, s.push(x)) == wsum(nodes, s) + sz(nodes, x.spec_index() as int),
{
    assert(s.push(x).drop_last() =~= s);
}

proof fn lemma_wsum_one(nodes: Seq<super::Node>, x: NodeId)
    ensures
        wsum(nodes, seq![x]) == sz(nodes, x.spec_index() as int),
{
    assert(seq![x].drop_last() =~= Seq::<NodeId>::empty());
    reveal_with_fuel(wsum, 2);
}

/// A branch's items from `pos` on, each three times its size and three.
spec fn ipot(nodes: Seq<super::Node>, items: Seq<NodeId>, pos: int) -> nat
    decreases items.len() - pos,
{
    if pos < 0 || pos >= items.len() {
        0
    } else {
        3 * sz(nodes, items[pos].spec_index() as int) + 3 + ipot(nodes, items, pos + 1)
    }
}

proof fn lemma_ipot_push(nodes: Seq<super::Node>, s: Seq<NodeId>, p: int, x: NodeId)
    requires
        0 <= p <= s.len(),
    ensures
        ipot(nodes, s.push(x), p) == ipot(nodes, s, p) + 3 * sz(nodes, x.spec_index() as int) + 3,
    decreases s.len() - p,
{
    if p < s.len() {
        lemma_ipot_push(nodes, s, p + 1, x);
        assert(s.push(x)[p] == s[p]);
    } else {
        assert(s.push(x)[p] == x);
        assert(ipot(nodes, s.push(x), p + 1) == 0);
    }
}

/// A frame's potential: what its remaining steps cost, and three for the
/// range it hands on when done.
spec fn fpot(ir: &Ir, f: Frame) -> nat {
    match f {
        Frame::Scan(todo) => 3 * wsum(ir.nodes@, todo@) + 4,
        Frame::Look(l) => 5 + 3 * l.lengths@.len(),
        Frame::Group(_) => 4,
        Frame::Branch(b) => 4 + ipot(ir.nodes@, b.items@, b.pos as int),
    }
}

/// The potential of a stack of frames.
spec fn spot(ir: &Ir, s: Seq<Frame>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        spot(ir, s.drop_last()) + fpot(ir, s.last())
    }
}

proof fn lemma_spot_push(ir: &Ir, s: Seq<Frame>, f: Frame)
    ensures
        spot(ir, s.push(f)) == spot(ir, s) + fpot(ir, f),
{
    assert(s.push(f).drop_last() =~= s);
}

/// Each frame's potential is at least four, so a stack's is at least four
/// per frame.
proof fn lemma_spot_len(ir: &Ir, s: Seq<Frame>)
    ensures
        4 * s.len() <= spot(ir, s),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_spot_len(ir, s.drop_last());
    }
}

/// The credit a range handed on carries.
spec fn cred(v: Option<(u32, u32)>) -> nat {
    if v is Some {
        3
    } else {
        0
    }
}

/// The credit a step's result carries.
spec fn credr(r: Result<Option<(u32, u32)>, ParseError>) -> nat {
    match r {
        Ok(v) => cred(v),
        Err(_) => 0,
    }
}

/// A `Vec<NodeId>` has at most `isize::MAX` elements: its slice is at most
/// `isize::MAX` bytes, which vstd's `layout_for_val_is_valid` and
/// `layout_of_slices` state, and an id is at least a byte
/// ([`NodeId::lemma_bytes`]). No code: the vstd call is an empty
/// `inline(always)` function.
// `s` is read only by the ghost argument, which ordinary builds erase.
#[allow(unused_variables)]
#[inline(always)]
fn ids_len(v: &Vec<NodeId>)
    ensures
        v@.len() <= isize::MAX,
{
    let s = v.as_slice();
    vstd::layout::layout_for_val_is_valid::<[NodeId]>(Tracked(s));
    proof {
        broadcast use vstd::layout::layout_of_slices;

        NodeId::lemma_bytes();
        let n = v@.len();
        let z = vstd::layout::size_of::<NodeId>();
        assert(n <= n * z) by (nonlinear_arith)
            requires
                z >= 1,
        ;
    }
}

/// A stack of one node weighs as the node.
proof fn lemma_weights_one(ir: &Ir, x: NodeId)
    ensures
        weights(ir, seq![x]) == weight(ir, x),
{
    assert(seq![x].drop_last() =~= Seq::<NodeId>::empty());
    reveal_with_fuel(weights, 2);
}

/// Pushing onto a stack adds the weight pushed.
proof fn lemma_weights_push(ir: &Ir, s: Seq<NodeId>, x: NodeId)
    ensures
        weights(ir, s.push(x)) == weights(ir, s) + weight(ir, x),
{
    assert(s.push(x).drop_last() =~= s);
}

/// Pushing a frame adds its weight.
proof fn lemma_stack_push(ir: &Ir, s: Seq<Frame>, f: Frame)
    ensures
        stack_weight(ir, s.push(f)) == stack_weight(ir, s) + frame_weight(ir, f),
{
    assert(s.push(f).drop_last() =~= s);
}

/// A vector of the one id `id` (`vec![id]`), or the heap failure.
fn one(id: NodeId) -> (r: Result<Vec<NodeId>, ParseError>)
    ensures
        r matches Ok(v) ==> v@ == seq![id],
{
    crate::parse::try_one(id, 0)
}

/// The frame an item hands over, if any.
spec fn item_frame(i: Item) -> Option<Frame> {
    match i {
        Item::Frame(f, _) => Some(f),
        _ => None,
    }
}

/// Pushes the children of `kind`, node `k` of `ir`, onto `todo`, last
/// first, so that they come off in pattern order (`for_each_child`,
/// reversed). They weigh less together than node `k`.
fn push_children(Ghost(ir): Ghost<&Ir>, Ghost(k): Ghost<int>, kind: &NodeKind, todo: &mut Vec<NodeId>) -> (r: Result<(), ParseError>)
    requires
        ir.wf(),
        0 <= k < ir.nodes@.len(),
        ir.nodes@[k].kind == *kind,
    ensures
        r is Ok ==> weights(ir, final(todo)@) < weights(ir, old(todo)@) + pw(base(ir), k as nat),
        r is Ok ==> wsum(ir.nodes@, final(todo)@) + 1 + items_of(kind) <= wsum(ir.nodes@, old(todo)@) + sz(ir.nodes@, k),
{
    let ghost p = pw(base(ir), (k - 1) as nat);
    let ghost w0 = weights(ir, todo@);
    let ghost s0 = wsum(ir.nodes@, todo@);
    let ghost nodes = ir.nodes@;
    proof {
        assert(super::children_below(&ir.nodes@[k].kind, k));
    }
    // How many children are pushed so far, each at most `p`.
    let ghost mut count: nat = 0;
    match kind {
        NodeKind::Concat(items) | NodeKind::Alternation(items) => {
            ids_len(items);
            let mut j = items.len();
            while j > 0
                invariant
                    ir.wf(),
                    0 <= k < ir.nodes@.len(),
                    ir.nodes@[k].kind == *kind,
                    j <= items@.len(),
                    count == items@.len() - j,
                    weights(ir, todo@) >= w0,
                    p == pw(base(ir), (k - 1) as nat),
                    weights(ir, todo@) <= w0 + count * p,
                    forall|i: int| 0 <= i < items@.len() ==> (#[trigger] items@[i]).spec_index() < k,
                    nodes == ir.nodes@,
                    s0 == wsum(nodes, old(todo)@),
                    wsum(nodes, todo@) + items@.len() == s0 + list_sz(nodes, k, items@, items@.len() as int) - list_sz(nodes, k, items@, j as int) + j,
                decreases j,
            {
                j -= 1;
                let Some(&child) = items.get(j) else {
                    break;
                };
                let ghost before = todo@;
                try_push(todo, child, 0)?;
                proof {
                    lemma_wsum_push(nodes, before, child);
                    assert(list_sz(nodes, k, items@, j + 1) == list_sz(nodes, k, items@, j as int) + 1 + sz(nodes, child.spec_index() as int));
                    lemma_weights_push(ir, before, child);
                    lemma_weight_below(ir, child, k);
                    assert((count + 1) * p == count * p + p) by (nonlinear_arith);
                    count = count + 1;
                }
            }
            proof {
                assert(count <= items_of(kind));
                if k == 0 && items@.len() > 0 {
                    assert(items@[0].spec_index() < k);
                }
                lemma_list_sz_ge(nodes, k, items@, j as int);
                assert(kids_sz(nodes, k) == list_sz(nodes, k, items@, items@.len() as int));
                assert(sz(nodes, k) == 1 + kids_sz(nodes, k));
            }
        }
        NodeKind::Group(child)
        | NodeKind::Atomic(child)
        | NodeKind::Capture { child, .. }
        | NodeKind::ScanSubstring { child, .. }
        | NodeKind::ScriptRun { child, .. } => {
            let ghost before = todo@;
            try_push(todo, *child, 0)?;
            proof {
                lemma_weights_push(ir, before, *child);
                lemma_wsum_push(nodes, before, *child);
                assert(kids_sz(nodes, k) == csz(nodes, k, *child));
                assert(csz(nodes, k, *child) == 1 + sz(nodes, child.spec_index() as int));
                lemma_weight_below(ir, *child, k);
                count = 1;
            }
        }
        NodeKind::Lookaround(l) => {
            let ghost before = todo@;
            try_push(todo, l.child, 0)?;
            proof {
                lemma_weights_push(ir, before, l.child);
                lemma_wsum_push(nodes, before, l.child);
                assert(kids_sz(nodes, k) == csz(nodes, k, l.child));
                assert(csz(nodes, k, l.child) == 1 + sz(nodes, l.child.spec_index() as int));
                lemma_weight_below(ir, l.child, k);
                count = 1;
            }
        }
        NodeKind::Repeat(rep) => {
            let ghost before = todo@;
            try_push(todo, rep.child, 0)?;
            proof {
                lemma_weights_push(ir, before, rep.child);
                lemma_wsum_push(nodes, before, rep.child);
                assert(kids_sz(nodes, k) == csz(nodes, k, rep.child));
                assert(csz(nodes, k, rep.child) == 1 + sz(nodes, rep.child.spec_index() as int));
                lemma_weight_below(ir, rep.child, k);
                count = 1;
            }
        }
        NodeKind::Conditional(c) => {
            if let Some(no) = c.no {
                let ghost before = todo@;
                try_push(todo, no, 0)?;
                proof {
                    lemma_weights_push(ir, before, no);
                    lemma_wsum_push(nodes, before, no);
                    assert(csz(nodes, k, no) == 1 + sz(nodes, no.spec_index() as int));
                    lemma_weight_below(ir, no, k);
                    count = count + 1;
                }
            }
            let ghost before = todo@;
            try_push(todo, c.yes, 0)?;
            proof {
                lemma_weights_push(ir, before, c.yes);
                lemma_wsum_push(nodes, before, c.yes);
                assert(csz(nodes, k, c.yes) == 1 + sz(nodes, c.yes.spec_index() as int));
                lemma_weight_below(ir, c.yes, k);
                assert((count + 1) * p == count * p + p) by (nonlinear_arith);
                count = count + 1;
            }
            if let Condition::Assertion { callout, assertion } = &c.cond {
                let ghost before = todo@;
                try_push(todo, *assertion, 0)?;
                proof {
                    lemma_weights_push(ir, before, *assertion);
                    lemma_wsum_push(nodes, before, *assertion);
                    assert(csz(nodes, k, *assertion) == 1 + sz(nodes, assertion.spec_index() as int));
                    lemma_weight_below(ir, *assertion, k);
                    assert((count + 1) * p == count * p + p) by (nonlinear_arith);
                    count = count + 1;
                }
                if let Some(id) = callout {
                    let ghost before = todo@;
                    try_push(todo, *id, 0)?;
                    proof {
                        lemma_weights_push(ir, before, *id);
                        lemma_wsum_push(nodes, before, *id);
                        assert(csz(nodes, k, *id) == 1 + sz(nodes, id.spec_index() as int));
                        lemma_weight_below(ir, *id, k);
                        assert((count + 1) * p == count * p + p) by (nonlinear_arith);
                        count = count + 1;
                    }
                }
            }
        }
        _ => {}
    }
    proof {
        if k == 0 {
            assert(count == 0);
        }
        lemma_children_lighter(ir, k, count, (weights(ir, todo@) - w0) as nat);
        assert(sz(nodes, k) == 1 + kids_sz(nodes, k));
    }
    Ok(())
}

struct Pass<'a> {
    ir: &'a Ir,
    bad_refs: &'a [(NodeId, ParseError)],
    empty_classes: &'a [NodeId],
    pattern: &'a [u8],
    max_varlookbehind: u32,
    utf: bool,
    width: Width,
    unset_backref: bool,
    /// `PCRE2_DUPCAPUSED`: the pattern has a `(?|` group.
    dupcap: bool,
    /// By group number: the group's first node in pattern order.
    first_capture: Vec<Option<NodeId>>,
    /// By group number: its (longest, shortest) once measured. Empty when
    /// lengths are not cached.
    cache: Vec<Option<(u32, u32)>>,
    /// By group number: whether it is being measured through a call.
    on_chain: Vec<bool>,
    /// Branches measured so far (upstream's loop counter).
    measured: u32,
    stack: Vec<Frame>,
    found: Vec<Found>,
    /// The steps taken so far (PW5).
    work: Ghost<nat>,
}

impl<'a> Pass<'a> {
    /// The IR is well formed, the branch count within its limit, and each
    /// lookbehind recorded is a step counted.
    spec fn inv(&self) -> bool {
        &&& self.ir.wf()
        &&& self.measured <= MAX_BRANCHES + 1
        &&& self.found@.len() <= self.work@
    }

    /// The work left to pay for: `kb` for each branch the limit still
    /// allows, and the frames' potential.
    spec fn phi(&self) -> nat {
        ((MAX_BRANCHES + 1 - self.measured) as nat) * kb(self.ir) + spot(self.ir, self.stack@)
    }

    /// A step on a popped frame worth `allow` (its potential and the
    /// credit handed to it, less the one step `run` charged for the pop)
    /// paid for itself: what it did and what it left to do, with the credit
    /// its range carries, cost no more than that. When it fails, the work
    /// stays within it, but for [`Pass::fail`]'s walk, at most the stack
    /// the step leaves.
    spec fn paid(&self, old: &Self, r: Result<Option<(u32, u32)>, ParseError>, allow: nat) -> bool {
        if r is Ok {
            self.work@ + self.phi() + credr(r) + 1 <= old.work@ + old.phi() + allow
        } else {
            self.work@ <= old.work@ + old.phi() + allow + self.stack@.len()
        }
    }

    /// From `old` to `self`, the work grew by at most [`Pass::fail`]'s
    /// walk over the stack `self` has, and not at all on success.
    spec fn walked(&self, old: &Self, ok: bool) -> bool {
        &&& old.work@ <= self.work@
        &&& self.work@ <= old.work@ + self.stack@.len()
        &&& ok ==> self.work == old.work
    }

    /// From `old` to `self`, the IR is the same, the branch count no
    /// lower, and the stack at most two frames longer.
    spec fn kept(&self, old: &Self) -> bool {
        &&& self.ir == old.ir
        &&& self.measured >= old.measured
        &&& self.stack@.len() <= old.stack@.len() + 2
    }

    /// A step that popped a frame of weight `w` from `old` and left
    /// `self` went down the measure: it counted a branch, or what it
    /// pushed weighs less than `w`.
    spec fn lighter(&self, old: &Self, w: nat) -> bool {
        self.measured > old.measured || stack_weight(self.ir, self.stack@) < stack_weight(old.ir, old.stack@) + w
    }

    /// Builds the pass and returns, ghost, the steps it took (PW5): one
    /// per entry of its three tables of `captures + 1` entries, charged
    /// before the first reservation, and one per node of its pass over
    /// the arena, charged before the node is looked at.
    fn new(
        ir: &'a Ir,
        opts: &LowerOptions<'a>,
        bad_refs: &'a [(NodeId, ParseError)],
        empty_classes: &'a [NodeId],
    ) -> (res: (Result<Pass<'a>, ParseError>, Ghost<nat>))
        requires
            ir.wf(),
        ensures
            res.1@ <= new_work(ir),
            res.0 matches Ok(p) ==> p.inv() && p.ir == ir && p.stack@.len() == 0 && p.work@ == 0 && p.measured == 0,
    {
        let groups = match usize::try_from(ir.captures).ok().and_then(|n: usize| n.checked_add(1)) {
            Some(groups) => groups,
            None => return (Err(internal()), Ghost(0)),
        };
        // The three tables, charged before the first reservation (PW5).
        let ghost g3: nat = 3 * (ir.captures as nat + 1);
        let ghost mut w: nat = g3;
        let mut first_capture: Vec<Option<NodeId>> = match try_filled(groups, None) {
            Ok(v) => v,
            Err(e) => {
                assert(w == g3);
                return (Err(e), Ghost(w));
            },
        };
        let mut index: usize = 0;
        while index < ir.nodes.len()
            invariant
                g3 == 3 * (ir.captures as nat + 1),
                index <= ir.nodes@.len(),
                w == g3 + index,
            decreases ir.nodes@.len() - index,
        {
            let Some(node) = ir.nodes.get(index) else {
                break;
            };
            proof {
                w = w + 1;
            }
            if let NodeKind::Capture { group, .. } = node.kind {
                let slot = match usize::try_from(group) {
                    Ok(g) => first_capture.get_mut(g),
                    Err(_) => None,
                };
                let Some(slot) = slot else {
                    return (Err(internal()), Ghost(w));
                };
                let earlier = slot.and_then(|id: NodeId| ir.get(id)).is_some_and(
                    |n: &super::Node| n.span.start <= node.span.start,
                );
                if !earlier {
                    *slot = Some(NodeId::new(index));
                }
            }
            index += 1;
        }
        let dupcap = ir.facts.has_branch_reset;
        let cache = if dupcap {
            Vec::new()
        } else {
            match try_filled(groups, None) {
                Ok(v) => v,
                Err(e) => return (Err(e), Ghost(w)),
            }
        };
        let on_chain = match try_filled(groups, false) {
            Ok(v) => v,
            Err(e) => return (Err(e), Ghost(w)),
        };
        (
            Ok(Pass {
                ir,
                bad_refs,
                empty_classes,
                pattern: opts.pattern,
                max_varlookbehind: opts.max_varlookbehind,
                utf: ir.options.compile & opt::UTF != 0,
                width: opts.width,
                unset_backref: ir.options.compile & opt::MATCH_UNSET_BACKREF != 0,
                dupcap,
                first_capture,
                cache,
                on_chain,
                measured: 0,
                stack: Vec::new(),
                found: Vec::new(),
                work: Ghost(0),
            }),
            Ghost(w),
        )
    }

    fn node(&self, id: NodeId) -> (r: Result<&'a super::Node, ParseError>)
        ensures
            r matches Ok(n) ==> id.spec_index() < self.ir.nodes@.len() && *n == self.ir.nodes@[id.spec_index() as int],
    {
        self.ir.get(id).ok_or_else(internal)
    }

    fn push(&mut self, frame: Frame) -> (r: Result<(), ParseError>)
        ensures
            final(self).ir == old(self).ir,
            final(self).measured == old(self).measured,
            final(self).work == old(self).work,
            final(self).found == old(self).found,
            r is Ok ==> final(self).stack@ == old(self).stack@.push(frame),
            r is Ok ==> final(self).phi() == old(self).phi() + fpot(old(self).ir, frame),
            r is Err ==> final(self).stack@ == old(self).stack@,
    {
        let r = try_push(&mut self.stack, frame, 0);
        proof {
            lemma_spot_push(self.ir, old(self).stack@, frame);
        }
        r
    }

    /// The error `code` at the offset of the innermost lookbehind being
    /// measured.
    ///
    /// Its walk charges one step per frame it looks at to the pass's work
    /// (PW5), at most the stack's length. Each caller ensures `walked` or
    /// `paid`, whose failure case allows one such walk over the stack it
    /// leaves, so a second call, or a pop after the call, fails the proof.
    fn fail(&mut self, code: i32) -> (e: ParseError)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).ir == old(self).ir,
            final(self).measured == old(self).measured,
            final(self).stack == old(self).stack,
            final(self).found == old(self).found,
            final(self).walked(old(self), false),
    {
        let ghost w0 = self.work@;
        let mut offset: usize = 0;
        let mut j = self.stack.len();
        while j > 0
            invariant
                self.inv(),
                self.ir == old(self).ir,
                self.measured == old(self).measured,
                self.stack == old(self).stack,
                self.found == old(self).found,
                self.pattern == old(self).pattern,
                w0 == old(self).work@,
                j <= self.stack@.len(),
                self.work@ == w0 + (self.stack@.len() - j),
            decreases j,
        {
            j -= 1;
            self.work = Ghost(self.work@ + 1);
            if let Some(Frame::Look(l)) = self.stack.get(j) {
                offset = l.offset;
                break;
            }
        }
        ParseError {
            code,
            offset: offset.min(self.pattern.len()),
        }
    }

    /// Runs the pass: the lookbehinds it measures, and, ghost, its work,
    /// which is at most [`work_bound`] whether it succeeds or fails (PW5).
    /// `w0` is [`Pass::new`]'s steps, which the work returned includes.
    fn run(self, Ghost(w0): Ghost<nat>) -> (res: (Result<Vec<Found>, ParseError>, Ghost<nat>))
        requires
            self.inv(),
            self.stack@.len() == 0,
            self.work@ == 0,
            self.measured == 0,
            w0 <= new_work(self.ir),
        ensures
            res.1@ <= work_bound(self.ir),
    {
        let mut this = self;
        let ghost ir = this.ir;
        proof {
            lemma_sz_top(ir, ir.root);
        }
        let root = match one(this.ir.root) {
            Ok(root) => root,
            Err(e) => return (Err(e), Ghost(w0 + this.work@)),
        };
        if let Err(e) = this.push(Frame::Scan(root)) {
            return (Err(e), Ghost(w0 + this.work@));
        }
        proof {
            lemma_wsum_one(ir.nodes@, ir.root);
            assert(spot(ir, Seq::<Frame>::empty()) == 0);
        }
        // What the pass may still spend: the starting potential.
        let ghost budget = (MAX_BRANCHES + 1) * kb(ir) + 3 * top_sz(ir) + 4;
        // The range the frame just popped hands to the one below it.
        let mut value: Option<(u32, u32)> = None;
        loop
            invariant
                this.inv(),
                this.ir == ir,
                ir == self.ir,
                w0 <= new_work(ir),
                budget == (MAX_BRANCHES + 1) * kb(ir) + 3 * top_sz(ir) + 4,
                this.work@ + this.phi() + cred(value) <= budget,
            decreases MAX_BRANCHES + 1 - this.measured, stack_weight(ir, this.stack@),
        {
            let ghost before = this;
            let Some(frame) = this.stack.pop() else {
                break;
            };
            proof {
                assert(this.stack@ == before.stack@.drop_last());
                assert(before.stack@ =~= this.stack@.push(frame));
                lemma_spot_push(ir, this.stack@, frame);
            }
            this.work = Ghost(this.work@ + 1);
            let ghost w = frame_weight(ir, frame);
            let ghost popped = this;
            let ghost allow = fpot(ir, frame) + cred(value);
            let step = match frame {
                Frame::Scan(todo) => this.scan(todo),
                Frame::Look(f) => this.look(f, value),
                Frame::Group(g) => this.group(g, value),
                Frame::Branch(b) => this.branch(b, value),
            };
            proof {
                assert(this.paid(&popped, step, allow));
            }
            value = match step {
                Ok(v) => v,
                Err(e) => {
                    // The work includes `fail`'s walk, which `paid` puts
                    // within the stack the step left (`kept`: at most one
                    // deeper than before the pop), at most a quarter of
                    // the budget (`lemma_spot_len`).
                    assert(this.work@ <= budget + 1 + this.stack@.len());
                    proof {
                        lemma_spot_len(ir, before.stack@);
                        assert(this.stack@.len() <= before.stack@.len() + 1);
                        assert(4 * before.stack@.len() <= budget);
                        let t = top_sz(ir);
                        assert(budget == 2001 * (10 * t + 16) + 3 * t + 4);
                        assert(depth_bound(ir) == 2001 * (3 * t + 4) + t + 2);
                        let l = before.stack@.len();
                        assert(l + 1 <= 2001 * (3 * t + 4) + t + 2) by (nonlinear_arith)
                            requires
                                4 * l <= 2001 * (10 * t + 16) + 3 * t + 4,
                                t >= 0,
                        ;
                        assert(this.work@ <= budget + 1 + depth_bound(ir));
                        assert(work_bound(ir) == budget + 1 + new_work(ir) + depth_bound(ir));
                    }
                    return (Err(e), Ghost(w0 + this.work@));
                },
            };
            proof {
                assert(this.lighter(&popped, w));
            }
        }
        (Ok(this.found), Ghost(w0 + this.work@))
    }

    /// Visits nodes in pattern order and starts measuring each lookbehind
    /// it meets. Returns the zero range when done.
    fn scan(&mut self, start: Vec<NodeId>) -> (r: Result<Option<(u32, u32)>, ParseError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).kept(old(self)),
            r is Ok ==> final(self).lighter(old(self), frame_weight(old(self).ir, Frame::Scan(start))),
            final(self).paid(old(self), r, fpot(old(self).ir, Frame::Scan(start))),
    {
        let ghost w0 = weights(self.ir, start@);
        let ghost nodes = self.ir.nodes@;
        let mut todo = start;
        loop
            invariant
                self.inv(),
                self.kept(old(self)),
                self.stack@ == old(self).stack@,
                weights(self.ir, todo@) <= w0,
                w0 == weights(old(self).ir, start@),
                nodes == self.ir.nodes@,
                self.phi() == old(self).phi(),
                self.work@ + 3 * wsum(nodes, todo@) <= old(self).work@ + 3 * wsum(nodes, start@),
            decreases weights(self.ir, todo@),
        {
            let ghost before = todo@;
            let Some(id) = todo.pop() else {
                break;
            };
            proof {
                assert(todo@ == before.drop_last());
                assert(before =~= todo@.push(id));
                lemma_wsum_push(nodes, todo@, id);
            }
            self.work = Ghost(self.work@ + 1);
            let node = self.node(id)?;
            if let NodeKind::Lookaround(l) = &node.kind {
                if l.direction == LookDirection::Behind {
                    let ghost rest = todo@;
                    let ghost s0 = self.stack@;
                    proof {
                        let k = id.spec_index() as int;
                        assert(super::children_below(&self.ir.nodes@[k].kind, k));
                        assert(sz(nodes, k) == 1 + kids_sz(nodes, k));
                        assert(kids_sz(nodes, k) == csz(nodes, k, l.child));
                        assert(sz(nodes, k) >= 3);
                    }
                    self.push(Frame::Scan(todo))?;
                    let ghost s1 = self.stack@;
                    let look = self.look_frame(id)?;
                    self.push(look)?;
                    proof {
                        lemma_stack_push(self.ir, s0, s1.last());
                        assert(s1 =~= s0.push(s1.last()));
                        lemma_stack_push(self.ir, s1, self.stack@.last());
                        assert(self.stack@ =~= s1.push(self.stack@.last()));
                        assert(before =~= rest.push(id));
                        lemma_weights_push(self.ir, rest, id);
                        assert(weight(self.ir, id) >= 1) by {
                            lemma_pw_mono(base(self.ir), 0, id.spec_index());
                        }
                    }
                    return Ok(None);
                }
            }
            let ghost rest = todo@;
            // The pushes are charged before they run, so a failed push
            // still reports the ones before it (PW5).
            let ghost w1 = self.work@;
            proof {
                lemma_items_le_sz(nodes, id.spec_index() as int);
            }
            self.work = Ghost(self.work@ + items_of(&node.kind));
            if let Err(e) = push_children(Ghost(self.ir), Ghost(id.spec_index() as int), &node.kind, &mut todo) {
                assert(self.work@ == w1 + items_of(&node.kind));
                return Err(e);
            }
            proof {
                assert(before =~= rest.push(id));
                lemma_weights_push(self.ir, rest, id);
            }
        }
        Ok(Some((0, 0)))
    }

    fn look_frame(&self, id: NodeId) -> (r: Result<Frame, ParseError>)
        ensures
            r matches Ok(f) ==> f is Look && fpot(self.ir, f) == 5,
    {
        let node = self.node(id)?;
        let NodeKind::Lookaround(l) = &node.kind else {
            return Err(internal());
        };
        Ok(Frame::Look(LookFrame {
            id,
            offset: look_offset(self.pattern, node.span),
            body: l.child,
            next: 0,
            lengths: Vec::new(),
        }))
    }

    /// The `index`th branch of `branches`, with the items that come before
    /// it (a condition's callout and assertion).
    fn branch_at(&self, branches: Branches, index: usize) -> (r: Result<Option<BranchAt>, ParseError>)
        ensures
            r matches Ok(Some(_)) ==> index < usize::MAX,
    {
        match branches {
            Branches::Body(body) => match &self.node(body)?.kind {
                NodeKind::Alternation(items) => {
                    ids_len(items);
                    Ok(items.get(index).map(|&b: &NodeId| (b, [None, None])))
                },
                _ => Ok((index == 0).then_some((body, [None, None]))),
            },
            Branches::Cond(id) => {
                let NodeKind::Conditional(c) = &self.node(id)?.kind else {
                    return Err(internal());
                };
                if index == 0 {
                    let prefix = match &c.cond {
                        Condition::Assertion { callout, assertion } => [*callout, Some(*assertion)],
                        _ => [None, None],
                    };
                    return Ok(Some((c.yes, prefix)));
                }
                let Some(no) = c.no else {
                    return Ok(None);
                };
                Ok(match &self.node(no)?.kind {
                    // Too many branches (module documentation).
                    NodeKind::Alternation(rest) => {
                        ids_len(rest);
                        rest.get(index - 1).map(|&b: &NodeId| (b, [None, None]))
                    },
                    _ => (index == 1).then_some((no, [None, None])),
                })
            }
        }
    }

    /// Counts one more branch measured (`ERROR_LOOKBEHIND_TOO_COMPLICATED`
    /// past the limit).
    fn count_branch(&mut self) -> (r: Result<(), ParseError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).ir == old(self).ir,
            final(self).stack@ == old(self).stack@,
            final(self).walked(old(self), r is Ok),
            final(self).found == old(self).found,
            r is Ok ==> final(self).measured == old(self).measured + 1,
            r is Ok ==> final(self).phi() + kb(old(self).ir) == old(self).phi() && old(self).phi() >= kb(old(self).ir),
            r is Err ==> final(self).measured == old(self).measured,
    {
        if self.measured > MAX_BRANCHES {
            return Err(self.fail(codes::ERROR_LOOKBEHIND_TOO_COMPLICATED));
        }
        let ghost m = self.measured as int;
        let ghost k = kb(self.ir);
        self.measured += 1;
        proof {
            assert(((2001 - m - 1) as nat) * k + k == ((2001 - m) as nat) * k) by (nonlinear_arith)
                requires
                    0 <= m <= 2000,
            ;
            assert(((2001 - m) as nat) * k >= k) by (nonlinear_arith)
                requires
                    0 <= m <= 2000,
            ;
        }
        Ok(())
    }

    /// Pushes a frame that measures `branch`, after `prefix`. Sequences
    /// inside the branch (`[[:<:]]` stands for one) are part of it.
    fn start_branch(
        &mut self,
        branch: NodeId,
        prefix: [Option<NodeId>; 2],
    ) -> (r: Result<(), ParseError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).kept(old(self)),
            final(self).stack@.len() <= old(self).stack@.len() + 1,
            r is Ok ==> final(self).measured > old(self).measured,
            r is Ok ==> final(self).work@ + final(self).phi() + 1 <= old(self).work@ + old(self).phi(),
            r is Err ==> final(self).work@ <= old(self).work@ + old(self).phi() + final(self).stack@.len(),
    {
        let ghost nodes = self.ir.nodes@;
        let ghost t = top_sz(self.ir);
        self.count_branch()?;
        let ghost phi1 = self.phi();
        let mut items = Vec::new();
        if let Some(id) = prefix[0] {
            proof {
                lemma_sz_top(self.ir, id);
                lemma_ipot_push(nodes, items@, 0, id);
            }
            try_push(&mut items, id, 0)?;
        }
        if let Some(id) = prefix[1] {
            proof {
                lemma_sz_top(self.ir, id);
                lemma_ipot_push(nodes, items@, 0, id);
            }
            try_push(&mut items, id, 0)?;
        }
        proof {
            lemma_sz_top(self.ir, branch);
        }
        let mut todo = one(branch)?;
        proof {
            lemma_wsum_one(nodes, branch);
        }
        loop
            invariant
                self.inv(),
                self.kept(old(self)),
                self.measured > old(self).measured,
                nodes == self.ir.nodes@,
                t == top_sz(self.ir),
                self.stack@ == old(self).stack@,
                self.phi() == phi1,
                phi1 + kb(self.ir) == old(self).phi(),
                self.work@ + 4 * wsum(nodes, todo@) + 3 * todo@.len() + ipot(nodes, items@, 0) <= old(self).work@ + 10 * t + 9,
            decreases weights(self.ir, todo@),
        {
            let ghost before = todo@;
            let Some(id) = todo.pop() else {
                break;
            };
            proof {
                assert(todo@ == before.drop_last());
                assert(before =~= todo@.push(id));
                lemma_wsum_push(nodes, todo@, id);
            }
            self.work = Ghost(self.work@ + 1);
            let ghost rest = todo@;
            let node = self.node(id)?;
            match &node.kind {
                NodeKind::Concat(list) => {
                    let ghost k = id.spec_index() as int;
                    let ghost p = pw(base(self.ir), (k - 1) as nat);
                    ids_len(list);
                    proof {
                        assert(super::children_below(&self.ir.nodes@[k].kind, k));
                        assert(kids_sz(nodes, k) == list_sz(nodes, k, list@, list@.len() as int));
                        assert(sz(nodes, k) == 1 + kids_sz(nodes, k));
                    }
                    let ghost wk = self.work@;
                    let ghost it0 = items@;
                    proof {
                        lemma_list_sz_ge(nodes, k, list@, list@.len() as int);
                    }
                    // The pushes are charged before they run, so a failed
                    // push still reports the ones before it (PW5).
                    self.work = Ghost(self.work@ + list@.len());
                    let mut j = list.len();
                    while j > 0
                        invariant
                            self.inv(),
                            self.kept(old(self)),
                            self.measured > old(self).measured,
                            self.ir.wf(),
                            0 <= k < self.ir.nodes@.len(),
                            self.ir.nodes@[k].kind == NodeKind::Concat(*list),
                            j <= list@.len(),
                            weights(self.ir, todo@) >= weights(self.ir, rest),
                            p == pw(base(self.ir), (k - 1) as nat),
                            weights(self.ir, todo@) <= weights(self.ir, rest) + (list@.len() - j) * p,
                            forall|i: int| 0 <= i < list@.len() ==> (#[trigger] list@[i]).spec_index() < k,
                            nodes == self.ir.nodes@,
                            self.stack@ == old(self).stack@,
                            self.phi() == phi1,
                            t == top_sz(self.ir),
                            phi1 + kb(self.ir) == old(self).phi(),
                            self.work@ == wk + list@.len(),
                            items@ == it0,
                            sz(nodes, k) == 1 + list_sz(nodes, k, list@, list@.len() as int),
                            list@.len() <= list_sz(nodes, k, list@, list@.len() as int),
                            wk + 4 * wsum(nodes, rest) + 4 * sz(nodes, k) + 3 * rest.len() + 3 + ipot(nodes, it0, 0) <= old(self).work@ + 10 * t + 10,
                            4 * wsum(nodes, todo@) + 3 * todo@.len() + list@.len() == 4 * wsum(nodes, rest) + 3 * rest.len() + 4 * (
                            list_sz(nodes, k, list@, list@.len() as int) - list_sz(nodes, k, list@, j as int)) + j,
                        decreases j,
                    {
                        j -= 1;
                        let Some(&item) = list.get(j) else {
                            break;
                        };
                        let ghost b = todo@;
                        try_push(&mut todo, item, 0)?;
                        proof {
                            lemma_wsum_push(nodes, b, item);
                            assert(list_sz(nodes, k, list@, j + 1) == list_sz(nodes, k, list@, j as int) + 1 + sz(nodes, item.spec_index() as int));
                            lemma_weights_push(self.ir, b, item);
                            lemma_weight_below(self.ir, item, k);
                            assert((list@.len() - j) * p == (list@.len() - (j + 1)) * p + p) by (nonlinear_arith);
                        }
                    }
                    proof {
                        lemma_list_sz_ge(nodes, k, list@, j as int);
                        assert((list@.len() - j) * p <= list@.len() * p) by (nonlinear_arith)
                            requires
                                0 <= j <= list@.len(),
                        ;
                        if k == 0 && list@.len() > 0 {
                            assert(list@[0].spec_index() < k);
                        }
                        lemma_children_lighter(self.ir, k, list@.len(), (weights(self.ir, todo@) - weights(self.ir, rest)) as nat);
                    }
                },
                NodeKind::Empty => {},
                _ => {
                    proof {
                        lemma_ipot_push(nodes, items@, 0, id);
                    }
                    try_push(&mut items, id, 0)?
                },
            }
            proof {
                assert(before =~= rest.push(id));
                lemma_weights_push(self.ir, rest, id);
                lemma_pw_mono(base(self.ir), 0, id.spec_index());
            }
        }
        self.push(Frame::Branch(BranchFrame {
            items,
            pos: 0,
            max: 0,
            min: 0,
            after: After::Add,
        }))
    }

    fn look(
        &mut self,
        f: LookFrame,
        value: Option<(u32, u32)>,
    ) -> (r: Result<Option<(u32, u32)>, ParseError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).kept(old(self)),
            r is Ok ==> final(self).lighter(old(self), 1),
            final(self).paid(old(self), r, fpot(old(self).ir, Frame::Look(f)) + cred(value)),
    {
        let ghost l0 = f.lengths@.len();
        let mut f = f;
        if let Some(v) = value {
            try_push(&mut f.lengths, v, 0)?;
        }
        assert(3 * f.lengths@.len() <= 3 * l0 + cred(value));
        if let Some((branch, prefix)) = self.branch_at(Branches::Body(f.body), f.next)? {
            f.next += 1;
            self.push(Frame::Look(f))?;
            self.start_branch(branch, prefix)?;
            return Ok(None);
        }
        // Both loops over the branches, and the record (`check`'s loop),
        // charged before any of them runs, so every exit below reports
        // them (PW5).
        let ghost w1 = self.work@;
        self.work = Ghost(self.work@ + 2 * f.lengths@.len() + 1);
        // Whether some branch is variable, the longest and the shortest.
        let mut variable = false;
        let mut max: Option<u32> = None;
        let mut min: Option<u32> = None;
        let mut i: usize = 0;
        while i < f.lengths.len()
            decreases f.lengths@.len() - i,
        {
            let Some(&(bmax, bmin)) = f.lengths.get(i) else {
                break;
            };
            variable = variable || bmax != bmin;
            max = match max {
                Some(m) if m > bmax => Some(m),
                _ => Some(bmax),
            };
            min = match min {
                Some(m) if m <= bmin => Some(m),
                _ => Some(bmin),
            };
            i += 1;
        }
        let (Some(max), Some(min)) = (max, min) else {
            return Err(internal());
        };
        if variable && max > self.max_varlookbehind {
            assert(self.work@ == w1 + 2 * f.lengths@.len() + 1);
            return Err(ParseError {
                code: codes::ERROR_MAX_VAR_LOOKBEHIND_EXCEEDED,
                offset: f.offset.min(self.pattern.len()),
            });
        }
        let mut branches = Vec::new();
        if crate::room::try_reserve_exact(&mut branches, f.lengths.len()).is_err() {
            assert(self.work@ == w1 + 2 * f.lengths@.len() + 1);
            return Err(heap_failed());
        }
        let mut i: usize = 0;
        while i < f.lengths.len()
            invariant
                i <= f.lengths@.len(),
                branches@.len() == i,
                crate::room::spec_capacity(&branches) >= f.lengths@.len(),
            decreases f.lengths@.len() - i,
        {
            let Some(&(bmax, _)) = f.lengths.get(i) else {
                break;
            };
            crate::room::push_within(&mut branches, Length {
                min: if variable { min } else { bmax },
                max: bmax,
            });
            i += 1;
        }
        let Some(branches) = crate::room::try_boxed(branches) else {
            assert(self.work@ == w1 + 2 * f.lengths@.len() + 1);
            return Err(heap_failed());
        };
        try_push(&mut self.found, (f.id, Length { min, max }, branches), 0)?;
        Ok(Some((0, 0)))
    }

    fn group(
        &mut self,
        g: GroupFrame,
        value: Option<(u32, u32)>,
    ) -> (r: Result<Option<(u32, u32)>, ParseError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).kept(old(self)),
            r is Ok ==> final(self).lighter(old(self), 1),
            final(self).paid(old(self), r, fpot(old(self).ir, Frame::Group(g)) + cred(value)),
    {
        let mut g = g;
        if let Some((max, min)) = value {
            g.max = g.max.max(max);
            g.min = g.min.min(min);
        }
        if let Some((branch, prefix)) = self.branch_at(g.branches, g.next)? {
            g.next += 1;
            self.push(Frame::Group(g))?;
            self.start_branch(branch, prefix)?;
            return Ok(None);
        }
        if g.next == 0 {
            return Err(internal());
        }
        if let Some(slot) = self.cache_slot(g.cache) {
            *slot = Some((g.max, g.min));
        }
        if let Some(group) = g.call {
            if let Ok(i) = usize::try_from(group) {
                if let Some(on) = self.on_chain.get_mut(i) {
                    *on = false;
                }
            }
        }
        Ok(Some((g.max, g.min)))
    }

    fn cache_slot(&mut self, group: u32) -> (r: Option<&mut Option<(u32, u32)>>)
        ensures
            final(self).ir == old(self).ir,
            final(self).measured == old(self).measured,
            final(self).stack@ == old(self).stack@,
            final(self).work == old(self).work,
            final(self).found == old(self).found,
    {
        if group == 0 {
            return None;
        }
        self.cache.get_mut(usize::try_from(group).ok()?)
    }

    fn cached(&mut self, group: u32) -> (r: Option<(u32, u32)>)
        ensures
            final(self).ir == old(self).ir,
            final(self).measured == old(self).measured,
            final(self).stack@ == old(self).stack@,
            final(self).work == old(self).work,
            final(self).found == old(self).found,
    {
        match self.cache_slot(group) {
            Some(slot) => *slot,
            None => None,
        }
    }

    fn branch(
        &mut self,
        frame: BranchFrame,
        value: Option<(u32, u32)>,
    ) -> (r: Result<Option<(u32, u32)>, ParseError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).kept(old(self)),
            r is Ok ==> final(self).lighter(old(self), frame_weight(old(self).ir, Frame::Branch(frame))),
            final(self).paid(old(self), r, fpot(old(self).ir, Frame::Branch(frame)) + cred(value)),
    {
        let ghost b0 = frame;
        let ghost nodes = self.ir.nodes@;
        let mut b = frame;
        if let Some((max, min)) = value {
            let after = core::mem::replace(&mut b.after, After::Add);
            self.apply(&mut b, max, min, after)?;
        }
        ids_len(&b.items);
        loop
            invariant
                self.inv(),
                self.kept(old(self)),
                self.measured > old(self).measured || self.stack@ == old(self).stack@,
                b.items@ == b0.items@,
                b.pos >= b0.pos,
                b0 == frame,
                b.items@.len() <= usize::MAX,
                nodes == self.ir.nodes@,
                self.stack@ == old(self).stack@,
                self.work@ + self.phi() + 4 + ipot(nodes, b.items@, b.pos as int) <= old(self).work@ + old(self).phi() + 4 + ipot(
                    nodes,
                    b0.items@,
                    b0.pos as int,
                ) + cred(value),
            decreases b.items@.len() - b.pos,
        {
            let Some(&id) = b.items.get(b.pos) else {
                break;
            };
            let ghost at = b.pos as int;
            proof {
                assert(ipot(nodes, b.items@, at) == 3 * sz(nodes, id.spec_index() as int) + 3 + ipot(nodes, b.items@, at + 1));
            }
            b.pos += 1;
            self.work = Ghost(self.work@ + 1);
            match self.item(id)? {
                Item::End => break,
                Item::Len(max, min, after) => self.apply(&mut b, max, min, after)?,
                Item::Frame(frame, after) => {
                    let ghost fw = frame_weight(self.ir, frame);
                    let ghost s0 = self.stack@;
                    b.after = after;
                    self.push(Frame::Branch(b))?;
                    let ghost s1 = self.stack@;
                    if let Frame::Group(GroupFrame { call: Some(group), .. }) = &frame {
                        if let Ok(i) = usize::try_from(*group) {
                            if let Some(on) = self.on_chain.get_mut(i) {
                                *on = true;
                            }
                        }
                    }
                    self.push(frame)?;
                    proof {
                        if self.measured == old(self).measured {
                            lemma_stack_push(self.ir, s0, s1.last());
                            assert(s1 =~= s0.push(s1.last()));
                            lemma_stack_push(self.ir, s1, self.stack@.last());
                            assert(self.stack@ =~= s1.push(self.stack@.last()));
                            lemma_items_left_mono(self.ir, b0.items@, b0.pos as int, at);
                            assert(items_left(self.ir, b0.items@, at) == 2 * weight(self.ir, id) + 2 + items_left(self.ir, b0.items@, at + 1));
                        }
                    }
                    return Ok(None);
                },
            }
        }
        Ok(Some((b.max, b.min)))
    }

    /// Adds an item's range to the branch, as upstream does at the end of
    /// its item loop.
    fn add(&mut self, b: &mut BranchFrame, max: u32, min: u32) -> (r: Result<(), ParseError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).ir == old(self).ir,
            final(self).measured == old(self).measured,
            final(self).stack == old(self).stack,
            final(self).found == old(self).found,
            final(self).walked(old(self), r is Ok),
            final(b).items@ == old(b).items@,
            final(b).pos == old(b).pos,
    {
        b.max = match b.max.checked_add(max) {
            Some(m) if m <= LOOKBEHIND_MAX => m,
            _ => return Err(self.fail(codes::ERROR_LOOKBEHIND_TOO_LONG)),
        };
        b.min = match b.min.checked_add(min) {
            Some(m) => m,
            None => return Err(self.fail(codes::ERROR_LOOKBEHIND_TOO_LONG)),
        };
        Ok(())
    }

    fn apply(
        &mut self,
        b: &mut BranchFrame,
        max: u32,
        min: u32,
        after: After,
    ) -> (r: Result<(), ParseError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).ir == old(self).ir,
            final(self).measured == old(self).measured,
            final(self).stack == old(self).stack,
            final(self).found == old(self).found,
            final(self).walked(old(self), r is Ok),
            final(b).items@ == old(b).items@,
            final(b).pos == old(b).pos,
    {
        self.add(b, max, min)?;
        match after {
            After::Add => Ok(()),
            After::Returns | After::Repeat { max: None, .. } => {
                Err(self.fail(codes::ERROR_LOOKBEHIND_NOT_FIXED_LENGTH))
            }
            After::Repeat {
                min: rmin,
                max: Some(rmax),
            } => {
                // The item is already in the branch once: take it out for
                // a zero count, else add the other `count - 1` copies.
                let (mut extra_max, mut extra_min) = (0, 0);
                if rmin == 0 {
                    b.min = b.min.checked_sub(min).ok_or_else(internal)?;
                } else {
                    proof {
                        assert((rmin - 1) as int * (min as int) <= u64::MAX as int) by (nonlinear_arith)
                            requires
                                0 <= rmin - 1 <= 0xffff_ffff,
                                0 <= min <= 0xffff_ffff,
                            ;
                    }
                    extra_min = u64::from(rmin - 1) * u64::from(min);
                }
                if rmax == 0 {
                    b.max = b.max.checked_sub(max).ok_or_else(internal)?;
                } else {
                    proof {
                        assert((rmax - 1) as int * (max as int) <= u64::MAX as int) by (nonlinear_arith)
                            requires
                                0 <= rmax - 1 <= 0xffff_ffff,
                                0 <= max <= 0xffff_ffff,
                            ;
                    }
                    extra_max = u64::from(rmax - 1) * u64::from(max);
                }
                let extra_max = match u32::try_from(extra_max) {
                    Ok(v) => v,
                    Err(_) => return Err(self.fail(codes::ERROR_LOOKBEHIND_TOO_LONG)),
                };
                let extra_min = match u32::try_from(extra_min) {
                    Ok(v) => v,
                    Err(_) => return Err(self.fail(codes::ERROR_LOOKBEHIND_TOO_LONG)),
                };
                self.add(b, extra_max, extra_min)
            }
        }
    }

    /// Looks at one item of a branch.
    fn item(&mut self, id: NodeId) -> (r: Result<Item, ParseError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).kept(old(self)),
            final(self).stack@ == old(self).stack@,
            r matches Ok(i) ==> (item_frame(i) matches Some(f) ==> frame_weight(final(self).ir, f) <= 2 * weight(final(self).ir, id) + 1),
            final(self).walked(old(self), r is Ok),
            final(self).found == old(self).found,
            final(self).phi() <= old(self).phi(),
            r matches Ok(i) ==> (item_frame(i) matches Some(f) ==> fpot(final(self).ir, f) <= 3 * sz(final(self).ir.nodes@, id.spec_index() as int) + 1),
    {
        let ghost nodes = self.ir.nodes@;
        let node = self.node(id)?;
        Ok(match &node.kind {
            NodeKind::Repeat(r) => {
                let child = self.node(r.child)?;
                proof {
                    let k = id.spec_index() as int;
                    assert(super::children_below(&self.ir.nodes@[k].kind, k));
                    lemma_lighter(self.ir, r.child, id);
                    let c = r.child.spec_index() as int;
                    assert(super::children_below(&self.ir.nodes@[c].kind, c));
                    assert(sz(nodes, k) == 1 + kids_sz(nodes, k));
                    assert(kids_sz(nodes, k) == csz(nodes, k, r.child));
                    assert(sz(nodes, c) == 1 + kids_sz(nodes, c));
                }
                match &child.kind {
                    // A quantifier on a lookahead is ignored.
                    NodeKind::Lookaround(l) if l.direction == LookDirection::Ahead => {
                        proof {
                            lemma_lighter(self.ir, l.child, id);
                            lemma_weights_one(self.ir, l.child);
                            lemma_wsum_one(nodes, l.child);
                            assert(kids_sz(nodes, r.child.spec_index() as int) == csz(nodes, r.child.spec_index() as int, l.child));
                        }
                        return Ok(Item::Frame(Frame::Scan(one(l.child)?), After::Add));
                    }
                    NodeKind::ScanSubstring { child, .. } => {
                        proof {
                            lemma_lighter(self.ir, *child, id);
                            lemma_weights_one(self.ir, *child);
                            lemma_wsum_one(nodes, *child);
                            assert(kids_sz(nodes, r.child.spec_index() as int) == csz(nodes, r.child.spec_index() as int, *child));
                        }
                        return Ok(Item::Frame(Frame::Scan(one(*child)?), After::Add));
                    }
                    // The return list comes before the quantifier.
                    NodeKind::Recurse(rec) if rec.returns.is_some() => {
                        let it = self.single(r.child)?;
                        return Ok(it);
                    }
                    // Upstream wraps a quantified (*ACCEPT) in a group.
                    NodeKind::Verb(_) => {
                        self.count_branch()?;
                        Item::Len(0, 0, After::Add)
                    }
                    NodeKind::Repeat(_) => return Err(internal()),
                    // A sequence here is a group of one branch.
                    NodeKind::Concat(_) => Item::Frame(
                        Frame::Group(GroupFrame {
                            branches: Branches::Body(r.child),
                            next: 0,
                            max: 0,
                            min: u32::MAX,
                            cache: 0,
                            call: None,
                        }),
                        After::Add,
                    ),
                    _ => self.single(r.child)?,
                }
                .with_after(After::Repeat {
                    min: r.min,
                    max: r.max,
                })
            }
            _ => self.single(id)?,
        })
    }

    /// Looks at an item that is not a quantifier.
    fn single(&mut self, id: NodeId) -> (r: Result<Item, ParseError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).kept(old(self)),
            final(self).stack@ == old(self).stack@,
            r matches Ok(i) ==> (item_frame(i) matches Some(f) ==> frame_weight(final(self).ir, f) <= 2 * weight(final(self).ir, id) + 1),
            final(self).walked(old(self), r is Ok),
            final(self).found == old(self).found,
            final(self).measured == old(self).measured,
            r matches Ok(i) ==> (item_frame(i) matches Some(f) ==> fpot(final(self).ir, f) <= 3 * sz(final(self).ir.nodes@, id.spec_index() as int) + 1),
    {
        let ghost nodes = self.ir.nodes@;
        let node = self.node(id)?;
        proof {
            let k = id.spec_index() as int;
            assert(sz(nodes, k) == 1 + kids_sz(nodes, k));
        }
        // Upstream gives up on these before it looks the group up. A
        // backreference by name to a missing group has no groups.
        if let NodeKind::Backref(groups) = &node.kind {
            if self.unset_backref || (self.dupcap && !groups.is_empty()) {
                return Err(self.fail(codes::ERROR_LOOKBEHIND_NOT_FIXED_LENGTH));
            }
        }
        if let Ok(i) = self.bad_refs.binary_search_by_key(&id, |&(r, _): &(NodeId, ParseError)| r) {
            return Err(self.bad_refs.get(i).map_or_else(internal, |&(_, e): &(NodeId, ParseError)| e));
        }
        proof {
            let k = id.spec_index() as int;
            assert(super::children_below(&self.ir.nodes@[k].kind, k));
        }
        Ok(match &node.kind {
            NodeKind::Empty
            | NodeKind::Assertion(_)
            | NodeKind::ResetMatchStart
            | NodeKind::Callout(_) => Item::Len(0, 0, After::Add),
            NodeKind::Verb(v) => match v.kind {
                VerbKind::Accept | VerbKind::Fail => Item::End,
                _ => Item::Len(0, 0, After::Add),
            },
            NodeKind::Class(_) if self.empty_classes.binary_search(&id).is_ok() => {
                return Err(self.fail(codes::ERROR_LOOKBEHIND_NOT_FIXED_LENGTH));
            }
            NodeKind::Literal(_)
            | NodeKind::CaselessLiteral(_)
            | NodeKind::Class(_)
            | NodeKind::Property(_)
            | NodeKind::AnyChar
            | NodeKind::AnyNotNewline => Item::Len(1, 1, After::Add),
            NodeKind::AnyCodeUnit => {
                // One unit is one character in UTF-32, so upstream allows
                // `\C` there (and outside UTF mode).
                if self.utf && self.width != Width::W32 {
                    return Err(self.fail(codes::ERROR_LOOKBEHIND_INVALID_BACKSLASH_C));
                }
                Item::Len(1, 1, After::Add)
            }
            NodeKind::AnyNewline => Item::Len(2, 1, After::Add),
            NodeKind::ExtendedGrapheme => return Err(self.fail(codes::ERROR_LOOKBEHIND_NOT_FIXED_LENGTH)),
            NodeKind::Lookaround(l) => match l.direction {
                LookDirection::Ahead => {
                    proof {
                        lemma_lighter(self.ir, l.child, id);
                        lemma_weights_one(self.ir, l.child);
                        lemma_wsum_one(nodes, l.child);
                        assert(kids_sz(nodes, id.spec_index() as int) == csz(nodes, id.spec_index() as int, l.child));
                    }
                    Item::Frame(Frame::Scan(one(l.child)?), After::Add)
                },
                LookDirection::Behind => {
                    proof {
                        assert(kids_sz(nodes, id.spec_index() as int) == csz(nodes, id.spec_index() as int, l.child));
                    }
                    Item::Frame(self.look_frame(id)?, After::Add)
                },
            },
            NodeKind::ScanSubstring { child, .. } => {
                proof {
                    lemma_lighter(self.ir, *child, id);
                    lemma_weights_one(self.ir, *child);
                    lemma_wsum_one(nodes, *child);
                    assert(kids_sz(nodes, id.spec_index() as int) == csz(nodes, id.spec_index() as int, *child));
                }
                Item::Frame(Frame::Scan(one(*child)?), After::Add)
            }
            NodeKind::Group(child)
            | NodeKind::Atomic(child)
            | NodeKind::ScriptRun { child, .. } => self.inline_group(0, Branches::Body(*child)),
            NodeKind::Capture { group, child } => self.inline_group(*group, Branches::Body(*child)),
            NodeKind::Conditional(c) => match c.cond {
                Condition::Define => Item::Len(0, 0, After::Add),
                _ => self.inline_group(0, Branches::Cond(id)),
            },
            NodeKind::Concat(_) => self.inline_group(0, Branches::Body(id)),
            NodeKind::Alternation(_) | NodeKind::Repeat(_) => return Err(internal()),
            NodeKind::Backref(groups) => {
                let only = if groups.len() == 1 && !self.unset_backref && !self.dupcap {
                    groups.first()
                } else {
                    None
                };
                let Some(&group) = only else {
                    return Err(self.fail(codes::ERROR_LOOKBEHIND_NOT_FIXED_LENGTH));
                };
                self.call(group, id)?
            },
            NodeKind::Recurse(r) => {
                if r.group == 0 {
                    return Err(self.fail(codes::ERROR_LOOKBEHIND_NOT_FIXED_LENGTH));
                }
                let item = self.call(r.group, id)?;
                if r.returns.is_some() {
                    item.with_after(After::Returns)
                } else {
                    item
                }
            }
        })
    }

    /// A group written inline: its cached length or a frame to measure it.
    fn inline_group(&mut self, group: u32, branches: Branches) -> (r: Item)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).kept(old(self)),
            final(self).stack@ == old(self).stack@,
            item_frame(r) matches Some(f) ==> f is Group,
            final(self).work == old(self).work,
            final(self).found == old(self).found,
            final(self).measured == old(self).measured,
    {
        let cache = if self.dupcap { 0 } else { group };
        if let Some((max, min)) = self.cached(cache) {
            return Item::Len(max, min, After::Add);
        }
        Item::Frame(
            Frame::Group(GroupFrame {
                branches,
                next: 0,
                max: 0,
                min: u32::MAX,
                cache,
                call: None,
            }),
            After::Add,
        )
    }

    /// A backreference or subroutine call `id` to `group`.
    fn call(&mut self, group: u32, id: NodeId) -> (r: Result<Item, ParseError>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).kept(old(self)),
            final(self).stack@ == old(self).stack@,
            r matches Ok(i) ==> (item_frame(i) matches Some(f) ==> f is Group),
            final(self).walked(old(self), r is Ok),
            final(self).found == old(self).found,
            final(self).measured == old(self).measured,
    {
        let index = usize::try_from(group).map_err(|_| internal())?;
        let target = self
            .first_capture
            .get(index)
            .copied()
            .flatten()
            .ok_or_else(internal)?;
        let target_node = self.node(target)?;
        let child = match &target_node.kind {
            NodeKind::Capture { child, .. } => *child,
            _ => return Err(internal()),
        };
        let at = self.node(id)?.span.start;
        // Recursion: the reference is inside the group it refers to.
        if target_node.span.start < at && at < target_node.span.end {
            return Err(self.fail(codes::ERROR_LOOKBEHIND_NOT_FIXED_LENGTH));
        }
        // Mutual recursion: the group is already being measured.
        if self.on_chain.get(index).copied().unwrap_or(false) {
            return Err(self.fail(codes::ERROR_LOOKBEHIND_NOT_FIXED_LENGTH));
        }
        let cache = if self.dupcap { 0 } else { group };
        if let Some((max, min)) = self.cached(cache) {
            return Ok(Item::Len(max, min, After::Add));
        }
        Ok(Item::Frame(
            Frame::Group(GroupFrame {
                branches: Branches::Body(child),
                next: 0,
                max: 0,
                min: u32::MAX,
                cache,
                call: Some(group),
            }),
            After::Add,
        ))
    }
}

impl Item {
    fn with_after(self, after: After) -> (r: Item)
        ensures
            item_frame(r) == item_frame(self),
    {
        match self {
            Item::Len(max, min, _) => Item::Len(max, min, after),
            Item::Frame(frame, _) => Item::Frame(frame, after),
            Item::End => Item::End,
        }
    }
}

} // verus!
