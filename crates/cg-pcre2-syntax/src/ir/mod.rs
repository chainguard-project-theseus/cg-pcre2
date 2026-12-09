//! The intermediate representation of a pattern (design 4.1).
//!
//! The IR, not the backends, is the semantic contract: a backend implements
//! a node exactly or refuses the whole pattern. [`lower`] builds it from an
//! [`Ast`](crate::ast::Ast). This is a shared contract: later work only adds
//! variants or fields.
//!
//! What lowering resolves:
//!
//! - Group numbers (`(?|` included) and names, into [`Ir::captures`] and the
//!   upstream-ordered [`NameTable`]. Every reference names the group
//!   numbers it means: a backreference to a duplicated name holds them all.
//! - Mode-dependent meanings: `.` with or without `PCRE2_DOTALL`, `^` and
//!   `$` under the multiline options, quantifier greed under
//!   `PCRE2_UNGREEDY`, and `\d`-style types and classes as code-point sets.
//! - Pattern-level facts: newline and `\R` conventions, `(*LIMIT_*)`
//!   values, and the flags upstream keeps in the compiled pattern.
//!
//! Like the AST, nodes live in one arena, [`Ir::nodes`], and refer to their
//! children by [`NodeId`]. Children always have smaller indices than their
//! parent and the root is the last node, so a bottom-up pass is a loop over
//! the arena and nothing needs to recurse (design 6). Every node keeps its
//! pattern span and the option bits in force where it was written.

use crate::ast::{greed_text, verb_text};
use crate::render::{Work, push_bool, push_char, push_chars, push_close, push_dec, push_kid};
#[cfg(verus_keep_ghost)]
use crate::render::{kids_weight, lemma_push, stack_weight};
use alloc::{boxed::Box, string::String, vec::Vec};
use core::fmt;
use vstd::prelude::*;

pub use crate::ast::{CalloutKind, CharType, Greed, LookDirection, OptionBits, Span, VerbKind};
pub use cg_pcre2_unicode::Property;

pub(crate) mod case;
pub(crate) mod class;
pub mod forest;
pub(crate) mod lookbehind;
mod lower;
pub mod names;

pub use lower::{Found, LowerOptions, lower, lower_found, lower_with_tables};
pub use names::{Groups, NameEntry, NameTable};
// The verified range-list algebra, which the linear engine's classes share.
#[cfg(verus_keep_ghost)]
pub use class::normal;
#[doc(hidden)]
pub use class::resolve_sets;
pub use class::{complement, max_char_for, normalize};
// Its lemmas, which the linear engine's class proofs call.
#[cfg(verus_keep_ghost)]
pub use class::{lemma_covers_push, lemma_shift_bit};
// The counted forms, which PW10 threads.
pub use class::{complement_counted, normalize_counted};

verus! {

/// The index of a node in [`Ir::nodes`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, StructuralEq)]
pub struct NodeId(usize);

impl NodeId {
    /// The index this id names, for specifications.
    pub closed spec fn spec_index(self) -> nat {
        self.0 as nat
    }

    /// The id for index `i`, for specifications.
    pub closed spec fn spec_new(i: usize) -> NodeId {
        NodeId(i)
    }

    /// An id is its index.
    pub proof fn lemma_index(a: NodeId, i: usize)
        ensures
            NodeId::spec_new(i).spec_index() == i,
            a.spec_index() == i ==> a == NodeId::spec_new(i),
    {
    }

    /// An id's index fits a `usize`.
    pub proof fn lemma_index_max(a: NodeId)
        ensures
            a.spec_index() <= usize::MAX,
    {
    }

    /// Creates an id for index `index` of [`Ir::nodes`].
    pub const fn new(index: usize) -> (r: NodeId)
        ensures
            r.spec_index() == index,
            r == NodeId::spec_new(index),
    {
        NodeId(index)
    }

    /// The index of this node in [`Ir::nodes`].
    pub const fn index(self) -> (r: usize)
        ensures
            r == self.spec_index(),
    {
        self.0
    }

    /// An id is at least a byte, so a slice of ids, at most `isize::MAX`
    /// bytes, has at most `isize::MAX` of them.
    pub proof fn lemma_bytes()
        ensures
            vstd::layout::size_of::<NodeId>() >= 1,
    {
    }
}

// An id is its `usize`, so its size is the target's pointer width. rustc
// checks each directive when it compiles the crate for Verus.
#[cfg(target_pointer_width = "64")]
global layout NodeId is size == 8, align == 8;

#[cfg(target_pointer_width = "32")]
global layout NodeId is size == 4, align == 4;

/// A lowered pattern.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ir {
    /// The node arena. Children always have smaller indices than their
    /// parent, and the root is the last node.
    pub nodes: Vec<Node>,
    /// The top-level node: the whole pattern.
    pub root: NodeId,
    /// The pattern-level options: the caller's options plus those set by
    /// start-of-pattern items such as `(*UTF)` ([`crate::ast::Ast::options`]).
    pub options: OptionBits,
    /// The number of capturing groups (upstream's `bracount`): the highest
    /// group number.
    pub captures: u32,
    /// The named groups, in `PCRE2_INFO_NAMETABLE` order.
    pub names: NameTable,
    /// The newline convention (`PCRE2_NEWLINE_*`): the last `(*CR)`-style
    /// start item, else the compile context's.
    pub newline: u32,
    /// What `\R` matches (`PCRE2_BSR_*`): the last `(*BSR_...)` start item,
    /// else the compile context's.
    pub bsr: u32,
    /// The `(*LIMIT_*)` start items.
    pub limits: Limits,
    /// Facts about the whole pattern.
    pub facts: Facts,
    /// How upstream compiles some [`NodeKind::Class`] nodes, where the set
    /// alone does not say: sorted by node, at most one per node.
    pub class_shapes: Vec<(NodeId, ClassShape)>,
}

impl Ir {
    /// The node with id `id`, or `None` if `id` is not in this IR.
    pub fn get(&self, id: NodeId) -> (r: Option<&Node>)
        ensures
            r is Some <==> id.spec_index() < self.nodes@.len(),
            r matches Some(n) ==> *n == self.nodes@[id.spec_index() as int],
    {
        self.nodes.get(id.index())
    }

    /// The root node.
    pub fn root_node(&self) -> Option<&Node> {
        self.get(self.root)
    }
}

impl Ir {
    /// The class shapes are recorded in node order, at most one a node,
    /// as lowering records them.
    pub open spec fn shapes_sorted(&self) -> bool {
        forall|i: int, j: int|
            0 <= i < j < self.class_shapes@.len() ==> (#[trigger] self.class_shapes@[i]).0.spec_index()
                < (#[trigger] self.class_shapes@[j]).0.spec_index()
    }

    /// The shape recorded for class node `id`, if any: one of those
    /// recorded, and with the shapes in node order ([`Ir::shapes_sorted`])
    /// exactly `id`'s.
    // `len() == 0`, not `is_empty()`, which has no specification.
    #[allow(clippy::len_zero)]
    pub fn class_shape(&self, id: NodeId) -> (r: Option<ClassShape>)
        ensures
            self.class_shapes@.len() == 0 ==> r is None,
            r matches Some(s) ==> exists|k: int| 0 <= k < self.class_shapes@.len() && #[trigger] self.class_shapes@[k].1 == s
                && self.class_shapes@[k].0.spec_index() == id.spec_index(),
            self.shapes_sorted() && r is None ==> forall|k: int|
                0 <= k < self.class_shapes@.len() ==> (#[trigger] self.class_shapes@[k]).0.spec_index() != id.spec_index(),
    {
        let tracked mut st = crate::sort::Steps { n: 0 };
        self.class_shape_counted(id, Tracked(&mut st))
    }

    /// [`Ir::class_shape`], its rounds counted (PW7, #1168): at most 64,
    /// as each halves the range searched, which starts below `2^64`.
    // `len() == 0`, not `is_empty()`, which has no specification.
    #[allow(clippy::len_zero)]
    pub fn class_shape_counted(&self, id: NodeId, Tracked(st): Tracked<&mut crate::sort::Steps>) -> (r: Option<ClassShape>)
        ensures
            self.class_shapes@.len() == 0 ==> r is None,
            r matches Some(s) ==> exists|k: int| 0 <= k < self.class_shapes@.len() && #[trigger] self.class_shapes@[k].1 == s
                && self.class_shapes@[k].0.spec_index() == id.spec_index(),
            self.shapes_sorted() && r is None ==> forall|k: int|
                0 <= k < self.class_shapes@.len() ==> (#[trigger] self.class_shapes@[k]).0.spec_index() != id.spec_index(),
            final(st).n <= old(st).n + 64,
    {
        // None recorded, the common case, is none to search.
        let n = self.class_shapes.len();
        if n == 0 {
            return None;
        }
        // A binary search by node index.
        let key = id.index();
        let mut lo: usize = 0;
        let mut hi: usize = n;
        // The rounds so far: the range left, times `2^r`, is within `n`.
        let ghost mut r: nat = 0;
        proof {
            vstd::arithmetic::power2::lemma2_to64();
        }
        while lo < hi
            invariant
                lo <= hi <= n == self.class_shapes@.len(),
                key == id.spec_index(),
                self.shapes_sorted() ==> forall|k: int| 0 <= k < lo ==> (#[trigger] self.class_shapes@[k]).0.spec_index() < key,
                self.shapes_sorted() ==> forall|k: int| hi <= k < n ==> (#[trigger] self.class_shapes@[k]).0.spec_index() > key,
                r <= 64,
                (hi - lo) * vstd::arithmetic::power2::pow2(r) <= n,
                vstd::arithmetic::power2::pow2(64) == 0x1_0000_0000_0000_0000,
                st.n == old(st).n + r,
            decreases hi - lo,
        {
            proof {
                // A range left means `2^r <= n < 2^64`.
                let p = vstd::arithmetic::power2::pow2(r);
                assert(1 <= hi - lo);
                assert(p <= (hi - lo) * p) by (nonlinear_arith)
                    requires
                        1 <= hi - lo,
                        0 <= p;
                if r == 64 {
                    assert(false);
                }
                st.n = st.n + 1;
            }
            let ghost (lo0, hi0) = (lo as int, hi as int);
            let mid = lo + (hi - lo) / 2;
            let (m, s) = self.class_shapes[mid];
            let mi = m.index();
            if mi == key {
                return Some(s);
            }
            if mi < key {
                lo = mid + 1;
            } else {
                hi = mid;
            }
            proof {
                // The range left is at most half the range before.
                let p = vstd::arithmetic::power2::pow2(r);
                vstd::arithmetic::power2::lemma_pow2_unfold(r + 1);
                let w = (hi - lo) as int;
                assert(2 * w <= hi0 - lo0);
                assert(w * (2 * p) <= n) by (nonlinear_arith)
                    requires
                        2 * w <= hi0 - lo0,
                        (hi0 - lo0) * p <= n,
                        0 <= w,
                        0 <= p;
                r = r + 1;
            }
        }
        None
    }
}

impl NodeKind {
    /// Calls `f` on each child, in pattern order. `f` need accept only the
    /// node's children ([`is_child`]), so a closure may require what
    /// [`children_below`] gives them ([`lemma_child_below`]).
    pub fn for_each_child(&self, mut f: impl FnMut(NodeId))
        requires
            forall|id: NodeId| is_child(self, id) ==> f.requires((id,)),
    {
        match self {
            // One arm per variant, each call after the `is_child` it is
            // allowed by (the `requires` is not triggered by the call).
            NodeKind::Concat(items) => {
                assert forall|id: NodeId|
                    (exists|i: int| 0 <= i < items@.len() && #[trigger] items@[i] == id)
                    implies f.requires((id,)) by {
                    assert(is_child(self, id));
                }
                for_each_item(items, f)
            },
            NodeKind::Alternation(items) => {
                assert forall|id: NodeId|
                    (exists|i: int| 0 <= i < items@.len() && #[trigger] items@[i] == id)
                    implies f.requires((id,)) by {
                    assert(is_child(self, id));
                }
                for_each_item(items, f)
            },
            NodeKind::Group(child) => {
                assert(is_child(self, *child));
                f(*child)
            },
            NodeKind::Atomic(child) => {
                assert(is_child(self, *child));
                f(*child)
            },
            NodeKind::Capture { child, .. } => {
                assert(is_child(self, *child));
                f(*child)
            },
            NodeKind::ScanSubstring { child, .. } => {
                assert(is_child(self, *child));
                f(*child)
            },
            NodeKind::ScriptRun { child, .. } => {
                assert(is_child(self, *child));
                f(*child)
            },
            NodeKind::Lookaround(l) => {
                assert(is_child(self, l.child));
                f(l.child)
            },
            NodeKind::Repeat(r) => {
                assert(is_child(self, r.child));
                f(r.child)
            },
            NodeKind::Conditional(c) => {
                if let Condition::Assertion { callout, assertion } = &c.cond {
                    if let Some(id) = callout {
                        assert(is_child(self, *id));
                        f(*id);
                    }
                    assert(is_child(self, *assertion));
                    f(*assertion);
                }
                assert(is_child(self, c.yes));
                f(c.yes);
                if let Some(no) = c.no {
                    assert(is_child(self, no));
                    f(no);
                }
            }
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
            | NodeKind::Callout(_) => {}
        }

    }
}

impl Ir {
    /// The arena is well formed: every child a node names has a smaller
    /// index than the node, and the root is the last node, as
    /// [`Ir::nodes`] says. Lowering builds the arena this way; the
    /// analyses that walk it require it (verus/SEAMS.md, "IR
    /// well-formedness").
    pub open spec fn wf(&self) -> bool {
        &&& self.nodes@.len() > 0
        &&& self.root.spec_index() == self.nodes@.len() - 1
        &&& forall|k: int|
            #![trigger self.nodes@[k]]
            0 <= k < self.nodes@.len() ==> children_below(&self.nodes@[k].kind, k)
    }
}

/// Calls `f` on each of `items`, in order.
fn for_each_item(items: &[NodeId], mut f: impl FnMut(NodeId))
    requires
        forall|id: NodeId|
            (exists|i: int| 0 <= i < items@.len() && #[trigger] items@[i] == id) ==> f.requires((id,)),
{
    let mut k: usize = 0;
    while k < items.len()
        invariant
            forall|id: NodeId|
                (exists|i: int| 0 <= i < items@.len() && #[trigger] items@[i] == id) ==> f.requires((id,)),
        decreases items@.len() - k,
    {
        assert(items@[k as int] == items@[k as int]);
        f(items[k]);
        k += 1;
    }
}

/// `id` is one of the children `kind` names, as
/// [`NodeKind::for_each_child`] visits them.
pub open spec fn is_child(kind: &NodeKind, id: NodeId) -> bool {
    match kind {
        NodeKind::Concat(items) => exists|i: int| 0 <= i < items@.len() && #[trigger] items@[i] == id,
        NodeKind::Alternation(items) => exists|i: int|
            0 <= i < items@.len() && #[trigger] items@[i] == id,
        NodeKind::Group(child) => *child == id,
        NodeKind::Atomic(child) => *child == id,
        NodeKind::Capture { child, .. } => *child == id,
        NodeKind::ScanSubstring { child, .. } => *child == id,
        NodeKind::ScriptRun { child, .. } => *child == id,
        NodeKind::Lookaround(l) => l.child == id,
        NodeKind::Repeat(r) => r.child == id,
        NodeKind::Conditional(c) => {
            ||| c.yes == id
            ||| c.no == Some(id)
            ||| (c.cond matches Condition::Assertion { callout, assertion } && (assertion == id
                || callout == Some(id)))
        },
        _ => false,
    }
}

/// A child of a node whose children are below `k` is below `k`.
pub proof fn lemma_child_below(kind: &NodeKind, k: int, id: NodeId)
    requires
        children_below(kind, k),
        is_child(kind, id),
    ensures
        id.spec_index() < k,
{
}

/// Every child `kind` names has an index below `k`.
pub open spec fn children_below(kind: &NodeKind, k: int) -> bool {
    match kind {
        NodeKind::Concat(items) => forall|i: int|
            0 <= i < items@.len() ==> (#[trigger] items@[i]).spec_index() < k,
        NodeKind::Alternation(items) => forall|i: int|
            0 <= i < items@.len() ==> (#[trigger] items@[i]).spec_index() < k,
        NodeKind::Group(child) => child.spec_index() < k,
        NodeKind::Atomic(child) => child.spec_index() < k,
        NodeKind::Capture { child, .. } => child.spec_index() < k,
        NodeKind::ScanSubstring { child, .. } => child.spec_index() < k,
        NodeKind::ScriptRun { child, .. } => child.spec_index() < k,
        NodeKind::Lookaround(l) => l.child.spec_index() < k,
        NodeKind::Repeat(r) => r.child.spec_index() < k,
        NodeKind::Conditional(c) => {
            &&& c.yes.spec_index() < k
            &&& (c.no matches Some(n) ==> n.spec_index() < k)
            &&& (c.cond matches Condition::Assertion { callout, assertion } ==> {
                &&& assertion.spec_index() < k
                &&& (callout matches Some(id) ==> id.spec_index() < k)
            })
        },
        _ => true,
    }
}

/// The children `kind` names, one entry per link, in the order PW5's
/// unfolded sizes add them: a list's items, a single child, or a
/// conditional group's "yes" branch, its "no" branch, its assertion and
/// its callout.
pub open spec fn kids(kind: &NodeKind) -> Seq<NodeId> {
    match kind {
        NodeKind::Concat(items) => items@,
        NodeKind::Alternation(items) => items@,
        NodeKind::Group(child) => seq![*child],
        NodeKind::Atomic(child) => seq![*child],
        NodeKind::Capture { child, .. } => seq![*child],
        NodeKind::ScanSubstring { child, .. } => seq![*child],
        NodeKind::ScriptRun { child, .. } => seq![*child],
        NodeKind::Lookaround(l) => seq![l.child],
        NodeKind::Repeat(r) => seq![r.child],
        NodeKind::Conditional(c) => seq![c.yes] + match c.no {
            Some(n) => seq![n],
            None => Seq::empty(),
        } + match c.cond {
            Condition::Assertion { callout, assertion } => seq![assertion] + match callout {
                Some(id) => seq![id],
                None => Seq::empty(),
            },
            _ => Seq::empty(),
        },
        _ => Seq::empty(),
    }
}

/// No node of `nodes` is named twice as a child, by two nodes or twice by
/// one: every node has at most one parent, so the arena is a forest and a
/// node's unfolded size is its subtree's nodes and links (PW5, "the bound
/// in the pattern's length").
pub open spec fn tree(nodes: Seq<Node>) -> bool {
    forall|k1: int, j1: int, k2: int, j2: int|
        #![trigger kids(&nodes[k1].kind)[j1], kids(&nodes[k2].kind)[j2]]
        0 <= k1 < nodes.len() && 0 <= k2 < nodes.len() && 0 <= j1 < kids(&nodes[k1].kind).len() && 0 <= j2 < kids(
            &nodes[k2].kind,
        ).len() && kids(&nodes[k1].kind)[j1].spec_index() == kids(&nodes[k2].kind)[j2].spec_index() ==> k1 == k2 && j1
            == j2
}

/// Two arenas whose nodes name the same children are both forests or
/// neither.
pub proof fn lemma_tree_kids(a: Seq<Node>, b: Seq<Node>)
    requires
        tree(a),
        a.len() == b.len(),
        forall|k: int| 0 <= k < b.len() ==> #[trigger] kids(&b[k].kind) == kids(&a[k].kind),
    ensures
        tree(b),
{
    assert forall|k1: int, j1: int, k2: int, j2: int|
        #![trigger kids(&b[k1].kind)[j1], kids(&b[k2].kind)[j2]]
        0 <= k1 < b.len() && 0 <= k2 < b.len() && 0 <= j1 < kids(&b[k1].kind).len() && 0 <= j2 < kids(&b[k2].kind).len()
            && kids(&b[k1].kind)[j1].spec_index() == kids(&b[k2].kind)[j2].spec_index() implies k1 == k2
        && j1 == j2 by {
        assert(kids(&b[k1].kind) == kids(&a[k1].kind));
        assert(kids(&b[k2].kind) == kids(&a[k2].kind));
        assert(kids(&a[k1].kind)[j1] == kids(&b[k1].kind)[j1]);
        assert(kids(&a[k2].kind)[j2] == kids(&b[k2].kind)[j2]);
    }
}

/// No node of `nodes` names index `c` as a child.
pub open spec fn free(nodes: Seq<Node>, c: int) -> bool {
    forall|k: int, j: int|
        #![trigger kids(&nodes[k].kind)[j]]
        0 <= k < nodes.len() && 0 <= j < kids(&nodes[k].kind).len() ==> kids(&nodes[k].kind)[j].spec_index() != c
}

/// Every child `kind` names, as [`kids`] lists them, is below `k`.
pub proof fn lemma_kids_below(kind: &NodeKind, k: int)
    requires
        children_below(kind, k),
    ensures
        forall|j: int| 0 <= j < kids(kind).len() ==> (#[trigger] kids(kind)[j]).spec_index() < k,
{
    match kind {
        NodeKind::Conditional(c) => {
            let ks = kids(kind);
            assert forall|j: int| 0 <= j < ks.len() implies (#[trigger] ks[j]).spec_index() < k by {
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
                if j < 1 {
                    assert(ks[j] == c.yes);
                } else if j < 1 + b.len() {
                    assert(ks[j] == b[j - 1]);
                } else {
                    assert(ks[j] == d[j - 1 - b.len()]);
                    if let Condition::Assertion { callout, assertion } = c.cond {
                        if j - 1 - b.len() >= 1 {
                            assert(d[j - 1 - b.len()] == callout->Some_0);
                        }
                    }
                }
            }
        },
        _ => {},
    }
}

/// The arena's children come before their parents ([`Ir::wf`]'s arena
/// part).
pub open spec fn below_all(nodes: Seq<Node>) -> bool {
    forall|k: int| #![trigger nodes[k]] 0 <= k < nodes.len() ==> children_below(&nodes[k].kind, k)
}

/// `b` is `a` with nodes that name no children added.
pub open spec fn grow(a: Seq<Node>, b: Seq<Node>) -> bool {
    &&& b.len() >= a.len()
    &&& forall|k: int| 0 <= k < a.len() ==> #[trigger] b[k] == a[k]
    &&& forall|k: int| a.len() <= k < b.len() ==> kids(&(#[trigger] b[k]).kind).len() == 0
}

/// [`grow`] is transitive, and an arena grows from itself.
pub proof fn lemma_grow_trans(a: Seq<Node>, b: Seq<Node>, c: Seq<Node>)
    requires
        grow(a, b),
        grow(b, c),
    ensures
        grow(a, c),
{
    assert forall|k: int| a.len() <= k < c.len() implies kids(&(#[trigger] c[k]).kind).len() == 0 by {
        if k < b.len() {
            assert(c[k] == b[k]);
        }
    }
}

/// An arena grows from itself.
pub proof fn lemma_grow_refl(a: Seq<Node>)
    ensures
        grow(a, a),
{
}

/// An arena grows by a node that names no children.
pub proof fn lemma_grow_push(a: Seq<Node>, n: Node)
    requires
        kids(&n.kind).len() == 0,
    ensures
        grow(a, a.push(n)),
{
    assert forall|k: int| 0 <= k < a.len() implies #[trigger] a.push(n)[k] == a[k] by {}
    assert forall|k: int| a.len() <= k < a.push(n).len() implies kids(&(#[trigger] a.push(n)[k]).kind).len() == 0 by {
        assert(a.push(n)[k] == n);
    }
}

/// Adding nodes that name no children keeps a forest, every free node
/// free, and leaves the added ones free.
pub proof fn lemma_grow(a: Seq<Node>, b: Seq<Node>)
    requires
        grow(a, b),
        below_all(a),
    ensures
        tree(a) ==> tree(b),
        forall|c: int| free(a, c) ==> #[trigger] free(b, c),
        forall|c: int| c >= a.len() ==> #[trigger] free(b, c),
{
    assert forall|c: int| free(a, c) implies #[trigger] free(b, c) by {
        assert forall|k: int, j: int| 0 <= k < b.len() && 0 <= j < kids(&b[k].kind).len() implies #[trigger] kids(
            &b[k].kind,
        )[j].spec_index() != c by {
            if k < a.len() {
                assert(b[k] == a[k]);
            }
        }
    }
    assert forall|c: int| c >= a.len() implies #[trigger] free(b, c) by {
        assert forall|k: int, j: int| 0 <= k < b.len() && 0 <= j < kids(&b[k].kind).len() implies #[trigger] kids(
            &b[k].kind,
        )[j].spec_index() != c by {
            if k < a.len() {
                assert(b[k] == a[k]);
                assert(children_below(&a[k].kind, k));
                lemma_kids_below(&a[k].kind, k);
            }
        }
    }
    if tree(a) {
        assert forall|k1: int, j1: int, k2: int, j2: int|
            #![trigger kids(&b[k1].kind)[j1], kids(&b[k2].kind)[j2]]
            0 <= k1 < b.len() && 0 <= k2 < b.len() && 0 <= j1 < kids(&b[k1].kind).len() && 0 <= j2 < kids(
                &b[k2].kind,
            ).len() && kids(&b[k1].kind)[j1].spec_index() == kids(&b[k2].kind)[j2].spec_index() implies k1 == k2 && j1
            == j2 by {
            assert(k1 < a.len() && k2 < a.len());
            assert(b[k1] == a[k1] && b[k2] == a[k2]);
            assert(kids(&a[k1].kind)[j1] == kids(&b[k1].kind)[j1]);
            assert(kids(&a[k2].kind)[j2] == kids(&b[k2].kind)[j2]);
        }
    }
}

/// Adding node `n`, whose children are distinct, below it and free, keeps a
/// forest; its children are the only free nodes it takes, and it is free
/// itself.
pub proof fn lemma_tree_push(a: Seq<Node>, n: Node)
    requires
        tree(a),
        below_all(a),
        children_below(&n.kind, a.len() as int),
        forall|j1: int, j2: int|
            0 <= j1 < j2 < kids(&n.kind).len() ==> (#[trigger] kids(&n.kind)[j1]).spec_index() != (#[trigger] kids(
                &n.kind,
            )[j2]).spec_index(),
        forall|j: int| 0 <= j < kids(&n.kind).len() ==> free(a, (#[trigger] kids(&n.kind)[j]).spec_index() as int),
    ensures
        tree(a.push(n)),
        below_all(a.push(n)),
        forall|c: int|
            free(a, c) && (forall|j: int| 0 <= j < kids(&n.kind).len() ==> kids(&n.kind)[j].spec_index() != c)
                ==> #[trigger] free(a.push(n), c),
        free(a.push(n), a.len() as int),
{
    let b = a.push(n);
    let m = a.len() as int;
    let kn = kids(&n.kind);
    lemma_kids_below(&n.kind, m);
    assert(b[m] == n);
    assert forall|k: int| #![trigger b[k]] 0 <= k < b.len() implies children_below(&b[k].kind, k) by {
        if k < m {
            assert(b[k] == a[k]);
        }
    }
    assert forall|k1: int, j1: int, k2: int, j2: int|
        #![trigger kids(&b[k1].kind)[j1], kids(&b[k2].kind)[j2]]
        0 <= k1 < b.len() && 0 <= k2 < b.len() && 0 <= j1 < kids(&b[k1].kind).len() && 0 <= j2 < kids(&b[k2].kind).len()
            && kids(&b[k1].kind)[j1].spec_index() == kids(&b[k2].kind)[j2].spec_index() implies k1 == k2 && j1 == j2 by {
        if k1 < m {
            assert(b[k1] == a[k1]);
            assert(kids(&a[k1].kind)[j1] == kids(&b[k1].kind)[j1]);
        }
        if k2 < m {
            assert(b[k2] == a[k2]);
            assert(kids(&a[k2].kind)[j2] == kids(&b[k2].kind)[j2]);
        }
        if k1 == m && k2 < m {
            assert(free(a, kn[j1].spec_index() as int));
        }
        if k2 == m && k1 < m {
            assert(free(a, kn[j2].spec_index() as int));
        }
        if k1 == m && k2 == m && j1 != j2 {
            if j1 < j2 {
                assert(kn[j1].spec_index() != kn[j2].spec_index());
            } else {
                assert(kn[j2].spec_index() != kn[j1].spec_index());
            }
        }
    }
    assert forall|c: int|
        free(a, c) && (forall|j: int| 0 <= j < kn.len() ==> kn[j].spec_index() != c) implies #[trigger] free(b, c) by {
        assert forall|k: int, j: int| 0 <= k < b.len() && 0 <= j < kids(&b[k].kind).len() implies #[trigger] kids(
            &b[k].kind,
        )[j].spec_index() != c by {
            if k < m {
                assert(b[k] == a[k]);
            }
        }
    }
    assert forall|k: int, j: int| 0 <= k < b.len() && 0 <= j < kids(&b[k].kind).len() implies #[trigger] kids(
        &b[k].kind,
    )[j].spec_index() != m by {
        if k < m {
            assert(b[k] == a[k]);
            assert(children_below(&a[k].kind, k));
            lemma_kids_below(&a[k].kind, k);
        } else {
            assert(kids(&b[k].kind)[j] == kn[j]);
        }
    }
}

/// Replacing node `c`'s two children `[x, l]` with `[l]` (a repeat of `l`)
/// keeps a forest, frees `x`, and frees nothing else that was taken.
pub proof fn lemma_tree_drop_first(a: Seq<Node>, c: int, n: Node)
    requires
        tree(a),
        0 <= c < a.len(),
        kids(&a[c].kind).len() == 2,
        kids(&n.kind) == seq![kids(&a[c].kind)[1]],
    ensures
        tree(a.update(c, n)),
        free(a.update(c, n), kids(&a[c].kind)[0].spec_index() as int),
        forall|x: int| free(a, x) ==> #[trigger] free(a.update(c, n), x),
{
    let b = a.update(c, n);
    let ka = kids(&a[c].kind);
    assert(b[c] == n);
    assert(kids(&b[c].kind)[0] == ka[1]);
    assert forall|k1: int, j1: int, k2: int, j2: int|
        #![trigger kids(&b[k1].kind)[j1], kids(&b[k2].kind)[j2]]
        0 <= k1 < b.len() && 0 <= k2 < b.len() && 0 <= j1 < kids(&b[k1].kind).len() && 0 <= j2 < kids(&b[k2].kind).len()
            && kids(&b[k1].kind)[j1].spec_index() == kids(&b[k2].kind)[j2].spec_index() implies k1 == k2 && j1 == j2 by {
        let i1 = if k1 == c { 1 } else { j1 };
        let i2 = if k2 == c { 1 } else { j2 };
        if k1 != c {
            assert(b[k1] == a[k1]);
        }
        if k2 != c {
            assert(b[k2] == a[k2]);
        }
        assert(kids(&b[k1].kind)[j1] == kids(&a[k1].kind)[i1]);
        assert(kids(&b[k2].kind)[j2] == kids(&a[k2].kind)[i2]);
    }
    assert forall|k: int, j: int| 0 <= k < b.len() && 0 <= j < kids(&b[k].kind).len() implies #[trigger] kids(
        &b[k].kind,
    )[j].spec_index() != ka[0].spec_index() by {
        if k != c {
            assert(b[k] == a[k]);
            assert(kids(&a[k].kind)[j] == kids(&b[k].kind)[j]);
            assert(kids(&a[c].kind)[0] == ka[0]);
        } else {
            assert(kids(&b[k].kind)[j] == ka[1]);
            assert(kids(&a[c].kind)[1] == ka[1]);
            assert(kids(&a[c].kind)[0] == ka[0]);
        }
    }
    assert forall|x: int| free(a, x) implies #[trigger] free(b, x) by {
        assert forall|k: int, j: int| 0 <= k < b.len() && 0 <= j < kids(&b[k].kind).len() implies #[trigger] kids(
            &b[k].kind,
        )[j].spec_index() != x by {
            if k != c {
                assert(b[k] == a[k]);
            } else {
                assert(kids(&a[c].kind)[1] == ka[1]);
            }
        }
    }
}

/// The `(*LIMIT_HEAP=n)`, `(*LIMIT_MATCH=n)` and `(*LIMIT_DEPTH=n)` values
/// (the last of each kind wins, as upstream). A pattern limit can only lower
/// the match context's limit, never raise it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Limits {
    /// `(*LIMIT_HEAP=n)`, in kibibytes.
    pub heap: Option<u32>,
    /// `(*LIMIT_MATCH=n)`
    pub match_limit: Option<u32>,
    /// `(*LIMIT_DEPTH=n)` or `(*LIMIT_RECURSION=n)`
    pub depth: Option<u32>,
}

/// Facts about the whole pattern, most of them flags upstream keeps in the
/// compiled pattern (`re->flags`) and reports through `pcre2_pattern_info`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Facts {
    /// `(*NOTEMPTY)` (`PCRE2_NOTEMPTY_SET`).
    pub not_empty: bool,
    /// `(*NOTEMPTY_ATSTART)` (`PCRE2_NE_ATST_SET`).
    pub not_empty_at_start: bool,
    /// `(*NO_JIT)` (`PCRE2_NOJIT`).
    pub no_jit: bool,
    /// A start item set the newline convention (`PCRE2_NL_SET`).
    pub newline_set: bool,
    /// A start item set the `\R` convention (`PCRE2_BSR_SET`).
    pub bsr_set: bool,
    /// The highest group number a backreference, a group condition, a
    /// number in a scan-substring list or a recursion return list, or a
    /// duplicated name in a scan-substring list refers to
    /// (`PCRE2_INFO_BACKREFMAX`).
    pub max_backref: u32,
    /// The bits of upstream's `backref_map` (bit `n` for group `n < 32`,
    /// bit 0 for any higher one) that the duplicated names in
    /// scan-substring lists set: all the groups of each name that is not
    /// already covered by the items before it.
    pub scan_name_map: u32,
    /// Some name is used by more than one group.
    pub dupnames: bool,
    /// The pattern has a `(?|` group (`PCRE2_DUPCAPUSED`).
    pub has_branch_reset: bool,
    /// A literal carriage return or linefeed (`PCRE2_HASCRORLF`).
    pub has_cr_or_lf: bool,
    /// `\p`, `\P` or `\X` (`PCRE2_HASBKPORX`).
    pub has_property_or_grapheme: bool,
    /// `\C` (`PCRE2_HASBKC`).
    pub has_code_unit: bool,
    /// `(*ACCEPT)` (`PCRE2_HASACCEPT`).
    pub has_accept: bool,
    /// `(*THEN)` (`PCRE2_HASTHEN`).
    pub has_then: bool,
    /// `\K` (`PCRE2_HASBSK`).
    pub has_reset_match_start: bool,
    /// A recursion or subroutine call.
    pub has_recursion: bool,
    /// A lookbehind assertion.
    pub has_lookbehind: bool,
    /// An inline option setting, `(?J)` or `(?-J:...)` for example, has a
    /// `J`, whether or not it changes anything (`PCRE2_JCHANGED`).
    pub jchanged: bool,
}

impl Limits {
    /// No limit (`Limits::default()`).
    pub fn none() -> (r: Limits)
        ensures
            r.heap is None && r.match_limit is None && r.depth is None,
    {
        Limits { heap: None, match_limit: None, depth: None }
    }
}

impl Facts {
    /// No fact set (`Facts::default()`).
    pub fn none() -> (r: Facts)
        ensures
            !r.has_lookbehind,
            !r.has_cr_or_lf,
            r.max_backref == 0,
            !r.not_empty,
            !r.not_empty_at_start,
            !r.no_jit,
            !r.has_code_unit,
            !r.has_recursion,
            !r.has_then,
    {
        Facts {
            not_empty: false,
            not_empty_at_start: false,
            no_jit: false,
            newline_set: false,
            bsr_set: false,
            max_backref: 0,
            scan_name_map: 0,
            dupnames: false,
            has_branch_reset: false,
            has_cr_or_lf: false,
            has_property_or_grapheme: false,
            has_code_unit: false,
            has_accept: false,
            has_then: false,
            has_reset_match_start: false,
            has_recursion: false,
            has_lookbehind: false,
            jchanged: false,
        }
    }
}

/// One IR node.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Node {
    /// What the node is.
    pub kind: NodeKind,
    /// Where it is in the pattern, in code units. Nodes that lowering
    /// synthesizes (the expansion of `[[:<:]]`) keep the span they come
    /// from.
    pub span: Span,
    /// The options in force where the node was written.
    pub options: OptionBits,
}

/// The kinds of node. "Character" means a code point in UTF mode and a code
/// unit otherwise.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NodeKind {
    /// The empty string.
    Empty,
    /// One character, matched exactly.
    Literal(u32),
    /// One character matched caselessly.
    CaselessLiteral(CaselessChar),
    /// One character in a set: a class, or a type such as `\d`.
    Class(Box<ClassSet>),
    /// `\p{..}` or `\P{..}` outside a class.
    Property(PropItem),
    /// `.` under `PCRE2_DOTALL`: any character.
    AnyChar,
    /// `.` without `PCRE2_DOTALL`, or `\N`: any character that does not
    /// start a newline (per [`Ir::newline`]).
    AnyNotNewline,
    /// `\C`: one code unit, even in UTF mode.
    AnyCodeUnit,
    /// `\R`: a newline sequence (per [`Ir::bsr`]).
    AnyNewline,
    /// `\X`: an extended grapheme cluster.
    ExtendedGrapheme,
    /// A zero-width assertion that needs no lookaround.
    Assertion(Anchor),
    /// `\K`: reset the reported match start.
    ResetMatchStart,
    /// A sequence.
    Concat(Vec<NodeId>),
    /// Alternatives, tried in order.
    Alternation(Vec<NodeId>),
    /// A non-capturing group: `(?: )`, `(?flags: )`, `(?| )`, or `( )` under
    /// `PCRE2_NO_AUTO_CAPTURE`.
    Group(NodeId),
    /// A capturing group.
    Capture {
        /// The group number, 1..=[`Ir::captures`].
        group: u32,
        /// The body.
        child: NodeId,
    },
    /// An atomic group `(?> )`.
    Atomic(NodeId),
    /// A lookaround assertion (boxed to keep nodes small).
    Lookaround(Box<Lookaround>),
    /// `(*scan_substring:(grouplist) )`.
    ScanSubstring {
        /// The groups whose substrings are scanned (the first one set), in
        /// list order, each duplicated name expanded in name-table order.
        groups: Box<[u32]>,
        /// The body.
        child: NodeId,
    },
    /// `(*script_run: )` or `(*atomic_script_run: )`.
    ScriptRun {
        /// The atomic form.
        atomic: bool,
        /// The body.
        child: NodeId,
    },
    /// A conditional group (boxed to keep nodes small).
    Conditional(Box<Conditional>),
    /// A quantified item.
    Repeat(Repeat),
    /// A backreference: the first set group of these, in this order (one
    /// group unless the reference is to a duplicated name; then the groups
    /// are in name-table order).
    Backref(Box<[u32]>),
    /// A recursion or subroutine call (boxed to keep nodes small).
    Recurse(Box<Recurse>),
    /// A backtracking control verb.
    Verb(Verb),
    /// A callout (boxed to keep nodes small).
    Callout(Box<Callout>),
}

/// A character matched caselessly: `c` or any of `others`.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CaselessChar {
    /// The character as written.
    pub c: u32,
    /// The other characters that match it, sorted, never empty (a
    /// character with no other case is a [`NodeKind::Literal`]).
    pub others: Box<[u32]>,
}

/// A set of characters: code-point ranges plus Unicode property items.
///
/// A character is in the set when it is in one of `ranges` or has one of
/// `props`, inverted when `negated`. Lowering applies case folding, so the
/// set is the final one.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct ClassSet {
    /// Inclusive ranges, sorted, neither overlapping nor adjacent.
    pub ranges: Vec<(u32, u32)>,
    /// Property items.
    pub props: Vec<PropItem>,
    /// The set is the complement.
    pub negated: bool,
}

/// `c` is in the inclusive range `r`.
pub open spec fn in_range(r: (u32, u32), c: int) -> bool {
    r.0 <= c <= r.1
}

/// `c` is in one of the ranges of `s`: a range list stands for the set of
/// the characters it covers.
pub open spec fn covers(s: Seq<(u32, u32)>, c: int) -> bool {
    exists|i: int| 0 <= i < s.len() && #[trigger] in_range(s[i], c)
}

/// A normalized list's shape: every range non-empty, and each one starts
/// more than one character after the end of every earlier one (sorted,
/// disjoint and not adjacent), so a set has exactly one such list.
pub open spec fn wf(s: Seq<(u32, u32)>) -> bool {
    &&& forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).0 <= s[i].1
    &&& forall|i: int, j: int|
        0 <= i < j < s.len() ==> (#[trigger] s[i]).1 + 1 < (#[trigger] s[j]).0
}

/// A node's class set, if it has one, is normalized ([`wf`]).
pub open spec fn kind_sets_wf(kind: &NodeKind) -> bool {
    match kind {
        NodeKind::Class(set) => wf(set.ranges@),
        _ => true,
    }
}

/// Every class set in the arena is normalized: lowering builds each one
/// with `class::norm` (#2335), so the compiler copies sorted
/// ranges (`vm::verify::ranges_sorted`). `Ir::wf` does not state it.
pub open spec fn sets_wf(nodes: Seq<Node>) -> bool {
    forall|k: int| #![trigger nodes[k]] 0 <= k < nodes.len() ==> kind_sets_wf(&nodes[k].kind)
}


/// `c` is a member of the bitmap `words` (bit `c % 64` of word `c / 64`).
pub open spec fn bit(words: [u64; 4], c: int) -> bool {
    0 <= c < 256 && (words[(c / 64) as int] >> ((c % 64) as u64)) & 1u64 == 1u64
}

impl ClassSet {
    /// A set of the given ranges (in any order; they are normalized).
    /// [`ClassSet::from_ranges`], its normalize's rounds counted (PW6,
    /// #1168): at most `134` per range (`class::norm`).
    pub(crate) fn from_ranges_counted(ranges: Vec<(u32, u32)>, Tracked(st): Tracked<&mut crate::sort::Steps>) -> (set: ClassSet)
        ensures
            wf(set.ranges@),
            forall|c: int| #[trigger] covers(set.ranges@, c) == covers(ranges@, c),
            set.props@.len() == 0,
            !set.negated,
            final(st).n <= old(st).n + 134 * ranges@.len(),
    {
        let mut set = ClassSet {
            ranges,
            props: Vec::new(),
            negated: false,
        };
        class::norm(&mut set.ranges, u32::MAX, Tracked(st));
        set
    }

    pub fn from_ranges(ranges: Vec<(u32, u32)>) -> (set: ClassSet)
        ensures
            wf(set.ranges@),
            forall|c: int| #[trigger] covers(set.ranges@, c) == covers(ranges@, c),
            set.props@.len() == 0,
            !set.negated,
    {
        let mut set = ClassSet {
            ranges,
            props: Vec::new(),
            negated: false,
        };
        set.normalize();
        set
    }

    /// Sorts `ranges` and merges overlapping or adjacent ones. Reversed
    /// pairs are dropped.
    pub fn normalize(&mut self)
        ensures
            wf(final(self).ranges@),
            forall|c: int|
                #[trigger] covers(final(self).ranges@, c) == covers(old(self).ranges@, c),
            final(self).props@ == old(self).props@,
            final(self).negated == old(self).negated,
    {
        class::normalize(&mut self.ranges, u32::MAX);
    }

    /// [`ClassSet::contains`], in specifications: in a range or passing a
    /// property test, unless negated.
    pub open spec fn spec_contains(&self, c: u32) -> bool {
        (covers(self.ranges@, c as int) || props_hold(self.props@, c)) != self.negated
    }

    /// Whether character `c` is in the set.
    pub fn contains(&self, c: u32) -> (r: bool)
        ensures
            wf(self.ranges@) && self.props@.len() == 0 ==> r == (covers(
                self.ranges@,
                c as int,
            ) != self.negated),
            wf(self.ranges@) ==> r == self.spec_contains(c),
    {
        let in_ranges = ranges_contain(&self.ranges, c);
        let found = in_ranges || props_contain(&self.props, c);
        found != self.negated
    }

    /// [`ClassSet::contains`], its rounds counted (PW6, #1168): the
    /// search of the ranges and the scan of the property items, at most
    /// one step per range and per item.
    pub(crate) fn contains_counted(&self, c: u32, Tracked(st): Tracked<&mut crate::sort::Steps>) -> (r: bool)
        ensures
            wf(self.ranges@) ==> r == self.spec_contains(c),
            final(st).n <= old(st).n + self.ranges@.len() + self.props@.len(),
    {
        let in_ranges = ranges_contain_counted(&self.ranges, c, Tracked(st));
        let found = in_ranges || props_contain_counted(&self.props, c, Tracked(st));
        found != self.negated
    }

    /// The characters below 256 that are in the set, as a bitmap: bit
    /// `c % 64` of word `c / 64` is set when `c` is in it. This is
    /// [`ClassSet::contains`] for each of them, with the ranges read in one
    /// pass and the property items tested only on the characters the
    /// ranges leave out.
    pub fn bitmap_below_256(&self) -> (words: [u64; 4])
        ensures
            self.props@.len() == 0 ==> forall|c: int|
                0 <= c < 256 ==> #[trigger] bit(words, c) == (covers(self.ranges@, c)
                    != self.negated),
            forall|c: int| 0 <= c < 256 ==> #[trigger] bit(words, c) == self.spec_contains(c as u32),
    {
        let tracked mut st = crate::sort::Steps { n: 0 };
        self.bitmap_below_256_counted(Tracked(&mut st))
    }

    /// [`ClassSet::bitmap_below_256`], its rounds counted (PW10): at most
    /// [`bitmap_bound`] of its ranges and property items.
    pub fn bitmap_below_256_counted(&self, Tracked(st): Tracked<&mut crate::sort::Steps>) -> (words: [u64; 4])
        ensures
            self.props@.len() == 0 ==> forall|c: int|
                0 <= c < 256 ==> #[trigger] bit(words, c) == (covers(self.ranges@, c)
                    != self.negated),
            forall|c: int| 0 <= c < 256 ==> #[trigger] bit(words, c) == self.spec_contains(c as u32),
            final(st).n <= old(st).n + bitmap_bound(self.ranges@.len() as int, self.props@.len() as int),
    {
        let mut words = ranges_bitmap_counted(&self.ranges, Tracked(st));
        let ghost s1 = st.n;
        let ghost q: int = 1 + self.props@.len() as int;
        if !self.props.is_empty() {
            let mut k: usize = 0;
            let mut base: u32 = 0;
            while k < 4
                invariant
                    k <= 4,
                    base == k * 64,
                    forall|c: int|
                        0 <= c < 256 ==> #[trigger] bit(words, c) == (covers(self.ranges@, c) || (c < base
                            && props_hold(self.props@, c as u32))),
                    q == 1 + self.props@.len(),
                    st.n <= s1 + k * (1 + 64 * q),
                decreases 4 - k,
            {
                proof {
                    st.n = st.n + 1;
                }
                let mut bit: u32 = 0;
                while bit < 64
                    invariant
                        k < 4,
                        bit <= 64,
                        base == k * 64,
                        forall|c: int|
                            0 <= c < 256 ==> #[trigger] self::bit(words, c) == (covers(self.ranges@, c) || (c
                                < base + bit && props_hold(self.props@, c as u32))),
                        q == 1 + self.props@.len(),
                        st.n <= s1 + k * (1 + 64 * q) + 1 + bit * q,
                    decreases 64 - bit,
                {
                    let ghost before = words;
                    let ghost c0: int = base + bit;
                    let ghost s2 = st.n;
                    proof {
                        assert(c0 / 64 == k as int && c0 % 64 == bit as int);
                        st.n = st.n + 1;
                        assert((bit + 1) * q == bit * q + q) by (nonlinear_arith);
                    }
                    if words[k] & (1 << bit) == 0 && props_contain_counted(&self.props, base + bit, Tracked(st)) {
                        words[k] |= 1 << bit;
                        proof {
                            assert forall|c: int| 0 <= c < 256 implies #[trigger] self::bit(words, c) == (covers(
                                self.ranges@,
                                c,
                            ) || (c < base + bit + 1 && props_hold(self.props@, c as u32))) by {
                                if c / 64 == k as int {
                                    assert(words[k as int] == before[k as int] | (1u64 << (bit as u64)));
                                    lemma_or_bit(before[k as int], bit as u64, (c % 64) as u64);
                                    assert(c == k * 64 + c % 64);
                                    assert(c == c0 <==> c % 64 == bit as int);
                                    assert(self::bit(before, c) == (((before[k as int] >> ((c % 64) as u64)) & 1u64)
                                        == 1u64));
                                    assert(self::bit(words, c) == (((words[k as int] >> ((c % 64) as u64)) & 1u64)
                                        == 1u64));
                                    assert(props_hold(self.props@, c0 as u32));
                                    assert(self::bit(before, c) == (covers(self.ranges@, c) || (c < base + bit
                                        && props_hold(self.props@, c as u32))));
                                    if c == c0 {
                                        assert(self::bit(words, c));
                                    } else {
                                        assert(self::bit(words, c) == self::bit(before, c));
                                    }
                                } else {
                                    assert(words[(c / 64) as int] == before[(c / 64) as int]);
                                    assert(self::bit(words, c) == self::bit(before, c));
                                    assert(c != c0);
                                }
                            }
                        }
                    } else {
                        proof {
                            if (words[k as int] & (1u64 << (bit as u64))) != 0 {
                                lemma_and_bit(words[k as int], bit as u64);
                                assert(self::bit(words, c0));
                            }
                            assert forall|c: int| 0 <= c < 256 implies #[trigger] self::bit(words, c) == (covers(
                                self.ranges@,
                                c,
                            ) || (c < base + bit + 1 && props_hold(self.props@, c as u32))) by {
                                if c == c0 {
                                }
                            }
                        }
                    }
                    bit += 1;
                }
                proof {
                    assert((k + 1) * (1 + 64 * q) == k * (1 + 64 * q) + 1 + 64 * q) by (nonlinear_arith);
                }
                k += 1;
                base += 64;
            }
        }
        proof {
            assert(4 * (1 + 64 * q) == 260 + 256 * self.props@.len());
            assert forall|c: int| 0 <= c < 256 implies #[trigger] bit(words, c) == (covers(self.ranges@, c)
                || props_hold(self.props@, c as u32)) by {
                if self.props@.len() == 0 {
                    assert(!props_hold(self.props@, c as u32));
                }
            }
        }
        if self.negated {
            let ghost before = words;
            words[0] = !words[0];
            words[1] = !words[1];
            words[2] = !words[2];
            words[3] = !words[3];
            proof {
                assert forall|c: int| 0 <= c < 256 implies #[trigger] bit(words, c) == !bit(
                    before,
                    c,
                ) by {
                    let w = before[c / 64];
                    let s = (c % 64) as u64;
                    assert(s < 64 ==> ((!w >> s) & 1u64 == 1u64) == !((w >> s) & 1u64 == 1u64))
                        by (bit_vector);
                }
            }
        }
        words
    }
}

/// Setting bit `b` of `w` sets that bit and leaves the others.
proof fn lemma_or_bit(w: u64, b: u64, s: u64)
    requires
        b < 64,
        s < 64,
    ensures
        (((w | (1u64 << b)) >> s) & 1u64 == 1u64) == (((w >> s) & 1u64 == 1u64) || s == b),
{
    assert((((w | (1u64 << b)) >> s) & 1u64 == 1u64) == (((w >> s) & 1u64 == 1u64) || s == b)) by (bit_vector)
        requires
            b < 64,
            s < 64,
    ;
}

/// Bit `b` of `w` is set when `w & (1 << b)` is not zero.
proof fn lemma_and_bit(w: u64, b: u64)
    requires
        b < 64,
        w & (1u64 << b) != 0,
    ensures
        (w >> b) & 1u64 == 1u64,
{
    assert((w >> b) & 1u64 == 1u64) by (bit_vector)
        requires
            b < 64,
            w & (1u64 << b) != 0,
    ;
}

/// Some item of `props` passes for `c`, in specifications.
pub open spec fn props_hold(props: Seq<PropItem>, c: u32) -> bool {
    exists|j: int| 0 <= j < props.len() && (#[trigger] props[j]).spec_holds(c)
}

/// PW10: the most steps [`ClassSet::bitmap_below_256_counted`] takes for
/// `r` ranges and `p` property items: five per range
/// ([`ranges_bitmap_counted`]), and with property items, its four words,
/// their 256 characters and each character's scan of the items.
pub open spec fn bitmap_bound(r: int, p: int) -> int {
    5 * r + 260 + 256 * p
}

/// Some item of `props` passes for `c`.
pub(crate) fn props_contain(props: &[PropItem], c: u32) -> (r: bool)
    ensures
        props@.len() == 0 ==> !r,
        r == props_hold(props@, c),
{
    let tracked mut st = crate::sort::Steps { n: 0 };
    props_contain_counted(props, c, Tracked(&mut st))
}

/// [`props_contain`], its rounds counted (PW10): one step per item
/// looked at, each a [`PropItem::contains`] (a lookup in the Unicode
/// tables, counted as one step).
pub(crate) fn props_contain_counted(props: &[PropItem], c: u32, Tracked(st): Tracked<&mut crate::sort::Steps>) -> (r: bool)
    ensures
        props@.len() == 0 ==> !r,
        r == props_hold(props@, c),
        final(st).n <= old(st).n + props@.len(),
{
    let mut i: usize = 0;
    while i < props.len()
        invariant
            i <= props@.len(),
            forall|j: int| 0 <= j < i ==> !(#[trigger] props@[j]).spec_holds(c),
            st.n <= old(st).n + i,
        decreases props@.len() - i,
    {
        proof {
            st.n = st.n + 1;
        }
        if props[i].contains(c) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether `c` is in one of `ranges` (sorted, disjoint): the standard
/// library's `binary_search_by` (its search, step for step), comparing
/// each range with `c`.
fn ranges_contain(ranges: &[(u32, u32)], c: u32) -> (r: bool)
    ensures
        wf(ranges@) ==> r == covers(ranges@, c as int),
{
    let tracked mut st = crate::sort::Steps { n: 0 };
    ranges_contain_counted(ranges, c, Tracked(&mut st))
}

/// [`ranges_contain`], its rounds counted (PW6, #1168): one per round of
/// the search, fewer than its length, as each round takes at least one
/// range off.
fn ranges_contain_counted(ranges: &[(u32, u32)], c: u32, Tracked(st): Tracked<&mut crate::sort::Steps>) -> (r: bool)
    ensures
        wf(ranges@) ==> r == covers(ranges@, c as int),
        final(st).n <= old(st).n + ranges@.len(),
{
    let mut size = ranges.len();
    if size == 0 {
        return false;
    }
    let mut base: usize = 0;
    // The range that holds `c`, if any, is at `base..base + size`.
    while size > 1
        invariant
            0 < size,
            ranges@.len() <= usize::MAX,
            base + size <= ranges@.len(),
            wf(ranges@) && covers(ranges@, c as int) ==> exists|k: int|
                base <= k < base + size && #[trigger] in_range(ranges@[k], c as int),
            st.n + size <= old(st).n + ranges@.len(),
        decreases size,
    {
        proof {
            st.n = st.n + 1;
        }
        let half = size / 2;
        let mid = base + half;
        let Some(&(lo, hi)) = ranges.get(mid) else {
            return false;
        };
        proof {
            if wf(ranges@) && covers(ranges@, c as int) {
                let k = choose|k: int| base <= k < base + size && #[trigger] in_range(ranges@[k], c as int);
                if k < mid {
                    assert(ranges@[k].1 + 1 < ranges@[mid as int].0);
                }
                if k > mid {
                    assert(ranges@[mid as int].1 + 1 < ranges@[k].0);
                }
            }
        }
        // Greater: the range starts after `c`.
        base = if lo > c && hi >= c { base } else { mid };
        size -= half;
    }
    let Some(&(lo, hi)) = ranges.get(base) else {
        return false;
    };
    proof {
        if in_range(ranges@[base as int], c as int) {
            assert(covers(ranges@, c as int));
        }
    }
    hi >= c && lo <= c
}

/// The characters of `ranges` (in any order) below 256, as a bitmap in
/// [`ClassSet::bitmap_below_256`]'s layout.
// No caller since PW6 (#1168), which calls `ranges_bitmap_counted`; kept,
// verified, because IR1's statement 2 is its contract.
#[allow(dead_code)]
pub(crate) fn ranges_bitmap(ranges: &[(u32, u32)]) -> (words: [u64; 4])
    ensures
        forall|c: int| 0 <= c < 256 ==> #[trigger] bit(words, c) == covers(ranges@, c),
{
    let tracked mut st = crate::sort::Steps { n: 0 };
    ranges_bitmap_counted(ranges, Tracked(&mut st))
}

/// [`ranges_bitmap`], its rounds counted (PW10): one step per range and
/// one per word for each, five per range.
pub(crate) fn ranges_bitmap_counted(ranges: &[(u32, u32)], Tracked(st): Tracked<&mut crate::sort::Steps>) -> (words: [u64; 4])
    ensures
        forall|c: int| 0 <= c < 256 ==> #[trigger] bit(words, c) == covers(ranges@, c),
        final(st).n <= old(st).n + 5 * ranges@.len(),
{
    let mut words = [0u64; 4];
    let mut i: usize = 0;
    proof {
        assert(forall|x: u64| #[trigger] ((0u64 >> x) & 1u64) == 0u64) by (bit_vector);
        assert forall|c: int| 0 <= c < 256 implies !#[trigger] bit(words, c) by {
            assert(((0u64 >> ((c % 64) as u64)) & 1u64) == 0u64);
        }
    }
    while i < ranges.len()
        invariant
            i <= ranges@.len(),
            forall|c: int|
                0 <= c < 256 ==> #[trigger] bit(words, c) == covers(
                    ranges@.take(i as int),
                    c,
                ),
            st.n <= old(st).n + 5 * i,
        decreases ranges@.len() - i,
    {
        proof {
            st.n = st.n + 1;
        }
        let (lo, hi) = ranges[i];
        let ghost before = words;
        let mut k: usize = 0;
        let mut base: u32 = 0;
        while k < 4
            invariant
                k <= 4,
                base == k * 64,
                forall|c: int|
                    0 <= c < 256 ==> #[trigger] bit(words, c) == (bit(before, c) || (c
                        / 64 < k && in_range((lo, hi), c))),
                st.n <= old(st).n + 5 * i + 1 + k,
            decreases 4 - k,
        {
            proof {
                st.n = st.n + 1;
            }
            let ghost w0 = words;
            let m = range_mask(lo, hi, base);
            words[k] |= m;
            proof {
                assert forall|c: int| 0 <= c < 256 implies #[trigger] bit(words, c) == (
                bit(w0, c) || (c / 64 == k && in_range((lo, hi), c))) by {
                    let s = (c % 64) as u64;
                    let w = w0[c / 64];
                    assert(s < 64 ==> (((w | m) >> s) & 1u64 == 1u64) == ((w >> s) & 1u64 == 1u64
                        || (m >> s) & 1u64 == 1u64)) by (bit_vector);
                    if c / 64 == k {
                        assert(c == k * 64 + s);
                    }
                }
            }
            k += 1;
            base += 64;
        }
        proof {
            class::lemma_covers_take(ranges@, i as int);
        }
        i += 1;
    }
    proof {
        assert(ranges@.take(ranges@.len() as int) =~= ranges@);
    }
    words
}

/// The bits of `lo..=hi` among the 64 characters from `base`.
fn range_mask(lo: u32, hi: u32, base: u32) -> (m: u64)
    requires
        base <= u32::MAX - 63,
    ensures
        forall|j: u64| j < 64 ==> (#[trigger] ((m >> j) & 1u64) == 1u64) == (lo <= base + j <= hi),
{
    let last = base + 63;
    if lo > hi || hi < base || lo > last {
        proof {
            assert(forall|j: u64| j < 64 ==> #[trigger] ((0u64 >> j) & 1u64) == 0u64) by (bit_vector);
        }
        return 0;
    }
    let from = lo.max(base) - base;
    let width = hi.min(last) - base - from + 1;
    // `wrapping_shr`: the shift is below 64, which the compiler cannot see
    // once this is not unrolled.
    let ones = u64::MAX.wrapping_shr(64 - width);
    proof {
        let f = from as u64;
        let w = width as u64;
        let o = ones;
        assert(o == 0xffff_ffff_ffff_ffffu64 >> sub(64u64, w));
        assert forall|j: u64| j < 64 implies (#[trigger] (((o << f) >> j) & 1u64) == 1u64) == (f <= j && j < f + w) by {
            assert(f < 64 && 1 <= w && f + w <= 64 && j < 64 && o == (0xffff_ffff_ffff_ffffu64 >> sub(64u64, w)) ==> ((((o << f) >> j) & 1u64) == 1u64) == (f <= j && j < add(f, w))) by (bit_vector);
        }
    }
    ones << from
}



/// What upstream compiles a [`NodeKind::Class`] node from, where the
/// node's [`ClassSet`] alone does not say. PCRE's start-of-match facts
/// depend on the opcode, so the study reads these (#125).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ClassShape {
    /// A `[...]` of exactly one or two literal characters, as written (no
    /// ranges, types or nested classes). Upstream compiles a negated one
    /// to a negated character (`OP_NOT`), and a positive pair of case
    /// partners to the first one matched caselessly. (A positive class of
    /// one character is lowered to that character.) Upstream skips both
    /// optimizations for a class with a literal from 0x80000000 (32-bit
    /// only), which then is not `Literals` and stays a class even alone
    /// (it can still be [`ClassShape::Folded`], #675).
    Literals {
        /// The first character written.
        first: u32,
        /// The second, if there are two.
        second: Option<u32>,
    },
    /// A type escape outside a class: `\d`, `\s`, `\w`, `\h`, `\v` or
    /// their negations (upstream's `OP_DIGIT` and friends, unless `PCRE2_UCP`
    /// makes it a property test), or the `\w` that `[[:<:]]` and `[[:>:]]`
    /// stand for.
    Type(CharType),
    /// An extended class (nested classes or set operations, design 4.1)
    /// that upstream does not reduce to a plain class: it keeps
    /// `OP_ECLASS`, or reduces it to one operand with property tests. An
    /// extended class that upstream reduces to a plain class has
    /// [`ClassShape::Folded`]. Also a class without nested classes that
    /// upstream compiles to an `OP_XCLASS` with property tests, whose
    /// [`ClassSet`] holds no property items because lowering resolved
    /// them into its ranges, as in `[[:xdigit:]]` or
    /// `[^[:graph:]\x{200}-\x{10ffff}]` under UCP. Neither has start bits
    /// (#378).
    Eclass,
    /// An extended class that upstream reduces to a plain class (`OP_CLASS`,
    /// `OP_NCLASS` or `OP_ALLANY`). One it reduces to an `OP_XCLASS`
    /// without property tests is [`ClassShape::FoldedXclass`]. Also a class
    /// with property tests whose other items hold every character from 256
    /// up (UTF mode, or the 16- and 32-bit libraries): upstream leaves the
    /// property tests out above 255 and compiles a plain class (#357).
    Folded,
    /// An extended class that upstream reduces to one `OP_XCLASS` without
    /// property tests (UTF mode, or any mode of the 16- and 32-bit
    /// libraries; the 8-bit library has no `OP_XCLASS` without UTF).
    FoldedXclass {
        /// The `XCL_NOT` flag, which comes from the negations pushed down
        /// to the leaf the `OP_XCLASS` was compiled from, not from the
        /// set: `[^[^A\x{100}]]` is a positive `OP_XCLASS`.
        negated: bool,
        /// It has a bitmap (`XCL_MAP`).
        map: bool,
    },
    /// `[]` or `[^]` as written (upstream's `META_CLASS_EMPTY` and
    /// `META_CLASS_EMPTY_NOT`). Unlike a class whose items match nothing,
    /// such as `[\P{Any}]`, it leaves the required code unit to restore
    /// after a zero repeat alone (#329).
    Empty,
}



/// A Unicode property test, `\p{..}` or `\P{..}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PropItem {
    /// The property.
    pub prop: Property,
    /// `\P`, or `\p{^..}`.
    pub negated: bool,
}

impl PropItem {
    /// [`PropItem::contains`], in specifications.
    pub open spec fn spec_holds(&self, c: u32) -> bool {
        cg_pcre2_unicode::props::spec_has_property(c, self.prop) != self.negated
    }

    /// Whether character `c` passes the test.
    pub fn contains(&self, c: u32) -> (r: bool)
        ensures
            r == self.spec_holds(c),
    {
        cg_pcre2_unicode::has_property(c, self.prop) != self.negated
    }
}


/// Zero-width assertions that need no lookaround, with their option-
/// dependent meaning resolved.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Anchor {
    /// `\A`: the start of the subject.
    SubjectStart,
    /// `\z`: the end of the subject.
    SubjectEnd,
    /// `\Z`: the end of the subject, or before a newline that ends it.
    SubjectEndOrNewline,
    /// `^` without `PCRE2_MULTILINE`.
    Circ,
    /// `^` with `PCRE2_MULTILINE`.
    CircMultiline {
        /// `PCRE2_ALT_CIRCUMFLEX`
        alt_circumflex: bool,
    },
    /// `$` without `PCRE2_MULTILINE`.
    Dollar {
        /// `PCRE2_DOLLAR_ENDONLY`
        endonly: bool,
    },
    /// `$` with `PCRE2_MULTILINE`.
    DollarMultiline,
    /// `\G`: the start of the match attempt.
    MatchStart,
    /// `\b` or `\B` (UCP semantics under `PCRE2_UCP`, in the node's
    /// options).
    WordBoundary {
        /// `\B`
        negated: bool,
    },
}

/// A lookaround assertion.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lookaround {
    /// Ahead or behind.
    pub direction: LookDirection,
    /// A negative assertion.
    pub negated: bool,
    /// False for the non-atomic forms such as `(*napla: )`.
    pub atomic: bool,
    /// The body.
    pub child: NodeId,
    /// For a lookbehind, the body's length in characters, filled in by the
    /// lookbehind pass. `None` until then, for a lookahead, and for a
    /// lookbehind upstream never measures (`ir/lookbehind.rs`).
    pub length: Option<Length>,
    /// For a lookbehind with a `length`, the lengths to try for each branch
    /// of the body, in order, as upstream's matcher steps back: each
    /// branch's own length when every branch has a fixed length, else from
    /// the body's shortest to the branch's longest. Empty otherwise.
    pub branches: Box<[Length]>,
    /// For a negative lookahead (false for any other lookaround): the body
    /// is empty in upstream's parsed pattern
    /// ([`crate::ast::Ast::empty_body`]), nothing, or only option settings
    /// that change no option. The body here is then `Empty`, but an
    /// `Empty` body is not always this: an option setting that changes
    /// an option lowers to nothing too. Upstream's parser makes such a
    /// negative lookahead with no quantifier `(*FAIL)`, so it is no group
    /// to the recursion guard (#1761).
    pub empty_body: bool,
}

/// A length range in characters.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Length {
    /// The shortest.
    pub min: u32,
    /// The longest.
    pub max: u32,
}

/// A conditional group.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Conditional {
    /// The condition.
    pub cond: Condition,
    /// The branch taken when the condition holds.
    pub yes: NodeId,
    /// The branch taken otherwise (`None`: match the empty string).
    pub no: Option<NodeId>,
}

/// The condition of a conditional group, resolved.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Condition {
    /// `(?(n)`, `(?(<name>)`, `(?(name)`, or `(?(R)`/`(?(Rn)` when a group
    /// has that name: one of these groups is set (several only for a
    /// duplicated name, in name-table order).
    Group(Box<[u32]>),
    /// `(?(R)` or `(?(R0)`: inside any recursion.
    RecursionAny,
    /// `(?(Rn)` or `(?(R&name)`: the innermost recursion is into one of
    /// these groups.
    Recursion(Box<[u32]>),
    /// `(?(DEFINE)`: never true; the group is only for subroutine calls.
    Define,
    /// `(?(VERSION>=x.y)` or `(?(VERSION=x.y)`: whether it holds for 10.49.
    Version(bool),
    /// An assertion condition.
    Assertion {
        /// A callout written before the assertion.
        callout: Option<NodeId>,
        /// The assertion: a [`NodeKind::Lookaround`] or
        /// [`NodeKind::ScanSubstring`] node.
        assertion: NodeId,
    },
}

/// A quantified item.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Repeat {
    /// The quantified item.
    pub child: NodeId,
    /// The minimum count.
    pub min: u32,
    /// The maximum count, `None` for unlimited.
    pub max: Option<u32>,
    /// The greed, with `PCRE2_UNGREEDY` already applied.
    pub greed: Greed,
}

/// A recursion or subroutine call.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Recurse {
    /// The called group (0 for the whole pattern). A call by a duplicated
    /// name calls the name's first group.
    pub group: u32,
    /// The 10.47 `(?n(grouplist))` form: the groups whose values return to
    /// the caller, each duplicated name expanded in name-table order.
    pub returns: Option<Box<[u32]>>,
}

/// A backtracking control verb.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Verb {
    /// Which verb.
    pub kind: VerbKind,
    /// The `:NAME` argument, as characters.
    pub name: Option<Box<[u32]>>,
}

/// A callout.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Callout {
    /// The argument.
    pub kind: CalloutKind,
    /// The offset just after the callout item (`pattern_position`).
    pub pattern_position: usize,
    /// The length of the next pattern item (`next_item_length`).
    pub next_item_length: usize,
}

// ---- Printing ----

/// A compact S-expression rendering, for tests and debugging. Spans and
/// options are not shown ([`Ir::render`]).
impl fmt::Display for Ir {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.render().as_str())
    }
}

/// The assertion condition's children: the callout, if any, then the
/// assertion.
pub(crate) open spec fn condition_kids(cond: &Condition) -> Seq<NodeId> {
    match cond {
        Condition::Assertion { callout, assertion } => (match callout {
            Some(id) => seq![*id],
            None => Seq::empty(),
        }) + seq![*assertion],
        _ => Seq::empty(),
    }
}

/// The children the rendering prints after a node's head, in
/// [`NodeKind::for_each_child`]'s order.
pub(crate) open spec fn printed_kids(kind: &NodeKind) -> Seq<NodeId> {
    match kind {
        NodeKind::Concat(items) => items@,
        NodeKind::Alternation(items) => items@,
        NodeKind::Group(child) => seq![*child],
        NodeKind::Atomic(child) => seq![*child],
        NodeKind::Capture { child, .. } => seq![*child],
        NodeKind::ScanSubstring { child, .. } => seq![*child],
        NodeKind::ScriptRun { child, .. } => seq![*child],
        NodeKind::Lookaround(l) => seq![l.child],
        NodeKind::Repeat(r) => seq![r.child],
        NodeKind::Conditional(c) => condition_kids(&c.cond) + seq![c.yes] + (match c.no {
            Some(n) => seq![n],
            None => Seq::empty(),
        }),
        _ => Seq::empty(),
    }
}

/// [`printed_kids`] of every node of `nodes`, as indices: the `ch` of the
/// rendering's termination measure (`crate::render`).
pub(crate) open spec fn kid_indices(nodes: Seq<Node>) -> spec_fn(int) -> Seq<int> {
    |i: int| printed_kids(&nodes[i].kind).map_values(|c: NodeId| c.spec_index() as int)
}

impl Ir {
    /// The text `Display` prints. The walk uses an explicit stack. A child
    /// whose index is not below its parent's, as the arena's order
    /// requires, prints as `<bad node N>`, as does an index past the arena.
    // Verus does not support `while let`.
    #[allow(clippy::while_let_loop)]
    pub(crate) fn render(&self) -> String {
        let ghost ch = kid_indices(self.nodes@);
        let ghost n = self.nodes@.len() as int;
        let mut out = String::new();
        let mut stack: Vec<Work> = Vec::new();
        stack.push(Work::Node(self.root.index()));
        loop
            invariant
                ch == kid_indices(self.nodes@),
                n == self.nodes@.len(),
            decreases stack_weight(ch, n, stack@),
        {
            let ghost before = stack@;
            let work = match stack.pop() {
                Some(w) => w,
                None => break,
            };
            proof {
                lemma_push(ch, n, stack@, work);
                assert(stack@.push(work) =~= before);
            }
            match work {
                Work::Text(t) => out.push_str(t),
                Work::Bad(i) => push_bad(&mut out, i),
                Work::Node(i) => {
                    if i < self.nodes.len() {
                        let kind = &self.nodes[i].kind;
                        if push_head(&mut out, kind) {
                            push_close(&mut stack, Ghost(ch), Ghost(n));
                            push_kids(&mut stack, kind, i, Ghost(ch), Ghost(n));
                        }
                    } else {
                        push_bad(&mut out, i);
                    }
                },
            }
        }
        out
    }
}

/// Appends `<bad node N>`.
fn push_bad(out: &mut String, i: usize) {
    out.push_str("<bad node ");
    push_dec(out, i as u64);
    out.push('>');
}

/// Pushes the children of node `parent`, whose kind is `kind`, in reverse,
/// each preceded by a space, so that they pop in order.
fn push_kids(
    stack: &mut Vec<Work>,
    kind: &NodeKind,
    parent: usize,
    Ghost(ch): Ghost<spec_fn(int) -> Seq<int>>,
    Ghost(n): Ghost<int>,
)
    requires
        parent < n,
        ch(parent as int) == printed_kids(kind).map_values(|c: NodeId| c.spec_index() as int),
    ensures
        stack_weight(ch, n, final(stack)@) == stack_weight(ch, n, old(stack)@) + kids_weight(
            ch,
            parent as int,
            ch(parent as int).len() as int,
        ),
{
    match kind {
        NodeKind::Concat(items) | NodeKind::Alternation(items) => {
            push_items(stack, items.as_slice(), parent, Ghost(ch), Ghost(n))
        },
        NodeKind::Group(child)
        | NodeKind::Atomic(child)
        | NodeKind::Capture { child, .. }
        | NodeKind::ScanSubstring { child, .. }
        | NodeKind::ScriptRun { child, .. } => {
            push_kid(stack, child.index(), parent, Ghost(ch), Ghost(n), Ghost(0))
        },
        NodeKind::Lookaround(l) => push_kid(
            stack,
            l.child.index(),
            parent,
            Ghost(ch),
            Ghost(n),
            Ghost(0),
        ),
        NodeKind::Repeat(r) => push_kid(stack, r.child.index(), parent, Ghost(ch), Ghost(n), Ghost(0)),
        NodeKind::Conditional(c) => {
            let mut kids: Vec<NodeId> = Vec::new();
            if let Condition::Assertion { callout, assertion } = &c.cond {
                if let Some(id) = callout {
                    kids.push(*id);
                }
                kids.push(*assertion);
            }
            let ghost cond = kids@;
            assert(cond =~= condition_kids(&c.cond));
            kids.push(c.yes);
            if let Some(no) = c.no {
                kids.push(no);
            }
            assert(kids@ =~= printed_kids(kind));
            push_items(stack, kids.as_slice(), parent, Ghost(ch), Ghost(n));
        },
        _ => {},
    }
}

/// [`push_kids`] for children held in a slice.
fn push_items(
    stack: &mut Vec<Work>,
    items: &[NodeId],
    parent: usize,
    Ghost(ch): Ghost<spec_fn(int) -> Seq<int>>,
    Ghost(n): Ghost<int>,
)
    requires
        parent < n,
        ch(parent as int) == items@.map_values(|c: NodeId| c.spec_index() as int),
    ensures
        stack_weight(ch, n, final(stack)@) == stack_weight(ch, n, old(stack)@) + kids_weight(
            ch,
            parent as int,
            items@.len() as int,
        ),
{
    let mut k = items.len();
    while k > 0
        invariant
            parent < n,
            k <= items@.len(),
            ch(parent as int) == items@.map_values(|c: NodeId| c.spec_index() as int),
            stack_weight(ch, n, stack@) + kids_weight(ch, parent as int, k as int) == stack_weight(
                ch,
                n,
                old(stack)@,
            ) + kids_weight(ch, parent as int, items@.len() as int),
        decreases k,
    {
        k -= 1;
        push_kid(stack, items[k].index(), parent, Ghost(ch), Ghost(n), Ghost(k as int));
    }
}

/// Appends a node's text up to its children. Returns true if it opened a
/// "(" that the caller closes after the children.
fn push_head(out: &mut String, kind: &NodeKind) -> bool {
    match kind {
        NodeKind::Empty => out.push_str("empty"),
        NodeKind::Literal(c) => push_char(out, *c),
        NodeKind::CaselessLiteral(c) => {
            out.push_str("(i ");
            push_char(out, c.c);
            out.push(')');
        },
        NodeKind::Class(set) => push_set(out, set),
        NodeKind::Property(p) => push_prop(out, p),
        NodeKind::AnyChar => out.push_str("any"),
        NodeKind::AnyNotNewline => out.push_str("dot"),
        NodeKind::AnyCodeUnit => out.push_str("\\C"),
        NodeKind::AnyNewline => out.push_str("\\R"),
        NodeKind::ExtendedGrapheme => out.push_str("\\X"),
        NodeKind::Assertion(a) => out.push_str(anchor_text(*a)),
        NodeKind::ResetMatchStart => out.push_str("\\K"),
        NodeKind::Concat(_) => {
            out.push_str("(cat");
            return true;
        },
        NodeKind::Alternation(_) => {
            out.push_str("(alt");
            return true;
        },
        NodeKind::Group(_) => {
            out.push_str("(group");
            return true;
        },
        NodeKind::Capture { group, .. } => {
            out.push_str("(capture ");
            push_dec(out, *group as u64);
            return true;
        },
        NodeKind::Atomic(_) => {
            out.push_str("(atomic");
            return true;
        },
        NodeKind::Lookaround(l) => {
            out.push_str(
                match l.direction {
                    LookDirection::Ahead => "(lookahead",
                    LookDirection::Behind => "(lookbehind",
                },
            );
            if l.negated {
                out.push_str(" negative");
            }
            if !l.atomic {
                out.push_str(" non-atomic");
            }
            if let Some(len) = l.length {
                out.push_str(" len ");
                push_dec(out, len.min as u64);
                out.push_str("..");
                push_dec(out, len.max as u64);
            }
            return true;
        },
        NodeKind::ScanSubstring { groups, .. } => {
            out.push_str("(scan-substring");
            push_groups(out, groups);
            return true;
        },
        NodeKind::ScriptRun { atomic, .. } => {
            out.push_str(
                if *atomic {
                    "(atomic-script-run"
                } else {
                    "(script-run"
                },
            );
            return true;
        },
        NodeKind::Conditional(c) => {
            out.push_str("(cond ");
            match &c.cond {
                Condition::Group(groups) => {
                    out.push_str("set");
                    push_groups(out, groups);
                },
                Condition::RecursionAny => out.push('R'),
                Condition::Recursion(groups) => {
                    out.push('R');
                    push_groups(out, groups);
                },
                Condition::Define => out.push_str("DEFINE"),
                Condition::Version(v) => {
                    out.push_str("VERSION ");
                    push_bool(out, *v);
                },
                Condition::Assertion { .. } => out.push_str("assert"),
            }
            return true;
        },
        NodeKind::Repeat(r) => {
            out.push_str("(repeat {");
            push_dec(out, r.min as u64);
            out.push(',');
            if let Some(max) = r.max {
                push_dec(out, max as u64);
            }
            out.push_str(greed_text(r.greed));
            return true;
        },
        NodeKind::Backref(groups) => {
            out.push_str("(backref");
            push_groups(out, groups);
            out.push(')');
        },
        NodeKind::Recurse(r) => {
            out.push_str("(recurse ");
            push_dec(out, r.group as u64);
            if let Some(list) = &r.returns {
                out.push_str(" returns");
                push_groups(out, list);
            }
            out.push(')');
        },
        NodeKind::Verb(v) => {
            out.push_str("(*");
            out.push_str(verb_text(v.kind));
            if let Some(name) = &v.name {
                out.push(':');
                push_chars(out, name);
            }
            out.push(')');
        },
        NodeKind::Callout(c) => match &c.kind {
            CalloutKind::Number(n) => {
                out.push_str("(callout ");
                push_dec(out, *n as u64);
                out.push(')');
            },
            CalloutKind::Auto => out.push_str("(callout auto)"),
            CalloutKind::String { text, .. } => {
                out.push_str("(callout \"");
                push_chars(out, text);
                out.push_str("\")");
            },
        },
    }
    false
}

fn anchor_text(a: Anchor) -> &'static str {
    match a {
        Anchor::SubjectStart => "\\A",
        Anchor::SubjectEnd => "\\z",
        Anchor::SubjectEndOrNewline => "\\Z",
        Anchor::Circ => "^",
        Anchor::CircMultiline { alt_circumflex: false } => "^m",
        Anchor::CircMultiline { alt_circumflex: true } => "^m-alt",
        Anchor::Dollar { endonly: false } => "$",
        Anchor::Dollar { endonly: true } => "$endonly",
        Anchor::DollarMultiline => "$m",
        Anchor::MatchStart => "\\G",
        Anchor::WordBoundary { negated: false } => "\\b",
        Anchor::WordBoundary { negated: true } => "\\B",
    }
}

/// Appends each of `groups`, each preceded by a space.
fn push_groups(out: &mut String, groups: &[u32]) {
    let mut i: usize = 0;
    while i < groups.len()
        decreases groups@.len() - i,
    {
        out.push(' ');
        push_dec(out, groups[i] as u64);
        i += 1;
    }
}

fn push_prop(out: &mut String, p: &PropItem) {
    out.push_str(if p.negated { "\\P{" } else { "\\p{" });
    push_property_debug(out, p.prop);
    out.push('}');
}

/// Appends `p` as `{:?}` prints it.
///
/// Trusted (SEAMS.md S-rd1): `Property`'s derived `Debug`,
/// which names variants of cg-pcre2-unicode's generated tables.
#[verifier::external_body]
fn push_property_debug(out: &mut String, p: Property) {
    use core::fmt::Write as _;
    let _ = write!(out, "{p:?}");
}

fn push_set(out: &mut String, set: &ClassSet) {
    out.push_str(if set.negated { "[^" } else { "[" });
    let mut first = true;
    let mut i: usize = 0;
    while i < set.ranges.len()
        decreases set.ranges@.len() - i,
    {
        let (lo, hi) = set.ranges[i];
        if !first {
            out.push(' ');
        }
        first = false;
        push_char(out, lo);
        if hi != lo {
            out.push('-');
            push_char(out, hi);
        }
        i += 1;
    }
    let mut i: usize = 0;
    while i < set.props.len()
        decreases set.props@.len() - i,
    {
        if !first {
            out.push(' ');
        }
        first = false;
        push_prop(out, &set.props[i]);
        i += 1;
    }
    out.push(']');
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::format;
    use alloc::vec;

    /// An index past the arena, and a child that is not below its parent,
    /// print as `<bad node N>`.
    #[test]
    fn bad_nodes() {
        let ir = |kind| {
            let mut ir = crate::ir::lower(
                &crate::parse::parse(b"a", &crate::parse::ParseOptions::default()).unwrap(),
                &crate::ir::LowerOptions::new(b"a"),
            )
            .unwrap();
            ir.nodes = vec![Node {
                kind,
                span: Span::new(0, 0),
                options: OptionBits::default(),
            }];
            ir.root = NodeId::new(0);
            ir
        };
        let mut far = ir(NodeKind::Empty);
        far.root = NodeId::new(5);
        assert_eq!(format!("{far}"), "<bad node 5>");
        let selfish = ir(NodeKind::Concat(vec![NodeId::new(0), NodeId::new(3)]));
        assert_eq!(format!("{selfish}"), "(cat <bad node 0> <bad node 3>)");
    }
}
