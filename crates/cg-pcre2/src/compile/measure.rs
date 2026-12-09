//! The compiler's view of the IR's shape: a node's children by index
//! ([`child_count`], [`child_at`]), in place of `for_each_child`'s closure,
//! and the powers and fan-out its termination measures are built from
//! (verus/theorems/EN3.md).

#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::children_below;
use cg_pcre2_syntax::ir::{Condition, NodeId, NodeKind};
// The powers and fan-out are analysis/measure.rs's, shared with the DFA
// compiler's and the linear engine's measures.
#[cfg(verus_keep_ghost)]
pub(crate) use crate::analysis::measure::{fan, items_of, lemma_fan, lemma_pw_mono, pw};
use vstd::prelude::*;

verus! {

/// A node's children, in the order `NodeKind::for_each_child` visits
/// them.
pub(crate) open spec fn child_seq(kind: &NodeKind) -> Seq<NodeId> {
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
        NodeKind::Conditional(c) => (match c.cond {
            Condition::Assertion { callout, assertion } => (match callout {
                Some(id) => seq![id],
                None => Seq::empty(),
            }) + seq![assertion],
            _ => Seq::empty(),
        }) + seq![c.yes] + (match c.no {
            Some(n) => seq![n],
            None => Seq::empty(),
        }),
        _ => Seq::empty(),
    }
}

/// The children of a node whose children lie below `k` lie below `k`.
pub(crate) proof fn lemma_child_seq_below(kind: &NodeKind, k: int)
    requires
        children_below(kind, k),
    ensures
        forall|j: int|
            0 <= j < child_seq(kind).len() ==> (#[trigger] child_seq(kind)[j]).spec_index() < k,
{
    match kind {
        NodeKind::Conditional(c) => {
            let s = child_seq(kind);
            let a = match c.cond {
                Condition::Assertion { callout, assertion } => (match callout {
                    Some(id) => seq![id],
                    None => Seq::<NodeId>::empty(),
                }) + seq![assertion],
                _ => Seq::<NodeId>::empty(),
            };
            let b = seq![c.yes];
            let d = match c.no {
                Some(n) => seq![n],
                None => Seq::<NodeId>::empty(),
            };
            assert(s == a + b + d);
            assert forall|j: int| 0 <= j < s.len() implies (#[trigger] s[j]).spec_index() < k by {
                if j < a.len() {
                    match c.cond {
                        Condition::Assertion { callout, assertion } => {
                            match callout {
                                Some(id) => {
                                    if j == 0 {
                                        assert(s[j] == id);
                                    } else {
                                        assert(s[j] == assertion);
                                    }
                                },
                                None => assert(s[j] == assertion),
                            }
                        },
                        _ => {},
                    }
                } else if j < a.len() + 1 {
                    assert(s[j] == c.yes);
                } else {
                    match c.no {
                        Some(n) => assert(s[j] == n),
                        None => {},
                    }
                }
            }
        },
        _ => {},
    }
}

/// The number of children ([`child_seq`]).
pub(crate) fn child_count(kind: &NodeKind) -> (r: usize)
    ensures
        r == child_seq(kind).len(),
{
    match kind {
        NodeKind::Concat(items) | NodeKind::Alternation(items) => items.len(),
        NodeKind::Group(_)
        | NodeKind::Atomic(_)
        | NodeKind::Capture { .. }
        | NodeKind::ScanSubstring { .. }
        | NodeKind::ScriptRun { .. }
        | NodeKind::Lookaround(_)
        | NodeKind::Repeat(_) => 1,
        NodeKind::Conditional(c) => {
            let cond = match &c.cond {
                Condition::Assertion { callout, .. } => match callout {
                    Some(_) => 2,
                    None => 1,
                },
                _ => 0,
            };
            let no = match c.no {
                Some(_) => 1,
                None => 0,
            };
            cond + 1 + no
        },
        _ => 0,
    }
}

/// Child `i`, in the order `NodeKind::for_each_child` visits them.
// A match, not `Option::filter`: the proof reads each arm.
#[allow(clippy::manual_filter)]
pub(crate) fn child_at(kind: &NodeKind, i: usize) -> (r: Option<NodeId>)
    ensures
        i < child_seq(kind).len() ==> r == Some(child_seq(kind)[i as int]),
        i >= child_seq(kind).len() ==> r is None,
{
    match kind {
        NodeKind::Concat(items) | NodeKind::Alternation(items) => {
            if i < items.len() {
                Some(items[i])
            } else {
                None
            }
        },
        NodeKind::Group(child)
        | NodeKind::Atomic(child)
        | NodeKind::Capture { child, .. }
        | NodeKind::ScanSubstring { child, .. }
        | NodeKind::ScriptRun { child, .. } => if i == 0 {
            Some(*child)
        } else {
            None
        },
        NodeKind::Lookaround(l) => if i == 0 {
            Some(l.child)
        } else {
            None
        },
        NodeKind::Repeat(r) => if i == 0 {
            Some(r.child)
        } else {
            None
        },
        NodeKind::Conditional(c) => {
            let mut j = i;
            if let Condition::Assertion { callout, assertion } = &c.cond {
                if let Some(id) = callout {
                    if j == 0 {
                        return Some(*id);
                    }
                    j -= 1;
                }
                if j == 0 {
                    return Some(*assertion);
                }
                j -= 1;
            }
            if j == 0 {
                return Some(c.yes);
            }
            j -= 1;
            match c.no {
                Some(n) => if j == 0 {
                    Some(n)
                } else {
                    None
                },
                None => None,
            }
        },
        _ => None,
    }
}

} // verus!
