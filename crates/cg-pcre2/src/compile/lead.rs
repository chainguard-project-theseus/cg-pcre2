//! UB1 item 6, the compiler's half (verus/theorems/UB1.md): for an IR whose
//! only UCP `\b` is its first item, met once (`linear::lead_only`), the
//! program [`super::compile`] makes has the leading shape
//! (`vm::ucp_ascii::lead_shape`): every UCP `\b` is instruction 0, and no
//! instruction moves to instruction 0.
//!
//! The run of the compiler goes through two phases ([`lead_state`]):
//!
//! - [`pre`]: nothing emitted yet. The task stack is the root alone, or
//!   the root sequence's items with the first item on top: so the first
//!   instruction emitted is the first item's.
//! - [`post`]: from then on no UCP `\b` is emitted past instruction 0 (the
//!   first item's node is on no task, [`lead_task`]), no `Recurse` is
//!   emitted, every mark a task holds is past instruction 0, and every
//!   move to instruction 0 is a placeholder a task or an alternation exit
//!   will patch ([`pend`]), which every patch does with a target past it.
//!
//! When the stack and the exits are empty, the program has the shape
//! ([`lemma_post_shape`]).

#[cfg(verus_keep_ghost)]
use super::prov::reached_by;
#[cfg(verus_keep_ghost)]
use super::{Loop, Task, has_mark, no_jumps};
#[cfg(verus_keep_ghost)]
use crate::linear::{first_item, lead_at, lead_kind, lead_only, ucp_word_node};
#[cfg(verus_keep_ghost)]
use crate::vm::Inst;
#[cfg(verus_keep_ghost)]
use crate::vm::verify::inst_next;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::{Ir, NodeId, NodeKind, children_below, is_child};
use vstd::prelude::*;

verus! {

/// The index of the pattern's first item (`linear::first_item`), or -1.
pub(crate) open spec fn lead_of(ir: &Ir) -> int {
    match first_item(ir) {
        Some(l) => l.spec_index() as int,
        None => -1,
    }
}

/// Task `t` will patch a placeholder target at `x`: an alternation's
/// `Split`, an optional item's or a star's `Split`, a counted loop's
/// `Repeat`, or a `Land`'s `Jump` or `Cond`.
pub(crate) open spec fn pmark(t: Task, x: int) -> bool {
    match t {
        Task::AltNext { split, .. } => x == split,
        Task::LoopEnd(Loop::Optional { split, .. }) => x == split,
        Task::LoopEnd(Loop::Star { head, .. }) => x == head,
        Task::LoopEnd(Loop::Counted { head, .. }) => x == head,
        Task::Adv(super::adv::AdvTask::Land { at }) => x == at,
        _ => false,
    }
}

/// Instruction `k` holds a placeholder some task or alternation exit will
/// patch.
pub(crate) open spec fn pend(tasks: Seq<Task>, exits: Seq<u32>, k: int) -> bool {
    ||| exists|i: int| 0 <= i < exits.len() && #[trigger] exits[i] as int == k
    ||| exists|j: int| 0 <= j < tasks.len() && #[trigger] pmark(tasks[j], k)
}

/// Task `t` waits in a program past the first item: it is no node task of
/// the first item or the root, no `Emit` of a UCP `\b` or a jump, no
/// [`super::adv`] work but a `Land`, an alternation's `Split` (when it is
/// one) goes first into code past instruction 0, and its marks are past
/// instruction 0.
pub(crate) open spec fn lead_task(ir: &Ir, insts: Seq<Inst>, t: Task) -> bool {
    &&& match t {
        Task::Node(n) => n.spec_index() != lead_of(ir) && n.spec_index() != ir.root.spec_index(),
        Task::Emit(i) => !(i is UcpWordBoundary) && no_jumps(i),
        Task::Adv(a) => a is Land,
        Task::AltNext { split, .. } => (split as int) < insts.len() && (insts[split as int] matches Inst::Split {
            first,
            ..
        } ==> first >= 1),
        _ => true,
    }
    &&& forall|x: int| #[trigger] has_mark(t, x) ==> x >= 1
}

/// No UCP `\b` past instruction 0, and no `Recurse`.
pub(crate) open spec fn post_insts(insts: Seq<Inst>) -> bool {
    &&& insts.len() >= 1
    &&& forall|k: int| 1 <= k < insts.len() ==> !(#[trigger] insts[k] is UcpWordBoundary)
    &&& forall|k: int| 0 <= k < insts.len() ==> !(#[trigger] insts[k] is Recurse)
}

/// No instruction is a `Recurse` (opaque, for [`super::adv::finish`]).
#[verifier::opaque]
pub(crate) open spec fn no_recurse(insts: Seq<Inst>) -> bool {
    forall|k: int| 0 <= k < insts.len() ==> !(#[trigger] insts[k] is Recurse)
}

/// [`no_recurse`] at `k`.
pub(crate) proof fn lemma_no_recurse_at(insts: Seq<Inst>, k: int)
    requires
        no_recurse(insts),
        0 <= k < insts.len(),
    ensures
        !(insts[k] is Recurse),
{
    reveal(no_recurse);
}

/// [`no_recurse`] after appending one that is not a `Recurse`.
pub(crate) proof fn lemma_no_recurse_push(insts: Seq<Inst>, inst: Inst)
    requires
        no_recurse(insts),
        !(inst is Recurse),
    ensures
        no_recurse(insts.push(inst)),
{
    reveal(no_recurse);
    let j = insts.push(inst);
    assert forall|k: int| 0 <= k < j.len() implies !(#[trigger] j[k] is Recurse) by {
        if k < insts.len() {
            assert(j[k] == insts[k]);
        }
    }
}

/// [`post`] has [`no_recurse`].
pub(crate) proof fn lemma_post_no_recurse(ir: &Ir, i: Seq<Inst>, t: Seq<Task>, e: Seq<u32>)
    requires
        post(ir, i, t, e),
    ensures
        no_recurse(i),
{
    reveal(no_recurse);
}

/// Every task is a [`lead_task`].
pub(crate) open spec fn post_tasks(ir: &Ir, insts: Seq<Inst>, tasks: Seq<Task>) -> bool {
    forall|j: int| 0 <= j < tasks.len() ==> lead_task(ir, insts, #[trigger] tasks[j])
}

/// [`post_but`] but for the length: its quantified part. Closed, as are
/// [`pre`] and [`lead_state`], so that the compiler's functions carry them
/// as facts and only this module's lemmas unfold them.
pub(crate) closed spec fn post_core(ir: &Ir, insts: Seq<Inst>, tasks: Seq<Task>, exits: Seq<u32>, b: int) -> bool {
    &&& post_insts(insts)
    &&& forall|k: int| 0 <= k < insts.len() && k != b && #[trigger] inst_next(insts[k], k, 0) ==> pend(tasks, exits, k)
    &&& post_tasks(ir, insts, tasks)
}

/// The compiler past the first item ([`post`]) but that instruction `b`
/// may move to instruction 0 with no task to patch it yet.
pub(crate) open spec fn post_but(ir: &Ir, insts: Seq<Inst>, tasks: Seq<Task>, exits: Seq<u32>, b: int) -> bool {
    &&& insts.len() >= 1
    &&& post_core(ir, insts, tasks, exits, b)
}

/// The compiler past the first item: see the module documentation.
pub(crate) open spec fn post(ir: &Ir, insts: Seq<Inst>, tasks: Seq<Task>, exits: Seq<u32>) -> bool {
    post_but(ir, insts, tasks, exits, -1)
}

/// Under [`post`], the task on top is a [`lead_task`].
pub(crate) proof fn lemma_top(ir: &Ir, i: Seq<Inst>, t: Seq<Task>, e: Seq<u32>, cur: Task)
    requires
        post(ir, i, t.push(cur), e),
    ensures
        lead_task(ir, i, cur),
{
    assert(t.push(cur)[t.len() as int] == cur);
}

/// The compiler starts in [`lead_state`]: nothing emitted, the root alone
/// on the stack.
pub(crate) proof fn lemma_state_start(ir: &Ir, i: Seq<Inst>, t: Seq<Task>, e: Seq<u32>)
    requires
        i.len() == 0,
        e.len() == 0,
        t == seq![Task::Node(ir.root)],
    ensures
        lead_state(ir, i, t, e),
{
}

/// With the stack empty, [`lead_state`] is [`post`].
pub(crate) proof fn lemma_state_done(ir: &Ir, i: Seq<Inst>, t: Seq<Task>, e: Seq<u32>)
    requires
        lead_state(ir, i, t, e),
        t.len() == 0,
    ensures
        post(ir, i, t, e),
{
}

/// A task below the top before anything is emitted: a node task of a
/// root sequence's item past the first, or a literal run.
pub(crate) open spec fn rest_task(ir: &Ir, t: Task) -> bool {
    match t {
        Task::Node(n) => n.spec_index() != lead_of(ir) && n.spec_index() != ir.root.spec_index(),
        Task::LiteralRun { .. } => true,
        _ => false,
    }
}

/// The compiler before anything is emitted: the root alone on the stack,
/// or the first item on top of [`rest_task`]s.
pub(crate) closed spec fn pre(ir: &Ir, insts: Seq<Inst>, tasks: Seq<Task>, exits: Seq<u32>) -> bool {
    &&& insts.len() == 0
    &&& exits.len() == 0
    &&& tasks.len() >= 1
    &&& (tasks == seq![Task::Node(ir.root)] || (tasks.last() matches Task::Node(n) && n.spec_index() == lead_of(ir)))
    &&& forall|j: int| 0 <= j < tasks.len() - 1 ==> rest_task(ir, #[trigger] tasks[j])
}

/// The compiler's phase for UB1 item 6: [`pre`] or [`post`].
pub(crate) closed spec fn lead_state(ir: &Ir, insts: Seq<Inst>, tasks: Seq<Task>, exits: Seq<u32>) -> bool {
    pre(ir, insts, tasks, exits) || post(ir, insts, tasks, exits)
}

/// A step of the compiler that runs task `cur` (popped from `t0`) keeps
/// [`post`].
pub(crate) open spec fn post_step(
    ir: &Ir,
    i0: Seq<Inst>,
    t0: Seq<Task>,
    e0: Seq<u32>,
    cur: Task,
    i1: Seq<Inst>,
    t1: Seq<Task>,
    e1: Seq<u32>,
) -> bool {
    lead_only(ir) && post(ir, i0, t0.push(cur), e0) ==> post(ir, i1, t1, e1)
}

/// A step of the compiler that runs task `cur` (popped from `t0`) keeps
/// [`lead_state`].
pub(crate) open spec fn lead_step(
    ir: &Ir,
    i0: Seq<Inst>,
    t0: Seq<Task>,
    e0: Seq<u32>,
    cur: Task,
    i1: Seq<Inst>,
    t1: Seq<Task>,
    e1: Seq<u32>,
) -> bool {
    lead_only(ir) && lead_state(ir, i0, t0.push(cur), e0) ==> lead_state(ir, i1, t1, e1)
}

/// Before anything is emitted, only a node task runs: a step of any other
/// task that keeps [`post`] keeps [`lead_state`].
pub(crate) proof fn lemma_step_not_node(
    ir: &Ir,
    i0: Seq<Inst>,
    t0: Seq<Task>,
    e0: Seq<u32>,
    cur: Task,
    i1: Seq<Inst>,
    t1: Seq<Task>,
    e1: Seq<u32>,
)
    requires
        !(cur is Node),
        post_step(ir, i0, t0, e0, cur, i1, t1, e1),
    ensures
        lead_step(ir, i0, t0, e0, cur, i1, t1, e1),
{
    let t = t0.push(cur);
    assert(t.last() == cur);
    if t == seq![Task::Node(ir.root)] {
        assert(t[0] == Task::Node(ir.root));
    }
}

/// Task `t` is one [`super::Compiler::concat`] pushes for sequence `id`
/// of `items`: a node task of an item (past the first when `rest`), or a
/// literal run of `id`.
pub(crate) open spec fn cpushed(id: NodeId, items: Seq<NodeId>, t: Task, rest: bool) -> bool {
    match t {
        Task::Node(c) => exists|k: int| (if rest { 1int } else { 0int }) <= k < items.len() && #[trigger] items[k] == c,
        Task::LiteralRun { node, .. } => node == id,
        _ => false,
    }
}

/// Task `t` is one [`super::Compiler::concat`] pushes for sequence `id`
/// of `items`, a node task of an item from `lo` on.
pub(crate) open spec fn cpushed_from(id: NodeId, items: Seq<NodeId>, t: Task, lo: int) -> bool {
    match t {
        Task::Node(c) => exists|k: int| lo <= k < items.len() && #[trigger] items[k] == c,
        Task::LiteralRun { node, .. } => node == id,
        _ => false,
    }
}

/// Node `c` of `ir` is a literal character written with case
/// (`Compiler::is_lit`).
pub(crate) open spec fn is_lit_spec(ir: &Ir, c: NodeId) -> bool {
    c.spec_index() < ir.nodes@.len() && cg_pcre2_syntax::subset::cased_lit(&ir.nodes@[c.spec_index() as int])
}

/// [`concat_pushes`] while `concat`'s loop, from the end of the sequence
/// down to `end`, runs.
pub(crate) open spec fn concat_from(ir: &Ir, id: NodeId, items: Seq<NodeId>, a: Seq<Task>, b: Seq<Task>, end: int) -> bool {
    &&& a.len() <= b.len()
    &&& forall|j: int| 0 <= j < a.len() ==> #[trigger] b[j] == a[j]
    &&& forall|j: int|
        a.len() <= j < b.len() ==> cpushed_from(id, items, #[trigger] b[j], if j < b.len() - 1 { end + 1 } else { end })
    &&& (0 <= end < items.len() && !is_lit_spec(ir, items[end]) ==> b.len() > a.len() && b.last() == Task::Node(items[end]))
}

/// `concat`'s loop pushes the node task of item `end - 1`.
pub(crate) proof fn lemma_concat_node(ir: &Ir, id: NodeId, items: Seq<NodeId>, a: Seq<Task>, b: Seq<Task>, end: int)
    requires
        concat_from(ir, id, items, a, b, end),
        0 < end <= items.len(),
    ensures
        concat_from(ir, id, items, a, b.push(Task::Node(items[end - 1])), end - 1),
{
    let c = b.push(Task::Node(items[end - 1]));
    assert forall|j: int| 0 <= j < a.len() implies #[trigger] c[j] == a[j] by {
        assert(c[j] == b[j]);
    }
    assert forall|j: int| a.len() <= j < c.len() implies cpushed_from(id, items, #[trigger] c[j], if j < c.len() - 1 { end } else {
        end - 1
    }) by {
        if j < b.len() {
            assert(c[j] == b[j]);
            assert(cpushed_from(id, items, b[j], if j < b.len() - 1 { end + 1 } else { end }));
            if let Task::Node(x) = b[j] {
                let k = choose|k: int| (if j < b.len() - 1 { end + 1 } else { end }) <= k < items.len() && #[trigger] items[k] == x;
                assert(end <= k);
            }
        } else {
            assert(items[end - 1] == items[end - 1]);
        }
    }
}

/// `concat`'s loop pushes `x`, a node task of the literal at `end - 1` or a
/// literal run of `id`, and moves `end` to `start`, a literal.
pub(crate) proof fn lemma_concat_run(
    ir: &Ir,
    id: NodeId,
    items: Seq<NodeId>,
    a: Seq<Task>,
    b: Seq<Task>,
    end: int,
    start: int,
    x: Task,
)
    requires
        concat_from(ir, id, items, a, b, end),
        0 <= start < end <= items.len(),
        is_lit_spec(ir, items[start]),
        x == Task::Node(items[end - 1]) || (x matches Task::LiteralRun { node, .. } && node == id),
    ensures
        concat_from(ir, id, items, a, b.push(x), start),
{
    let c = b.push(x);
    assert forall|j: int| 0 <= j < a.len() implies #[trigger] c[j] == a[j] by {
        assert(c[j] == b[j]);
    }
    assert forall|j: int| a.len() <= j < c.len() implies cpushed_from(id, items, #[trigger] c[j], if j < c.len() - 1 {
        start + 1
    } else {
        start
    }) by {
        if j < b.len() {
            assert(c[j] == b[j]);
            assert(cpushed_from(id, items, b[j], if j < b.len() - 1 { end + 1 } else { end }));
            if let Task::Node(y) = b[j] {
                let k = choose|k: int| (if j < b.len() - 1 { end + 1 } else { end }) <= k < items.len() && #[trigger] items[k] == y;
                assert(start + 1 <= k);
            }
        } else {
            assert(c[j] == x);
            if x == Task::Node(items[end - 1]) {
                assert(items[end - 1] == items[end - 1]);
            }
        }
    }
}

/// `concat`'s loop done: [`concat_pushes`].
pub(crate) proof fn lemma_concat_done(ir: &Ir, id: NodeId, items: Seq<NodeId>, a: Seq<Task>, b: Seq<Task>)
    requires
        concat_from(ir, id, items, a, b, 0),
    ensures
        concat_pushes(ir, id, items, a, b),
{
    assert forall|j: int| a.len() <= j < b.len() implies cpushed(id, items, #[trigger] b[j], j < b.len() - 1) by {
        assert(cpushed_from(id, items, b[j], if j < b.len() - 1 { 1 } else { 0 }));
        if let Task::Node(y) = b[j] {
            let k = choose|k: int| (if j < b.len() - 1 { 1int } else { 0int }) <= k < items.len() && #[trigger] items[k] == y;
        }
    }
    if items.len() > 0 && !(ir.nodes@[items[0].spec_index() as int].kind is Literal) {
        assert(!is_lit_spec(ir, items[0]));
    }
}

/// What [`super::Compiler::concat`] does to the stack `a`, making `b`:
/// it pushes [`cpushed`] tasks, every one but the last of an item past the
/// first, the first item's on top when that item is no literal.
pub(crate) open spec fn concat_pushes(ir: &Ir, id: NodeId, items: Seq<NodeId>, a: Seq<Task>, b: Seq<Task>) -> bool {
    &&& a.len() <= b.len()
    &&& forall|j: int| 0 <= j < a.len() ==> #[trigger] b[j] == a[j]
    &&& forall|j: int| a.len() <= j < b.len() ==> cpushed(id, items, #[trigger] b[j], j < b.len() - 1)
    &&& (items.len() > 0 && !(ir.nodes@[items[0].spec_index() as int].kind is Literal) ==> b.len() > a.len() && b.last()
        == Task::Node(items[0]))
}

// ---- Lemmas over the phases ----

/// Appending `inst`, which is no UCP `\b`, no `Recurse` and no move to
/// instruction 0, keeps [`post_but`].
pub(crate) proof fn lemma_emit(ir: &Ir, i: Seq<Inst>, t: Seq<Task>, e: Seq<u32>, b: int, inst: Inst)
    requires
        post_but(ir, i, t, e, b),
        !(inst is UcpWordBoundary),
        !(inst is Recurse),
        !inst_next(inst, i.len() as int, 0),
    ensures
        post_but(ir, i.push(inst), t, e, b),
{
    let j = i.push(inst);
    assert forall|k: int| 0 <= k < i.len() implies #[trigger] j[k] == i[k] by {}
    assert forall|x: int| 0 <= x < t.len() implies lead_task(ir, j, #[trigger] t[x]) by {
        assert(lead_task(ir, i, t[x]));
    }
    assert forall|k: int| 0 <= k < j.len() && k != b && #[trigger] inst_next(j[k], k, 0) implies pend(t, e, k) by {
        if k < i.len() {
            assert(inst_next(i[k], k, 0));
        }
    }
    assert forall|k: int| 1 <= k < j.len() implies !(#[trigger] j[k] is UcpWordBoundary) by {
        if k < i.len() {
            assert(i[k] == j[k]);
        }
    }
    assert forall|k: int| 0 <= k < j.len() implies !(#[trigger] j[k] is Recurse) by {
        if k < i.len() {
            assert(i[k] == j[k]);
        }
    }
}

/// Appending a placeholder (an instruction that may move to instruction
/// 0) leaves [`post_but`] of it until its task is pushed.
pub(crate) proof fn lemma_emit_ph(ir: &Ir, i: Seq<Inst>, t: Seq<Task>, e: Seq<u32>, inst: Inst)
    requires
        post(ir, i, t, e),
        !(inst is UcpWordBoundary),
        !(inst is Recurse),
    ensures
        post_but(ir, i.push(inst), t, e, i.len() as int),
{
    let j = i.push(inst);
    assert forall|k: int| 0 <= k < i.len() implies #[trigger] j[k] == i[k] by {}
    assert forall|x: int| 0 <= x < t.len() implies lead_task(ir, j, #[trigger] t[x]) by {
        assert(lead_task(ir, i, t[x]));
    }
    assert forall|k: int| 0 <= k < j.len() && k != i.len() && #[trigger] inst_next(j[k], k, 0) implies pend(t, e, k) by {
        assert(inst_next(i[k], k, 0));
    }
    assert forall|k: int| 1 <= k < j.len() implies !(#[trigger] j[k] is UcpWordBoundary) by {
        if k < i.len() {
            assert(i[k] == j[k]);
        }
    }
    assert forall|k: int| 0 <= k < j.len() implies !(#[trigger] j[k] is Recurse) by {
        if k < i.len() {
            assert(i[k] == j[k]);
        }
    }
}

/// Pushing task `x` that will patch `b` restores [`post`].
pub(crate) proof fn lemma_but_push(ir: &Ir, i: Seq<Inst>, t: Seq<Task>, e: Seq<u32>, b: int, x: Task)
    requires
        post_but(ir, i, t, e, b),
        lead_task(ir, i, x),
        pmark(x, b),
    ensures
        post(ir, i, t.push(x), e),
{
    lemma_push_but(ir, i, t, e, b, x);
    let u = t.push(x);
    assert forall|k: int| 0 <= k < i.len() && k != -1 && #[trigger] inst_next(i[k], k, 0) implies pend(u, e, k) by {
        if k == b {
            assert(pmark(u[t.len() as int], k));
        }
    }
}

/// Pushing a [`lead_task`] keeps [`post_but`].
pub(crate) proof fn lemma_push_but(ir: &Ir, i: Seq<Inst>, t: Seq<Task>, e: Seq<u32>, b: int, x: Task)
    requires
        post_but(ir, i, t, e, b),
        lead_task(ir, i, x),
    ensures
        post_but(ir, i, t.push(x), e, b),
{
    let u = t.push(x);
    assert forall|j: int| 0 <= j < u.len() implies lead_task(ir, i, #[trigger] u[j]) by {
        if j < t.len() {
            assert(u[j] == t[j]);
        }
    }
    assert forall|k: int| 0 <= k < i.len() && k != b && #[trigger] inst_next(i[k], k, 0) implies pend(u, e, k) by {
        assert(pend(t, e, k));
        if exists|j: int| 0 <= j < t.len() && #[trigger] pmark(t[j], k) {
            let j = choose|j: int| 0 <= j < t.len() && #[trigger] pmark(t[j], k);
            assert(u[j] == t[j]);
        }
    }
}

/// [`post_but`] of an instruction that moves nowhere near instruction 0
/// is [`post`].
pub(crate) proof fn lemma_but_post(ir: &Ir, i: Seq<Inst>, t: Seq<Task>, e: Seq<u32>, b: int)
    requires
        post_but(ir, i, t, e, b),
        0 <= b < i.len() ==> !inst_next(i[b], b, 0),
    ensures
        post(ir, i, t, e),
{
}

/// Recording `b` as an alternation's exit restores [`post`].
pub(crate) proof fn lemma_but_exit(ir: &Ir, i: Seq<Inst>, t: Seq<Task>, e: Seq<u32>, b: u32)
    requires
        post_but(ir, i, t, e, b as int),
    ensures
        post(ir, i, t, e.push(b)),
{
    let f = e.push(b);
    assert forall|k: int| 0 <= k < i.len() && k != -1 && #[trigger] inst_next(i[k], k, 0) implies pend(t, f, k) by {
        if k == b {
            assert(f[e.len() as int] as int == k);
        } else {
            assert(pend(t, e, k));
            if exists|x: int| 0 <= x < e.len() && #[trigger] e[x] as int == k {
                let x = choose|x: int| 0 <= x < e.len() && #[trigger] e[x] as int == k;
                assert(f[x] == e[x]);
            }
        }
    }
}

/// Dropping task `c`, every placeholder of which is patched, keeps
/// [`post`].
pub(crate) proof fn lemma_drop(ir: &Ir, i: Seq<Inst>, t: Seq<Task>, e: Seq<u32>, c: Task)
    requires
        post(ir, i, t.push(c), e),
        forall|k: int| 0 <= k < i.len() && #[trigger] pmark(c, k) ==> !inst_next(i[k], k, 0),
    ensures
        post(ir, i, t, e),
{
    let u = t.push(c);
    assert forall|j: int| 0 <= j < t.len() implies lead_task(ir, i, #[trigger] t[j]) by {
        assert(u[j] == t[j]);
    }
    assert forall|k: int| 0 <= k < i.len() && k != -1 && #[trigger] inst_next(i[k], k, 0) implies pend(t, e, k) by {
        assert(pend(u, e, k));
        if exists|j: int| 0 <= j < u.len() && #[trigger] pmark(u[j], k) {
            let j = choose|j: int| 0 <= j < u.len() && #[trigger] pmark(u[j], k);
            if j == t.len() {
                assert(u[j] == c);
            } else {
                assert(t[j] == u[j]);
            }
        }
    }
}

/// Swapping the top two tasks keeps [`post_but`]: it reads the tasks as a
/// set.
pub(crate) proof fn lemma_swap(ir: &Ir, i: Seq<Inst>, t: Seq<Task>, e: Seq<u32>, b: int, x: Task, y: Task)
    requires
        post_but(ir, i, t.push(x).push(y), e, b),
    ensures
        post_but(ir, i, t.push(y).push(x), e, b),
{
    let u = t.push(x).push(y);
    let w = t.push(y).push(x);
    assert(u[t.len() as int] == x && u[t.len() as int + 1] == y);
    assert(w[t.len() as int] == y && w[t.len() as int + 1] == x);
    assert forall|j: int| 0 <= j < w.len() implies lead_task(ir, i, #[trigger] w[j]) by {
        if j < t.len() {
            assert(w[j] == u[j]);
        } else if j == t.len() {
            assert(lead_task(ir, i, u[t.len() as int + 1]));
        } else {
            assert(lead_task(ir, i, u[t.len() as int]));
        }
    }
    assert forall|k: int| 0 <= k < i.len() && k != b && #[trigger] inst_next(i[k], k, 0) implies pend(w, e, k) by {
        assert(pend(u, e, k));
        if exists|j: int| 0 <= j < u.len() && #[trigger] pmark(u[j], k) {
            let j = choose|j: int| 0 <= j < u.len() && #[trigger] pmark(u[j], k);
            if j < t.len() {
                assert(w[j] == u[j]);
            } else if j == t.len() {
                assert(pmark(w[t.len() as int + 1], k));
            } else {
                assert(pmark(w[t.len() as int], k));
            }
        }
    }
}

/// Pushing a [`lead_task`] under the running task `c` keeps [`post_but`].
pub(crate) proof fn lemma_push_under(ir: &Ir, i: Seq<Inst>, t: Seq<Task>, e: Seq<u32>, b: int, c: Task, x: Task)
    requires
        post_but(ir, i, t.push(c), e, b),
        lead_task(ir, i, x),
    ensures
        post_but(ir, i, t.push(x).push(c), e, b),
{
    lemma_push_but(ir, i, t.push(c), e, b, x);
    lemma_swap(ir, i, t, e, b, c, x);
}

/// [`lemma_but_push`] under the running task `c`.
pub(crate) proof fn lemma_but_push_under(ir: &Ir, i: Seq<Inst>, t: Seq<Task>, e: Seq<u32>, b: int, c: Task, x: Task)
    requires
        post_but(ir, i, t.push(c), e, b),
        lead_task(ir, i, x),
        pmark(x, b),
    ensures
        post(ir, i, t.push(x).push(c), e),
{
    lemma_but_push(ir, i, t.push(c), e, b, x);
    lemma_swap(ir, i, t, e, -1, c, x);
}

/// Patching instruction `at` with `inst`, no UCP `\b`, no `Recurse`, no
/// move to instruction 0 and (a `Split`) going first past instruction 0,
/// keeps [`post`].
pub(crate) proof fn lemma_patch(ir: &Ir, i: Seq<Inst>, t: Seq<Task>, e: Seq<u32>, at: int, inst: Inst)
    requires
        post(ir, i, t, e),
        0 <= at < i.len(),
        !(inst is UcpWordBoundary),
        !(inst is Recurse),
        !inst_next(inst, at, 0),
        inst matches Inst::Split { first, .. } ==> first >= 1,
    ensures
        post(ir, i.update(at, inst), t, e),
{
    let j = i.update(at, inst);
    assert forall|k: int| 0 <= k < i.len() && k != at implies #[trigger] j[k] == i[k] by {}
    assert forall|x: int| 0 <= x < t.len() implies lead_task(ir, j, #[trigger] t[x]) by {
        assert(lead_task(ir, i, t[x]));
    }
    assert forall|k: int| 0 <= k < j.len() && k != -1 && #[trigger] inst_next(j[k], k, 0) implies pend(t, e, k) by {
        if k != at {
            assert(inst_next(i[k], k, 0));
        }
    }
    assert forall|k: int| 1 <= k < j.len() implies !(#[trigger] j[k] is UcpWordBoundary) by {
        if k != at {
            assert(i[k] == j[k]);
        }
    }
    assert forall|k: int| 0 <= k < j.len() implies !(#[trigger] j[k] is Recurse) by {
        if k != at {
            assert(i[k] == j[k]);
        }
    }
}

/// [`lemma_patch`] under [`post_but`] of another instruction.
pub(crate) proof fn lemma_patch_but(ir: &Ir, i: Seq<Inst>, t: Seq<Task>, e: Seq<u32>, b: int, at: int, inst: Inst)
    requires
        post_but(ir, i, t, e, b),
        0 <= at < i.len(),
        at != b,
        !(inst is UcpWordBoundary),
        !(inst is Recurse),
        !inst_next(inst, at, 0),
        inst matches Inst::Split { first, .. } ==> first >= 1,
    ensures
        post_but(ir, i.update(at, inst), t, e, b),
{
    let j = i.update(at, inst);
    assert forall|k: int| 0 <= k < i.len() && k != at implies #[trigger] j[k] == i[k] by {}
    assert forall|x: int| 0 <= x < t.len() implies lead_task(ir, j, #[trigger] t[x]) by {
        assert(lead_task(ir, i, t[x]));
    }
    assert forall|k: int| 0 <= k < j.len() && k != b && #[trigger] inst_next(j[k], k, 0) implies pend(t, e, k) by {
        if k != at {
            assert(inst_next(i[k], k, 0));
        }
    }
    assert forall|k: int| 1 <= k < j.len() implies !(#[trigger] j[k] is UcpWordBoundary) by {
        if k != at {
            assert(i[k] == j[k]);
        }
    }
    assert forall|k: int| 0 <= k < j.len() implies !(#[trigger] j[k] is Recurse) by {
        if k != at {
            assert(i[k] == j[k]);
        }
    }
}

/// [`super::Compiler::alt_next`]'s first half keeps [`post`]: running task
/// `AltNext` at `split` emits the alternative's exit `Jump(0)` (an exit),
/// and patches the `Split` at `split` (going first to `kept`) to go next to
/// `here`, past the jump.
pub(crate) proof fn lemma_alt_next_head(
    ir: &Ir,
    i0: Seq<Inst>,
    t0: Seq<Task>,
    e0: Seq<u32>,
    node: NodeId,
    index: usize,
    split: u32,
    base: usize,
    kept: u32,
    here: u32,
)
    requires
        post(ir, i0, t0.push(Task::AltNext { node, index, split, base }), e0),
        (split as int) < i0.len() + 1,
        i0.push(Inst::Jump(0))[split as int] matches Inst::Split { first, .. } && first == kept,
        here == i0.len() + 1,
    ensures
        post(
            ir,
            i0.push(Inst::Jump(0)).update(split as int, Inst::Split { first: kept, second: here }),
            t0,
            e0.push(i0.len() as u32),
        ),
{
    let cur = Task::AltNext { node, index, split, base };
    lemma_top(ir, i0, t0, e0, cur);
    let i1 = i0.push(Inst::Jump(0));
    let e1 = e0.push(i0.len() as u32);
    lemma_emit_ph(ir, i0, t0.push(cur), e0, Inst::Jump(0));
    lemma_but_exit(ir, i1, t0.push(cur), e0, i0.len() as u32);
    assert(i1[split as int] == i0[split as int]);
    lemma_patch(ir, i1, t0.push(cur), e1, split as int, Inst::Split { first: kept, second: here });
    lemma_drop(ir, i1.update(split as int, Inst::Split { first: kept, second: here }), t0, e1, cur);
}

/// [`super::Compiler::alt_next`]'s second half keeps [`post`]: from `i1`
/// and `t1`, it pushes the alternation's end (`last`) or the next `AltNext`
/// over a fresh `Split` at the end of `i1`, emits a `(*THEN)` marker when
/// `then`, and pushes the next alternative `alt` of `node`.
pub(crate) proof fn lemma_alt_next_tail(
    ir: &Ir,
    i1: Seq<Inst>,
    t1: Seq<Task>,
    e: Seq<u32>,
    node: NodeId,
    next: usize,
    base: usize,
    then: bool,
    last: bool,
    alt: NodeId,
    i3: Seq<Inst>,
    t2: Seq<Task>,
)
    requires
        ir.wf(),
        lead_only(ir),
        post(ir, i1, t1, e),
        !last ==> i1.len() + 1 <= u32::MAX,
        reached_by(ir, node.spec_index() as int),
        0 <= node.spec_index() < ir.nodes@.len(),
        ir.nodes@[node.spec_index() as int].kind is Alternation,
        is_child(&ir.nodes@[node.spec_index() as int].kind, alt),
        ({
            let i2 = if last {
                i1
            } else {
                i1.push(Inst::Split { first: (i1.len() + 1) as u32, second: 0 })
            };
            i3 == if then {
                i2.push(Inst::Verb { verb: crate::vm::Verb::ThenBranch, name: None })
            } else {
                i2
            }
        }),
        t2 == if last {
            t1.push(Task::AltEnd { base, then })
        } else {
            t1.push(Task::AltNext { node, index: next, split: i1.len() as u32, base })
        },
    ensures
        post(ir, i3, t2.push(Task::Node(alt)), e),
{
    let i2 = if last {
        i1
    } else {
        i1.push(Inst::Split { first: (i1.len() + 1) as u32, second: 0 })
    };
    if last {
        lemma_push_but(ir, i1, t1, e, -1, Task::AltEnd { base, then });
    } else {
        let sp = Inst::Split { first: (i1.len() + 1) as u32, second: 0 };
        lemma_emit_ph(ir, i1, t1, e, sp);
        assert(i2[i1.len() as int] == sp);
        lemma_but_push(ir, i2, t1, e, i1.len() as int, Task::AltNext { node, index: next, split: i1.len() as u32, base });
    }
    if then {
        lemma_emit(ir, i2, t2, e, -1, Inst::Verb { verb: crate::vm::Verb::ThenBranch, name: None });
    }
    let n = node.spec_index() as int;
    lemma_reached_kind(ir, n);
    lemma_not_root(ir, n);
    lemma_child_task(ir, i3, n, alt);
    lemma_push_but(ir, i3, t2, e, -1, Task::Node(alt));
}

/// `i` with the iteration-start register `null`'s `RegSavePos` appended,
/// when there is one.
pub(crate) open spec fn opt_save(i: Seq<Inst>, null: Option<u32>) -> Seq<Inst> {
    match null {
        Some(g) => i.push(Inst::RegSavePos { reg: g }),
        None => i,
    }
}

/// Appending `null`'s `RegSavePos` ([`opt_save`]) keeps [`post_but`].
proof fn lemma_opt_save(ir: &Ir, i: Seq<Inst>, t: Seq<Task>, e: Seq<u32>, b: int, null: Option<u32>)
    requires
        post_but(ir, i, t, e, b),
    ensures
        post_but(ir, opt_save(i, null), t, e, b),
{
    if let Some(g) = null {
        lemma_emit(ir, i, t, e, b, Inst::RegSavePos { reg: g });
    }
}

/// [`super::Compiler::loop_start`] for `x?` keeps [`post`]: a `Split` to
/// the body, and the `LoopEnd` that will patch its exit.
pub(crate) proof fn lemma_loop_opt(ir: &Ir, i0: Seq<Inst>, t0: Seq<Task>, e0: Seq<u32>, split: u32, greedy: bool)
    requires
        post(ir, i0, t0, e0),
        split == i0.len(),
        i0.len() + 1 <= u32::MAX,
    ensures
        post(
            ir,
            i0.push(Inst::Split { first: (split + 1) as u32, second: 0 }),
            t0.push(Task::LoopEnd(Loop::Optional { split, greedy })),
            e0,
        ),
{
    let sp = Inst::Split { first: (split + 1) as u32, second: 0 };
    lemma_emit_ph(ir, i0, t0, e0, sp);
    assert(i0.push(sp)[split as int] == sp);
    lemma_but_push(ir, i0.push(sp), t0, e0, split as int, Task::LoopEnd(Loop::Optional { split, greedy }));
}

/// [`super::Compiler::loop_start`] for `x*` keeps [`post`]: a `Split` at
/// `head` both of whose targets wait for the `LoopEnd`, and `null`'s
/// `RegSavePos`.
pub(crate) proof fn lemma_loop_star(
    ir: &Ir,
    i0: Seq<Inst>,
    t0: Seq<Task>,
    e0: Seq<u32>,
    head: u32,
    greedy: bool,
    null: Option<u32>,
    used: bool,
)
    requires
        post(ir, i0, t0, e0),
        head == i0.len(),
    ensures
        post(
            ir,
            opt_save(i0.push(Inst::Split { first: 0, second: 0 }), null),
            t0.push(Task::LoopEnd(Loop::Star { head, greedy, null, used })),
            e0,
        ),
{
    let i1 = i0.push(Inst::Split { first: 0, second: 0 });
    lemma_emit_ph(ir, i0, t0, e0, Inst::Split { first: 0, second: 0 });
    lemma_opt_save(ir, i1, t0, e0, head as int, null);
    lemma_but_push(ir, opt_save(i1, null), t0, e0, head as int, Task::LoopEnd(Loop::Star { head, greedy, null, used }));
}

/// [`super::Compiler::loop_start`] for `x+` keeps [`post`]: `null`'s
/// `RegSavePos`, and the `LoopEnd` that will go back to `head`.
pub(crate) proof fn lemma_loop_plus(
    ir: &Ir,
    i0: Seq<Inst>,
    t0: Seq<Task>,
    e0: Seq<u32>,
    head: u32,
    greedy: bool,
    null: Option<u32>,
    used: bool,
)
    requires
        post(ir, i0, t0, e0),
        head == i0.len(),
    ensures
        post(ir, opt_save(i0, null), t0.push(Task::LoopEnd(Loop::Plus { head, greedy, null, used })), e0),
{
    lemma_opt_save(ir, i0, t0, e0, -1, null);
    lemma_push_but(ir, opt_save(i0, null), t0, e0, -1, Task::LoopEnd(Loop::Plus { head, greedy, null, used }));
}

/// [`super::Compiler::loop_start`] for a counted loop keeps [`post`]: the
/// counter's `RegSet`, the `Repeat` at `head` whose exit waits for the
/// `LoopEnd`, its `RegIncr`, and `null`'s `RegSavePos`.
pub(crate) proof fn lemma_loop_counted(
    ir: &Ir,
    i0: Seq<Inst>,
    t0: Seq<Task>,
    e0: Seq<u32>,
    reg: u32,
    min: u32,
    max: u32,
    greedy: bool,
    head: u32,
    null: Option<u32>,
    used: bool,
)
    requires
        post(ir, i0, t0, e0),
        head == i0.len() + 1,
    ensures
        post(
            ir,
            opt_save(
                i0.push(Inst::RegSet { reg, value: 0 }).push(Inst::Repeat { reg, min, max, greedy, exit: 0 }).push(
                    Inst::RegIncr { reg },
                ),
                null,
            ),
            t0.push(Task::LoopEnd(Loop::Counted { head, reg, min, null, used })),
            e0,
        ),
{
    let i1 = i0.push(Inst::RegSet { reg, value: 0 });
    let i2 = i1.push(Inst::Repeat { reg, min, max, greedy, exit: 0 });
    let i3 = i2.push(Inst::RegIncr { reg });
    lemma_emit(ir, i0, t0, e0, -1, Inst::RegSet { reg, value: 0 });
    lemma_emit_ph(ir, i1, t0, e0, Inst::Repeat { reg, min, max, greedy, exit: 0 });
    lemma_emit(ir, i2, t0, e0, head as int, Inst::RegIncr { reg });
    lemma_opt_save(ir, i3, t0, e0, head as int, null);
    lemma_but_push(ir, opt_save(i3, null), t0, e0, head as int, Task::LoopEnd(Loop::Counted { head, reg, min, null, used }));
}

/// An exit `x` whose jump is patched leaves the pending exits: [`post`]
/// over `a` is [`post`] over `b`, which has every exit of `a` but `x`.
pub(crate) proof fn lemma_exits_less(ir: &Ir, i: Seq<Inst>, t: Seq<Task>, a: Seq<u32>, b: Seq<u32>, x: int)
    requires
        post(ir, i, t, a),
        forall|k: int| 0 <= k < a.len() && a[k] as int != x ==> exists|m: int| 0 <= m < b.len() && #[trigger] b[m] == a[k],
        0 <= x < i.len() ==> !inst_next(i[x], x, 0),
    ensures
        post(ir, i, t, b),
{
    assert forall|k: int| 0 <= k < i.len() && k != -1 && #[trigger] inst_next(i[k], k, 0) implies pend(t, b, k) by {
        assert(pend(t, a, k));
        if exists|q: int| 0 <= q < a.len() && #[trigger] a[q] as int == k {
            let q = choose|q: int| 0 <= q < a.len() && #[trigger] a[q] as int == k;
            let m = choose|m: int| 0 <= m < b.len() && #[trigger] b[m] == a[q];
            assert(b[m] as int == k);
        }
    }
}

/// An alternation's end patches its exit jumps one by one: once the one
/// at `js[k]` moves nowhere near instruction 0, it is no longer pending.
pub(crate) proof fn lemma_exits_step(ir: &Ir, i: Seq<Inst>, t: Seq<Task>, ex: Seq<u32>, js: Seq<u32>, k: int)
    requires
        post(ir, i, t, ex + js.subrange(k, js.len() as int)),
        0 <= k < js.len(),
        0 <= js[k] < i.len() ==> !inst_next(i[js[k] as int], js[k] as int, 0),
    ensures
        post(ir, i, t, ex + js.subrange(k + 1, js.len() as int)),
{
    let a = ex + js.subrange(k, js.len() as int);
    let b = ex + js.subrange(k + 1, js.len() as int);
    assert forall|q: int| 0 <= q < a.len() && a[q] as int != js[k] as int implies exists|m: int|
        0 <= m < b.len() && #[trigger] b[m] == a[q] by {
        if q < ex.len() {
            assert(b[q] == a[q]);
        } else {
            assert(a[q] == js[k + (q - ex.len())]);
            assert(q - ex.len() != 0);
            assert(b[q - 1] == js[k + 1 + (q - 1 - ex.len())]);
        }
    }
    lemma_exits_less(ir, i, t, a, b, js[k] as int);
}

/// The first item's instruction, emitted onto nothing, with the rest of
/// the stack [`rest_task`]s, gives [`post`].
pub(crate) proof fn lemma_pre_post(ir: &Ir, t: Seq<Task>, inst: Inst)
    requires
        forall|j: int| 0 <= j < t.len() ==> rest_task(ir, #[trigger] t[j]),
        inst is Assert || inst is WordBoundary || inst is UcpWordBoundary,
    ensures
        post(ir, seq![inst], t, Seq::empty()),
{
    let i = seq![inst];
    assert forall|j: int| 0 <= j < t.len() implies lead_task(ir, i, #[trigger] t[j]) by {
        assert(rest_task(ir, t[j]));
    }
    assert forall|k: int| 0 <= k < i.len() && k != -1 && #[trigger] inst_next(i[k], k, 0) implies pend(t, Seq::empty(), k) by {
        assert(i[k] == inst);
    }
    assert forall|k: int| 0 <= k < i.len() implies !(#[trigger] i[k] is Recurse) by {
        assert(i[k] == inst);
    }
}

/// The root sequence's tasks, pushed onto nothing, give [`pre`] when its
/// first item is the pattern's only UCP `\b`.
pub(crate) proof fn lemma_pre_concat(ir: &Ir, items: Seq<NodeId>, b: Seq<Task>)
    requires
        ir.wf(),
        lead_only(ir),
        ir.nodes@[ir.root.spec_index() as int].kind matches NodeKind::Concat(v) && v@ == items,
        concat_pushes(ir, ir.root, items, Seq::empty(), b),
    ensures
        pre(ir, Seq::empty(), b, Seq::empty()),
{
    let root = ir.root.spec_index() as int;
    let l = lead_of(ir);
    assert(items.len() > 0 && items[0].spec_index() == l);
    assert(children_below(&ir.nodes@[root].kind, root));
    assert(!(ir.nodes@[l].kind is Literal));
    assert forall|j: int| 0 <= j < b.len() - 1 implies rest_task(ir, #[trigger] b[j]) by {
        assert(cpushed(ir.root, items, b[j], true));
        if let Task::Node(c) = b[j] {
            let k = choose|k: int| 1 <= k < items.len() && #[trigger] items[k] == c;
            assert(items[k].spec_index() < root);
        }
    }
}

/// With the stack and the exits empty, [`post`] is the leading shape.
pub(crate) proof fn lemma_post_shape<U>(ir: &Ir, p: crate::vm::Program<U>)
    requires
        post(ir, p.insts@, Seq::empty(), Seq::empty()),
    ensures
        crate::vm::ucp_ascii::lead_shape(p),
{
    assert forall|k: int| 0 <= k < p.insts@.len() implies !inst_next(#[trigger] p.insts@[k], k, 0) by {
        if inst_next(p.insts@[k], k, 0) {
            assert(pend(Seq::<Task>::empty(), Seq::<u32>::empty(), k));
        }
    }
}

/// A node task of a child of a reached node other than the root, in a
/// pattern whose only UCP `\b` is its first item, is a [`lead_task`].
pub(crate) proof fn lemma_child_task(ir: &Ir, i: Seq<Inst>, p: int, c: NodeId)
    requires
        ir.wf(),
        lead_only(ir),
        reached_by(ir, p),
        0 <= p < ir.nodes@.len(),
        p != ir.root.spec_index(),
        is_child(&ir.nodes@[p].kind, c),
    ensures
        lead_task(ir, i, Task::Node(c)),
{
    let l = first_item(ir)->Some_0.spec_index() as int;
    assert(lead_at(ir, l));
    lemma_reached_kind(ir, p);
    lemma_child_below(ir, p, c);
}

/// A child's index is below its parent's.
pub(crate) proof fn lemma_child_below(ir: &Ir, p: int, c: NodeId)
    requires
        ir.wf(),
        0 <= p < ir.nodes@.len(),
        lead_kind(ir.nodes@[p].kind),
        is_child(&ir.nodes@[p].kind, c),
    ensures
        c.spec_index() < p,
{
    assert(children_below(&ir.nodes@[p].kind, p));
    match ir.nodes@[p].kind {
        NodeKind::Concat(items) => {
            let k = choose|k: int| 0 <= k < items@.len() && #[trigger] items@[k] == c;
        },
        NodeKind::Alternation(items) => {
            let k = choose|k: int| 0 <= k < items@.len() && #[trigger] items@[k] == c;
        },
        _ => {},
    }
}

/// The node task of every child of a node of kind `kind` is a
/// [`lead_task`].
pub(crate) open spec fn kids_ok(ir: &Ir, i: Seq<Inst>, kind: NodeKind) -> bool {
    forall|c: NodeId| #[trigger] is_child(&kind, c) ==> lead_task(ir, i, Task::Node(c))
}

/// An item instruction moves only to the next one.
pub(crate) proof fn lemma_item_next(inst: Inst, pc: int)
    requires
        inst.repeatable_possessive(),
        0 <= pc,
    ensures
        !inst_next(inst, pc, 0),
        !(inst is UcpWordBoundary),
        !(inst is Recurse),
{
}

/// A `RepeatOne` and its item emitted keep [`post`]: `repeat_one`'s
/// step, on a prover of its own so that its context does not carry the
/// compiler's invariant.
pub(crate) proof fn lemma_emit_rep(ir: &Ir, i0: Seq<Inst>, t0: Seq<Task>, e0: Seq<u32>, a: Inst, item: Inst)
    requires
        post(ir, i0, t0, e0),
        a is RepeatOne,
        item.repeatable_possessive(),
    ensures
        post(ir, i0.push(a).push(item), t0, e0),
{
    lemma_emit(ir, i0, t0, e0, -1, a);
    lemma_item_next(item, i0.len() as int + 1);
    lemma_emit(ir, i0.push(a), t0, e0, -1, item);
}

/// Tasks pushed onto `t0`, each a [`lead_task`], keep [`post_but`].
pub(crate) proof fn lemma_post_extend(ir: &Ir, i: Seq<Inst>, t0: Seq<Task>, t1: Seq<Task>, e: Seq<u32>, b: int)
    requires
        post_but(ir, i, t0, e, b),
        t0.len() <= t1.len(),
        forall|j: int| 0 <= j < t0.len() ==> #[trigger] t1[j] == t0[j],
        forall|j: int| t0.len() <= j < t1.len() ==> lead_task(ir, i, #[trigger] t1[j]),
    ensures
        post_but(ir, i, t1, e, b),
{
    assert forall|j: int| 0 <= j < t1.len() implies lead_task(ir, i, #[trigger] t1[j]) by {
        if j < t0.len() {
            assert(t1[j] == t0[j]);
        }
    }
    assert forall|k: int| 0 <= k < i.len() && k != b && #[trigger] inst_next(i[k], k, 0) implies pend(t1, e, k) by {
        assert(pend(t0, e, k));
        if exists|j: int| 0 <= j < t0.len() && #[trigger] pmark(t0[j], k) {
            let j = choose|j: int| 0 <= j < t0.len() && #[trigger] pmark(t0[j], k);
            assert(t1[j] == t0[j]);
        }
    }
}

/// A node of a kind the lowering refuses, reached, means the pattern is
/// not [`lead_only`].
pub(crate) proof fn lemma_enter_odd(ir: &Ir, id: NodeId)
    requires
        reached_by(ir, id.spec_index() as int),
        id.spec_index() < ir.nodes@.len(),
        !lead_kind(ir.nodes@[id.spec_index() as int].kind),
    ensures
        !lead_only(ir),
{
    if lead_only(ir) {
        lemma_reached_kind(ir, id.spec_index() as int);
    }
}

/// Running the node task of `id`, not the root's sequence and not the
/// pattern's only UCP `\b`, keeps [`lead_state`] when it keeps [`post`]
/// given its children's node tasks are [`lead_task`]s: such a task never
/// runs before anything is emitted.
pub(crate) proof fn lemma_enter_inner(
    ir: &Ir,
    i0: Seq<Inst>,
    t0: Seq<Task>,
    e0: Seq<u32>,
    id: NodeId,
    i1: Seq<Inst>,
    t1: Seq<Task>,
    e1: Seq<u32>,
)
    requires
        ir.wf(),
        reached_by(ir, id.spec_index() as int),
        0 <= id.spec_index() < ir.nodes@.len(),
        !(ir.nodes@[id.spec_index() as int].kind is Concat),
        !ucp_word_node(ir, id.spec_index() as int),
        lead_only(ir) && post(ir, i0, t0, e0) && kids_ok(ir, i0, ir.nodes@[id.spec_index() as int].kind) ==> post(
            ir,
            i1,
            t1,
            e1,
        ),
    ensures
        lead_step(ir, i0, t0, e0, Task::Node(id), i1, t1, e1),
{
    if lead_only(ir) && lead_state(ir, i0, t0.push(Task::Node(id)), e0) {
        let n = id.spec_index() as int;
        let l = lead_of(ir);
        assert(lead_at(ir, l));
        let t = t0.push(Task::Node(id));
        assert(t.last() == Task::Node(id));
        if pre(ir, i0, t, e0) {
            if t == seq![Task::Node(ir.root)] {
                assert(t[0] == Task::Node(ir.root));
                assert(id == ir.root);
            }
            assert(false);
        }
        assert(lead_task(ir, i0, t[t0.len() as int]));
        lemma_drop(ir, i0, t0, e0, Task::Node(id));
        lemma_reached_kind(ir, n);
        assert forall|c: NodeId| #[trigger] is_child(&ir.nodes@[n].kind, c) implies lead_task(ir, i0, Task::Node(c)) by {
            lemma_child_task(ir, i0, n, c);
        }
    }
}

/// Running the node task of `id`, which emits one instruction `inst`
/// (an item, or the `\b` of the first item), keeps [`lead_state`].
pub(crate) proof fn lemma_enter_emit(ir: &Ir, i0: Seq<Inst>, t0: Seq<Task>, e0: Seq<u32>, id: NodeId, inst: Inst)
    requires
        ir.wf(),
        reached_by(ir, id.spec_index() as int),
        0 <= id.spec_index() < ir.nodes@.len(),
        !(ir.nodes@[id.spec_index() as int].kind is Concat),
        !(inst is Recurse),
        !inst_next(inst, i0.len() as int, 0),
        inst is UcpWordBoundary ==> ucp_word_node(ir, id.spec_index() as int),
        ir.nodes@[id.spec_index() as int].kind is Assertion ==> (inst is Assert || inst is WordBoundary || inst is UcpWordBoundary),
    ensures
        lead_step(ir, i0, t0, e0, Task::Node(id), i0.push(inst), t0, e0),
{
    if lead_only(ir) && lead_state(ir, i0, t0.push(Task::Node(id)), e0) {
        let n = id.spec_index() as int;
        let l = lead_of(ir);
        assert(lead_at(ir, l));
        let t = t0.push(Task::Node(id));
        assert(t.last() == Task::Node(id));
        if pre(ir, i0, t, e0) {
            if t == seq![Task::Node(ir.root)] {
                assert(t[0] == Task::Node(ir.root));
                assert(id == ir.root);
            }
            assert(n == l);
            assert(i0.push(inst) =~= seq![inst]);
            assert(e0 =~= Seq::<u32>::empty());
            assert forall|j: int| 0 <= j < t0.len() implies rest_task(ir, #[trigger] t0[j]) by {
                assert(t[j] == t0[j]);
            }
            lemma_pre_post(ir, t0, inst);
        } else {
            assert(lead_task(ir, i0, t[t0.len() as int]));
            lemma_drop(ir, i0, t0, e0, Task::Node(id));
            lemma_reached_kind(ir, n);
            lemma_emit(ir, i0, t0, e0, -1, inst);
        }
    }
}

/// Running the node task of the sequence `id`, which pushes its items'
/// tasks ([`concat_pushes`]) and emits nothing, keeps [`lead_state`].
pub(crate) proof fn lemma_enter_concat(
    ir: &Ir,
    i0: Seq<Inst>,
    t0: Seq<Task>,
    e0: Seq<u32>,
    id: NodeId,
    items: Seq<NodeId>,
    t1: Seq<Task>,
)
    requires
        ir.wf(),
        reached_by(ir, id.spec_index() as int),
        0 <= id.spec_index() < ir.nodes@.len(),
        ir.nodes@[id.spec_index() as int].kind matches NodeKind::Concat(v) && v@ == items,
        concat_pushes(ir, id, items, t0, t1),
    ensures
        lead_step(ir, i0, t0, e0, Task::Node(id), i0, t1, e0),
{
    if lead_only(ir) && lead_state(ir, i0, t0.push(Task::Node(id)), e0) {
        let n = id.spec_index() as int;
        let l = lead_of(ir);
        assert(lead_at(ir, l));
        let t = t0.push(Task::Node(id));
        assert(t.last() == Task::Node(id));
        if pre(ir, i0, t, e0) {
            if t == seq![Task::Node(ir.root)] {
                assert(t[0] == Task::Node(ir.root));
                assert(t0.len() == 0);
                assert(t0 =~= Seq::<Task>::empty());
                assert(i0 =~= Seq::<Inst>::empty());
                assert(e0 =~= Seq::<u32>::empty());
                lemma_pre_concat(ir, items, t1);
            } else {
                assert(n == l);
                assert(false);
            }
        } else {
            assert(lead_task(ir, i0, t[t0.len() as int]));
            lemma_drop(ir, i0, t0, e0, Task::Node(id));
            assert forall|j: int| t0.len() <= j < t1.len() implies lead_task(ir, i0, #[trigger] t1[j]) by {
                assert(cpushed(id, items, t1[j], j < t1.len() - 1));
                if let Task::Node(c) = t1[j] {
                    let k = choose|k: int| (if j < t1.len() - 1 { 1int } else { 0int }) <= k < items.len() && #[trigger] items[k] == c;
                    assert(is_child(&ir.nodes@[n].kind, c));
                    lemma_child_task(ir, i0, n, c);
                }
            }
            lemma_post_extend(ir, i0, t0, t1, e0, -1);
        }
    }
}

/// A group's node task: its `GroupExit`, then its child's node task.
pub(crate) proof fn lemma_group_step(ir: &Ir, i0: Seq<Inst>, t0: Seq<Task>, e0: Seq<u32>, kind: NodeKind, child: NodeId)
    requires
        post(ir, i0, t0, e0),
        kids_ok(ir, i0, kind),
        is_child(&kind, child),
    ensures
        post(ir, i0, t0.push(Task::GroupExit).push(Task::Node(child)), e0),
{
    lemma_push_but(ir, i0, t0, e0, -1, Task::GroupExit);
    lemma_push_but(ir, i0, t0.push(Task::GroupExit), e0, -1, Task::Node(child));
}

/// A capture group's node task: its `GroupExit`, its `RegSavePos`, its
/// `CaptureEnd`, then its child's node task.
pub(crate) proof fn lemma_capture_step(
    ir: &Ir,
    i0: Seq<Inst>,
    t0: Seq<Task>,
    e0: Seq<u32>,
    kind: NodeKind,
    child: NodeId,
    save: Inst,
    ce: Task,
)
    requires
        post(ir, i0, t0, e0),
        kids_ok(ir, i0, kind),
        is_child(&kind, child),
        save is RegSavePos,
        ce is CaptureEnd,
    ensures
        post(ir, i0.push(save), t0.push(Task::GroupExit).push(ce).push(Task::Node(child)), e0),
{
    let i1 = i0.push(save);
    lemma_push_but(ir, i0, t0, e0, -1, Task::GroupExit);
    lemma_emit(ir, i0, t0.push(Task::GroupExit), e0, -1, save);
    lemma_push_but(ir, i1, t0.push(Task::GroupExit), e0, -1, ce);
    lemma_push_but(ir, i1, t0.push(Task::GroupExit).push(ce), e0, -1, Task::Node(child));
}

/// The root of a pattern whose only UCP `\b` is its first item is a
/// sequence or that `\b`: so a node of another kind is not the root.
pub(crate) proof fn lemma_not_root(ir: &Ir, n: int)
    requires
        lead_only(ir),
        0 <= n < ir.nodes@.len(),
        !(ir.nodes@[n].kind is Concat),
        !ucp_word_node(ir, n),
    ensures
        n != ir.root.spec_index(),
{
    let l = first_item(ir)->Some_0.spec_index() as int;
    assert(lead_at(ir, l));
}

/// Auto-possessification keeps [`lead_only`]: it changes only repeats'
/// greed (`analysis::possess::same_but_greed`), so the IR the linear
/// engine's check lowered and the one the compiler compiles have the same
/// first item, kinds, children and reached nodes.
pub(crate) proof fn lemma_lead_greed(a: &Ir, b: &Ir)
    requires
        b.wf(),
        crate::analysis::possess::same_but_greed(a, b),
        lead_only(a),
    ensures
        lead_only(b),
{
    let root = b.root.spec_index() as int;
    let l = first_item(a)->Some_0.spec_index() as int;
    assert(lead_at(a, l));
    assert(b.nodes@[root].kind is Repeat == a.nodes@[root].kind is Repeat);
    if !(a.nodes@[root].kind is Repeat) {
        assert(b.nodes@[root] == a.nodes@[root]);
    }
    assert(first_item(b) == first_item(a));
    assert(b.nodes@[l] == a.nodes@[l]);
    assert forall|i: int| #[trigger] reached_by(b, i) && 0 <= i < b.nodes@.len() implies lead_kind(b.nodes@[i].kind) && (
    ucp_word_node(b, i) ==> i == l) by {
        super::prov::lemma_reached_greed(a, b, i);
        assert(b.nodes@[i].kind is Repeat == a.nodes@[i].kind is Repeat);
        if !(a.nodes@[i].kind is Repeat) {
            assert(b.nodes@[i] == a.nodes@[i]);
        }
    }
    assert forall|p: int, c: NodeId|
        #![trigger reached_by(b, p), is_child(&b.nodes@[p].kind, c)]
        reached_by(b, p) && 0 <= p < b.nodes@.len() && is_child(&b.nodes@[p].kind, c) && c.spec_index() == l implies p == root by {
        super::prov::lemma_reached_greed(a, b, p);
        assert(b.nodes@[p].kind is Repeat == a.nodes@[p].kind is Repeat);
        if a.nodes@[p].kind is Repeat {
            assert(b.nodes@[p].kind->Repeat_0.child == a.nodes@[p].kind->Repeat_0.child);
            assert(is_child(&a.nodes@[p].kind, c));
        } else {
            assert(b.nodes@[p] == a.nodes@[p]);
        }
    }
    assert(lead_at(b, l));
}

/// A reached node is of a kind the lowering takes, and is the pattern's
/// only UCP `\b` if it is one.
pub(crate) proof fn lemma_reached_kind(ir: &Ir, n: int)
    requires
        lead_only(ir),
        reached_by(ir, n),
        0 <= n < ir.nodes@.len(),
    ensures
        lead_kind(ir.nodes@[n].kind),
        ucp_word_node(ir, n) ==> n == lead_of(ir),
{
    let l = first_item(ir)->Some_0.spec_index() as int;
    assert(lead_at(ir, l));
}

} // verus!
