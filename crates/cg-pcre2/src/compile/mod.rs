//! The VM compiler: IR to [`Program`] (design 4.1, 4.3).
//!
//! One pass over the IR with an explicit work stack ([`Task`]), emitting
//! into growable `Vec`s; nothing recurses on the pattern's nesting
//! (design 6). Every jump is an instruction index, patched once its target
//! is known. The result is well formed by proof (`wf`, T3), and the
//! caller makes it a `VerifiedProgram` with `vm::verify::verify_compiled`.
//!
//! This module compiles the core language: characters, classes, `.`,
//! anchors, `\K`, alternation, groups and every quantifier. The other
//! nodes go to [`adv`], which also adds to capture groups (recursion
//! returns), alternations (`(*THEN)` markers), quantifiers and the end of
//! the pattern (its module documentation).
//!
//! Shapes (`body` is the quantified item's code):
//!
//! - Capture group `n`: `RegSavePos r; body; Capture { n, r }`, so the
//!   group is set when it closes (design 4.3).
//! - Alternation: `Split { a1, next }; a1; Jump end; next: ...; an; end:`.
//! - `x?`: `Split { body, end }; body; end:` (the branches swap when lazy).
//! - `x*`: `L: Split { body, end }; body; Jump L; end:`.
//! - `x+`: `L: body; Split { L, end }; end:`.
//! - `x{n,m}` otherwise: a counted loop on a register,
//!   `RegSet c 0; L: Repeat { c, n, m, exit: end }; RegIncr c; body;
//!   Jump L; end:`, so the program grows with the pattern, never with the
//!   counts. A fixed count `{n}` of a non-capturing group of anchors
//!   (`(?:^){100}`) is the group once (#1711).
//! - Possessive: the greedy loop between `AtomicStart` and `AtomicEnd`,
//!   except for the items below and `\R` and `\X`, which a possessive
//!   `RepeatOne` takes.
//! - A call possessive without limit from two on, `(?n){m,}+`: `m` plain
//!   calls, `RegSet c 0; L: RegIncr c; Recurse; Repeat { c, m, m, exit:
//!   E }; Jump L; E:`, then the possessive star of the call, as upstream's
//!   `m` copies of `OP_RECURSE` and `OP_BRAPOSZERO` (#2124).
//! - A one-character item (a character, caseless character, class,
//!   property, `.`, `\C`) under any quantifier but `{1}`:
//!   `RepeatOne { min, max, mode }; item`, which takes the run in one step
//!   and keeps one frame for backtracking (design 4.3), as upstream's
//!   `OP_STAR` and friends. A multi-unit UTF character is a one-character
//!   `Literal` item.
//!
//! An unbounded loop whose body can match the empty string saves the
//! position at the start of each iteration and leaves the loop after an
//! iteration that matched nothing (`NullCheck`), as upstream's `KETRMAX`
//! does. Upstream copies `x{n,}` as `n - 1` plain copies and then `x+`, so
//! the first `n - 1` iterations are not checked; a counted loop skips the
//! check while the counter is below `n` (a `Repeat` with `min == max == n`
//! is a branch on the counter). Bounded loops are never checked, as
//! upstream.

pub mod adv;
pub mod gseq;
pub(crate) mod lead;
pub(crate) mod measure;
pub mod prov;
pub mod subset;
pub(crate) mod work;

use crate::analysis::study::{case_pair, case_set};
use cg_pcre2_syntax::Width;
use cg_pcre2_syntax::ir::{
    Anchor, CharType, ClassSet, ClassShape, Greed, Ir, Node, NodeId, NodeKind, PropItem, Repeat,
    VerbKind, max_char_for,
};
use cg_pcre2_unicode::Property as UProp;

use crate::codes;
use crate::options::{CASELESS, EXTRA_ASCII_BSW, RecursionGuard, UCP, UTF};
use crate::regex::CompileError;
use crate::tables::Tables;
use crate::vm::verify::{MAX_CAPTURES, vec_try_reserve_exact};
use crate::vm::{
    self, Bsr, Class, ClassProp, CodeUnit, InPlace, Inst, Newline, Program, PropKind, Property,
    RepeatMode, Verb,
};

#[cfg(verus_keep_ghost)]
use crate::vm::verify::{
    balanced, calls_framed, can_fall_through, captures_disciplined, captures_framed, captures_into,
    counts_into, cscan, cstep, frame, group_ok, inst_next, inst_ok, list_ok, next_pc, pos_regs_fit,
    reg_ok, seq_prefix, tables_ok, target_ok, visible, wf,
};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::{Condition, children_below};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::subset::{Tok, tok_of};
#[cfg(verus_keep_ghost)]
use measure::{child_seq, fan, items_of, lemma_child_seq_below, lemma_fan, lemma_pw_mono, pw};
use vstd::prelude::*;

verus! {

// ---- the work stack's termination measure ----
//
// In a well-formed IR every child has a smaller index than its node. A
// node of index `k` weighs `B^k`, where `B` exceeds every node's number of
// children ([`cbase`]), so a node's children weigh less together than it
// does. A task weighs what it will still put on the stack: a node its own
// weight, an alternation's or per-branch lookbehind's next step the
// branches still to come, a conditional's assertion step its parts. The
// stack's weight ([`sw`]) never grows; when it stays the same, its ranks
// ([`sr`]) fall.

/// The weight base: above every node's fan-out and above four (a
/// conditional's children).
pub(crate) open spec fn cbase(ir: &Ir) -> nat {
    fan(ir.nodes@, ir.nodes@.len() as int) + 5
}

/// A node's weight; an id outside the arena weighs nothing (entering it
/// fails).
pub(crate) open spec fn cw(ir: &Ir, id: NodeId) -> nat {
    if id.spec_index() < ir.nodes@.len() {
        pw(cbase(ir), id.spec_index())
    } else {
        0
    }
}

/// The weights of a sequence of nodes.
pub(crate) open spec fn csum(ir: &Ir, s: Seq<NodeId>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        cw(ir, s[0]) + csum(ir, s.subrange(1, s.len() as int))
    }
}

/// The weights of `s` from `from` on.
pub(crate) open spec fn tail(ir: &Ir, s: Seq<NodeId>, from: int) -> nat {
    if 0 <= from < s.len() {
        csum(ir, s.subrange(from, s.len() as int))
    } else {
        0
    }
}

/// The kind of node `id`, if it is in the arena.
pub(crate) open spec fn kind_of(ir: &Ir, id: NodeId) -> Option<NodeKind> {
    if id.spec_index() < ir.nodes@.len() {
        Some(ir.nodes@[id.spec_index() as int].kind)
    } else {
        None
    }
}

/// An alternation's branches (none for another node).
pub(crate) open spec fn alts(ir: &Ir, id: NodeId) -> Seq<NodeId> {
    match kind_of(ir, id) {
        Some(NodeKind::Alternation(items)) => items@,
        _ => Seq::empty(),
    }
}

/// The branches of a lookaround's body alternation (none otherwise).
pub(crate) open spec fn look_alts(ir: &Ir, id: NodeId) -> Seq<NodeId> {
    match kind_of(ir, id) {
        Some(NodeKind::Lookaround(l)) => alts(ir, l.child),
        _ => Seq::empty(),
    }
}

/// A conditional's "no" branch weight.
pub(crate) open spec fn no_w(ir: &Ir, id: NodeId) -> nat {
    match kind_of(ir, id) {
        Some(NodeKind::Conditional(cd)) => match cd.no {
            Some(n) => cw(ir, n),
            None => 0,
        },
        _ => 0,
    }
}

/// A conditional's "yes" branch weight.
pub(crate) open spec fn yes_w(ir: &Ir, id: NodeId) -> nat {
    match kind_of(ir, id) {
        Some(NodeKind::Conditional(cd)) => cw(ir, cd.yes),
        _ => 0,
    }
}

/// A conditional's assertion, "yes" and "no" weights.
pub(crate) open spec fn cond_w(ir: &Ir, id: NodeId) -> nat {
    match kind_of(ir, id) {
        Some(NodeKind::Conditional(cd)) => (match cd.cond {
            Condition::Assertion { assertion, .. } => cw(ir, assertion),
            _ => 0,
        }) + cw(ir, cd.yes) + no_w(ir, id),
        _ => 0,
    }
}

/// What a task will still put on the stack.
pub(crate) open spec fn tw(ir: &Ir, t: Task) -> nat {
    match t {
        Task::Node(id) => cw(ir, id),
        Task::AltNext { node, index, .. } => tail(ir, alts(ir, node), index + 1),
        Task::Adv(a) => match a {
            adv::AdvTask::CondAssertion { cond } => cond_w(ir, cond),
            adv::AdvTask::CondNo { cond, .. } => no_w(ir, cond),
            adv::AdvTask::BehindNext { look, index, .. } => tail(ir, look_alts(ir, look), index + 1),
            _ => 0,
        },
        _ => 0,
    }
}

/// Twice the branches still to come.
pub(crate) open spec fn left2(len: nat, index: int) -> nat {
    if index < len {
        (2 * (len - index)) as nat
    } else {
        0
    }
}

/// A task's rank: the chain steps still to come, for a step that moves its
/// weight onto the stack unchanged.
pub(crate) open spec fn tr(ir: &Ir, t: Task) -> nat {
    match t {
        Task::AltNext { node, index, .. } => left2(alts(ir, node).len(), index as int),
        Task::Adv(a) => match a {
            adv::AdvTask::CondNo { .. } => 2,
            adv::AdvTask::BehindNext { look, index, .. } => left2(look_alts(ir, look).len(), index as int),
            _ => 0,
        },
        _ => 0,
    }
}

/// The stack's weight.
pub(crate) open spec fn sw(ir: &Ir, s: Seq<Task>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        sw(ir, s.drop_last()) + tw(ir, s.last())
    }
}

/// The stack's ranks, one more per task.
pub(crate) open spec fn sr(ir: &Ir, s: Seq<Task>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        sr(ir, s.drop_last()) + tr(ir, s.last()) + 1
    }
}

proof fn lemma_push(ir: &Ir, s: Seq<Task>, t: Task)
    ensures
        sw(ir, s.push(t)) == sw(ir, s) + tw(ir, t),
        sr(ir, s.push(t)) == sr(ir, s) + tr(ir, t) + 1,
{
    assert(s.push(t).drop_last() =~= s);
}

/// PW7: the compiler's potential, what its waiting work may still cost:
/// its tasks' ([`work::phi`]), and one for each exit jump and call still
/// to patch (`alt_end`, `adv::behind_next` and `adv::finish` patch them).
pub(crate) open spec fn cpot<U>(c: Compiler<'_, U>) -> int {
    (work::phi(c.ir, c.tasks@) + c.exits@.len() + c.adv.exits@.len() + c.adv.calls@.len()) as int
}

/// PW7: a step from `c0` (meter at `n0`) to `c1` (at `n1`) within budget
/// `b`: what it counted and left waiting, or on failure (`!ok`) what it
/// counted, is within `c0`'s potential and `b`.
pub(crate) open spec fn paid<U>(c0: Compiler<'_, U>, c1: Compiler<'_, U>, n0: nat, n1: nat, ok: bool, b: int) -> bool {
    if ok {
        n1 + cpot(c1) <= n0 + cpot(c0) + b
    } else {
        n1 <= n0 + cpot(c0) + b
    }
}

/// PW7 (#1168): [`paid`] with one more step for each `Capture` that
/// `(*ACCEPT)` emitted in the step ([`adv::close_open_groups`]), counted
/// on a second meter from `k0` to `k1`; on success or failure they are
/// instructions the step added.
pub(crate) open spec fn paid_closes<U>(
    c0: Compiler<'_, U>,
    c1: Compiler<'_, U>,
    n0: nat,
    n1: nat,
    k0: nat,
    k1: nat,
    ok: bool,
    b: int,
) -> bool {
    &&& k0 <= k1
    &&& k1 - k0 <= c1.prog.insts@.len() - c0.prog.insts@.len()
    &&& closes_capped(k0, k1, c0.prog.insts@.len())
    &&& paid(c0, c1, n0, n1, ok, b + (k1 - k0))
}

/// PW7 (#1168): the most instructions a program holds, `2^32`: an emit
/// succeeds only at an index a `u32` holds ([`Compiler::pc`]).
pub(crate) open spec fn code_cap() -> nat {
    u32::MAX as nat + 1
}

/// PW7 (#1168): closes counted from `k0` to `k1`, on success or failure,
/// from a program of `l0` instructions: none, or each an instruction
/// emitted after them, so at most [`code_cap`] less `l0`.
pub(crate) open spec fn closes_capped(k0: nat, k1: nat, l0: nat) -> bool {
    k1 == k0 || k1 - k0 <= code_cap() - l0
}

/// A node below `k` weighs at most `B^(k - 1)`.
proof fn lemma_cw_below(ir: &Ir, id: NodeId, k: int)
    requires
        id.spec_index() < k <= ir.nodes@.len(),
    ensures
        cw(ir, id) <= pw(cbase(ir), (k - 1) as nat),
{
    lemma_pw_mono(cbase(ir), id.spec_index(), (k - 1) as nat);
}

/// Nodes below `k` weigh at most `B^(k - 1)` each.
proof fn lemma_csum_below(ir: &Ir, s: Seq<NodeId>, k: int)
    requires
        0 < k <= ir.nodes@.len(),
        forall|j: int| 0 <= j < s.len() ==> (#[trigger] s[j]).spec_index() < k,
    ensures
        csum(ir, s) <= s.len() * pw(cbase(ir), (k - 1) as nat),
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.subrange(1, s.len() as int);
        assert forall|j: int| 0 <= j < t.len() implies (#[trigger] t[j]).spec_index() < k by {
            assert(t[j] == s[j + 1]);
        }
        lemma_csum_below(ir, t, k);
        lemma_cw_below(ir, s[0], k);
        assert(s.len() * pw(cbase(ir), (k - 1) as nat) == pw(cbase(ir), (k - 1) as nat) + t.len() * pw(
            cbase(ir),
            (k - 1) as nat,
        )) by (nonlinear_arith)
            requires
                s.len() == t.len() + 1,
        ;
    }
}

/// Fewer than `B` children below `k` weigh less than node `k`.
proof fn lemma_lighter(ir: &Ir, k: int, total: nat, m: nat)
    requires
        0 < k < ir.nodes@.len(),
        m < cbase(ir),
        total <= m * pw(cbase(ir), (k - 1) as nat),
    ensures
        total < pw(cbase(ir), k as nat),
{
    let b = cbase(ir);
    let p = pw(b, (k - 1) as nat);
    assert(pw(b, k as nat) == b * p);
    assert(p >= 1) by {
        lemma_pw_mono(b, 0, (k - 1) as nat);
    }
    assert(m * p < b * p) by (nonlinear_arith)
        requires
            m < b,
            p >= 1,
    ;
}

/// A sequence's weight is its first node's and the rest's.
proof fn lemma_tail_step(ir: &Ir, s: Seq<NodeId>, from: int)
    requires
        0 <= from < s.len(),
    ensures
        tail(ir, s, from) == cw(ir, s[from]) + tail(ir, s, from + 1),
{
    let t = s.subrange(from, s.len() as int);
    assert(t.subrange(1, t.len() as int) =~= s.subrange(from + 1, s.len() as int));
    assert(t[0] == s[from]);
    assert(csum(ir, t) == cw(ir, t[0]) + csum(ir, t.subrange(1, t.len() as int)));
    if from + 1 == s.len() {
        assert(t.subrange(1, t.len() as int) =~= Seq::<NodeId>::empty());
    }
}

/// The children of a sequence or alternation node weigh less than it.
proof fn lemma_items_lighter(ir: &Ir, k: int, items: Seq<NodeId>)
    requires
        ir.wf(),
        0 <= k < ir.nodes@.len(),
        (ir.nodes@[k].kind matches NodeKind::Concat(v) && v@ == items) || (ir.nodes@[k].kind matches NodeKind::Alternation(v) && v@ == items),
    ensures
        csum(ir, items) < pw(cbase(ir), k as nat),
{
    let kind = ir.nodes@[k].kind;
    assert(children_below(&kind, k));
    if items.len() == 0 {
        lemma_pw_mono(cbase(ir), 0, k as nat);
    } else {
        assert(k > 0) by {
            assert(items[0].spec_index() < k);
        }
        lemma_csum_below(ir, items, k);
        lemma_fan(ir.nodes@, ir.nodes@.len() as int, k);
        assert(items_of(&kind) == items.len());
        lemma_lighter(ir, k, csum(ir, items), items.len());
    }
}

/// The items of a reached sequence or alternation node are reached.
proof fn lemma_kids_reached(ir: &Ir, k: int, items: Seq<NodeId>)
    requires
        prov::reached_by(ir, k),
        0 <= k < ir.nodes@.len(),
        (ir.nodes@[k].kind matches NodeKind::Concat(v) && v@ == items) || (ir.nodes@[k].kind matches NodeKind::Alternation(v) && v@ == items),
    ensures
        forall|i: int| 0 <= i < items.len() ==> prov::reached_by(ir, (#[trigger] items[i]).spec_index() as int),
{
    assert forall|i: int| 0 <= i < items.len() implies prov::reached_by(ir, (#[trigger] items[i]).spec_index() as int) by {
        assert(cg_pcre2_syntax::ir::is_child(&ir.nodes@[k].kind, items[i]));
        prov::lemma_reached_child(ir, k, items[i]);
    }
}

/// Up to four children below `k` weigh less than node `k`.
proof fn lemma_few_lighter(ir: &Ir, k: int, a: NodeId, b: NodeId, c: NodeId, d: NodeId, total: nat)
    requires
        0 < k < ir.nodes@.len(),
        total <= cw(ir, a) + cw(ir, b) + cw(ir, c) + cw(ir, d),
        a.spec_index() < k || cw(ir, a) == 0,
        b.spec_index() < k || cw(ir, b) == 0,
        c.spec_index() < k || cw(ir, c) == 0,
        d.spec_index() < k || cw(ir, d) == 0,
    ensures
        total < pw(cbase(ir), k as nat),
{
    let p = pw(cbase(ir), (k - 1) as nat);
    if a.spec_index() < k {
        lemma_cw_below(ir, a, k);
    }
    if b.spec_index() < k {
        lemma_cw_below(ir, b, k);
    }
    if c.spec_index() < k {
        lemma_cw_below(ir, c, k);
    }
    if d.spec_index() < k {
        lemma_cw_below(ir, d, k);
    }
    lemma_lighter(ir, k, total, 4);
}

/// A node weighs at least one.
pub(crate) proof fn lemma_cw_pos(ir: &Ir, id: NodeId)
    requires
        id.spec_index() < ir.nodes@.len(),
    ensures
        cw(ir, id) >= 1,
{
    lemma_pw_mono(cbase(ir), 0, id.spec_index());
}

/// A child weighs less than its node.
pub(crate) proof fn lemma_one_lighter(ir: &Ir, child: NodeId, id: NodeId)
    requires
        child.spec_index() < id.spec_index() < ir.nodes@.len(),
    ensures
        cw(ir, child) < cw(ir, id),
{
    let k = id.spec_index() as int;
    lemma_cw_below(ir, child, k);
    lemma_lighter(ir, k, cw(ir, child), 1);
}

/// A later suffix of a sequence weighs no more.
pub(crate) proof fn lemma_tail_mono(ir: &Ir, s: Seq<NodeId>, a: int, b: int)
    requires
        0 <= a <= b <= s.len(),
    ensures
        tail(ir, s, b) <= tail(ir, s, a),
    decreases b - a,
{
    if a < b {
        lemma_tail_step(ir, s, a);
        lemma_tail_mono(ir, s, a + 1, b);
    }
}

/// A sequence's weight from its start is its whole weight.
pub(crate) proof fn lemma_tail_all(ir: &Ir, s: Seq<NodeId>)
    ensures
        tail(ir, s, 0) == csum(ir, s),
{
    if s.len() > 0 {
        assert(s.subrange(0, s.len() as int) =~= s);
    }
}

/// A conditional's parts weigh less than it.
pub(crate) proof fn lemma_cond_lighter(ir: &Ir, id: NodeId)
    requires
        ir.wf(),
        id.spec_index() < ir.nodes@.len(),
    ensures
        kind_of(ir, id) matches Some(NodeKind::Conditional(cd)) ==> {
            &&& no_w(ir, id) + yes_w(ir, id) < cw(ir, id)
            &&& cond_w(ir, id) < cw(ir, id)
            &&& (cd.cond matches Condition::Assertion { callout: Some(co), .. } ==> cond_w(ir, id) + cw(ir, co) < cw(ir, id))
        },
{
    let k = id.spec_index() as int;
    match kind_of(ir, id) {
        Some(NodeKind::Conditional(cd)) => {
            assert(children_below(&ir.nodes@[k].kind, k));
            assert(k > 0);
            let a = match cd.cond {
                Condition::Assertion { assertion, .. } => assertion,
                _ => cd.yes,
            };
            let co = match cd.cond {
                Condition::Assertion { callout: Some(x), .. } => x,
                _ => cd.yes,
            };
            let n = match cd.no {
                Some(x) => x,
                None => cd.yes,
            };
            let extra = match cd.cond {
                Condition::Assertion { callout: Some(x), .. } => cw(ir, x),
                _ => 0,
            };
            lemma_few_lighter(ir, k, a, cd.yes, n, co, cond_w(ir, id) + extra);
            lemma_few_lighter(ir, k, a, cd.yes, n, co, cond_w(ir, id));
            lemma_few_lighter(ir, k, a, cd.yes, n, co, no_w(ir, id) + yes_w(ir, id));
        },
        _ => {},
    }
}

/// A lookaround's body branches weigh less than it.
pub(crate) proof fn lemma_look_lighter(ir: &Ir, id: NodeId)
    requires
        ir.wf(),
        id.spec_index() < ir.nodes@.len(),
        kind_of(ir, id) matches Some(NodeKind::Lookaround(_)),
    ensures
        tail(ir, look_alts(ir, id), 0) < cw(ir, id),
{
    let k = id.spec_index() as int;
    assert(children_below(&ir.nodes@[k].kind, k));
    lemma_tail_all(ir, look_alts(ir, id));
    match ir.nodes@[k].kind {
        NodeKind::Lookaround(l) => {
            let ck = l.child.spec_index() as int;
            lemma_one_lighter(ir, l.child, id);
            match ir.nodes@[ck].kind {
                NodeKind::Alternation(v) => lemma_items_lighter(ir, ck, v@),
                _ => {},
            }
        },
        _ => {},
    }
}


/// A node's children (in `for_each_child`'s order) weigh less together
/// than it does.
pub(crate) proof fn lemma_kids_lighter(ir: &Ir, id: NodeId)
    requires
        ir.wf(),
        id.spec_index() < ir.nodes@.len(),
    ensures
        csum(ir, child_seq(&ir.nodes@[id.spec_index() as int].kind)) < cw(ir, id),
{
    let k = id.spec_index() as int;
    let kind = ir.nodes@[k].kind;
    let s = child_seq(&kind);
    assert(children_below(&kind, k));
    lemma_child_seq_below(&kind, k);
    lemma_cw_pos(ir, id);
    if s.len() == 0 {
        assert(s =~= Seq::<NodeId>::empty());
    } else {
        assert(k > 0) by {
            assert(s[0].spec_index() < k);
        }
        assert forall|j: int| 0 <= j < s.len() implies (#[trigger] s[j]).spec_index() < k by {}
        lemma_csum_below(ir, s, k);
        lemma_fan(ir.nodes@, ir.nodes@.len() as int, k);
        match kind {
            NodeKind::Concat(v) => assert(items_of(&kind) == s.len()),
            NodeKind::Alternation(v) => assert(items_of(&kind) == s.len()),
            _ => assert(s.len() <= 4),
        }
        lemma_lighter(ir, k, csum(ir, s), s.len());
    }
}

/// The weight of a walk's stack of (node, owner) entries.
pub(crate) open spec fn stack_w(ir: &Ir, s: Seq<(NodeId, Option<NodeId>)>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        stack_w(ir, s.drop_last()) + cw(ir, s.last().0)
    }
}

pub(crate) proof fn lemma_stack_push(ir: &Ir, s: Seq<(NodeId, Option<NodeId>)>, e: (NodeId, Option<NodeId>))
    ensures
        stack_w(ir, s.push(e)) == stack_w(ir, s) + cw(ir, e.0),
{
    assert(s.push(e).drop_last() =~= s);
}

// ---- operands in range (verus/theorems/T3.md, "The compiler") ----
//
// What `verify`'s `inst_ok` asks of an instruction splits in two: its
// operands ([`ops_ok`]: side-table indices, groups, registers, slots and
// ordered bounds), which hold from the moment it is emitted, and its links
// ([`links_ok`]: jump targets and what follows it), which hold only once
// the program is finished ([`lemma_inst_ok_split`]). The compiler keeps
// the first for every instruction it has emitted, every instruction a
// task will emit and every open capture group ([`Compiler::ops_inv`]).
// The program only grows ([`grows`]), so an operand in range stays in
// range.

/// The operands of `inst` are in range in `p`: what [`inst_ok`] asks of
/// it but its jump targets and its successor.
pub open spec fn ops_ok<U>(p: &Program<U>, inst: Inst) -> bool {
    match inst {
        Inst::Literal(i) => i < p.literals@.len() && p.literals@[i as int]@.len() > 0,
        Inst::Class(i) => i < p.classes@.len(),
        Inst::CaselessSet(i) => i < p.sets@.len(),
        Inst::RegSet { reg, .. } => reg_ok(p, reg),
        Inst::RegIncr { reg } => reg_ok(p, reg),
        Inst::RegSavePos { reg } => reg_ok(p, reg),
        Inst::ScriptRun { reg } => reg_ok(p, reg),
        Inst::Repeat { reg, min, max, .. } => reg_ok(p, reg) && min <= max,
        Inst::NullCheck { reg, .. } => reg_ok(p, reg),
        Inst::Save(slot) => slot < 2 * (p.captures + 1),
        Inst::Capture { group, reg } => 1 <= group <= p.captures && reg_ok(p, reg),
        Inst::RepeatOne { min, max, .. } => min <= max,
        Inst::Backref { group, .. } => group_ok(p, group),
        Inst::BackrefCaseless { group, .. } => group_ok(p, group),
        Inst::BackrefList { list, .. } => list_ok(p, list),
        Inst::BackrefListCaseless { list, .. } => list_ok(p, list),
        Inst::LookStart { look, .. } => match look.kind {
            vm::LookKind::Ahead => true,
            vm::LookKind::Behind { min, max } => min <= max,
            vm::LookKind::ScanSubstring { list } => list_ok(p, list),
        },
        Inst::Recurse { group, returns, .. } => group_ok(p, group) && (returns matches Some(l)
            ==> list_ok(p, l)),
        Inst::GroupEnd { group } => group_ok(p, group),
        Inst::Cond { cond, .. } => match cond {
            vm::Condition::Group(g) => group_ok(p, g),
            vm::Condition::RecursionGroup(g) => group_ok(p, g),
            vm::Condition::GroupList(l) => list_ok(p, l),
            vm::Condition::RecursionList(l) => list_ok(p, l),
            vm::Condition::Recursion => true,
        },
        Inst::Verb { name, .. } => name matches Some(n) ==> n < p.verb_names@.len(),
        Inst::Callout(i) => i < p.callouts@.len(),
        // #1825, VS-nlw: as `inst_ok`, never in a VM program.
        Inst::LiteralAlt { .. } | Inst::BackrefWide { .. } | Inst::AnyWide { .. } | Inst::PropWide { .. } | Inst::NlWide => false,
        _ => true,
    }
}

/// The rest of [`inst_ok`] for the instruction at `pc`: its jump targets
/// exist, a `LookStart`'s end is after it, and a `RepeatOne` is followed
/// by an item it can repeat.
pub(crate) open spec fn links_ok<U>(p: &Program<U>, pc: int) -> bool {
    match p.insts@[pc] {
        Inst::Split { first, second } => target_ok(p, first) && target_ok(p, second),
        Inst::Jump(t) => target_ok(p, t),
        Inst::Repeat { exit, .. } => target_ok(p, exit),
        Inst::NullCheck { exit, .. } => target_ok(p, exit),
        Inst::RepeatOne { .. } => {
            &&& pc + 1 < p.insts@.len()
            &&& (p.insts@[pc + 1].repeatable() || p.insts@[pc + 1] is ExtGrapheme)
        },
        Inst::LookStart { end, cond_no, .. } => {
            &&& target_ok(p, end)
            &&& pc < end
            &&& (cond_no matches Some(no) ==> target_ok(p, no))
        },
        Inst::Recurse { target, .. } => target_ok(p, target),
        Inst::Cond { no, .. } => target_ok(p, no),
        _ => true,
    }
}

/// [`inst_ok`] is exactly [`ops_ok`] and [`links_ok`].
pub(crate) proof fn lemma_inst_ok_split<U>(p: &Program<U>, pc: int)
    ensures
        inst_ok(p, pc) == (ops_ok(p, p.insts@[pc]) && links_ok(p, pc)),
{
}

/// The jump targets of the instruction at `pc` exist: [`links_ok`] but a
/// `LookStart`'s end being after it and a `RepeatOne`'s item.
pub open spec fn targets_ok<U>(p: &Program<U>, pc: int) -> bool {
    match p.insts@[pc] {
        Inst::Split { first, second } => target_ok(p, first) && target_ok(p, second),
        Inst::Jump(t) => target_ok(p, t),
        Inst::Repeat { exit, .. } => target_ok(p, exit),
        Inst::NullCheck { exit, .. } => target_ok(p, exit),
        Inst::LookStart { end, cond_no, .. } => target_ok(p, end) && (cond_no matches Some(no)
            ==> target_ok(p, no)),
        Inst::Recurse { target, .. } => target_ok(p, target),
        Inst::Cond { no, .. } => target_ok(p, no),
        _ => true,
    }
}

/// The rest of [`links_ok`]: a `LookStart`'s end is after it, and a
/// `RepeatOne` is followed by an item it can repeat.
pub open spec fn order_ok<U>(p: &Program<U>, pc: int) -> bool {
    &&& item_after(p.insts@, pc)
    &&& (p.insts@[pc] matches Inst::LookStart { end, .. } ==> pc < end)
}

/// A `RepeatOne` at `pc` is followed by an item it can repeat: the
/// `RepeatOne` half of [`order_ok`].
pub open spec fn item_after(insts: Seq<Inst>, pc: int) -> bool {
    insts[pc] is RepeatOne ==> {
        &&& pc + 1 < insts.len()
        &&& (insts[pc + 1].repeatable() || insts[pc + 1] is ExtGrapheme)
    }
}

/// `inst` has jump targets the compiler patches: what every patch site
/// holds. None of them is an item a `RepeatOne` repeats.
pub(crate) open spec fn patchable(inst: Inst) -> bool {
    inst is Split || inst is Jump || inst is Repeat || inst is LookStart || inst is Recurse || inst is Cond
}

/// `a` and `b` are the same kind of patchable instruction: a patch
/// changes an instruction's targets, never its kind.
pub(crate) open spec fn same_kind(a: Inst, b: Inst) -> bool {
    ||| (a is Split && b is Split)
    ||| (a is Jump && b is Jump)
    ||| (a is Repeat && b is Repeat)
    ||| (a is LookStart && b is LookStart)
    ||| (a is Recurse && b is Recurse)
    ||| (a is Cond && b is Cond)
}

/// A patch of a `LookStart` keeps its end: only the task that closes it
/// sets the end ([`Compiler::close_look`]).
pub(crate) open spec fn keeps_end(old: Inst, inst: Inst) -> bool {
    match (old, inst) {
        (Inst::LookStart { end: kept, .. }, Inst::LookStart { end, .. }) => kept == end,
        _ => true,
    }
}

/// Position `at` holds a `Jump`.
pub(crate) open spec fn jump_at(insts: Seq<Inst>, at: int) -> bool {
    0 <= at < insts.len() && insts[at] is Jump
}

/// Position `at` holds a `Split`.
pub(crate) open spec fn split_at(insts: Seq<Inst>, at: int) -> bool {
    0 <= at < insts.len() && insts[at] is Split
}

/// Position `at` holds what a `Land` patches: a `Jump` or a `Cond`.
pub(crate) open spec fn land_at(insts: Seq<Inst>, at: int) -> bool {
    jump_at(insts, at) || (0 <= at < insts.len() && insts[at] is Cond)
}

/// The patch positions a task holds without reading back what is there
/// first, with the kind each holds: an optional item's `Split`, a star's
/// head (a `Split`), a `Land`'s `Jump` or `Cond`, and a false condition's
/// `Jump`.
pub(crate) open spec fn task_patch(insts: Seq<Inst>, t: Task) -> bool {
    match t {
        Task::LoopEnd(Loop::Optional { split, .. }) => split_at(insts, split as int),
        Task::LoopEnd(Loop::Star { head, .. }) => split_at(insts, head as int),
        Task::Adv(adv::AdvTask::Land { at }) => land_at(insts, at as int),
        Task::Adv(adv::AdvTask::CondNo { site: adv::Site::Jump(at), .. }) => jump_at(insts, at as int),
        _ => true,
    }
}

/// Every patch position the compiler holds (the alternations' and the
/// per-branch lookbehinds' exit jumps, and the tasks') holds the kind of
/// instruction it patches.
pub(crate) open spec fn patches_ok(insts: Seq<Inst>, tasks: Seq<Task>, exits: Seq<u32>, adv_exits: Seq<u32>) -> bool {
    &&& forall|k: int| 0 <= k < exits.len() ==> jump_at(insts, #[trigger] exits[k] as int)
    &&& forall|k: int| 0 <= k < adv_exits.len() ==> jump_at(insts, #[trigger] adv_exits[k] as int)
    &&& forall|k: int| 0 <= k < tasks.len() ==> task_patch(insts, #[trigger] tasks[k])
}

/// Every patchable instruction of `a` is one of the same kind in `b`.
pub(crate) open spec fn keeps_patches(a: Seq<Inst>, b: Seq<Inst>) -> bool {
    forall|x: int| 0 <= x < a.len() && patchable(#[trigger] a[x]) ==> x < b.len() && same_kind(a[x], b[x])
}

/// Patch positions keep their kinds as instructions are appended.
proof fn lemma_patches_push(insts: Seq<Inst>, extra: Seq<Inst>, tasks: Seq<Task>, exits: Seq<u32>, adv_exits: Seq<u32>)
    requires
        patches_ok(insts, tasks, exits, adv_exits),
    ensures
        patches_ok(insts + extra, tasks, exits, adv_exits),
{
    let q = insts + extra;
    assert forall|at: int| 0 <= at < insts.len() implies #[trigger] q[at] == insts[at] by {}
    assert forall|k: int| 0 <= k < tasks.len() implies task_patch(q, #[trigger] tasks[k]) by {
        assert(task_patch(insts, tasks[k]));
    }
}

/// Patch positions keep their kinds when one is patched with its kind.
proof fn lemma_patches_update(insts: Seq<Inst>, at: int, inst: Inst, tasks: Seq<Task>, exits: Seq<u32>, adv_exits: Seq<u32>)
    requires
        patches_ok(insts, tasks, exits, adv_exits),
        0 <= at < insts.len(),
        same_kind(insts[at], inst),
    ensures
        patches_ok(insts.update(at, inst), tasks, exits, adv_exits),
        keeps_patches(insts, insts.update(at, inst)),
{
    let q = insts.update(at, inst);
    assert forall|x: int| 0 <= x < insts.len() && x != at implies #[trigger] q[x] == insts[x] by {}
    assert forall|k: int| 0 <= k < tasks.len() implies task_patch(q, #[trigger] tasks[k]) by {
        assert(task_patch(insts, tasks[k]));
    }
}

// ---- lookaround ends (verus/theorems/T3.md, "The compiler") ----
//
// A `LookStart` is emitted with the placeholder end 0 together with the
// task that patches it ([`Compiler::emit_look`]), and that task patches
// it to the index of its `LookEnd` ([`Compiler::close_look`]). So every
// `LookStart` has its end after it or a task waiting to patch it
// ([`looks_ok`]); `run` pops a task before running it, so while one runs
// the invariant counts it as waiting ([`Compiler::ops_inv_with`]).

/// `t` patches the end of the `LookStart` at `at`.
pub(crate) open spec fn look_task(t: Task, at: int) -> bool {
    match t {
        Task::Adv(adv::AdvTask::LookEnd { start }) => start == at,
        Task::Adv(adv::AdvTask::BehindNext { inner, .. }) => inner == at,
        _ => false,
    }
}

/// A task waiting will patch the end of the `LookStart` at `at`.
pub(crate) open spec fn look_waits(tasks: Seq<Task>, at: int) -> bool {
    exists|k: int| 0 <= k < tasks.len() && look_task(#[trigger] tasks[k], at)
}

/// The `LookStart` at `i`, if one is there, has its end after it or a
/// task waiting to patch it.
pub(crate) open spec fn look_ok_at(insts: Seq<Inst>, tasks: Seq<Task>, i: int) -> bool {
    insts[i] matches Inst::LookStart { end, .. } ==> (i < end || look_waits(tasks, i))
}

/// [`look_ok_at`] of every instruction.
pub(crate) open spec fn looks_ok(insts: Seq<Inst>, tasks: Seq<Task>) -> bool {
    forall|i: int| 0 <= i < insts.len() ==> #[trigger] look_ok_at(insts, tasks, i)
}

/// A waiting task still waits with another pushed above it.
proof fn lemma_looks_task(insts: Seq<Inst>, tasks: Seq<Task>, t: Task)
    requires
        looks_ok(insts, tasks),
    ensures
        looks_ok(insts, tasks.push(t)),
{
    let q = tasks.push(t);
    assert forall|i: int| 0 <= i < insts.len() implies #[trigger] look_ok_at(insts, q, i) by {
        assert(look_ok_at(insts, tasks, i));
        if look_waits(tasks, i) {
            let k = choose|k: int| 0 <= k < tasks.len() && look_task(#[trigger] tasks[k], i);
            assert(q[k] == tasks[k]);
        }
    }
}

/// A task that patches no `LookStart` is not needed as a witness.
proof fn lemma_looks_drop(insts: Seq<Inst>, tasks: Seq<Task>, t: Task)
    requires
        looks_ok(insts, tasks.push(t)),
        forall|at: int| !look_task(t, at),
    ensures
        looks_ok(insts, tasks),
{
    let q = tasks.push(t);
    assert forall|i: int| 0 <= i < insts.len() implies #[trigger] look_ok_at(insts, tasks, i) by {
        assert(look_ok_at(insts, q, i));
        if look_waits(q, i) {
            let k = choose|k: int| 0 <= k < q.len() && look_task(#[trigger] q[k], i);
            assert(k < tasks.len());
            assert(q[k] == tasks[k]);
        }
    }
}

/// Appending instructions other than `LookStart` keeps [`looks_ok`].
proof fn lemma_looks_insts(insts: Seq<Inst>, extra: Seq<Inst>, tasks: Seq<Task>)
    requires
        looks_ok(insts, tasks),
        forall|j: int| 0 <= j < extra.len() ==> !(#[trigger] extra[j] is LookStart),
    ensures
        looks_ok(insts + extra, tasks),
{
    let q = insts + extra;
    assert forall|i: int| 0 <= i < q.len() implies #[trigger] look_ok_at(q, tasks, i) by {
        if i < insts.len() {
            assert(q[i] == insts[i]);
            assert(look_ok_at(insts, tasks, i));
        } else {
            assert(q[i] == extra[i - insts.len()]);
        }
    }
}

/// A patch that keeps the kind, and a `LookStart`'s end, keeps
/// [`looks_ok`].
proof fn lemma_looks_update(insts: Seq<Inst>, at: int, inst: Inst, tasks: Seq<Task>)
    requires
        looks_ok(insts, tasks),
        0 <= at < insts.len(),
        same_kind(insts[at], inst),
        keeps_end(insts[at], inst),
    ensures
        looks_ok(insts.update(at, inst), tasks),
{
    let q = insts.update(at, inst);
    assert forall|i: int| 0 <= i < q.len() implies #[trigger] look_ok_at(q, tasks, i) by {
        assert(look_ok_at(insts, tasks, i));
    }
}

/// The running task `t` patches the `LookStart` at `s` to an end after
/// it, after which it is not needed as a witness.
proof fn lemma_looks_close(insts: Seq<Inst>, tasks: Seq<Task>, t: Task, s: int, inst: Inst)
    requires
        looks_ok(insts, tasks.push(t)),
        look_task(t, s),
        0 <= s < insts.len(),
        inst matches Inst::LookStart { end, .. } && s < end,
    ensures
        looks_ok(insts.update(s, inst), tasks),
{
    let q = insts.update(s, inst);
    let w = tasks.push(t);
    assert forall|i: int| 0 <= i < q.len() implies #[trigger] look_ok_at(q, tasks, i) by {
        if i != s {
            assert(look_ok_at(insts, w, i));
            if look_waits(w, i) && !(i < insts[i]->LookStart_end) {
                let k = choose|k: int| 0 <= k < w.len() && look_task(#[trigger] w[k], i);
                assert(k < tasks.len());
                assert(w[k] == tasks[k]);
            }
        }
    }
}

/// A `LookStart` appended with the task that patches it keeps
/// [`looks_ok`].
proof fn lemma_looks_open(insts: Seq<Inst>, inst: Inst, tasks: Seq<Task>, t: Task)
    requires
        looks_ok(insts, tasks),
        look_task(t, insts.len() as int),
    ensures
        looks_ok(insts.push(inst), tasks.push(t)),
{
    let q = insts.push(inst);
    let w = tasks.push(t);
    lemma_looks_task(insts, tasks, t);
    assert forall|i: int| 0 <= i < q.len() implies #[trigger] look_ok_at(q, w, i) by {
        if i < insts.len() {
            assert(q[i] == insts[i]);
            assert(look_ok_at(insts, w, i));
        } else {
            assert(w[tasks.len() as int] == t);
        }
    }
}

// ---- begin/end balance (verus/theorems/T3.md, "The compiler") ----
//
// `verify`'s `balanced` scans the program with a stack of open begins
// (`open_after`), each `LookStart` carrying its end, which the compiler
// patches only when the `LookEnd` comes. So the compiler keeps its own
// scan, [`gscan`], whose stack holds where each `LookStart` is, not its
// end, and reads the end only when a `LookEnd` closes it. The begins open
// are the closing tasks waiting on the task stack, in the same order
// ([`balance_ok`]): every begin is emitted together with the task that
// closes it ([`Compiler::emit_atomic`], [`Compiler::emit_look`]), and a
// task runs only once every task above it has. At the end no task waits,
// so nothing is open, and [`lemma_gscan_open_after`] turns the scan into
// `open_after`'s.

/// The `LookStart` at `b` (an open begin) closes at a `LookEnd` at `pc`:
/// it is before `pc` and its end is `pc`.
pub(crate) open spec fn look_closes(insts: Seq<Inst>, b: Option<int>, pc: int) -> bool {
    match b {
        Some(s) => 0 <= s < pc && match insts[s] {
            Inst::LookStart { end, .. } => end == pc,
            _ => false,
        },
        None => false,
    }
}

/// The instruction at `pc`'s effect on the open begins: `None` for an
/// atomic group, `Some(s)` for the `LookStart` at `s`. `None` when an end
/// does not match.
pub(crate) open spec fn gstep(insts: Seq<Inst>, st: Seq<Option<int>>, pc: int) -> Option<Seq<Option<int>>> {
    match insts[pc] {
        Inst::AtomicStart => Some(st.push(None)),
        Inst::LookStart { .. } => Some(st.push(Some(pc))),
        Inst::AtomicEnd => if st.len() > 0 && st.last() is None {
            Some(st.drop_last())
        } else {
            None
        },
        Inst::LookEnd => if st.len() > 0 && look_closes(insts, st.last(), pc) {
            Some(st.drop_last())
        } else {
            None
        },
        _ => Some(st),
    }
}

/// The begins open after the first `n` instructions.
pub(crate) open spec fn gscan(insts: Seq<Inst>, n: nat) -> Option<Seq<Option<int>>>
    decreases n,
{
    if n == 0 {
        Some(Seq::empty())
    } else {
        match gscan(insts, (n - 1) as nat) {
            Some(st) => gstep(insts, st, n - 1),
            None => None,
        }
    }
}

/// The begin task `t` closes, if it closes one.
pub(crate) open spec fn closer(t: Task) -> Option<Option<int>> {
    match t {
        Task::Emit(Inst::AtomicEnd) => Some(None),
        Task::Adv(adv::AdvTask::LookEnd { start }) => Some(Some(start as int)),
        Task::Adv(adv::AdvTask::BehindNext { inner, .. }) => Some(Some(inner as int)),
        _ => None,
    }
}

/// The begins the tasks waiting close, bottom of the stack first.
pub(crate) open spec fn closers(tasks: Seq<Task>) -> Seq<Option<int>>
    decreases tasks.len(),
{
    if tasks.len() == 0 {
        Seq::empty()
    } else {
        let rest = closers(tasks.drop_last());
        match closer(tasks.last()) {
            Some(b) => rest.push(b),
            None => rest,
        }
    }
}

/// The begins open are the ones the waiting tasks close, in order.
pub(crate) open spec fn balance_ok(insts: Seq<Inst>, tasks: Seq<Task>) -> bool {
    gscan(insts, insts.len()) == Some(closers(tasks))
}

/// What `open_after` holds for the open begin `b`.
pub(crate) open spec fn open_of(insts: Seq<Inst>, b: Option<int>) -> vm::verify::Open {
    match b {
        Some(s) => match insts[s] {
            Inst::LookStart { end, .. } => vm::verify::Open::Look { end: end as usize },
            _ => vm::verify::Open::Atomic,
        },
        None => vm::verify::Open::Atomic,
    }
}

/// The open begins are below `n` and in increasing order.
pub(crate) open spec fn stack_ok(st: Seq<Option<int>>, n: int) -> bool {
    &&& forall|i: int| 0 <= i < st.len() ==> (#[trigger] st[i] matches Some(t) ==> 0 <= t < n)
    &&& forall|i: int, j: int|
        0 <= i < j < st.len() && (#[trigger] st[i]) is Some && (#[trigger] st[j]) is Some ==> st[i]->Some_0
            < st[j]->Some_0
}

/// Pushing a task adds the begin it closes, if any.
proof fn lemma_closers_push(tasks: Seq<Task>, t: Task)
    ensures
        closers(tasks.push(t)) == match closer(t) {
            Some(b) => closers(tasks).push(b),
            None => closers(tasks),
        },
{
    assert(tasks.push(t).drop_last() =~= tasks);
}

/// A scan that gets to `n` gets to every `m` before it.
proof fn lemma_gscan_some(insts: Seq<Inst>, n: nat, m: nat)
    requires
        m <= n,
        gscan(insts, n) is Some,
    ensures
        gscan(insts, m) is Some,
    decreases n - m,
{
    if m < n {
        assert(gscan(insts, (n - 1) as nat) is Some);
        lemma_gscan_some(insts, (n - 1) as nat, m);
    }
}

/// The open begins are below the position scanned to, in order.
proof fn lemma_gscan_stack(insts: Seq<Inst>, n: nat)
    requires
        gscan(insts, n) is Some,
    ensures
        stack_ok(gscan(insts, n)->Some_0, n as int),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_gscan_stack(insts, m);
        let st = gscan(insts, m)->Some_0;
        let st2 = gscan(insts, n)->Some_0;
        let pc = m as int;
        assert(gstep(insts, st, pc) == Some(st2));
        if st2.len() > st.len() {
            assert(st2 == st.push(st2.last()));
            assert forall|i: int| 0 <= i < st2.len() implies (#[trigger] st2[i] matches Some(t) ==> 0 <= t < n) by {
                if i < st.len() {
                    assert(st2[i] == st[i]);
                }
            }
            assert forall|i: int, j: int|
                0 <= i < j < st2.len() && (#[trigger] st2[i]) is Some && (#[trigger] st2[j]) is Some implies st2[i]->Some_0
                    < st2[j]->Some_0 by {
                assert(st2[i] == st[i]);
                if j < st.len() {
                    assert(st2[j] == st[j]);
                }
            }
        } else if st2.len() < st.len() {
            assert(st2 == st.drop_last());
            assert forall|i: int| 0 <= i < st2.len() implies (#[trigger] st2[i] matches Some(t) ==> 0 <= t < n) by {
                assert(st2[i] == st[i]);
            }
            assert forall|i: int, j: int|
                0 <= i < j < st2.len() && (#[trigger] st2[i]) is Some && (#[trigger] st2[j]) is Some implies st2[i]->Some_0
                    < st2[j]->Some_0 by {
                assert(st2[i] == st[i]);
                assert(st2[j] == st[j]);
            }
        } else {
            assert(st2 == st);
            assert forall|i: int| 0 <= i < st2.len() implies (#[trigger] st2[i] matches Some(t) ==> 0 <= t < n) by {
                assert(st2[i] == st[i]);
            }
        }
    }
}

/// Appending instructions leaves the scan of the ones before alone.
proof fn lemma_gscan_extend(insts: Seq<Inst>, extra: Seq<Inst>, n: nat)
    requires
        n <= insts.len(),
    ensures
        gscan(insts + extra, n) == gscan(insts, n),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_gscan_extend(insts, extra, m);
        let q = insts + extra;
        let pc = m as int;
        assert(q[pc] == insts[pc]);
        if let Some(st) = gscan(insts, m) {
            if st.len() > 0 {
                if let Some(s) = st.last() {
                    if 0 <= s < pc {
                        assert(q[s] == insts[s]);
                    }
                }
            }
            assert(gstep(q, st, pc) == gstep(insts, st, pc));
        }
    }
}

/// A patch that keeps the instruction's kind, and a `LookStart`'s end,
/// leaves the scan alone.
proof fn lemma_gscan_kept(insts: Seq<Inst>, at: int, inst: Inst, n: nat)
    requires
        0 <= at < insts.len(),
        n <= insts.len(),
        same_kind(insts[at], inst),
        keeps_end(insts[at], inst),
    ensures
        gscan(insts.update(at, inst), n) == gscan(insts, n),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_gscan_kept(insts, at, inst, m);
        let q = insts.update(at, inst);
        let pc = m as int;
        if let Some(st) = gscan(insts, m) {
            if st.len() > 0 {
                if let Some(s) = st.last() {
                    if 0 <= s < pc && s != at {
                        assert(q[s] == insts[s]);
                    }
                }
            }
            if pc != at {
                assert(q[pc] == insts[pc]);
            }
            assert(gstep(q, st, pc) == gstep(insts, st, pc));
        }
    }
}

/// A begin open at `n` was open at every `m` after it began.
proof fn lemma_gscan_member(insts: Seq<Inst>, n: nat, m: nat, s: int)
    requires
        s < m <= n,
        gscan(insts, n) is Some,
        gscan(insts, n)->Some_0.contains(Some(s)),
    ensures
        gscan(insts, m) is Some,
        gscan(insts, m)->Some_0.contains(Some(s)),
    decreases n - m,
{
    if m < n {
        let k = (n - 1) as nat;
        let st = gscan(insts, k)->Some_0;
        let st2 = gscan(insts, n)->Some_0;
        assert(gstep(insts, st, k as int) == Some(st2));
        let i = choose|i: int| 0 <= i < st2.len() && st2[i] == Some(s);
        if st2.len() > st.len() {
            assert(st2 == st.push(st2.last()));
            assert(i < st.len());
            assert(st[i] == st2[i]);
        } else if st2.len() < st.len() {
            assert(st2 == st.drop_last());
            assert(st[i] == st2[i]);
        } else {
            assert(st2 == st);
        }
        assert(st.contains(Some(s)));
        lemma_gscan_member(insts, k, m, s);
    }
}

/// [`lemma_gscan_close`] for the first `m` instructions.
proof fn lemma_gscan_close_to(insts: Seq<Inst>, n: nat, s: int, inst: Inst, m: nat)
    requires
        n <= insts.len(),
        m <= n,
        gscan(insts, n) is Some,
        gscan(insts, n)->Some_0.len() > 0,
        gscan(insts, n)->Some_0.last() == Some(s),
        0 <= s < insts.len(),
        insts[s] is LookStart,
        inst is LookStart,
    ensures
        gscan(insts.update(s, inst), m) == gscan(insts, m),
    decreases m,
{
    if m > 0 {
        let k = (m - 1) as nat;
        lemma_gscan_close_to(insts, n, s, inst, k);
        let q = insts.update(s, inst);
        let pc = k as int;
        lemma_gscan_some(insts, n, m);
        let st = gscan(insts, k)->Some_0;
        if pc != s {
            assert(q[pc] == insts[pc]);
        }
        if st.len() > 0 && st.last() == Some(s) && insts[pc] is LookEnd {
            // The scan goes on past `pc`, so `pc` closes `s`; but `s` is
            // still open at `n`, and a begin is open once at most.
            lemma_gscan_stack(insts, k);
            let st2 = gscan(insts, m)->Some_0;
            assert(st2 == st.drop_last());
            assert(gscan(insts, n)->Some_0.contains(Some(s)));
            lemma_gscan_member(insts, n, m, s);
            let i = choose|i: int| 0 <= i < st2.len() && st2[i] == Some(s);
            assert(st[i] == st2[i]);
            assert(st[st.len() - 1] == Some(s));
            assert(false);
        }
        if st.len() > 0 {
            if let Some(t) = st.last() {
                if 0 <= t < pc && t != s {
                    assert(q[t] == insts[t]);
                }
            }
        }
        assert(gstep(q, st, pc) == gstep(insts, st, pc));
    }
}

/// Patching the end of the `LookStart` on top of the open begins leaves
/// the scan alone: no `LookEnd` before has closed it.
proof fn lemma_gscan_close(insts: Seq<Inst>, s: int, inst: Inst)
    requires
        gscan(insts, insts.len()) is Some,
        gscan(insts, insts.len())->Some_0.len() > 0,
        gscan(insts, insts.len())->Some_0.last() == Some(s),
        0 <= s < insts.len(),
        insts[s] is LookStart,
        inst is LookStart,
    ensures
        gscan(insts.update(s, inst), insts.len()) == gscan(insts, insts.len()),
{
    lemma_gscan_close_to(insts, insts.len(), s, inst, insts.len());
}

/// An instruction that neither begins nor ends a group keeps
/// [`balance_ok`], and an `AtomicEnd` closes the atomic group its task
/// closes.
proof fn lemma_balance_emit(insts: Seq<Inst>, tasks: Seq<Task>, inst: Inst)
    requires
        !(inst is AtomicStart || inst is LookStart || inst is LookEnd),
        inst is AtomicEnd ==> balance_ok(insts, tasks.push(Task::Emit(Inst::AtomicEnd))),
        !(inst is AtomicEnd) ==> balance_ok(insts, tasks),
    ensures
        balance_ok(insts.push(inst), tasks),
{
    let q = insts.push(inst);
    assert(q =~= insts + seq![inst]);
    lemma_gscan_extend(insts, seq![inst], insts.len());
    lemma_closers_push(tasks, Task::Emit(Inst::AtomicEnd));
    assert(q[insts.len() as int] == inst);
    if inst is AtomicEnd {
        assert(closers(tasks).push(None).drop_last() =~= closers(tasks));
    }
}

/// A begin appended with the task that closes it keeps [`balance_ok`].
proof fn lemma_balance_open(insts: Seq<Inst>, tasks: Seq<Task>, inst: Inst, t: Task)
    requires
        balance_ok(insts, tasks),
        (inst is AtomicStart && closer(t) == Some(None::<int>)) || (inst is LookStart && closer(t) == Some(
            Some(insts.len() as int),
        )),
    ensures
        balance_ok(insts.push(inst), tasks.push(t)),
{
    let q = insts.push(inst);
    assert(q =~= insts + seq![inst]);
    lemma_gscan_extend(insts, seq![inst], insts.len());
    lemma_closers_push(tasks, t);
    assert(q[insts.len() as int] == inst);
}

/// A task that closes no begin is not needed by [`balance_ok`].
proof fn lemma_balance_drop(insts: Seq<Inst>, tasks: Seq<Task>, t: Task)
    requires
        balance_ok(insts, tasks.push(t)),
        closer(t) is None,
    ensures
        balance_ok(insts, tasks),
{
    lemma_closers_push(tasks, t);
}

/// The compiler's scan is `verify`'s, with each `LookStart` read for its
/// end ([`open_of`]).
proof fn lemma_gscan_open_after(insts: Seq<Inst>, n: nat)
    requires
        n <= insts.len(),
        gscan(insts, n) is Some,
    ensures
        vm::verify::open_after(insts, n) == Some(gscan(insts, n)->Some_0.map_values(|b: Option<int>| open_of(insts, b))),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_gscan_some(insts, n, m);
        lemma_gscan_open_after(insts, m);
        let f = |b: Option<int>| open_of(insts, b);
        let st = gscan(insts, m)->Some_0;
        let pc = m as int;
        let mst = st.map_values(f);
        assert(vm::verify::open_after(insts, n) == vm::verify::step_open(mst, insts[pc], pc));
        match insts[pc] {
            Inst::AtomicStart => {
                assert(st.push(None).map_values(f) =~= mst.push(vm::verify::Open::Atomic));
            },
            Inst::LookStart { end, .. } => {
                assert(st.push(Some(pc)).map_values(f) =~= mst.push(vm::verify::Open::Look { end: end as usize }));
            },
            Inst::AtomicEnd => {
                assert(st.drop_last().map_values(f) =~= mst.drop_last());
                assert(mst.last() == f(st.last()));
            },
            Inst::LookEnd => {
                assert(st.drop_last().map_values(f) =~= mst.drop_last());
                assert(mst.last() == f(st.last()));
            },
            _ => {},
        }
    }
}

// ---- capture discipline (verus/theorems/OV1.md, "Stage 4") ----
//
// `compile` ensures `captures_disciplined`: vm/verify.rs's scan
// (`cscan`) gets to the end of the program. Its levels are `gscan`'s
// begins and a bottom one ([`lemma_cscan_shape`]), so a waiting task
// waits at a level: the number of begins the tasks under it close
// ([`level`]). A `CaptureEnd` waits at the level its group's `RegSavePos`
// wrote its register in, where the register is visible ([`caps_ok`]); the
// tasks above it close what they open, so the levels are the same when it
// runs. `(*ACCEPT)` closes the groups whose `CaptureEnd` waits above the
// innermost lookaround's end task, so only atomic levels are between
// ([`lemma_closes_visible`], `adv::close_open_groups`).

/// The levels after the whole program.
pub(crate) open spec fn cs_of(insts: Seq<Inst>) -> Seq<(bool, Set<u32>)> {
    cscan(insts, insts.len())->Some_0
}

/// The level task `j` waits at: the begins the tasks under it close.
pub(crate) open spec fn level(tasks: Seq<Task>, j: int) -> int {
    closers(tasks.take(j)).len() as int
}

/// Task `j` waiting under the levels `cs`: an `Emit` emits no `Save` and
/// no `Capture`, and a `CaptureEnd`'s register is visible at its level.
pub(crate) open spec fn cap_task_ok(cs: Seq<(bool, Set<u32>)>, tasks: Seq<Task>, j: int) -> bool {
    match tasks[j] {
        Task::Emit(i) => !(i is Save) && !(i is Capture),
        Task::CaptureEnd { reg, .. } => visible(cs.take(level(tasks, j) + 1)).contains(reg),
        _ => true,
    }
}

/// The program so far is disciplined, and so is what the tasks waiting
/// will emit.
pub(crate) open spec fn caps_ok(insts: Seq<Inst>, tasks: Seq<Task>) -> bool {
    &&& cscan(insts, insts.len()) is Some
    &&& forall|j: int| 0 <= j < tasks.len() ==> #[trigger] cap_task_ok(cs_of(insts), tasks, j)
}

/// The levels `cs` are the begins open `st` and a bottom one, which
/// counts as a lookaround's, as is a `LookStart`'s.
pub(crate) open spec fn shape_ok(cs: Seq<(bool, Set<u32>)>, st: Seq<Option<int>>) -> bool {
    &&& cs.len() == st.len() + 1
    &&& cs[0].0
    &&& forall|k: int| 0 <= k < st.len() ==> cs[k + 1].0 == (#[trigger] st[k] is Some)
}

/// The levels follow the begins open.
proof fn lemma_cscan_shape(insts: Seq<Inst>, n: nat)
    requires
        gscan(insts, n) is Some,
        cscan(insts, n) is Some,
    ensures
        shape_ok(cscan(insts, n)->Some_0, gscan(insts, n)->Some_0),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_gscan_some(insts, n, m);
        assert(cscan(insts, m) is Some);
        lemma_cscan_shape(insts, m);
        let st = gscan(insts, m)->Some_0;
        let cs = cscan(insts, m)->Some_0;
        let st2 = gscan(insts, n)->Some_0;
        let cs2 = cscan(insts, n)->Some_0;
        let pc = m as int;
        assert(gstep(insts, st, pc) == Some(st2));
        assert(cstep(insts, cs, pc) == Some(cs2));
        match insts[pc] {
            Inst::AtomicStart | Inst::LookStart { .. } => {
                assert forall|k: int| 0 <= k < st2.len() implies cs2[k + 1].0 == (#[trigger] st2[k] is Some) by {
                    if k < st.len() {
                        assert(st2[k] == st[k]);
                        assert(cs2[k + 1] == cs[k + 1]);
                    }
                }
            },
            Inst::AtomicEnd | Inst::LookEnd => {
                assert forall|k: int| 0 <= k < st2.len() implies cs2[k + 1].0 == (#[trigger] st2[k] is Some) by {
                    assert(st2[k] == st[k]);
                    assert(cs2[k + 1] == cs[k + 1]);
                }
            },
            Inst::RegSavePos { .. } => {
                assert(st2 == st);
                assert forall|k: int| 0 <= k < st2.len() implies cs2[k + 1].0 == (#[trigger] st2[k] is Some) by {
                    assert(st2[k] == st[k]);
                    if k + 1 < cs.len() - 1 {
                        assert(cs2[k + 1] == cs[k + 1]);
                    }
                }
            },
            _ => {
                assert(st2 == st);
                assert(cs2 == cs);
            },
        }
    }
}

/// Appending instructions leaves the levels of the ones before alone.
proof fn lemma_cscan_extend(insts: Seq<Inst>, extra: Seq<Inst>, n: nat)
    requires
        n <= insts.len(),
    ensures
        cscan(insts + extra, n) == cscan(insts, n),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_cscan_extend(insts, extra, m);
        let q = insts + extra;
        assert(q[m as int] == insts[m as int]);
        if let Some(cs) = cscan(insts, m) {
            assert(cstep(q, cs, m as int) == cstep(insts, cs, m as int));
        }
    }
}

/// The levels after one more instruction.
proof fn lemma_cscan_push(insts: Seq<Inst>, inst: Inst)
    ensures
        cscan(insts.push(inst), insts.len() + 1) == match cscan(insts, insts.len()) {
            Some(cs) => cstep(insts.push(inst), cs, insts.len() as int),
            None => None,
        },
        insts.push(inst)[insts.len() as int] == inst,
{
    assert(insts.push(inst) =~= insts + seq![inst]);
    lemma_cscan_extend(insts, seq![inst], insts.len());
}

/// A patch that keeps the instruction's kind leaves the levels alone.
proof fn lemma_cscan_kept(insts: Seq<Inst>, at: int, inst: Inst, n: nat)
    requires
        0 <= at < insts.len(),
        n <= insts.len(),
        same_kind(insts[at], inst),
    ensures
        cscan(insts.update(at, inst), n) == cscan(insts, n),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_cscan_kept(insts, at, inst, m);
        let q = insts.update(at, inst);
        let pc = m as int;
        if pc != at {
            assert(q[pc] == insts[pc]);
        }
        if let Some(cs) = cscan(insts, m) {
            assert(cstep(q, cs, pc) == cstep(insts, cs, pc));
        }
    }
}

/// The begins the tasks under `j` close are the first of the begins all
/// the tasks close.
proof fn lemma_closers_take(tasks: Seq<Task>, j: int)
    requires
        0 <= j <= tasks.len(),
    ensures
        level(tasks, j) <= closers(tasks).len(),
        closers(tasks).take(level(tasks, j)) == closers(tasks.take(j)),
    decreases tasks.len(),
{
    if j == tasks.len() {
        assert(tasks.take(j) =~= tasks);
        assert(closers(tasks).take(level(tasks, j)) =~= closers(tasks));
    } else {
        let d = tasks.drop_last();
        assert(d.take(j) =~= tasks.take(j));
        lemma_closers_take(d, j);
        assert(level(d, j) == level(tasks, j));
        assert(closers(tasks).take(level(tasks, j)) =~= closers(d).take(level(tasks, j)));
    }
}

/// Task `i`'s level and the next one's: one more when task `i` closes a
/// begin, which is then the begin open at its level.
proof fn lemma_level_step(tasks: Seq<Task>, i: int)
    requires
        0 <= i < tasks.len(),
    ensures
        closer(tasks[i]) is None ==> level(tasks, i + 1) == level(tasks, i),
        closer(tasks[i]) matches Some(b) ==> level(tasks, i + 1) == level(tasks, i) + 1 && level(tasks, i)
            < closers(tasks).len() && closers(tasks)[level(tasks, i)] == b,
{
    assert(tasks.take(i + 1) =~= tasks.take(i).push(tasks[i]));
    lemma_closers_push(tasks.take(i), tasks[i]);
    lemma_closers_take(tasks, i + 1);
    if let Some(b) = closer(tasks[i]) {
        assert(closers(tasks).take(level(tasks, i + 1))[level(tasks, i)] == b);
    }
}

/// A `RegSavePos` adds its register to the visible ones.
proof fn lemma_visible_insert(cs: Seq<(bool, Set<u32>)>, r: u32)
    requires
        cs.len() > 0,
    ensures
        visible(cs.update(cs.len() - 1, (cs.last().0, cs.last().1.insert(r)))) == visible(cs).insert(r),
{
    let u = cs.update(cs.len() - 1, (cs.last().0, cs.last().1.insert(r)));
    assert(u.drop_last() =~= cs.drop_last());
    assert(u.last() == (cs.last().0, cs.last().1.insert(r)));
    if !cs.last().0 {
        assert(cs.last().1.insert(r).union(visible(cs.drop_last())) =~= cs.last().1.union(visible(cs.drop_last())).insert(r));
    }
}

/// Under atomic levels only, the registers visible in a level below stay
/// visible.
proof fn lemma_visible_atomic(cs: Seq<(bool, Set<u32>)>, m: int)
    requires
        1 <= m <= cs.len(),
        forall|k: int| m <= k < cs.len() ==> !(#[trigger] cs[k]).0,
    ensures
        visible(cs.take(m)).subset_of(visible(cs)),
    decreases cs.len() - m,
{
    if m == cs.len() {
        assert(cs.take(m) =~= cs);
    } else {
        let d = cs.drop_last();
        assert(d.take(m) =~= cs.take(m));
        assert forall|k: int| m <= k < d.len() implies !(#[trigger] d[k]).0 by {
            assert(d[k] == cs[k]);
        }
        lemma_visible_atomic(d, m);
        assert(!cs[cs.len() - 1].0);
    }
}

/// The levels `cs` below level `m` are the same in `cs2`.
proof fn lemma_take_same(cs: Seq<(bool, Set<u32>)>, cs2: Seq<(bool, Set<u32>)>, m: int)
    requires
        0 <= m <= cs.len(),
        m <= cs2.len(),
        forall|k: int| 0 <= k < m ==> cs2[k] == cs[k],
    ensures
        cs2.take(m) == cs.take(m),
{
    assert(cs2.take(m) =~= cs.take(m));
}

/// An instruction that neither begins nor ends a group, nor is a `Save`,
/// keeps [`caps_ok`] if it is a `Capture` of a visible register: the
/// levels are the same, or a `RegSavePos` adds its register to the top
/// one.
proof fn lemma_caps_emit(insts: Seq<Inst>, tasks: Seq<Task>, inst: Inst)
    requires
        caps_ok(insts, tasks),
        balance_ok(insts, tasks),
        !(inst is AtomicStart || inst is AtomicEnd || inst is LookStart || inst is LookEnd || inst is Save),
        inst matches Inst::Capture { reg, .. } ==> visible(cs_of(insts)).contains(reg),
    ensures
        caps_ok(insts.push(inst), tasks),
        !(inst is RegSavePos) ==> cs_of(insts.push(inst)) == cs_of(insts),
        inst matches Inst::RegSavePos { reg } ==> visible(cs_of(insts.push(inst))).contains(reg),
{
    let q = insts.push(inst);
    lemma_cscan_push(insts, inst);
    lemma_cscan_shape(insts, insts.len());
    let cs = cs_of(insts);
    let cs2 = cs_of(q);
    assert(cscan(q, q.len()) is Some);
    if let Inst::RegSavePos { reg } = inst {
        lemma_visible_insert(cs, reg);
        assert forall|j: int| 0 <= j < tasks.len() implies #[trigger] cap_task_ok(cs2, tasks, j) by {
            assert(cap_task_ok(cs, tasks, j));
            lemma_closers_take(tasks, j);
            let m = level(tasks, j) + 1;
            if m < cs.len() {
                lemma_take_same(cs, cs2, m);
            } else {
                assert(cs.take(m) =~= cs);
                assert(cs2.take(m) =~= cs2);
            }
        }
    } else {
        assert(cs2 == cs);
        assert forall|j: int| 0 <= j < tasks.len() implies #[trigger] cap_task_ok(cs2, tasks, j) by {
            assert(cap_task_ok(cs, tasks, j));
        }
    }
}

/// The end that the running task `cur` closes keeps [`caps_ok`]: the
/// tasks waiting are at levels below the one it drops.
proof fn lemma_caps_close(insts: Seq<Inst>, tasks: Seq<Task>, cur: Task, inst: Inst)
    requires
        caps_ok(insts, tasks.push(cur)),
        balance_ok(insts, tasks.push(cur)),
        closer(cur) is Some,
        inst is AtomicEnd || inst is LookEnd,
    ensures
        caps_ok(insts.push(inst), tasks),
{
    let q = insts.push(inst);
    let w = tasks.push(cur);
    lemma_cscan_push(insts, inst);
    lemma_cscan_shape(insts, insts.len());
    lemma_closers_push(tasks, cur);
    let cs = cs_of(insts);
    assert(cs.len() > 1);
    let cs2 = cs_of(q);
    assert(cs2 == cs.drop_last());
    assert forall|j: int| 0 <= j < tasks.len() implies #[trigger] cap_task_ok(cs2, tasks, j) by {
        assert(cap_task_ok(cs, w, j));
        assert(w[j] == tasks[j]);
        assert(w.take(j) =~= tasks.take(j));
        lemma_closers_take(tasks, j);
        let m = level(tasks, j) + 1;
        lemma_take_same(cs, cs2, m);
    }
}

/// A begin appended with the task that closes it keeps [`caps_ok`]: the
/// tasks waiting are at levels below the new one.
proof fn lemma_caps_open(insts: Seq<Inst>, tasks: Seq<Task>, inst: Inst, t: Task)
    requires
        caps_ok(insts, tasks),
        balance_ok(insts, tasks),
        inst is AtomicStart || inst is LookStart,
        closer(t) is Some,
    ensures
        caps_ok(insts.push(inst), tasks.push(t)),
{
    let q = insts.push(inst);
    let w = tasks.push(t);
    lemma_cscan_push(insts, inst);
    lemma_cscan_shape(insts, insts.len());
    let cs = cs_of(insts);
    let cs2 = cs_of(q);
    assert(cs2 == cs.push((inst is LookStart, Set::<u32>::empty())));
    assert forall|j: int| 0 <= j < w.len() implies #[trigger] cap_task_ok(cs2, w, j) by {
        if j < tasks.len() {
            assert(cap_task_ok(cs, tasks, j));
            assert(w[j] == tasks[j]);
            assert(w.take(j) =~= tasks.take(j));
            lemma_closers_take(tasks, j);
            lemma_take_same(cs, cs2, level(tasks, j) + 1);
        } else {
            assert(w[j] == t);
        }
    }
}

/// A task pushed keeps [`caps_ok`] when it emits no `Save` or `Capture`,
/// and, for a `CaptureEnd`, its register is visible now: its level is
/// the top one.
proof fn lemma_caps_push(insts: Seq<Inst>, tasks: Seq<Task>, t: Task)
    requires
        caps_ok(insts, tasks),
        balance_ok(insts, tasks),
        closer(t) is None,
        t matches Task::Emit(i) ==> !(i is Save) && !(i is Capture),
        t matches Task::CaptureEnd { reg, .. } ==> visible(cs_of(insts)).contains(reg),
    ensures
        caps_ok(insts, tasks.push(t)),
{
    let w = tasks.push(t);
    lemma_cscan_shape(insts, insts.len());
    let cs = cs_of(insts);
    assert forall|j: int| 0 <= j < w.len() implies #[trigger] cap_task_ok(cs, w, j) by {
        assert(w.take(j) =~= tasks.take(j));
        if j < tasks.len() {
            assert(cap_task_ok(cs, tasks, j));
            assert(w[j] == tasks[j]);
        } else {
            assert(w[j] == t);
            assert(tasks.take(j) =~= tasks);
            assert(cs.take(level(w, j) + 1) =~= cs);
        }
    }
}

/// The running task `t`, which closes no begin, is not needed by
/// [`caps_ok`]; it emits no `Save` or `Capture`, and a `CaptureEnd`'s
/// register is visible now.
proof fn lemma_caps_drop(insts: Seq<Inst>, tasks: Seq<Task>, t: Task)
    requires
        caps_ok(insts, tasks.push(t)),
        balance_ok(insts, tasks.push(t)),
        closer(t) is None,
    ensures
        caps_ok(insts, tasks),
        t matches Task::Emit(i) ==> !(i is Save) && !(i is Capture),
        t matches Task::CaptureEnd { reg, .. } ==> visible(cs_of(insts)).contains(reg),
{
    let w = tasks.push(t);
    let cs = cs_of(insts);
    lemma_closers_push(tasks, t);
    lemma_cscan_shape(insts, insts.len());
    assert forall|j: int| 0 <= j < tasks.len() implies #[trigger] cap_task_ok(cs, tasks, j) by {
        assert(cap_task_ok(cs, w, j));
        assert(w[j] == tasks[j]);
        assert(w.take(j) =~= tasks.take(j));
    }
    assert(cap_task_ok(cs, w, tasks.len() as int));
    assert(w[tasks.len() as int] == t);
    assert(w.take(tasks.len() as int) =~= tasks);
    assert(cs.take(level(w, tasks.len() as int) + 1) =~= cs);
}

// ---- the open groups (verus/theorems/OV1.md, stage 4) ----
//
// `adv::State::open` lists the capture groups open at this point, with
// `None` where an assertion starts. The waiting tasks list the same: an
// open group's `CaptureEnd` waits, and so does an assertion's `LookEnd`
// ([`opens`]). A per-branch lookbehind's branches are lookbehinds inside
// the outer lookahead with no entry of their own, and each branch's
// `BehindNext` waits right above that lookahead's `LookEnd`
// ([`behind_ok`]). So `(*ACCEPT)` closes the same groups whether it walks
// the list or the tasks ([`lemma_closes_same`]).

/// What task `t` adds to the open-group list.
pub(crate) open spec fn task_entry(t: Task) -> Seq<Option<(u32, u32)>> {
    match t {
        Task::CaptureEnd { group, reg, .. } => seq![Some((group, reg))],
        Task::Adv(adv::AdvTask::LookEnd { .. }) => seq![None],
        _ => Seq::empty(),
    }
}

/// The open-group list the waiting tasks describe, outermost first.
pub(crate) open spec fn opens(tasks: Seq<Task>) -> Seq<Option<(u32, u32)>>
    decreases tasks.len(),
{
    if tasks.len() == 0 {
        Seq::empty()
    } else {
        opens(tasks.drop_last()) + task_entry(tasks.last())
    }
}

/// Each waiting `BehindNext` waits right above a `LookEnd`.
pub(crate) open spec fn behind_ok(tasks: Seq<Task>) -> bool {
    forall|j: int|
        0 <= j < tasks.len() && (#[trigger] tasks[j] matches Task::Adv(adv::AdvTask::BehindNext { .. })) ==> 0 < j
            && tasks[j - 1] matches Task::Adv(adv::AdvTask::LookEnd { .. })
}

/// `open` is the list the tasks describe, and the tasks keep
/// [`behind_ok`].
#[verifier::opaque]
pub(crate) open spec fn opens_ok(open: Seq<Option<(u32, u32)>>, tasks: Seq<Task>) -> bool {
    open == opens(tasks) && behind_ok(tasks)
}

/// The `Capture`s the walk of the open-group list emits for `(*ACCEPT)`:
/// one for each group above the innermost assertion, innermost first.
pub(crate) open spec fn accept_closes(open: Seq<Option<(u32, u32)>>) -> Seq<Inst>
    decreases open.len(),
{
    if open.len() == 0 {
        Seq::empty()
    } else {
        match open.last() {
            Some((group, reg)) => seq![Inst::Capture { group, reg }] + accept_closes(open.drop_last()),
            None => Seq::empty(),
        }
    }
}

/// The `Capture`s the walk of the tasks emits for `(*ACCEPT)`: one for
/// each `CaptureEnd` above the innermost `LookEnd` or `BehindNext`,
/// innermost first.
pub(crate) open spec fn task_closes(tasks: Seq<Task>) -> Seq<Inst>
    decreases tasks.len(),
{
    if tasks.len() == 0 {
        Seq::empty()
    } else {
        match tasks.last() {
            Task::CaptureEnd { group, reg, .. } => seq![Inst::Capture { group, reg }] + task_closes(tasks.drop_last()),
            Task::Adv(adv::AdvTask::LookEnd { .. }) | Task::Adv(adv::AdvTask::BehindNext { .. }) => Seq::empty(),
            _ => task_closes(tasks.drop_last()),
        }
    }
}

/// [`behind_ok`] holds of a stack with a task pushed when it held before,
/// and a pushed `BehindNext` waits above a `LookEnd`.
proof fn lemma_behind_push(tasks: Seq<Task>, t: Task)
    requires
        behind_ok(tasks),
        t matches Task::Adv(adv::AdvTask::BehindNext { .. }) ==> tasks.len() > 0
            && tasks.last() matches Task::Adv(adv::AdvTask::LookEnd { .. }),
    ensures
        behind_ok(tasks.push(t)),
{
    let w = tasks.push(t);
    assert forall|j: int|
        0 <= j < w.len() && (#[trigger] w[j] matches Task::Adv(adv::AdvTask::BehindNext { .. })) implies 0 < j
        && w[j - 1] matches Task::Adv(adv::AdvTask::LookEnd { .. }) by {
        if j < tasks.len() {
            assert(w[j] == tasks[j]);
            assert(w[j - 1] == tasks[j - 1]);
        } else {
            assert(w[j - 1] == tasks.last());
        }
    }
}

/// [`behind_ok`] holds of a stack's prefix, and a top `BehindNext` waits
/// above a `LookEnd`.
proof fn lemma_behind_drop(tasks: Seq<Task>, t: Task)
    requires
        behind_ok(tasks.push(t)),
    ensures
        behind_ok(tasks),
        t matches Task::Adv(adv::AdvTask::BehindNext { .. }) ==> tasks.len() > 0
            && tasks.last() matches Task::Adv(adv::AdvTask::LookEnd { .. }),
{
    let w = tasks.push(t);
    assert forall|j: int|
        0 <= j < tasks.len() && (#[trigger] tasks[j] matches Task::Adv(adv::AdvTask::BehindNext { .. })) implies 0 < j
        && tasks[j - 1] matches Task::Adv(adv::AdvTask::LookEnd { .. }) by {
        assert(w[j] == tasks[j]);
        assert(w[j - 1] == tasks[j - 1]);
    }
    assert(w[tasks.len() as int] == t);
}

/// The list a stack with `t` pushed describes.
proof fn lemma_opens_step(tasks: Seq<Task>, t: Task)
    ensures
        opens(tasks.push(t)) == opens(tasks) + task_entry(t),
{
    assert(tasks.push(t).drop_last() =~= tasks);
}

/// No open groups and no tasks: [`opens_ok`].
pub(crate) proof fn lemma_opens_empty(open: Seq<Option<(u32, u32)>>, tasks: Seq<Task>)
    requires
        open.len() == 0,
        tasks.len() == 0,
    ensures
        opens_ok(open, tasks),
{
    reveal(opens_ok);
    assert(open =~= opens(tasks));
}

/// A task pushed with its entry appended to the list keeps [`opens_ok`];
/// a `BehindNext` must wait above a `LookEnd`.
pub(crate) proof fn lemma_opens_push(open: Seq<Option<(u32, u32)>>, tasks: Seq<Task>, t: Task)
    requires
        opens_ok(open, tasks),
        t matches Task::Adv(adv::AdvTask::BehindNext { .. }) ==> tasks.len() > 0
            && tasks.last() matches Task::Adv(adv::AdvTask::LookEnd { .. }),
    ensures
        task_entry(t).len() == 0 ==> opens_ok(open, tasks.push(t)),
        task_entry(t).len() == 1 ==> opens_ok(open.push(task_entry(t)[0]), tasks.push(t)),
{
    reveal(opens_ok);
    lemma_opens_step(tasks, t);
    lemma_behind_push(tasks, t);
    assert(task_entry(t).len() == 0 ==> open + task_entry(t) =~= open);
    assert(task_entry(t).len() == 1 ==> open + task_entry(t) =~= open.push(task_entry(t)[0]));
}

/// A popped task's entry is the top of the list, and the rest of the
/// list is what the rest of the stack describes.
pub(crate) proof fn lemma_opens_drop(open: Seq<Option<(u32, u32)>>, tasks: Seq<Task>, t: Task)
    requires
        opens_ok(open, tasks.push(t)),
    ensures
        task_entry(t).len() == 0 ==> opens_ok(open, tasks),
        task_entry(t).len() == 1 ==> open.len() > 0 && open.last() == task_entry(t)[0] && opens_ok(open.drop_last(), tasks),
        t matches Task::Adv(adv::AdvTask::BehindNext { .. }) ==> tasks.len() > 0
            && tasks.last() matches Task::Adv(adv::AdvTask::LookEnd { .. }),
{
    reveal(opens_ok);
    lemma_opens_step(tasks, t);
    lemma_behind_drop(tasks, t);
    let e = task_entry(t);
    let o = opens(tasks);
    assert(e.len() == 0 ==> o + e =~= o);
    assert(e.len() == 1 ==> (o + e).drop_last() =~= o && (o + e).last() == e[0]);
}

/// The two `(*ACCEPT)` walks emit the same `Capture`s: under
/// [`behind_ok`], the tasks' walk ([`task_closes`]) is the walk of the
/// list they describe ([`accept_closes`] of [`opens`]). A `BehindNext`
/// stops the tasks' walk where the `LookEnd` under it stops the list's.
pub(crate) proof fn lemma_closes_same(tasks: Seq<Task>)
    requires
        behind_ok(tasks),
    ensures
        task_closes(tasks) == accept_closes(opens(tasks)),
    decreases tasks.len(),
{
    if tasks.len() > 0 {
        let d = tasks.drop_last();
        let t = tasks.last();
        assert(d.push(t) =~= tasks);
        lemma_behind_drop(d, t);
        lemma_closes_same(d);
        lemma_opens_step(d, t);
        let o = opens(d);
        match t {
            Task::CaptureEnd { .. } => {
                assert((o + task_entry(t)).drop_last() =~= o);
            },
            Task::Adv(adv::AdvTask::BehindNext { .. }) => {
                // The `LookEnd` under it ends the list with `None`.
                let dd = d.drop_last();
                assert(dd.push(d.last()) =~= d);
                lemma_opens_step(dd, d.last());
                assert(o + task_entry(t) =~= o);
            },
            Task::Adv(adv::AdvTask::LookEnd { .. }) => {},
            _ => {
                assert(o + task_entry(t) =~= o);
            },
        }
    }
}

/// The walk of the open-group list emits what the walk of the tasks
/// does, under [`opens_ok`].
pub(crate) proof fn lemma_accept_closes(open: Seq<Option<(u32, u32)>>, tasks: Seq<Task>)
    requires
        opens_ok(open, tasks),
    ensures
        task_closes(tasks) == accept_closes(open),
{
    reveal(opens_ok);
    lemma_closes_same(tasks);
}

/// Every `Capture` the tasks' `(*ACCEPT)` walk emits from below task `i`
/// ([`task_closes`]) reads a register visible under the levels `cs`: the
/// tasks between it and `i` close only atomic levels, so its group's
/// register, visible at its own level ([`cap_task_ok`]), is visible at
/// the top ([`lemma_visible_atomic`]), and its `CaptureEnd` waits
/// ([`awaited`]). Ghost only: `close_open_groups` walks the open-group
/// list, which is as long as the nesting, not the stack.
pub(crate) proof fn lemma_closes_visible(cs: Seq<(bool, Set<u32>)>, tasks: Seq<Task>, i: int)
    requires
        0 <= i <= tasks.len(),
        level(tasks, i) + 1 <= cs.len(),
        forall|k: int| level(tasks, i) + 1 <= k < cs.len() ==> !(#[trigger] cs[k]).0,
        shape_ok(cs, closers(tasks)),
        forall|j: int| 0 <= j < tasks.len() ==> #[trigger] cap_task_ok(cs, tasks, j),
    ensures
        forall|k: int|
            0 <= k < task_closes(tasks.take(i)).len() ==> (#[trigger] task_closes(tasks.take(i))[k] matches Inst::Capture {
                reg,
                ..
            } && visible(cs).contains(reg) && awaited(tasks, task_closes(tasks.take(i))[k])),
    decreases i,
{
    if i > 0 {
        let w = tasks.take(i);
        let t = tasks[i - 1];
        assert(w.drop_last() =~= tasks.take(i - 1));
        assert(w.last() == t);
        lemma_level_step(tasks, i - 1);
        let l = level(tasks, i - 1);
        if let Some(b) = closer(t) {
            assert(closers(tasks)[l] == b);
            // An atomic group's level is not a lookaround's.
            if b is None {
                assert(!cs[l + 1].0);
            }
        }
        match t {
            Task::Adv(adv::AdvTask::LookEnd { .. }) | Task::Adv(adv::AdvTask::BehindNext { .. }) => {},
            Task::CaptureEnd { group, reg, .. } => {
                lemma_closes_visible(cs, tasks, i - 1);
                assert(cap_task_ok(cs, tasks, i - 1));
                assert(closes_with(tasks[i - 1], Inst::Capture { group, reg }));
                lemma_visible_atomic(cs, l + 1);
                let rest = task_closes(tasks.take(i - 1));
                assert(task_closes(w) == seq![Inst::Capture { group, reg }] + rest);
                assert forall|k: int| 0 <= k < task_closes(w).len() implies (#[trigger] task_closes(w)[k] matches Inst::Capture {
                    reg,
                    ..
                } && visible(cs).contains(reg) && awaited(tasks, task_closes(w)[k])) by {
                    if k > 0 {
                        assert(task_closes(w)[k] == rest[k - 1]);
                    }
                }
            },
            _ => {
                lemma_closes_visible(cs, tasks, i - 1);
                assert(task_closes(w) == task_closes(tasks.take(i - 1)));
            },
        }
    }
}

/// `t` is a `CaptureEnd` that ends its group with `inst`.
pub(crate) open spec fn closes_with(t: Task, inst: Inst) -> bool {
    match (t, inst) {
        (Task::CaptureEnd { group, reg, .. }, Inst::Capture { group: g, reg: r }) => g == group && r == reg,
        _ => false,
    }
}

/// Some waiting task is a `CaptureEnd` that ends its group with `inst`.
pub(crate) open spec fn awaited(tasks: Seq<Task>, inst: Inst) -> bool {
    exists|j: int| 0 <= j < tasks.len() && #[trigger] closes_with(tasks[j], inst)
}

// ---- capture frames (verus/theorems/OV1.md, "Stage 4") ----
//
// `compile` ensures `captures_framed` (vm/verify.rs): every `Capture`
// lies in its group's frame, entered only at the group's `RegSavePos`.
// The compiler keeps the frames it has closed (`Compiler::frames`); the
// open ones are the waiting `CaptureEnd`s, each with the index of its
// `RegSavePos` (`start`). [`frames_ok`] says every move of the program so
// far ([`live`]) enters a closed frame only from inside it, and an open
// one only from its start on. A forward target is the placeholder 0 until
// a task patches it with the index the code after it starts at; a task
// patches only sites at or after the start of every group open below it,
// and jumps back only to marks (loop heads) at or before the start of
// every group opened above it, so inside no frame closed since
// ([`held`]).

/// A move of the program so far: [`inst_next`], but a `LookStart` whose
/// end is still the placeholder (not after it) goes only into its body or
/// to its "no" branch.
pub(crate) open spec fn inst_live(i: Inst, pc: int, t: int) -> bool {
    &&& inst_next(i, pc, t)
    &&& (i matches Inst::LookStart { end, cond_no, .. } ==> (pc < end || t == pc + 1 || (cond_no matches Some(
        no,
    ) && t == no)))
}

/// [`inst_live`] of the instruction at `pc`.
pub(crate) open spec fn live(insts: Seq<Inst>, pc: int, t: int) -> bool {
    inst_live(insts[pc], pc, t)
}

/// No closed frame has `x` after its start and at or before its end.
pub(crate) open spec fn unstraddled(fr: Seq<(int, int)>, x: int) -> bool {
    forall|i: int| #![trigger fr[i]] 0 <= i < fr.len() ==> !(fr[i].0 < x <= fr[i].1)
}

/// Every open frame (a waiting `CaptureEnd`) starts at or before `x`.
pub(crate) open spec fn starts_le(tasks: Seq<Task>, x: int) -> bool {
    forall|j: int|
        #![trigger tasks[j]]
        0 <= j < tasks.len() ==> (tasks[j] matches Task::CaptureEnd { start, .. } ==> start <= x)
}

/// The move from `pc` to `t` is within the `n` instructions, enters a
/// closed frame only from inside it and an open one only from its start
/// on.
pub(crate) open spec fn edge_fine(n: int, fr: Seq<(int, int)>, tasks: Seq<Task>, pc: int, t: int) -> bool {
    &&& t <= n
    &&& forall|i: int| #![trigger fr[i]] 0 <= i < fr.len() && fr[i].0 < t <= fr[i].1 ==> fr[i].0 <= pc < fr[i].1
    &&& forall|j: int|
        #![trigger tasks[j]]
        0 <= j < tasks.len() ==> (tasks[j] matches Task::CaptureEnd { start, .. } ==> (start < t ==> start <= pc))
}

/// `x` is an instruction index task `t` patches or jumps back to.
pub(crate) open spec fn has_mark(t: Task, x: int) -> bool {
    match t {
        Task::AltNext { split, .. } => x == split,
        Task::LoopEnd(Loop::Optional { split, .. }) => x == split,
        Task::LoopEnd(Loop::Star { head, .. }) => x == head,
        Task::LoopEnd(Loop::Plus { head, .. }) => x == head,
        Task::LoopEnd(Loop::Counted { head, .. }) => x == head,
        Task::Adv(adv::AdvTask::LookEnd { start }) => x == start,
        Task::Adv(adv::AdvTask::Land { at }) => x == at,
        Task::Adv(adv::AdvTask::CondNo { site, .. }) => match site {
            adv::Site::Cond(a) => x == a,
            adv::Site::Look(a) => x == a,
            adv::Site::Jump(a) => x == a,
            adv::Site::None => false,
        },
        Task::Adv(adv::AdvTask::BehindNext { inner, split, .. }) => x == inner || (split matches Some(s) && x == s),
        _ => false,
    }
}

/// Where the alternation exits task `t` patches start in
/// `Compiler::exits`.
pub(crate) open spec fn alt_base(t: Task) -> Option<int> {
    match t {
        Task::AltNext { base, .. } => Some(base as int),
        Task::AltEnd { base, .. } => Some(base as int),
        _ => None,
    }
}

/// Where the per-branch lookbehind exits task `t` patches start in
/// `adv::State::exits`.
pub(crate) open spec fn behind_base(t: Task) -> Option<int> {
    match t {
        Task::Adv(adv::AdvTask::BehindNext { base, .. }) => Some(base as int),
        _ => None,
    }
}

/// An instruction a waiting `Task::Emit` emits: no targets, no
/// `Capture` and no call.
pub(crate) open spec fn no_jumps(i: Inst) -> bool {
    !(i is Split || i is Jump || i is Repeat || i is NullCheck || i is Cond || i is LookStart || i is RepeatOne
        || i is Capture || i is Recurse)
}

/// Task `t`, other than a `CaptureEnd`, over the open frames `tasks`
/// (the ones under it) and the closed frames `fr` of `n` instructions:
/// its marks are at most `n`, inside no closed frame, and at or after the
/// start of each open frame; so are the exits it patches.
pub(crate) open spec fn held(
    n: int,
    fr: Seq<(int, int)>,
    tasks: Seq<Task>,
    exits: Seq<u32>,
    aexits: Seq<u32>,
    t: Task,
) -> bool {
    &&& !(t is CaptureEnd)
    &&& forall|x: int| #[trigger] has_mark(t, x) ==> x <= n && unstraddled(fr, x) && starts_le(tasks, x)
    &&& (alt_base(t) matches Some(b) ==> forall|k: int|
        b <= k < exits.len() ==> starts_le(tasks, #[trigger] exits[k] as int))
    &&& (behind_base(t) matches Some(b) ==> forall|k: int|
        b <= k < aexits.len() ==> starts_le(tasks, #[trigger] aexits[k] as int))
    &&& (t matches Task::Emit(i) ==> no_jumps(i))
}

/// Every mark of `tasks` is at most `s`.
pub(crate) open spec fn marks_le(tasks: Seq<Task>, s: int) -> bool {
    forall|i: int, x: int| 0 <= i < tasks.len() && #[trigger] has_mark(tasks[i], x) ==> x <= s
}

/// Frame `f` of `insts`: a `RegSavePos` and, after it, a `Capture` of
/// its register.
pub(crate) open spec fn frame_shape(insts: Seq<Inst>, f: (int, int)) -> bool {
    &&& 0 <= f.0 < f.1 < insts.len()
    &&& match (insts[f.0], insts[f.1]) {
        (Inst::RegSavePos { reg }, Inst::Capture { reg: r, .. }) => r == reg,
        _ => false,
    }
}

/// Task `t` opens the frame the `Capture` `i` at `q` belongs to.
pub(crate) open spec fn cap_of(t: Task, i: Inst, q: int) -> bool {
    match (t, i) {
        (Task::CaptureEnd { group, reg, start }, Inst::Capture { group: g, reg: r }) => g == group && r == reg && start
            < q,
        _ => false,
    }
}

/// The `Capture` at `q` lies in a closed frame a `Capture` like it ends,
/// or after the start of an open frame of its group.
pub(crate) open spec fn covered(insts: Seq<Inst>, tasks: Seq<Task>, fr: Seq<(int, int)>, q: int) -> bool {
    ||| exists|i: int| #![trigger fr[i]] 0 <= i < fr.len() && fr[i].0 < q <= fr[i].1 && insts[fr[i].1] == insts[q]
    ||| exists|j: int| #![trigger tasks[j]] 0 <= j < tasks.len() && cap_of(tasks[j], insts[q], q)
}

/// No move of `insts` comes from before `s` to after it.
pub(crate) open spec fn open_entry(insts: Seq<Inst>, s: int) -> bool {
    forall|pc: int, t: int| 0 <= pc < insts.len() && #[trigger] live(insts, pc, t) && s < t ==> s <= pc
}

/// The frames of the program so far: its moves are [`edge_fine`]; each
/// closed frame and open one starts at a `RegSavePos` of its register;
/// each `Capture` is [`covered`]; each task is [`held`] over the open
/// frames under it, and each open frame starts at or after the marks of
/// the tasks under it.
pub(crate) open spec fn frames_ok(
    insts: Seq<Inst>,
    tasks: Seq<Task>,
    exits: Seq<u32>,
    aexits: Seq<u32>,
    fr: Seq<(int, int)>,
) -> bool {
    &&& forall|pc: int, t: int|
        0 <= pc < insts.len() && #[trigger] live(insts, pc, t) ==> edge_fine(insts.len() as int, fr, tasks, pc, t)
    &&& forall|i: int| 0 <= i < fr.len() ==> frame_shape(insts, #[trigger] fr[i])
    &&& forall|j: int|
        0 <= j < tasks.len() ==> (#[trigger] tasks[j] matches Task::CaptureEnd { reg, start, .. } ==> start
            < insts.len() && insts[start as int] == Inst::RegSavePos { reg })
    &&& forall|q: int| 0 <= q < insts.len() && (#[trigger] insts[q]) is Capture ==> covered(insts, tasks, fr, q)
    &&& forall|j: int|
        0 <= j < tasks.len() && !(#[trigger] tasks[j] is CaptureEnd) ==> held(
            insts.len() as int,
            fr,
            tasks.take(j),
            exits,
            aexits,
            tasks[j],
        )
    &&& forall|j: int|
        0 <= j < tasks.len() ==> (#[trigger] tasks[j] matches Task::CaptureEnd { start, .. } ==> marks_le(
            tasks.take(j),
            start as int,
        ))
}

/// The first `j` tasks of `tasks` with `t` pushed are the first `j` of
/// `tasks`.
proof fn lemma_take_push(tasks: Seq<Task>, t: Task, j: int)
    requires
        0 <= j <= tasks.len(),
    ensures
        tasks.push(t).take(j) == tasks.take(j),
        tasks.push(t).take(tasks.len() as int) == tasks,
{
    assert(tasks.push(t).take(j) =~= tasks.take(j));
    assert(tasks.push(t).take(tasks.len() as int) =~= tasks);
}

/// [`starts_le`] of some tasks holds of the first `j`.
proof fn lemma_starts_take(tasks: Seq<Task>, x: int, j: int)
    requires
        starts_le(tasks, x),
        0 <= j <= tasks.len(),
    ensures
        starts_le(tasks.take(j), x),
{
    assert forall|i: int| 0 <= i < tasks.take(j).len() implies (#[trigger] tasks.take(j)[i] matches Task::CaptureEnd {
        start,
        ..
    } ==> start <= x) by {
        assert(tasks.take(j)[i] == tasks[i]);
    }
}

/// What the invariant says of the program's end: every open frame starts
/// before it, every move stays within it, every mark is at most it, and
/// every index from it on is inside no closed frame.
pub(crate) proof fn lemma_frames_bound(
    insts: Seq<Inst>,
    tasks: Seq<Task>,
    exits: Seq<u32>,
    aexits: Seq<u32>,
    fr: Seq<(int, int)>,
)
    requires
        frames_ok(insts, tasks, exits, aexits, fr),
    ensures
        starts_le(tasks, insts.len() - 1),
        starts_le(tasks, insts.len() as int),
        marks_le(tasks, insts.len() as int),
        forall|x: int| x >= insts.len() ==> #[trigger] unstraddled(fr, x),
        unstraddled(fr, 0),
        forall|pc: int, t: int| 0 <= pc < insts.len() && #[trigger] live(insts, pc, t) ==> t <= insts.len(),
{
    let n = insts.len() as int;
    assert forall|j: int| 0 <= j < tasks.len() implies (#[trigger] tasks[j] matches Task::CaptureEnd { start, .. }
        ==> start <= n - 1) by {
        if let Task::CaptureEnd { start, .. } = tasks[j] {
        }
    }
    assert forall|j: int| 0 <= j < tasks.len() implies (#[trigger] tasks[j] matches Task::CaptureEnd { start, .. }
        ==> start <= n) by {
        if let Task::CaptureEnd { start, .. } = tasks[j] {
        }
    }
    assert forall|i: int, x: int| 0 <= i < tasks.len() && #[trigger] has_mark(tasks[i], x) implies x <= n by {
        assert(!(tasks[i] is CaptureEnd));
        assert(held(n, fr, tasks.take(i), exits, aexits, tasks[i]));
    }
    assert forall|x: int| x >= n implies #[trigger] unstraddled(fr, x) by {
        assert forall|i: int| 0 <= i < fr.len() implies !(fr[i].0 < x <= #[trigger] fr[i].1) by {
            assert(frame_shape(insts, fr[i]));
        }
    }
    assert forall|i: int| 0 <= i < fr.len() implies !(fr[i].0 < 0 <= #[trigger] fr[i].1) by {
        assert(frame_shape(insts, fr[i]));
    }
    assert forall|pc: int, t: int| 0 <= pc < insts.len() && #[trigger] live(insts, pc, t) implies t <= n by {
        assert(edge_fine(n, fr, tasks, pc, t));
    }
}

/// The `Capture` at `x` stays [`covered`] in `q` when it and every closed
/// frame's end are as in `insts`.
proof fn lemma_covered_keep(
    insts: Seq<Inst>,
    q: Seq<Inst>,
    tasks: Seq<Task>,
    fr: Seq<(int, int)>,
    x: int,
)
    requires
        covered(insts, tasks, fr, x),
        q[x] == insts[x],
        forall|i: int| 0 <= i < fr.len() ==> q[#[trigger] fr[i].1] == insts[fr[i].1],
    ensures
        covered(q, tasks, fr, x),
{
    if exists|i: int| #![trigger fr[i]] 0 <= i < fr.len() && fr[i].0 < x <= fr[i].1 && insts[fr[i].1] == insts[x] {
        let i = choose|i: int| #![trigger fr[i]] 0 <= i < fr.len() && fr[i].0 < x <= fr[i].1 && insts[fr[i].1] == insts[x];
        assert(q[fr[i].1] == insts[fr[i].1]);
    } else {
        let j = choose|j: int| #![trigger tasks[j]] 0 <= j < tasks.len() && cap_of(tasks[j], insts[x], x);
        assert(cap_of(tasks[j], q[x], x));
    }
}

/// The empty program, with no tasks and no frames.
pub(crate) proof fn lemma_frames_new(exits: Seq<u32>, aexits: Seq<u32>)
    ensures
        frames_ok(Seq::empty(), Seq::empty(), exits, aexits, Seq::empty()),
{
}

/// Appended instructions keep [`frames_ok`] when their moves stay in the
/// program, each to an index from the old end on or inside no closed
/// frame, and each `Capture` among them is of an open frame.
pub(crate) proof fn lemma_frames_append(
    insts: Seq<Inst>,
    extra: Seq<Inst>,
    tasks: Seq<Task>,
    exits: Seq<u32>,
    aexits: Seq<u32>,
    fr: Seq<(int, int)>,
)
    requires
        frames_ok(insts, tasks, exits, aexits, fr),
        forall|pc: int, t: int|
            insts.len() <= pc < insts.len() + extra.len() && #[trigger] live(insts + extra, pc, t) ==> t <= insts.len()
                + extra.len() && (t >= insts.len() || unstraddled(fr, t)),
        forall|pc: int|
            insts.len() <= pc < insts.len() + extra.len() && (#[trigger] (insts + extra)[pc]) is Capture ==> exists|j: int|
                #![trigger tasks[j]]
                0 <= j < tasks.len() && cap_of(tasks[j], (insts + extra)[pc], pc),
    ensures
        frames_ok(insts + extra, tasks, exits, aexits, fr),
{
    let q = insts + extra;
    let n = insts.len() as int;
    let m = q.len() as int;
    assert forall|x: int| 0 <= x < n implies #[trigger] q[x] == insts[x] by {}
    assert forall|pc: int, t: int| 0 <= pc < m && #[trigger] live(q, pc, t) implies edge_fine(m, fr, tasks, pc, t) by {
        if pc < n {
            assert(q[pc] == insts[pc]);
            assert(live(insts, pc, t));
            assert(edge_fine(n, fr, tasks, pc, t));
        } else {
            assert forall|i: int| 0 <= i < fr.len() && fr[i].0 < t <= #[trigger] fr[i].1 implies fr[i].0 <= pc
                < fr[i].1 by {
                assert(frame_shape(insts, fr[i]));
            }
            assert forall|j: int| 0 <= j < tasks.len() implies (#[trigger] tasks[j] matches Task::CaptureEnd {
                start,
                ..
            } ==> (start < t ==> start <= pc)) by {
                if let Task::CaptureEnd { start, .. } = tasks[j] {
                }
            }
        }
    }
    assert forall|i: int| 0 <= i < fr.len() implies frame_shape(q, #[trigger] fr[i]) by {
        assert(frame_shape(insts, fr[i]));
        assert(q[fr[i].0] == insts[fr[i].0]);
        assert(q[fr[i].1] == insts[fr[i].1]);
    }
    assert forall|j: int| 0 <= j < tasks.len() implies (#[trigger] tasks[j] matches Task::CaptureEnd { reg, start, .. }
        ==> start < q.len() && q[start as int] == Inst::RegSavePos { reg }) by {
        if let Task::CaptureEnd { start, .. } = tasks[j] {
            assert(q[start as int] == insts[start as int]);
        }
    }
    assert forall|x: int| 0 <= x < m && (#[trigger] q[x]) is Capture implies covered(q, tasks, fr, x) by {
        if x < n {
            assert forall|i: int| 0 <= i < fr.len() implies q[#[trigger] fr[i].1] == insts[fr[i].1] by {
                assert(frame_shape(insts, fr[i]));
            }
            lemma_covered_keep(insts, q, tasks, fr, x);
        }
    }
    assert forall|j: int| 0 <= j < tasks.len() && !(#[trigger] tasks[j] is CaptureEnd) implies held(
        m,
        fr,
        tasks.take(j),
        exits,
        aexits,
        tasks[j],
    ) by {
        assert(held(n, fr, tasks.take(j), exits, aexits, tasks[j]));
    }
}

/// A patch at `at`, which is neither a `RegSavePos` nor a `Capture`
/// before or after, keeps [`frames_ok`] when each move it adds is
/// [`edge_fine`].
pub(crate) proof fn lemma_frames_patch(
    insts: Seq<Inst>,
    at: int,
    inst: Inst,
    tasks: Seq<Task>,
    exits: Seq<u32>,
    aexits: Seq<u32>,
    fr: Seq<(int, int)>,
)
    requires
        frames_ok(insts, tasks, exits, aexits, fr),
        0 <= at < insts.len(),
        !(insts[at] is RegSavePos || insts[at] is Capture),
        !(inst is RegSavePos || inst is Capture),
        forall|t: int| inst_live(inst, at, t) && !live(insts, at, t) ==> edge_fine(insts.len() as int, fr, tasks, at, t),
    ensures
        frames_ok(insts.update(at, inst), tasks, exits, aexits, fr),
{
    let q = insts.update(at, inst);
    let n = insts.len() as int;
    assert forall|x: int| 0 <= x < n && x != at implies #[trigger] q[x] == insts[x] by {}
    assert forall|pc: int, t: int| 0 <= pc < n && #[trigger] live(q, pc, t) implies edge_fine(n, fr, tasks, pc, t) by {
        if pc != at {
            assert(live(insts, pc, t));
        } else if live(insts, pc, t) {
        } else {
            assert(inst_live(inst, at, t));
        }
    }
    assert forall|i: int| 0 <= i < fr.len() implies frame_shape(q, #[trigger] fr[i]) by {
        assert(frame_shape(insts, fr[i]));
        assert(q[fr[i].0] == insts[fr[i].0]);
        assert(q[fr[i].1] == insts[fr[i].1]);
    }
    assert forall|j: int| 0 <= j < tasks.len() implies (#[trigger] tasks[j] matches Task::CaptureEnd { reg, start, .. }
        ==> start < q.len() && q[start as int] == Inst::RegSavePos { reg }) by {
        if let Task::CaptureEnd { start, .. } = tasks[j] {
            assert(q[start as int] == insts[start as int]);
        }
    }
    assert forall|x: int| 0 <= x < n && (#[trigger] q[x]) is Capture implies covered(q, tasks, fr, x) by {
        assert(x != at);
        assert forall|i: int| 0 <= i < fr.len() implies q[#[trigger] fr[i].1] == insts[fr[i].1] by {
            assert(frame_shape(insts, fr[i]));
        }
        lemma_covered_keep(insts, q, tasks, fr, x);
    }
}

/// The running task `t`, not a `CaptureEnd`, is not needed by
/// [`frames_ok`]; it is [`held`] over the open frames.
pub(crate) proof fn lemma_frames_drop(
    insts: Seq<Inst>,
    tasks: Seq<Task>,
    t: Task,
    exits: Seq<u32>,
    aexits: Seq<u32>,
    fr: Seq<(int, int)>,
)
    requires
        frames_ok(insts, tasks.push(t), exits, aexits, fr),
        !(t is CaptureEnd),
    ensures
        frames_ok(insts, tasks, exits, aexits, fr),
        held(insts.len() as int, fr, tasks, exits, aexits, t),
{
    let w = tasks.push(t);
    let n = insts.len() as int;
    assert forall|j: int| 0 <= j < tasks.len() implies #[trigger] w[j] == tasks[j] by {}
    assert forall|pc: int, t2: int| 0 <= pc < n && #[trigger] live(insts, pc, t2) implies edge_fine(n, fr, tasks, pc, t2) by {
        assert(edge_fine(n, fr, w, pc, t2));
        assert forall|j: int| 0 <= j < tasks.len() implies (#[trigger] tasks[j] matches Task::CaptureEnd { start, .. }
            ==> (start < t2 ==> start <= pc)) by {
            assert(w[j] == tasks[j]);
        }
    }
    assert forall|j: int| 0 <= j < tasks.len() implies (#[trigger] tasks[j] matches Task::CaptureEnd { reg, start, .. }
        ==> start < insts.len() && insts[start as int] == Inst::RegSavePos { reg }) by {
        assert(w[j] == tasks[j]);
    }
    assert forall|x: int| 0 <= x < n && (#[trigger] insts[x]) is Capture implies covered(insts, tasks, fr, x) by {
        assert(covered(insts, w, fr, x));
        if !(exists|i: int| #![trigger fr[i]] 0 <= i < fr.len() && fr[i].0 < x <= fr[i].1 && insts[fr[i].1] == insts[x]) {
            let j = choose|j: int| #![trigger w[j]] 0 <= j < w.len() && cap_of(w[j], insts[x], x);
            assert(j < tasks.len());
            assert(w[j] == tasks[j]);
        }
    }
    assert forall|j: int| 0 <= j < tasks.len() && !(#[trigger] tasks[j] is CaptureEnd) implies held(
        n,
        fr,
        tasks.take(j),
        exits,
        aexits,
        tasks[j],
    ) by {
        assert(w[j] == tasks[j]);
        lemma_take_push(tasks, t, j);
    }
    assert forall|j: int| 0 <= j < tasks.len() implies (#[trigger] tasks[j] matches Task::CaptureEnd { start, .. }
        ==> marks_le(tasks.take(j), start as int)) by {
        assert(w[j] == tasks[j]);
        lemma_take_push(tasks, t, j);
    }
    assert(w[tasks.len() as int] == t);
    lemma_take_push(tasks, t, tasks.len() as int);
}

/// A task pushed that is not a `CaptureEnd` keeps [`frames_ok`] when it is
/// [`held`].
pub(crate) proof fn lemma_frames_push(
    insts: Seq<Inst>,
    tasks: Seq<Task>,
    t: Task,
    exits: Seq<u32>,
    aexits: Seq<u32>,
    fr: Seq<(int, int)>,
)
    requires
        frames_ok(insts, tasks, exits, aexits, fr),
        held(insts.len() as int, fr, tasks, exits, aexits, t),
    ensures
        frames_ok(insts, tasks.push(t), exits, aexits, fr),
{
    let w = tasks.push(t);
    let n = insts.len() as int;
    assert(w[tasks.len() as int] == t);
    assert forall|j: int| 0 <= j < tasks.len() implies #[trigger] w[j] == tasks[j] by {}
    assert forall|pc: int, t2: int| 0 <= pc < n && #[trigger] live(insts, pc, t2) implies edge_fine(n, fr, w, pc, t2) by {
        assert(edge_fine(n, fr, tasks, pc, t2));
        assert forall|j: int| 0 <= j < w.len() implies (#[trigger] w[j] matches Task::CaptureEnd { start, .. } ==> (start
            < t2 ==> start <= pc)) by {
            if j < tasks.len() {
                assert(w[j] == tasks[j]);
            }
        }
    }
    assert forall|j: int| 0 <= j < w.len() implies (#[trigger] w[j] matches Task::CaptureEnd { reg, start, .. } ==> start
        < insts.len() && insts[start as int] == Inst::RegSavePos { reg }) by {
        if j < tasks.len() {
            assert(w[j] == tasks[j]);
        }
    }
    assert forall|x: int| 0 <= x < n && (#[trigger] insts[x]) is Capture implies covered(insts, w, fr, x) by {
        assert(covered(insts, tasks, fr, x));
        if !(exists|i: int| #![trigger fr[i]] 0 <= i < fr.len() && fr[i].0 < x <= fr[i].1 && insts[fr[i].1] == insts[x]) {
            let j = choose|j: int| #![trigger tasks[j]] 0 <= j < tasks.len() && cap_of(tasks[j], insts[x], x);
            assert(w[j] == tasks[j]);
        }
    }
    assert forall|j: int| 0 <= j < w.len() && !(#[trigger] w[j] is CaptureEnd) implies held(n, fr, w.take(j), exits, aexits, w[j]) by {
        lemma_take_push(tasks, t, j);
        if j < tasks.len() {
            assert(w[j] == tasks[j]);
        }
    }
    assert forall|j: int| 0 <= j < w.len() implies (#[trigger] w[j] matches Task::CaptureEnd { start, .. } ==> marks_le(
        w.take(j),
        start as int,
    )) by {
        lemma_take_push(tasks, t, j);
        if j < tasks.len() {
            assert(w[j] == tasks[j]);
        }
    }
}

/// A `CaptureEnd` pushed for the `RegSavePos` at `start` keeps
/// [`frames_ok`] when no move comes from before `start` to after it and
/// every mark of the tasks under it is at most `start`.
pub(crate) proof fn lemma_frames_open(
    insts: Seq<Inst>,
    tasks: Seq<Task>,
    group: u32,
    reg: u32,
    start: u32,
    exits: Seq<u32>,
    aexits: Seq<u32>,
    fr: Seq<(int, int)>,
)
    requires
        frames_ok(insts, tasks, exits, aexits, fr),
        start < insts.len(),
        insts[start as int] == (Inst::RegSavePos { reg }),
        open_entry(insts, start as int),
        marks_le(tasks, start as int),
    ensures
        frames_ok(insts, tasks.push(Task::CaptureEnd { group, reg, start }), exits, aexits, fr),
{
    let t = Task::CaptureEnd { group, reg, start };
    let w = tasks.push(t);
    let n = insts.len() as int;
    assert(w[tasks.len() as int] == t);
    assert forall|j: int| 0 <= j < tasks.len() implies #[trigger] w[j] == tasks[j] by {}
    assert forall|pc: int, t2: int| 0 <= pc < n && #[trigger] live(insts, pc, t2) implies edge_fine(n, fr, w, pc, t2) by {
        assert(edge_fine(n, fr, tasks, pc, t2));
        assert forall|j: int| 0 <= j < w.len() implies (#[trigger] w[j] matches Task::CaptureEnd { start, .. } ==> (start
            < t2 ==> start <= pc)) by {
            if j < tasks.len() {
                assert(w[j] == tasks[j]);
            }
        }
    }
    assert forall|j: int| 0 <= j < w.len() implies (#[trigger] w[j] matches Task::CaptureEnd { reg, start, .. } ==> start
        < insts.len() && insts[start as int] == Inst::RegSavePos { reg }) by {
        if j < tasks.len() {
            assert(w[j] == tasks[j]);
        }
    }
    assert forall|x: int| 0 <= x < n && (#[trigger] insts[x]) is Capture implies covered(insts, w, fr, x) by {
        assert(covered(insts, tasks, fr, x));
        if !(exists|i: int| #![trigger fr[i]] 0 <= i < fr.len() && fr[i].0 < x <= fr[i].1 && insts[fr[i].1] == insts[x]) {
            let j = choose|j: int| #![trigger tasks[j]] 0 <= j < tasks.len() && cap_of(tasks[j], insts[x], x);
            assert(w[j] == tasks[j]);
        }
    }
    assert forall|j: int| 0 <= j < w.len() && !(#[trigger] w[j] is CaptureEnd) implies held(n, fr, w.take(j), exits, aexits, w[j]) by {
        lemma_take_push(tasks, t, j);
        assert(w[j] == tasks[j]);
    }
    assert forall|j: int| 0 <= j < w.len() implies (#[trigger] w[j] matches Task::CaptureEnd { start, .. } ==> marks_le(
        w.take(j),
        start as int,
    )) by {
        lemma_take_push(tasks, t, j);
        if j < tasks.len() {
            assert(w[j] == tasks[j]);
        }
    }
}

/// The running `CaptureEnd` appends its `Capture`, which closes its
/// frame: from its `RegSavePos` to the `Capture`.
pub(crate) proof fn lemma_frames_close(
    insts: Seq<Inst>,
    tasks: Seq<Task>,
    group: u32,
    reg: u32,
    start: u32,
    exits: Seq<u32>,
    aexits: Seq<u32>,
    fr: Seq<(int, int)>,
)
    requires
        frames_ok(insts, tasks.push(Task::CaptureEnd { group, reg, start }), exits, aexits, fr),
    ensures
        frames_ok(
            insts.push(Inst::Capture { group, reg }),
            tasks,
            exits,
            aexits,
            fr.push((start as int, insts.len() as int)),
        ),
{
    let t = Task::CaptureEnd { group, reg, start };
    let w = tasks.push(t);
    let n = insts.len() as int;
    let q = insts.push(Inst::Capture { group, reg });
    let f = (start as int, n);
    let fr2 = fr.push(f);
    assert(w[tasks.len() as int] == t);
    assert forall|j: int| 0 <= j < tasks.len() implies #[trigger] w[j] == tasks[j] by {}
    assert forall|x: int| 0 <= x < n implies #[trigger] q[x] == insts[x] by {}
    assert forall|i: int| 0 <= i < fr.len() implies #[trigger] fr2[i] == fr[i] by {}
    assert(fr2[fr.len() as int] == f);
    assert(start < n && insts[start as int] == Inst::RegSavePos { reg });
    assert forall|pc: int, t2: int| 0 <= pc < n + 1 && #[trigger] live(q, pc, t2) implies edge_fine(n + 1, fr2, tasks, pc, t2) by {
        if pc < n {
            assert(q[pc] == insts[pc]);
            assert(live(insts, pc, t2));
            assert(edge_fine(n, fr, w, pc, t2));
            assert forall|i: int| 0 <= i < fr2.len() && fr2[i].0 < t2 <= #[trigger] fr2[i].1 implies fr2[i].0 <= pc
                < fr2[i].1 by {
                if i < fr.len() {
                    assert(fr2[i] == fr[i]);
                }
            }
            assert forall|j: int| 0 <= j < tasks.len() implies (#[trigger] tasks[j] matches Task::CaptureEnd {
                start,
                ..
            } ==> (start < t2 ==> start <= pc)) by {
                assert(w[j] == tasks[j]);
            }
        } else {
            assert(t2 == n + 1);
            assert forall|i: int| 0 <= i < fr2.len() && fr2[i].0 < t2 <= #[trigger] fr2[i].1 implies fr2[i].0 <= pc
                < fr2[i].1 by {
                if i < fr.len() {
                    assert(fr2[i] == fr[i]);
                    assert(frame_shape(insts, fr[i]));
                }
            }
            assert forall|j: int| 0 <= j < tasks.len() implies (#[trigger] tasks[j] matches Task::CaptureEnd {
                start,
                ..
            } ==> (start < t2 ==> start <= pc)) by {
                assert(w[j] == tasks[j]);
            }
        }
    }
    assert forall|i: int| 0 <= i < fr2.len() implies frame_shape(q, #[trigger] fr2[i]) by {
        if i < fr.len() {
            assert(fr2[i] == fr[i]);
            assert(frame_shape(insts, fr[i]));
            assert(q[fr[i].0] == insts[fr[i].0]);
            assert(q[fr[i].1] == insts[fr[i].1]);
        } else {
            assert(q[start as int] == insts[start as int]);
            assert(q[n] == Inst::Capture { group, reg });
        }
    }
    assert forall|j: int| 0 <= j < tasks.len() implies (#[trigger] tasks[j] matches Task::CaptureEnd { reg, start, .. }
        ==> start < q.len() && q[start as int] == Inst::RegSavePos { reg }) by {
        assert(w[j] == tasks[j]);
        if let Task::CaptureEnd { start, .. } = tasks[j] {
            assert(q[start as int] == insts[start as int]);
        }
    }
    assert forall|x: int| 0 <= x < n + 1 && (#[trigger] q[x]) is Capture implies covered(q, tasks, fr2, x) by {
        if x < n {
            assert(covered(insts, w, fr, x));
            if exists|i: int| #![trigger fr[i]] 0 <= i < fr.len() && fr[i].0 < x <= fr[i].1 && insts[fr[i].1] == insts[x] {
                let i = choose|i: int| #![trigger fr[i]] 0 <= i < fr.len() && fr[i].0 < x <= fr[i].1 && insts[fr[i].1]
                    == insts[x];
                assert(frame_shape(insts, fr[i]));
                assert(fr2[i] == fr[i]);
                assert(q[fr2[i].1] == q[x]);
            } else {
                let j = choose|j: int| #![trigger w[j]] 0 <= j < w.len() && cap_of(w[j], insts[x], x);
                if j < tasks.len() {
                    assert(w[j] == tasks[j]);
                    assert(cap_of(tasks[j], q[x], x));
                } else {
                    assert(w[j] == t);
                    assert(q[x] == Inst::Capture { group, reg });
                    assert(fr2[fr.len() as int].0 < x <= fr2[fr.len() as int].1);
                    assert(q[fr2[fr.len() as int].1] == q[x]);
                }
            }
        } else {
            assert(fr2[fr.len() as int].0 < x <= fr2[fr.len() as int].1);
            assert(q[fr2[fr.len() as int].1] == q[x]);
        }
    }
    assert(marks_le(tasks, start as int)) by {
        assert(marks_le(w.take(tasks.len() as int), start as int));
        lemma_take_push(tasks, t, tasks.len() as int);
    }
    assert forall|j: int| 0 <= j < tasks.len() && !(#[trigger] tasks[j] is CaptureEnd) implies held(
        n + 1,
        fr2,
        tasks.take(j),
        exits,
        aexits,
        tasks[j],
    ) by {
        assert(w[j] == tasks[j]);
        lemma_take_push(tasks, t, j);
        assert(held(n, fr, tasks.take(j), exits, aexits, tasks[j]));
        assert forall|x: int| #[trigger] has_mark(tasks[j], x) implies x <= n + 1 && unstraddled(fr2, x) && starts_le(
            tasks.take(j),
            x,
        ) by {
            assert(x <= start);
            assert(unstraddled(fr, x));
            assert forall|i: int| 0 <= i < fr2.len() implies !(fr2[i].0 < x <= #[trigger] fr2[i].1) by {
                if i < fr.len() {
                    assert(fr2[i] == fr[i]);
                }
            }
        }
    }
    assert forall|j: int| 0 <= j < tasks.len() implies (#[trigger] tasks[j] matches Task::CaptureEnd { start, .. }
        ==> marks_le(tasks.take(j), start as int)) by {
        assert(w[j] == tasks[j]);
        lemma_take_push(tasks, t, j);
    }
}

/// [`frames_ok`] with other exit lists: each exit is one the old list had
/// at the same index, or at or after the start of every open frame.
pub(crate) proof fn lemma_frames_exits(
    insts: Seq<Inst>,
    tasks: Seq<Task>,
    exits: Seq<u32>,
    aexits: Seq<u32>,
    exits2: Seq<u32>,
    aexits2: Seq<u32>,
    fr: Seq<(int, int)>,
)
    requires
        frames_ok(insts, tasks, exits, aexits, fr),
        forall|k: int| 0 <= k < exits2.len() ==> (k < exits.len() && #[trigger] exits2[k] == exits[k]) || starts_le(tasks, exits2[k] as int),
        forall|k: int| 0 <= k < aexits2.len() ==> (k < aexits.len() && #[trigger] aexits2[k] == aexits[k]) || starts_le(tasks, aexits2[k] as int),
    ensures
        frames_ok(insts, tasks, exits2, aexits2, fr),
{
    let n = insts.len() as int;
    assert forall|j: int| 0 <= j < tasks.len() && !(#[trigger] tasks[j] is CaptureEnd) implies held(
        n,
        fr,
        tasks.take(j),
        exits2,
        aexits2,
        tasks[j],
    ) by {
        let t = tasks[j];
        assert(held(n, fr, tasks.take(j), exits, aexits, t));
        if let Some(b) = alt_base(t) {
            assert forall|k: int| b <= k < exits2.len() implies starts_le(tasks.take(j), #[trigger] exits2[k] as int) by {
                if !(k < exits.len() && exits2[k] == exits[k]) {
                    lemma_starts_take(tasks, exits2[k] as int, j);
                }
            }
        }
        if let Some(b) = behind_base(t) {
            assert forall|k: int| b <= k < aexits2.len() implies starts_le(tasks.take(j), #[trigger] aexits2[k] as int) by {
                if !(k < aexits.len() && aexits2[k] == aexits[k]) {
                    lemma_starts_take(tasks, aexits2[k] as int, j);
                }
            }
        }
    }
}

/// Instruction `i` appended at `pc`, the program then `m` long and `n`
/// before the appends: its targets are in the program (a `RepeatOne`'s
/// item after it, a `LookStart`'s end still the placeholder), and each
/// before `n` is 0 or inside no closed frame.
pub(crate) open spec fn emit_ok(i: Inst, pc: int, m: int, n: int, fr: Seq<(int, int)>) -> bool {
    &&& targets_le(i, m)
    &&& pc + 1 <= m
    &&& (i is RepeatOne ==> pc + 2 <= m)
    &&& (i matches Inst::LookStart { end, .. } ==> end <= pc)
    &&& forall|t: int| inst_live(i, pc, t) && t < n ==> t == 0 || unstraddled(fr, t)
}

/// Appended instructions that are each [`emit_ok`], and each `Capture`
/// among them of an open frame, keep [`frames_ok`]; the old end is inside
/// no closed frame and at or after the start of every open one.
pub(crate) proof fn lemma_frames_emits(
    insts: Seq<Inst>,
    extra: Seq<Inst>,
    tasks: Seq<Task>,
    exits: Seq<u32>,
    aexits: Seq<u32>,
    fr: Seq<(int, int)>,
)
    requires
        frames_ok(insts, tasks, exits, aexits, fr),
        forall|k: int|
            0 <= k < extra.len() ==> emit_ok(
                #[trigger] extra[k],
                insts.len() + k,
                (insts.len() + extra.len()) as int,
                insts.len() as int,
                fr,
            ),
        forall|k: int|
            0 <= k < extra.len() && (#[trigger] extra[k]) is Capture ==> exists|j: int|
                #![trigger tasks[j]]
                0 <= j < tasks.len() && cap_of(tasks[j], extra[k], insts.len() + k),
    ensures
        frames_ok(insts + extra, tasks, exits, aexits, fr),
        unstraddled(fr, insts.len() as int),
        starts_le(tasks, insts.len() as int),
{
    let q = insts + extra;
    let n = insts.len() as int;
    let m = q.len() as int;
    lemma_frames_bound(insts, tasks, exits, aexits, fr);
    assert forall|pc: int, t: int| n <= pc < m && #[trigger] live(q, pc, t) implies t <= m && (t >= n || unstraddled(
        fr,
        t,
    )) by {
        let k = pc - n;
        assert(q[pc] == extra[k]);
        assert(emit_ok(extra[k], pc, m, n, fr));
        assert(inst_live(extra[k], pc, t));
    }
    assert forall|pc: int| n <= pc < m && (#[trigger] q[pc]) is Capture implies exists|j: int|
        #![trigger tasks[j]]
        0 <= j < tasks.len() && cap_of(tasks[j], q[pc], pc) by {
        let k = pc - n;
        assert(q[pc] == extra[k]);
        assert(extra[k] is Capture);
    }
    lemma_frames_append(insts, extra, tasks, exits, aexits, fr);
    assert(starts_le(tasks, n)) by {
        assert forall|j: int| 0 <= j < tasks.len() implies (#[trigger] tasks[j] matches Task::CaptureEnd { start, .. }
            ==> start <= n) by {
            if let Task::CaptureEnd { start, .. } = tasks[j] {
            }
        }
    }
}

/// [`lemma_frames_emits`] of one instruction, appended with `push`.
pub(crate) proof fn lemma_frames_emit(
    insts: Seq<Inst>,
    inst: Inst,
    tasks: Seq<Task>,
    exits: Seq<u32>,
    aexits: Seq<u32>,
    fr: Seq<(int, int)>,
)
    requires
        frames_ok(insts, tasks, exits, aexits, fr),
        emit_ok(inst, insts.len() as int, (insts.len() + 1) as int, insts.len() as int, fr),
        inst is Capture ==> exists|j: int|
            #![trigger tasks[j]]
            0 <= j < tasks.len() && cap_of(tasks[j], inst, insts.len() as int),
    ensures
        frames_ok(insts.push(inst), tasks, exits, aexits, fr),
        unstraddled(fr, insts.len() as int),
        starts_le(tasks, insts.len() as int),
{
    let e = seq![inst];
    assert(e[0] == inst);
    assert(insts.push(inst) =~= insts + e);
    lemma_frames_emits(insts, e, tasks, exits, aexits, fr);
}

/// [`held`] at a program length holds at a longer one.
pub(crate) proof fn lemma_held_grow(
    n: int,
    m: int,
    fr: Seq<(int, int)>,
    tasks: Seq<Task>,
    exits: Seq<u32>,
    aexits: Seq<u32>,
    t: Task,
)
    requires
        held(n, fr, tasks, exits, aexits, t),
        n <= m,
    ensures
        held(m, fr, tasks, exits, aexits, t),
{
}

/// The instruction a conditional's "no" branch is linked in at, if any.
pub(crate) open spec fn site_at(site: adv::Site) -> Option<int> {
    match site {
        adv::Site::Cond(a) => Some(a as int),
        adv::Site::Look(a) => Some(a as int),
        adv::Site::Jump(a) => Some(a as int),
        adv::Site::None => None,
    }
}

/// A conditional's site, for the `CondNo` that will patch it: at most the
/// program's end `n`, and before it inside no closed frame and at or after
/// the start of every open one.
pub(crate) open spec fn site_new(n: int, tasks: Seq<Task>, fr: Seq<(int, int)>, site: adv::Site) -> bool {
    site_at(site) matches Some(a) ==> a <= n && (a == n || (unstraddled(fr, a) && starts_le(tasks, a)))
}

/// [`held`], but a mark at the program's end `n` needs nothing more:
/// what a task just pushed may hold.
pub(crate) open spec fn held_new(
    n: int,
    fr: Seq<(int, int)>,
    tasks: Seq<Task>,
    exits: Seq<u32>,
    aexits: Seq<u32>,
    t: Task,
) -> bool {
    &&& !(t is CaptureEnd)
    &&& forall|x: int| #[trigger] has_mark(t, x) ==> x <= n && (x == n || (unstraddled(fr, x) && starts_le(tasks, x)))
    &&& (alt_base(t) matches Some(b) ==> forall|k: int|
        b <= k < exits.len() ==> starts_le(tasks, #[trigger] exits[k] as int))
    &&& (behind_base(t) matches Some(b) ==> forall|k: int|
        b <= k < aexits.len() ==> starts_le(tasks, #[trigger] aexits[k] as int))
    &&& (t matches Task::Emit(i) ==> no_jumps(i))
}

/// [`held_new`] is [`held`] under [`frames_ok`].
pub(crate) proof fn lemma_held_new(
    insts: Seq<Inst>,
    tasks: Seq<Task>,
    t: Task,
    exits: Seq<u32>,
    aexits: Seq<u32>,
    fr: Seq<(int, int)>,
)
    requires
        frames_ok(insts, tasks, exits, aexits, fr),
        held_new(insts.len() as int, fr, tasks, exits, aexits, t),
    ensures
        held(insts.len() as int, fr, tasks, exits, aexits, t),
{
    lemma_frames_bound(insts, tasks, exits, aexits, fr);
}

/// A patch's move from `at` to `t` is [`edge_fine`] when `t` is the next
/// instruction, or is in the program, inside no closed frame and at or
/// after the start of every open frame that `at` is.
pub(crate) proof fn lemma_edge_patch(
    insts: Seq<Inst>,
    tasks: Seq<Task>,
    exits: Seq<u32>,
    aexits: Seq<u32>,
    fr: Seq<(int, int)>,
    at: int,
    t: int,
)
    requires
        frames_ok(insts, tasks, exits, aexits, fr),
        0 <= at < insts.len(),
        t == at + 1 || (t <= insts.len() && (t == insts.len() || unstraddled(fr, t)) && starts_le(tasks, at)),
    ensures
        edge_fine(insts.len() as int, fr, tasks, at, t),
{
    lemma_frames_bound(insts, tasks, exits, aexits, fr);
    if t != at + 1 {
        assert(unstraddled(fr, t));
        assert forall|j: int| 0 <= j < tasks.len() implies (#[trigger] tasks[j] matches Task::CaptureEnd { start, .. }
            ==> (start < t ==> start <= at)) by {
            if let Task::CaptureEnd { start, .. } = tasks[j] {
            }
        }
    } else {
        assert forall|j: int| 0 <= j < tasks.len() implies (#[trigger] tasks[j] matches Task::CaptureEnd { start, .. }
            ==> (start < t ==> start <= at)) by {
            if let Task::CaptureEnd { start, .. } = tasks[j] {
            }
        }
    }
}

/// No move of a program comes from before its end to after it, so a
/// `RegSavePos` appended there starts a frame entered only from it on.
pub(crate) proof fn lemma_open_entry_new(insts: Seq<Inst>, reg: u32)
    requires
        forall|pc: int, t: int| 0 <= pc < insts.len() && #[trigger] live(insts, pc, t) ==> t <= insts.len(),
    ensures
        open_entry(insts.push(Inst::RegSavePos { reg }), insts.len() as int),
{
    let q = insts.push(Inst::RegSavePos { reg });
    assert forall|pc: int, t: int| 0 <= pc < q.len() && #[trigger] live(q, pc, t) && insts.len() < t implies insts.len()
        <= pc by {
        if pc < insts.len() {
            assert(q[pc] == insts[pc]);
            assert(live(insts, pc, t));
        }
    }
}

/// A program the invariant holds of with no task left, all its
/// `LookStart`s ended, has its `Capture`s framed.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_frames_done<U>(p: &Program<U>, exits: Seq<u32>, aexits: Seq<u32>, fr: Seq<(int, int)>)
    requires
        frames_ok(p.insts@, Seq::empty(), exits, aexits, fr),
        forall|pc: int| 0 <= pc < p.insts@.len() ==> (#[trigger] p.insts@[pc] matches Inst::LookStart { end, .. } ==> pc < end),
        nest_ok(p.insts@, Seq::empty(), fr),
    ensures
        captures_framed(p),
{
    let insts = p.insts@;
    let tasks = Seq::<Task>::empty();
    assert forall|q: int| 0 <= q < insts.len() && (#[trigger] insts[q]) is Capture implies exists|s: int, c: int|
        #![trigger frame(insts, s, c)]
        frame(insts, s, c) && s < q <= c && insts[c] == insts[q] by {
        assert(covered(insts, tasks, fr, q));
        let i = choose|i: int| #![trigger fr[i]] 0 <= i < fr.len() && fr[i].0 < q <= fr[i].1 && insts[fr[i].1] == insts[q];
        lemma_frame_of(p, exits, aexits, fr, i);
        assert(frame(insts, fr[i].0, fr[i].1));
    }
}

/// Each closed frame of a program the invariant holds of with no task
/// left, all its `LookStart`s ended, is a `frame`.
pub(crate) proof fn lemma_frame_of<U>(p: &Program<U>, exits: Seq<u32>, aexits: Seq<u32>, fr: Seq<(int, int)>, i: int)
    requires
        frames_ok(p.insts@, Seq::empty(), exits, aexits, fr),
        forall|pc: int| 0 <= pc < p.insts@.len() ==> (#[trigger] p.insts@[pc] matches Inst::LookStart { end, .. } ==> pc < end),
        nest_ok(p.insts@, Seq::empty(), fr),
        0 <= i < fr.len(),
    ensures
        frame(p.insts@, fr[i].0, fr[i].1),
{
    let insts = p.insts@;
    let tasks = Seq::<Task>::empty();
    let s = fr[i].0;
    let c = fr[i].1;
    assert(frame_shape(insts, fr[i]));
    assert forall|pc: int, t: int| 0 <= pc < insts.len() && #[trigger] next_pc(insts, pc, t) && s < t <= c implies s
        <= pc < c by {
        assert(live(insts, pc, t));
        assert(edge_fine(insts.len() as int, fr, tasks, pc, t));
    }
    lemma_nest_frame(insts, tasks, fr, i);
}

/// A program the invariant holds of with no task left and no call still
/// to patch, all its `LookStart`s ended, has its calls framed.
pub(crate) proof fn lemma_calls_done<U>(
    p: &Program<U>,
    exits: Seq<u32>,
    aexits: Seq<u32>,
    fr: Seq<(int, int)>,
    starts: Seq<Option<u32>>,
)
    requires
        frames_ok(p.insts@, Seq::empty(), exits, aexits, fr),
        forall|pc: int| 0 <= pc < p.insts@.len() ==> (#[trigger] p.insts@[pc] matches Inst::LookStart { end, .. } ==> pc < end),
        nest_ok(p.insts@, Seq::empty(), fr),
        calls_ok(p.insts@, Seq::empty(), fr, starts, Seq::empty()),
    ensures
        calls_framed(p),
{
    let insts = p.insts@;
    assert forall|pc: int| 0 <= pc < insts.len() && (#[trigger] insts[pc]) is Recurse implies match insts[pc] {
        Inst::Recurse { group, target, .. } => if group == 0 {
            target == 0
        } else {
            exists|c: int|
                #![trigger frame(insts, target as int, c)]
                frame(insts, target as int, c) && (insts[c] matches Inst::Capture { group: g, .. } && g == group)
        },
        _ => true,
    } by {
        if let Inst::Recurse { group, target, .. } = insts[pc] {
            assert(!listed(Seq::<u32>::empty(), pc));
            if group != 0 {
                let i = choose|i: int|
                    #![trigger fr[i]]
                    0 <= i < fr.len() && fr[i].0 == target && (insts[fr[i].1] matches Inst::Capture { group: g, .. }
                        && g == group);
                lemma_frame_of(p, exits, aexits, fr, i);
                assert(frame(insts, target as int, fr[i].1));
            }
        }
    }
}

// ---- frames nest with the begins (verus/theorems/OV1.md, "Stage 4") ----
//
// A frame nests with the lookaround bodies and atomic groups
// (`vm::verify::nested`): the begins open at its `RegSavePos` stay open,
// beneath any others, to its `Capture`, and are the ones open after it.
// The compiler's scan of the begins is the waiting tasks' closers
// (`balance_ok`), so the begins open at a group's start are the closers of
// the tasks under its `CaptureEnd`, which stay waiting while the group's
// body is compiled ([`nest_ok`]).

/// The scan of the begins gets to each instruction from `a` to `b`, with
/// `p` at its start.
pub(crate) open spec fn prefix_from(insts: Seq<Inst>, p: Seq<Option<int>>, a: int, b: int) -> bool {
    forall|k: int|
        a <= k <= b ==> #[trigger] gscan(insts, k as nat) is Some && seq_prefix(p, gscan(insts, k as nat)->Some_0)
}

/// Each closed frame nests with the begins; each open one has the begins
/// the tasks under its `CaptureEnd` close open at its start and beneath
/// those open at each instruction since.
pub(crate) open spec fn nest_ok(insts: Seq<Inst>, tasks: Seq<Task>, fr: Seq<(int, int)>) -> bool {
    &&& forall|i: int|
        0 <= i < fr.len() ==> {
            let f = #[trigger] fr[i];
            &&& 0 <= f.0 <= f.1 < insts.len()
            &&& gscan(insts, f.0 as nat) is Some
            &&& prefix_from(insts, gscan(insts, f.0 as nat)->Some_0, f.0, f.1 + 1)
            &&& gscan(insts, (f.1 + 1) as nat) == gscan(insts, f.0 as nat)
        }
    &&& forall|j: int|
        0 <= j < tasks.len() ==> (#[trigger] tasks[j] matches Task::CaptureEnd { start, .. } ==> {
            &&& start < insts.len()
            &&& gscan(insts, start as nat) == Some(closers(tasks.take(j)))
            &&& prefix_from(insts, closers(tasks.take(j)), start as int, insts.len() as int)
        })
}

/// The begins the tasks under `j` close are the start of those all the
/// tasks close.
proof fn lemma_closers_prefix(tasks: Seq<Task>, j: int)
    requires
        0 <= j <= tasks.len(),
    ensures
        seq_prefix(closers(tasks.take(j)), closers(tasks)),
{
    lemma_closers_take(tasks, j);
}

/// An instruction appended keeps [`nest_ok`] when the scan gets past it
/// with the waiting tasks' closers.
pub(crate) proof fn lemma_nest_push1(insts: Seq<Inst>, inst: Inst, tasks: Seq<Task>, fr: Seq<(int, int)>)
    requires
        nest_ok(insts, tasks, fr),
        balance_ok(insts.push(inst), tasks),
    ensures
        nest_ok(insts.push(inst), tasks, fr),
{
    let q = insts.push(inst);
    let n = insts.len();
    assert(q =~= insts + seq![inst]);
    assert forall|k: nat| k <= n implies #[trigger] gscan(q, k) == gscan(insts, k) by {
        lemma_gscan_extend(insts, seq![inst], k);
    }
    assert forall|i: int| 0 <= i < fr.len() implies {
        let f = #[trigger] fr[i];
        &&& 0 <= f.0 <= f.1 < q.len()
        &&& gscan(q, f.0 as nat) is Some
        &&& prefix_from(q, gscan(q, f.0 as nat)->Some_0, f.0, f.1 + 1)
        &&& gscan(q, (f.1 + 1) as nat) == gscan(q, f.0 as nat)
    } by {
        let f = fr[i];
        assert(gscan(q, f.0 as nat) == gscan(insts, f.0 as nat));
        assert(gscan(q, (f.1 + 1) as nat) == gscan(insts, (f.1 + 1) as nat));
        assert forall|k: int| f.0 <= k <= f.1 + 1 implies #[trigger] gscan(q, k as nat) is Some && seq_prefix(
            gscan(q, f.0 as nat)->Some_0,
            gscan(q, k as nat)->Some_0,
        ) by {
            assert(gscan(q, k as nat) == gscan(insts, k as nat));
        }
    }
    assert forall|j: int| 0 <= j < tasks.len() implies (#[trigger] tasks[j] matches Task::CaptureEnd { start, .. } ==> {
        &&& start < q.len()
        &&& gscan(q, start as nat) == Some(closers(tasks.take(j)))
        &&& prefix_from(q, closers(tasks.take(j)), start as int, q.len() as int)
    }) by {
        if let Task::CaptureEnd { start, .. } = tasks[j] {
            assert(gscan(q, start as nat) == gscan(insts, start as nat));
            lemma_closers_prefix(tasks, j);
            assert forall|k: int| start <= k <= q.len() implies #[trigger] gscan(q, k as nat) is Some && seq_prefix(
                closers(tasks.take(j)),
                gscan(q, k as nat)->Some_0,
            ) by {
                if k <= n {
                    assert(gscan(q, k as nat) == gscan(insts, k as nat));
                }
            }
        }
    }
}

/// [`lemma_nest_push1`] of two instructions.
pub(crate) proof fn lemma_nest_push2(insts: Seq<Inst>, a: Inst, b: Inst, tasks: Seq<Task>, fr: Seq<(int, int)>)
    requires
        nest_ok(insts, tasks, fr),
        balance_ok(insts.push(a), tasks),
        balance_ok(insts.push(a).push(b), tasks),
    ensures
        nest_ok(insts.push(a).push(b), tasks, fr),
{
    lemma_nest_push1(insts, a, tasks, fr);
    lemma_nest_push1(insts.push(a), b, tasks, fr);
}

/// A patch that leaves the scan alone keeps [`nest_ok`].
pub(crate) proof fn lemma_nest_patch(insts: Seq<Inst>, at: int, inst: Inst, tasks: Seq<Task>, fr: Seq<(int, int)>)
    requires
        nest_ok(insts, tasks, fr),
        0 <= at < insts.len(),
        forall|k: nat| k <= insts.len() ==> #[trigger] gscan(insts.update(at, inst), k) == gscan(insts, k),
    ensures
        nest_ok(insts.update(at, inst), tasks, fr),
{
    let q = insts.update(at, inst);
    assert forall|i: int| 0 <= i < fr.len() implies {
        let f = #[trigger] fr[i];
        &&& 0 <= f.0 <= f.1 < q.len()
        &&& gscan(q, f.0 as nat) is Some
        &&& prefix_from(q, gscan(q, f.0 as nat)->Some_0, f.0, f.1 + 1)
        &&& gscan(q, (f.1 + 1) as nat) == gscan(q, f.0 as nat)
    } by {
        let f = fr[i];
        assert(gscan(q, f.0 as nat) == gscan(insts, f.0 as nat));
        assert(gscan(q, (f.1 + 1) as nat) == gscan(insts, (f.1 + 1) as nat));
        assert forall|k: int| f.0 <= k <= f.1 + 1 implies #[trigger] gscan(q, k as nat) is Some && seq_prefix(
            gscan(q, f.0 as nat)->Some_0,
            gscan(q, k as nat)->Some_0,
        ) by {
            assert(gscan(q, k as nat) == gscan(insts, k as nat));
        }
    }
    assert forall|j: int| 0 <= j < tasks.len() implies (#[trigger] tasks[j] matches Task::CaptureEnd { start, .. } ==> {
        &&& start < q.len()
        &&& gscan(q, start as nat) == Some(closers(tasks.take(j)))
        &&& prefix_from(q, closers(tasks.take(j)), start as int, q.len() as int)
    }) by {
        if let Task::CaptureEnd { start, .. } = tasks[j] {
            assert(gscan(q, start as nat) == gscan(insts, start as nat));
            assert forall|k: int| start <= k <= q.len() implies #[trigger] gscan(q, k as nat) is Some && seq_prefix(
                closers(tasks.take(j)),
                gscan(q, k as nat)->Some_0,
            ) by {
                assert(gscan(q, k as nat) == gscan(insts, k as nat));
            }
        }
    }
}

/// A task pushed or dropped that is not a `CaptureEnd` leaves
/// [`nest_ok`] as it was.
pub(crate) proof fn lemma_nest_task(insts: Seq<Inst>, tasks: Seq<Task>, t: Task, fr: Seq<(int, int)>)
    requires
        !(t is CaptureEnd),
    ensures
        nest_ok(insts, tasks, fr) <==> nest_ok(insts, tasks.push(t), fr),
{
    let w = tasks.push(t);
    assert(w[tasks.len() as int] == t);
    assert forall|j: int| 0 <= j < tasks.len() implies #[trigger] w[j] == tasks[j] && w.take(j) == tasks.take(j) by {
        lemma_take_push(tasks, t, j);
    }
    if nest_ok(insts, tasks, fr) {
        assert forall|j: int| 0 <= j < w.len() implies (#[trigger] w[j] matches Task::CaptureEnd { start, .. } ==> {
            &&& start < insts.len()
            &&& gscan(insts, start as nat) == Some(closers(w.take(j)))
            &&& prefix_from(insts, closers(w.take(j)), start as int, insts.len() as int)
        }) by {
            if j < tasks.len() {
                assert(w[j] == tasks[j] && w.take(j) == tasks.take(j));
            }
        }
    }
    if nest_ok(insts, w, fr) {
        assert forall|j: int| 0 <= j < tasks.len() implies (#[trigger] tasks[j] matches Task::CaptureEnd { start, .. } ==> {
            &&& start < insts.len()
            &&& gscan(insts, start as nat) == Some(closers(tasks.take(j)))
            &&& prefix_from(insts, closers(tasks.take(j)), start as int, insts.len() as int)
        }) by {
            assert(w[j] == tasks[j] && w.take(j) == tasks.take(j));
        }
    }
}

/// A `CaptureEnd` pushed for the `RegSavePos` just appended keeps
/// [`nest_ok`]: the begins open at it are the tasks' closers.
pub(crate) proof fn lemma_nest_open(
    insts: Seq<Inst>,
    tasks: Seq<Task>,
    group: u32,
    reg: u32,
    start: u32,
    fr: Seq<(int, int)>,
)
    requires
        nest_ok(insts, tasks, fr),
        balance_ok(insts, tasks),
        start + 1 == insts.len(),
        insts[start as int] is RegSavePos,
    ensures
        nest_ok(insts, tasks.push(Task::CaptureEnd { group, reg, start }), fr),
{
    let t = Task::CaptureEnd { group, reg, start };
    let w = tasks.push(t);
    let n = insts.len();
    assert(gscan(insts, (start + 1) as nat) == gscan(insts, start as nat)) by {
        lemma_gscan_some(insts, n, start as nat);
    }
    assert(w[tasks.len() as int] == t);
    lemma_take_push(tasks, t, tasks.len() as int);
    assert forall|j: int| 0 <= j < w.len() implies (#[trigger] w[j] matches Task::CaptureEnd { start, .. } ==> {
        &&& start < insts.len()
        &&& gscan(insts, start as nat) == Some(closers(w.take(j)))
        &&& prefix_from(insts, closers(w.take(j)), start as int, insts.len() as int)
    }) by {
        lemma_take_push(tasks, t, j);
        if j < tasks.len() {
            assert(w[j] == tasks[j]);
        } else {
            assert(closers(tasks).take(closers(tasks).len() as int) =~= closers(tasks));
            assert forall|k: int| start <= k <= n implies #[trigger] gscan(insts, k as nat) is Some && seq_prefix(
                closers(tasks),
                gscan(insts, k as nat)->Some_0,
            ) by {}
        }
    }
}

/// The running `CaptureEnd` appends its `Capture`: its frame, from its
/// `RegSavePos` to the `Capture`, nests with the begins.
pub(crate) proof fn lemma_nest_close(
    insts: Seq<Inst>,
    tasks: Seq<Task>,
    group: u32,
    reg: u32,
    start: u32,
    fr: Seq<(int, int)>,
)
    requires
        nest_ok(insts, tasks.push(Task::CaptureEnd { group, reg, start }), fr),
        balance_ok(insts, tasks),
    ensures
        nest_ok(
            insts.push(Inst::Capture { group, reg }),
            tasks,
            fr.push((start as int, insts.len() as int)),
        ),
{
    let t = Task::CaptureEnd { group, reg, start };
    let w = tasks.push(t);
    let n = insts.len();
    let inst = Inst::Capture { group, reg };
    let q = insts.push(inst);
    let fr2 = fr.push((start as int, n as int));
    assert(w[tasks.len() as int] == t);
    lemma_take_push(tasks, t, tasks.len() as int);
    assert(q =~= insts + seq![inst]);
    assert forall|k: nat| k <= n implies #[trigger] gscan(q, k) == gscan(insts, k) by {
        lemma_gscan_extend(insts, seq![inst], k);
    }
    assert(gscan(q, n as nat) == gscan(insts, n as nat));
    assert(gscan(q, (n + 1) as nat) == Some(closers(tasks)));
    // The tasks under it are as they were: the frame below is unchanged.
    assert(nest_ok(insts, tasks, fr)) by {
        assert forall|j: int| 0 <= j < tasks.len() implies (#[trigger] tasks[j] matches Task::CaptureEnd { start, .. } ==> {
            &&& start < insts.len()
            &&& gscan(insts, start as nat) == Some(closers(tasks.take(j)))
            &&& prefix_from(insts, closers(tasks.take(j)), start as int, insts.len() as int)
        }) by {
            lemma_take_push(tasks, t, j);
            assert(w[j] == tasks[j]);
        }
    }
    lemma_nest_push1(insts, inst, tasks, fr);
    assert(gscan(insts, start as nat) == Some(closers(tasks)));
    assert forall|i: int| 0 <= i < fr2.len() implies {
        let f = #[trigger] fr2[i];
        &&& 0 <= f.0 <= f.1 < q.len()
        &&& gscan(q, f.0 as nat) is Some
        &&& prefix_from(q, gscan(q, f.0 as nat)->Some_0, f.0, f.1 + 1)
        &&& gscan(q, (f.1 + 1) as nat) == gscan(q, f.0 as nat)
    } by {
        if i < fr.len() {
            assert(fr2[i] == fr[i]);
        } else {
            assert(fr2[i] == (start as int, n as int));
            assert(gscan(q, start as nat) == gscan(insts, start as nat));
            assert forall|k: int| start <= k <= n + 1 implies #[trigger] gscan(q, k as nat) is Some && seq_prefix(
                closers(tasks),
                gscan(q, k as nat)->Some_0,
            ) by {
                if k <= n {
                    assert(gscan(q, k as nat) == gscan(insts, k as nat));
                    assert(seq_prefix(closers(w.take(tasks.len() as int)), gscan(insts, k as nat)->Some_0));
                } else {
                    assert(closers(tasks).take(closers(tasks).len() as int) =~= closers(tasks));
                }
            }
        }
    }
}

/// The scan's prefix, read as `verify`'s: a start of one stays a start.
proof fn lemma_prefix_map(insts: Seq<Inst>, a: Seq<Option<int>>, b: Seq<Option<int>>)
    requires
        seq_prefix(a, b),
    ensures
        seq_prefix(
            a.map_values(|x: Option<int>| open_of(insts, x)),
            b.map_values(|x: Option<int>| open_of(insts, x)),
        ),
{
    let f = |x: Option<int>| open_of(insts, x);
    assert(b.map_values(f).take(a.len() as int) =~= a.map_values(f)) by {
        assert forall|i: int| 0 <= i < a.len() implies b.map_values(f).take(a.len() as int)[i] == a.map_values(f)[i] by {
            assert(b.take(a.len() as int)[i] == a[i]);
        }
    }
}

/// A closed frame of a program whose scan gets to its end nests with the
/// begins, in `verify`'s scan.
pub(crate) proof fn lemma_nest_frame(insts: Seq<Inst>, tasks: Seq<Task>, fr: Seq<(int, int)>, i: int)
    requires
        nest_ok(insts, tasks, fr),
        0 <= i < fr.len(),
    ensures
        vm::verify::nested(insts, fr[i].0, fr[i].1),
{
    let s = fr[i].0;
    let c = fr[i].1;
    let p = gscan(insts, s as nat)->Some_0;
    let f = |x: Option<int>| open_of(insts, x);
    lemma_gscan_open_after(insts, s as nat);
    assert forall|k: int| s <= k <= c + 1 implies #[trigger] vm::verify::open_after(insts, k as nat) is Some && seq_prefix(
        vm::verify::open_after(insts, s as nat)->Some_0,
        vm::verify::open_after(insts, k as nat)->Some_0,
    ) by {
        assert(gscan(insts, k as nat) is Some);
        lemma_gscan_open_after(insts, k as nat);
        lemma_prefix_map(insts, p, gscan(insts, k as nat)->Some_0);
    }
    lemma_gscan_open_after(insts, (c + 1) as nat);
    vm::verify::lemma_nested_intro(insts, s, c);
}

// ---- call targets (verus/theorems/OV1.md, "Stage 4") ----
//
// A `Recurse` is emitted with the placeholder target 0 and listed in
// `adv::State::calls`; `adv::finish` patches each with its group's start
// (`adv::State::starts`), the first `RegSavePos` of a group with that
// number, which `adv::capture_open` records once the group's `CaptureEnd`
// waits. [`calls_ok`]: each start is a frame's, closed or open, of its
// group, and each `Recurse` is listed or calls a closed frame's start.

/// A call to `group` at `target`: the pattern at 0, or a capture group
/// at the start of a closed frame that a `Capture` of the group ends.
pub(crate) open spec fn call_ok(insts: Seq<Inst>, fr: Seq<(int, int)>, group: u32, target: u32) -> bool {
    if group == 0 {
        target == 0
    } else {
        exists|i: int|
            #![trigger fr[i]]
            0 <= i < fr.len() && fr[i].0 == target && (insts[fr[i].1] matches Inst::Capture { group: g, .. } && g == group)
    }
}

/// Group `g` starts at `t`: a closed frame's start that a `Capture` of
/// the group ends, or an open one's (a waiting `CaptureEnd` of the group).
pub(crate) open spec fn start_ok(insts: Seq<Inst>, tasks: Seq<Task>, fr: Seq<(int, int)>, g: int, t: u32) -> bool {
    ||| exists|i: int|
        #![trigger fr[i]]
        0 <= i < fr.len() && fr[i].0 == t && (insts[fr[i].1] matches Inst::Capture { group, .. } && group == g)
    ||| exists|j: int|
        #![trigger tasks[j]]
        0 <= j < tasks.len() && (tasks[j] matches Task::CaptureEnd { group, start, .. } && group == g && start == t)
}

/// `pc` is one of the calls listed.
pub(crate) open spec fn listed(calls: Seq<u32>, pc: int) -> bool {
    exists|j: int| 0 <= j < calls.len() && calls[j] as int == pc
}

/// Each group start a call is patched to is its group's frame's, and
/// each `Recurse` is still to be patched (listed in `calls`) or calls a
/// closed frame's start.
pub(crate) open spec fn calls_ok(
    insts: Seq<Inst>,
    tasks: Seq<Task>,
    fr: Seq<(int, int)>,
    starts: Seq<Option<u32>>,
    calls: Seq<u32>,
) -> bool {
    &&& forall|g: int| 0 <= g < starts.len() ==> (#[trigger] starts[g] matches Some(t) ==> start_ok(insts, tasks, fr, g, t))
    &&& forall|pc: int|
        0 <= pc < insts.len() ==> (#[trigger] insts[pc] matches Inst::Recurse { group, target, .. } ==> listed(calls, pc) || call_ok(insts, fr, group, target))
}

/// [`calls_ok`] of a program grown or patched: every closed frame's end
/// is as it was, and every `Recurse` is one it had or is listed or calls a
/// closed frame's start.
pub(crate) proof fn lemma_calls_keep(
    insts: Seq<Inst>,
    q: Seq<Inst>,
    tasks: Seq<Task>,
    fr: Seq<(int, int)>,
    starts: Seq<Option<u32>>,
    calls: Seq<u32>,
)
    requires
        calls_ok(insts, tasks, fr, starts, calls),
        forall|i: int| 0 <= i < fr.len() ==> #[trigger] fr[i].1 < insts.len() && q[fr[i].1] == insts[fr[i].1],
        forall|pc: int|
            0 <= pc < q.len() && (#[trigger] q[pc]) is Recurse ==> (pc < insts.len() && q[pc] == insts[pc]) || match q[pc] {
                Inst::Recurse { group, target, .. } => listed(calls, pc) || call_ok(q, fr, group, target),
                _ => true,
            },
    ensures
        calls_ok(q, tasks, fr, starts, calls),
{
    assert forall|g: int| 0 <= g < starts.len() implies (#[trigger] starts[g] matches Some(t) ==> start_ok(
        q,
        tasks,
        fr,
        g,
        t,
    )) by {
        if let Some(t) = starts[g] {
            assert(start_ok(insts, tasks, fr, g, t));
            if exists|i: int|
                #![trigger fr[i]]
                0 <= i < fr.len() && fr[i].0 == t && (insts[fr[i].1] matches Inst::Capture { group, .. } && group == g) {
                let i = choose|i: int|
                    #![trigger fr[i]]
                    0 <= i < fr.len() && fr[i].0 == t && (insts[fr[i].1] matches Inst::Capture { group, .. } && group == g);
                assert(q[fr[i].1] == insts[fr[i].1]);
            }
        }
    }
    assert forall|pc: int| 0 <= pc < q.len() implies (#[trigger] q[pc] matches Inst::Recurse { group, target, .. }
        ==> listed(calls, pc) || call_ok(q, fr, group, target)) by {
        if let Inst::Recurse { group, target, .. } = q[pc] {
            if pc < insts.len() && q[pc] == insts[pc] && !listed(calls, pc) && group != 0 {
                let i = choose|i: int|
                    #![trigger fr[i]]
                    0 <= i < fr.len() && fr[i].0 == target && (insts[fr[i].1] matches Inst::Capture { group: g, .. }
                        && g == group);
                assert(q[fr[i].1] == insts[fr[i].1]);
            }
        }
    }
}

/// A task pushed keeps [`calls_ok`]; one dropped that is not a
/// `CaptureEnd` keeps it too.
pub(crate) proof fn lemma_calls_task(
    insts: Seq<Inst>,
    tasks: Seq<Task>,
    t: Task,
    fr: Seq<(int, int)>,
    starts: Seq<Option<u32>>,
    calls: Seq<u32>,
)
    ensures
        calls_ok(insts, tasks, fr, starts, calls) ==> calls_ok(insts, tasks.push(t), fr, starts, calls),
        !(t is CaptureEnd) && calls_ok(insts, tasks.push(t), fr, starts, calls) ==> calls_ok(
            insts,
            tasks,
            fr,
            starts,
            calls,
        ),
{
    let w = tasks.push(t);
    assert(w[tasks.len() as int] == t);
    assert forall|j: int| 0 <= j < tasks.len() implies #[trigger] w[j] == tasks[j] by {}
    if calls_ok(insts, tasks, fr, starts, calls) {
        assert forall|g: int| 0 <= g < starts.len() implies (#[trigger] starts[g] matches Some(x) ==> start_ok(
            insts,
            w,
            fr,
            g,
            x,
        )) by {
            if let Some(x) = starts[g] {
                assert(start_ok(insts, tasks, fr, g, x));
                if exists|j: int|
                    #![trigger tasks[j]]
                    0 <= j < tasks.len() && (tasks[j] matches Task::CaptureEnd { group, start, .. } && group == g && start == x) {
                    let j = choose|j: int|
                        #![trigger tasks[j]]
                        0 <= j < tasks.len() && (tasks[j] matches Task::CaptureEnd { group, start, .. } && group == g
                            && start == x);
                    assert(w[j] == tasks[j]);
                }
            }
        }
    }
    if !(t is CaptureEnd) && calls_ok(insts, w, fr, starts, calls) {
        assert forall|g: int| 0 <= g < starts.len() implies (#[trigger] starts[g] matches Some(x) ==> start_ok(
            insts,
            tasks,
            fr,
            g,
            x,
        )) by {
            if let Some(x) = starts[g] {
                assert(start_ok(insts, w, fr, g, x));
                if exists|j: int|
                    #![trigger w[j]]
                    0 <= j < w.len() && (w[j] matches Task::CaptureEnd { group, start, .. } && group == g && start == x) {
                    let j = choose|j: int|
                        #![trigger w[j]]
                        0 <= j < w.len() && (w[j] matches Task::CaptureEnd { group, start, .. } && group == g && start == x);
                    assert(j < tasks.len());
                    assert(w[j] == tasks[j]);
                }
            }
        }
    }
}

/// The running `CaptureEnd` appends its `Capture`: a start it is the
/// witness of is now its closed frame's.
pub(crate) proof fn lemma_calls_close(
    insts: Seq<Inst>,
    tasks: Seq<Task>,
    group: u32,
    reg: u32,
    start: u32,
    fr: Seq<(int, int)>,
    starts: Seq<Option<u32>>,
    calls: Seq<u32>,
)
    requires
        calls_ok(insts, tasks.push(Task::CaptureEnd { group, reg, start }), fr, starts, calls),
        forall|i: int| 0 <= i < fr.len() ==> #[trigger] fr[i].1 < insts.len(),
    ensures
        calls_ok(
            insts.push(Inst::Capture { group, reg }),
            tasks,
            fr.push((start as int, insts.len() as int)),
            starts,
            calls,
        ),
{
    let t = Task::CaptureEnd { group, reg, start };
    let w = tasks.push(t);
    let n = insts.len() as int;
    let q = insts.push(Inst::Capture { group, reg });
    let fr2 = fr.push((start as int, n));
    assert(w[tasks.len() as int] == t);
    assert forall|j: int| 0 <= j < tasks.len() implies #[trigger] w[j] == tasks[j] by {}
    assert forall|i: int| 0 <= i < fr.len() implies #[trigger] fr2[i] == fr[i] && q[fr[i].1] == insts[fr[i].1] by {}
    assert(fr2[fr.len() as int] == (start as int, n));
    assert(q[n] == Inst::Capture { group, reg });
    assert forall|g: int| 0 <= g < starts.len() implies (#[trigger] starts[g] matches Some(x) ==> start_ok(
        q,
        tasks,
        fr2,
        g,
        x,
    )) by {
        if let Some(x) = starts[g] {
            assert(start_ok(insts, w, fr, g, x));
            if exists|i: int|
                #![trigger fr[i]]
                0 <= i < fr.len() && fr[i].0 == x && (insts[fr[i].1] matches Inst::Capture { group, .. } && group == g) {
                let i = choose|i: int|
                    #![trigger fr[i]]
                    0 <= i < fr.len() && fr[i].0 == x && (insts[fr[i].1] matches Inst::Capture { group, .. } && group == g);
                assert(fr2[i] == fr[i]);
            } else {
                let j = choose|j: int|
                    #![trigger w[j]]
                    0 <= j < w.len() && (w[j] matches Task::CaptureEnd { group, start, .. } && group == g && start == x);
                if j < tasks.len() {
                    assert(w[j] == tasks[j]);
                } else {
                    assert(fr2[fr.len() as int].0 == x);
                }
            }
        }
    }
    assert forall|pc: int| 0 <= pc < q.len() implies (#[trigger] q[pc] matches Inst::Recurse { group, target, .. }
        ==> listed(calls, pc) || call_ok(q, fr2, group, target)) by {
        if let Inst::Recurse { group: rg, target, .. } = q[pc] {
            assert(pc < n);
            assert(q[pc] == insts[pc]);
            if !listed(calls, pc) && rg != 0 {
                let i = choose|i: int|
                    #![trigger fr[i]]
                    0 <= i < fr.len() && fr[i].0 == target && (insts[fr[i].1] matches Inst::Capture { group: g, .. }
                        && g == rg);
                assert(fr2[i] == fr[i]);
            }
        }
    }
}

/// `adv::capture_open` records `start` as group `g`'s first start, while
/// the group's `CaptureEnd` waits.
pub(crate) proof fn lemma_calls_open(
    insts: Seq<Inst>,
    tasks: Seq<Task>,
    fr: Seq<(int, int)>,
    starts: Seq<Option<u32>>,
    calls: Seq<u32>,
    group: u32,
    reg: u32,
    start: u32,
)
    requires
        calls_ok(insts, tasks, fr, starts, calls),
        group < starts.len(),
        tasks.len() > 0,
        tasks.last() == (Task::CaptureEnd { group, reg, start }),
    ensures
        calls_ok(insts, tasks, fr, starts.update(group as int, Some(start)), calls),
{
    let g = group as int;
    let s2 = starts.update(g, Some(start));
    assert(tasks[tasks.len() - 1] == tasks.last());
    assert forall|h: int| 0 <= h < s2.len() implies (#[trigger] s2[h] matches Some(x) ==> start_ok(insts, tasks, fr, h, x)) by {
        if h != g {
            assert(s2[h] == starts[h]);
        }
    }
}

/// A call listed keeps [`calls_ok`] with more calls listed.
pub(crate) proof fn lemma_calls_more(
    insts: Seq<Inst>,
    tasks: Seq<Task>,
    fr: Seq<(int, int)>,
    starts: Seq<Option<u32>>,
    calls: Seq<u32>,
    at: u32,
)
    requires
        calls_ok(insts, tasks, fr, starts, calls),
    ensures
        calls_ok(insts, tasks, fr, starts, calls.push(at)),
        listed(calls.push(at), at as int),
{
    let c2 = calls.push(at);
    assert(c2[calls.len() as int] == at);
    assert forall|pc: int| 0 <= pc < insts.len() implies (#[trigger] insts[pc] matches Inst::Recurse { group, target, .. }
        ==> listed(c2, pc) || call_ok(insts, fr, group, target)) by {
        if listed(calls, pc) {
            let j = choose|j: int| 0 <= j < calls.len() && calls[j] as int == pc;
            assert(c2[j] == calls[j]);
        }
    }
}

/// [`call_ok`] in `q`, whose closed frames end as in `insts`.
pub(crate) proof fn lemma_call_keep(insts: Seq<Inst>, q: Seq<Inst>, fr: Seq<(int, int)>, group: u32, target: u32)
    requires
        call_ok(insts, fr, group, target),
        forall|i: int| 0 <= i < fr.len() ==> q[#[trigger] fr[i].1] == insts[fr[i].1],
    ensures
        call_ok(q, fr, group, target),
{
    if group != 0 {
        let i = choose|i: int|
            #![trigger fr[i]]
            0 <= i < fr.len() && fr[i].0 == target && (insts[fr[i].1] matches Inst::Capture { group: g, .. } && g == group);
        assert(q[fr[i].1] == insts[fr[i].1]);
    }
}

/// A call patched, with no task left, to its group's start is
/// [`call_ok`].
pub(crate) proof fn lemma_call_start(insts: Seq<Inst>, tasks: Seq<Task>, fr: Seq<(int, int)>, group: u32, target: u32)
    requires
        tasks.len() == 0,
        group == 0 ==> target == 0,
        group != 0 ==> start_ok(insts, tasks, fr, group as int, target),
    ensures
        call_ok(insts, fr, group, target),
{
}

/// [`calls_ok`] of a program grown or patched where every `Capture` stays
/// and every `Recurse` is one it had or is listed.
pub(crate) proof fn lemma_calls_append(
    insts: Seq<Inst>,
    q: Seq<Inst>,
    tasks: Seq<Task>,
    exits: Seq<u32>,
    aexits: Seq<u32>,
    fr: Seq<(int, int)>,
    starts: Seq<Option<u32>>,
    calls: Seq<u32>,
)
    requires
        frames_ok(insts, tasks, exits, aexits, fr),
        calls_ok(insts, tasks, fr, starts, calls),
        insts.len() <= q.len(),
        forall|x: int| 0 <= x < insts.len() && (#[trigger] insts[x]) is Capture ==> q[x] == insts[x],
        forall|pc: int|
            0 <= pc < q.len() && (#[trigger] q[pc]) is Recurse ==> (pc < insts.len() && q[pc] == insts[pc])
                || listed(calls, pc),
    ensures
        calls_ok(q, tasks, fr, starts, calls),
{
    assert forall|i: int| 0 <= i < fr.len() implies #[trigger] fr[i].1 < insts.len() && q[fr[i].1] == insts[fr[i].1] by {
        assert(frame_shape(insts, fr[i]));
        assert(insts[fr[i].1] is Capture);
    }
    assert forall|pc: int| 0 <= pc < q.len() && (#[trigger] q[pc]) is Recurse implies (pc < insts.len() && q[pc]
        == insts[pc]) || match q[pc] {
        Inst::Recurse { group, target, .. } => listed(calls, pc) || call_ok(q, fr, group, target),
        _ => true,
    } by {}
    lemma_calls_keep(insts, q, tasks, fr, starts, calls);
}

/// The first `k` calls listed are patched: each is in the program and,
/// a `Recurse`, calls its group's start.
pub(crate) open spec fn checked(insts: Seq<Inst>, fr: Seq<(int, int)>, calls: Seq<u32>, k: int) -> bool {
    forall|j: int|
        0 <= j < k ==> (#[trigger] calls[j]) < insts.len() && (insts[calls[j] as int] matches Inst::Recurse {
            group,
            target,
            ..
        } ==> call_ok(insts, fr, group, target))
}

/// Patching call `k` to a [`call_ok`] target keeps the ones before.
pub(crate) proof fn lemma_checked_step(
    insts: Seq<Inst>,
    tasks: Seq<Task>,
    exits: Seq<u32>,
    aexits: Seq<u32>,
    fr: Seq<(int, int)>,
    calls: Seq<u32>,
    k: int,
    inst: Inst,
)
    requires
        frames_ok(insts, tasks, exits, aexits, fr),
        checked(insts, fr, calls, k),
        0 <= k < calls.len(),
        calls[k] < insts.len(),
        insts[calls[k] as int] is Recurse,
        inst matches Inst::Recurse { group, target, .. } && call_ok(insts, fr, group, target),
    ensures
        checked(insts.update(calls[k] as int, inst), fr, calls, k + 1),
{
    let at = calls[k] as int;
    let q = insts.update(at, inst);
    assert forall|i: int| 0 <= i < fr.len() implies q[#[trigger] fr[i].1] == insts[fr[i].1] by {
        assert(frame_shape(insts, fr[i]));
    }
    assert forall|j: int| 0 <= j < k + 1 implies (#[trigger] calls[j]) < q.len() && (q[calls[j] as int] matches Inst::Recurse {
        group,
        target,
        ..
    } ==> call_ok(q, fr, group, target)) by {
        if calls[j] as int == at {
            if let Inst::Recurse { group, target, .. } = inst {
                lemma_call_keep(insts, q, fr, group, target);
            }
        } else {
            assert(q[calls[j] as int] == insts[calls[j] as int]);
            if let Inst::Recurse { group, target, .. } = insts[calls[j] as int] {
                lemma_call_keep(insts, q, fr, group, target);
            }
        }
    }
}

/// With every call listed patched, none needs listing.
pub(crate) proof fn lemma_checked_all(
    insts: Seq<Inst>,
    tasks: Seq<Task>,
    fr: Seq<(int, int)>,
    starts: Seq<Option<u32>>,
    calls: Seq<u32>,
)
    requires
        calls_ok(insts, tasks, fr, starts, calls),
        checked(insts, fr, calls, calls.len() as int),
    ensures
        calls_ok(insts, tasks, fr, starts, Seq::empty()),
{
    assert forall|pc: int| 0 <= pc < insts.len() implies (#[trigger] insts[pc] matches Inst::Recurse { group, target, .. }
        ==> listed(Seq::<u32>::empty(), pc) || call_ok(insts, fr, group, target)) by {
        if let Inst::Recurse { .. } = insts[pc] {
            if listed(calls, pc) {
                let j = choose|j: int| 0 <= j < calls.len() && calls[j] as int == pc;
                assert(calls[j] < insts.len());
                assert(calls[j] as int == pc);
            }
        }
    }
}

// ---- registers by kind (verus/theorems/T3.md, "The compiler") ----
//
// A register holds a position (`RegSavePos`, read by a `Capture`,
// `NullCheck` or `ScriptRun`) or a count (`RegSet` and `RegIncr`, read by
// `Repeat`). The compiler allocates each with the instruction that first
// writes it ([`Compiler::position_reg`], [`Compiler::count_reg`]) and keeps
// a ghost record of which are counts (`Compiler::kinds`), so a `Capture`
// never reads a count and no register is allocated without an
// instruction: what `pos_regs_fit` asks.

/// `inst` writes counts only to count registers, and a `Capture` reads a
/// position register.
pub(crate) open spec fn reg_kind_ok(kinds: Seq<bool>, inst: Inst) -> bool {
    match inst {
        Inst::RegSet { reg, .. } => reg < kinds.len() && kinds[reg as int],
        Inst::RegIncr { reg } => reg < kinds.len() && kinds[reg as int],
        Inst::Capture { reg, .. } => reg < kinds.len() && !kinds[reg as int],
        _ => true,
    }
}

/// What task `t` emits keeps [`reg_kind_ok`].
pub(crate) open spec fn task_kind_ok(kinds: Seq<bool>, t: Task) -> bool {
    match t {
        Task::Emit(inst) => reg_kind_ok(kinds, inst),
        Task::CaptureEnd { reg, .. } => reg < kinds.len() && !kinds[reg as int],
        _ => true,
    }
}

/// The register record: one kind per register, no more registers than
/// instructions, and every instruction, waiting task and open capture
/// group using registers of the right kind.
pub(crate) open spec fn kinds_ok(insts: Seq<Inst>, tasks: Seq<Task>, open: Seq<Option<(u32, u32)>>, kinds: Seq<bool>, regs: u32) -> bool {
    &&& kinds.len() == regs
    &&& regs <= insts.len()
    &&& forall|i: int| 0 <= i < insts.len() ==> reg_kind_ok(kinds, #[trigger] insts[i])
    &&& forall|i: int| 0 <= i < tasks.len() ==> task_kind_ok(kinds, #[trigger] tasks[i])
    &&& forall|i: int| 0 <= i < open.len() ==> (#[trigger] open[i] matches Some((_, r)) ==> r < kinds.len() && !kinds[r as int])
}

/// The record holds with instructions appended that keep it.
proof fn lemma_kinds_push(insts: Seq<Inst>, extra: Seq<Inst>, tasks: Seq<Task>, open: Seq<Option<(u32, u32)>>, kinds: Seq<bool>, regs: u32)
    requires
        kinds_ok(insts, tasks, open, kinds, regs),
        forall|j: int| 0 <= j < extra.len() ==> reg_kind_ok(kinds, #[trigger] extra[j]),
    ensures
        kinds_ok(insts + extra, tasks, open, kinds, regs),
{
    let q = insts + extra;
    assert forall|i: int| 0 <= i < q.len() implies reg_kind_ok(kinds, #[trigger] q[i]) by {
        if i < insts.len() {
            assert(q[i] == insts[i]);
        } else {
            assert(q[i] == extra[i - insts.len()]);
        }
    }
}

/// The record holds with an instruction patched to one with targets.
proof fn lemma_kinds_update(insts: Seq<Inst>, at: int, inst: Inst, tasks: Seq<Task>, open: Seq<Option<(u32, u32)>>, kinds: Seq<bool>, regs: u32)
    requires
        kinds_ok(insts, tasks, open, kinds, regs),
        0 <= at < insts.len(),
        patchable(inst),
    ensures
        kinds_ok(insts.update(at, inst), tasks, open, kinds, regs),
{
    let q = insts.update(at, inst);
    assert forall|i: int| 0 <= i < q.len() implies reg_kind_ok(kinds, #[trigger] q[i]) by {
        if i != at {
            assert(q[i] == insts[i]);
        }
    }
}

/// The record holds with one more register of kind `count` (and its
/// instruction appended, which writes or saves it).
proof fn lemma_kinds_new(insts: Seq<Inst>, inst: Inst, tasks: Seq<Task>, open: Seq<Option<(u32, u32)>>, kinds: Seq<bool>, regs: u32, count: bool)
    requires
        kinds_ok(insts, tasks, open, kinds, regs),
        regs < u32::MAX,
        reg_kind_ok(kinds.push(count), inst),
    ensures
        kinds_ok(insts.push(inst), tasks, open, kinds.push(count), (regs + 1) as u32),
{
    let k = kinds.push(count);
    let q = insts.push(inst);
    assert forall|i: int| 0 <= i < q.len() implies reg_kind_ok(k, #[trigger] q[i]) by {
        if i < insts.len() {
            assert(q[i] == insts[i]);
            assert(reg_kind_ok(kinds, insts[i]));
            match insts[i] {
                Inst::RegSet { reg, .. } => assert(k[reg as int] == kinds[reg as int]),
                Inst::RegIncr { reg } => assert(k[reg as int] == kinds[reg as int]),
                Inst::Capture { reg, .. } => assert(k[reg as int] == kinds[reg as int]),
                _ => {},
            }
        }
    }
    assert forall|i: int| 0 <= i < tasks.len() implies task_kind_ok(k, #[trigger] tasks[i]) by {
        assert(task_kind_ok(kinds, tasks[i]));
        match tasks[i] {
            Task::Emit(e) => match e {
                Inst::RegSet { reg, .. } => assert(k[reg as int] == kinds[reg as int]),
                Inst::RegIncr { reg } => assert(k[reg as int] == kinds[reg as int]),
                Inst::Capture { reg, .. } => assert(k[reg as int] == kinds[reg as int]),
                _ => {},
            },
            Task::CaptureEnd { reg, .. } => assert(k[reg as int] == kinds[reg as int]),
            _ => {},
        }
    }
    assert forall|i: int| 0 <= i < open.len() implies (#[trigger] open[i] matches Some((_, r)) ==> r < k.len() && !k[r as int]) by {
        if let Some((_, r)) = open[i] {
            assert(k[r as int] == kinds[r as int]);
        }
    }
}

/// [`links_ok`] is exactly [`targets_ok`] and [`order_ok`].
pub(crate) proof fn lemma_links_ok_split<U>(p: &Program<U>, pc: int)
    ensures
        links_ok(p, pc) == (targets_ok(p, pc) && order_ok(p, pc)),
{
}

/// Every jump target of `inst` is at most `b`. While the program grows,
/// a forward target is the placeholder 0 until it is patched with the
/// index the code after it starts at, so every target is at most the
/// program's length ([`ops_inv_of`]).
pub(crate) open spec fn targets_le(inst: Inst, b: int) -> bool {
    match inst {
        Inst::Split { first, second } => first <= b && second <= b,
        Inst::Jump(t) => t <= b,
        Inst::Repeat { exit, .. } => exit <= b,
        Inst::NullCheck { exit, .. } => exit <= b,
        Inst::LookStart { end, cond_no, .. } => end <= b && (cond_no matches Some(no) ==> no <= b),
        Inst::Recurse { target, .. } => target <= b,
        Inst::Cond { no, .. } => no <= b,
        _ => true,
    }
}

/// Targets below the length of the program are [`targets_ok`].
proof fn lemma_targets_ok<U>(p: &Program<U>, pc: int)
    requires
        0 <= pc < p.insts@.len(),
        targets_le(p.insts@[pc], p.insts@.len() - 1),
    ensures
        targets_ok(p, pc),
{
}

/// `q` is `p` with more added: the same groups, names and character
/// tables, as many instructions and registers or more, and each side
/// table `p`'s with entries appended.
pub(crate) open spec fn grows<U>(p: &Program<U>, q: &Program<U>) -> bool {
    &&& q.captures == p.captures
    &&& p.insts@.len() <= q.insts@.len()
    &&& q.names@ == p.names@
    &&& p.regs <= q.regs
    &&& p.literals@.len() <= q.literals@.len()
    &&& forall|i: int| 0 <= i < p.literals@.len() ==> #[trigger] q.literals@[i] == p.literals@[i]
    &&& p.classes@.len() <= q.classes@.len()
    &&& forall|i: int| 0 <= i < p.classes@.len() ==> #[trigger] q.classes@[i] == p.classes@[i]
    &&& p.sets@.len() <= q.sets@.len()
    &&& p.lists@.len() <= q.lists@.len()
    &&& forall|i: int| 0 <= i < p.lists@.len() ==> #[trigger] q.lists@[i] == p.lists@[i]
    &&& p.verb_names@.len() <= q.verb_names@.len()
    &&& p.callouts@.len() <= q.callouts@.len()
    &&& q.tables@ == p.tables@
}

/// Operands in range stay in range as the program grows.
pub(crate) proof fn lemma_ops_grows<U>(p: &Program<U>, q: &Program<U>, inst: Inst)
    requires
        grows(p, q),
        ops_ok(p, inst),
    ensures
        ops_ok(q, inst),
{
    match inst {
        Inst::Literal(i) => assert(q.literals@[i as int] == p.literals@[i as int]),
        Inst::BackrefList { list, .. } => assert(q.lists@[list as int] == p.lists@[list as int]),
        Inst::BackrefListCaseless { list, .. } => assert(q.lists@[list as int] == p.lists@[list as int]),
        Inst::LookStart { look, .. } => {
            if let vm::LookKind::ScanSubstring { list } = look.kind {
                assert(q.lists@[list as int] == p.lists@[list as int]);
            }
        },
        Inst::Recurse { returns, .. } => {
            if let Some(l) = returns {
                assert(q.lists@[l as int] == p.lists@[l as int]);
            }
        },
        Inst::Cond { cond, .. } => match cond {
            vm::Condition::GroupList(l) => assert(q.lists@[l as int] == p.lists@[l as int]),
            vm::Condition::RecursionList(l) => assert(q.lists@[l as int] == p.lists@[l as int]),
            _ => {},
        },
        _ => {},
    }
}

/// Every group list is non-empty: the list part of [`tables_ok`], word
/// for word.
pub open spec fn lists_ok<U>(p: &Program<U>) -> bool {
    forall|k: int| 0 <= k < p.lists@.len() ==> (#[trigger] p.lists@[k])@.len() > 0
}

/// Every named group is a capture group: the name part of [`tables_ok`],
/// word for word.
pub open spec fn names_ok<U>(p: &Program<U>) -> bool {
    forall|k: int| 0 <= k < p.names@.len() ==> 1 <= (#[trigger] p.names@[k]).group <= p.captures
}

/// Every class range is ordered (`lo <= hi`): the class part of
/// [`tables_ok`], word for word.
pub open spec fn classes_ok<U>(p: &Program<U>) -> bool {
    forall|k: int, j: int|
        0 <= k < p.classes@.len() && 0 <= j < p.classes@[k].ranges@.len() ==> {
            let r = #[trigger] p.classes@[k].ranges@[j];
            r.0 <= r.1
        }
}

/// The ranges of class `c` are ordered.
pub(crate) open spec fn class_ok(c: Class) -> bool {
    forall|j: int| 0 <= j < c.ranges@.len() ==> (#[trigger] c.ranges@[j]).0 <= c.ranges@[j].1
}

/// The registers a loop's end uses exist, and so do the instructions it
/// patches and jumps back to: an optional item's `Split` and a star's
/// head are emitted, and a plus's or counted loop's head is at most the
/// program's length.
pub(crate) open spec fn loop_ok<U>(p: &Program<U>, l: Loop) -> bool {
    match l {
        Loop::Optional { split, .. } => split < p.insts@.len(),
        Loop::Star { head, null, .. } => head < p.insts@.len() && (null matches Some(r) ==> reg_ok(p, r)),
        Loop::Plus { head, null, .. } => head <= p.insts@.len() && (null matches Some(r) ==> reg_ok(p, r)),
        Loop::Counted { head, reg, null, .. } => head <= p.insts@.len() && reg_ok(p, reg) && (null matches Some(r)
            ==> reg_ok(p, r)),
    }
}

/// What task `t` emits has its operands in range in `p`, and its targets
/// at most `p`'s length.
pub(crate) open spec fn task_ok<U>(p: &Program<U>, t: Task) -> bool {
    match t {
        Task::Emit(inst) => ops_ok(p, inst) && targets_le(inst, p.insts@.len() as int) && !(inst is RepeatOne) && !(inst is LookStart) && !(inst is AtomicStart)
            && !(inst is LookEnd) && !prov::traced(inst),
        Task::CaptureEnd { group, reg, .. } => 1 <= group <= p.captures && reg_ok(p, reg),
        Task::LoopEnd(l) => loop_ok(p, l),
        _ => true,
    }
}

/// The node task `t` compiles, or whose children it goes on to, is
/// [`prov::reached_by`] from the root (UB1 item 4).
pub(crate) open spec fn task_reached(ir: &Ir, t: Task) -> bool {
    match t {
        Task::Node(id) => prov::reached_by(ir, id.spec_index() as int),
        Task::LiteralRun { node, .. } => prov::reached_by(ir, node.spec_index() as int),
        Task::AltNext { node, .. } => prov::reached_by(ir, node.spec_index() as int),
        Task::Adv(adv::AdvTask::CondAssertion { cond }) => prov::reached_by(ir, cond.spec_index() as int),
        Task::Adv(adv::AdvTask::CondNo { cond, .. }) => prov::reached_by(ir, cond.spec_index() as int),
        Task::Adv(adv::AdvTask::BehindNext { look, .. }) => prov::reached_by(ir, look.spec_index() as int),
        _ => true,
    }
}

/// Every task waiting is [`task_reached`]. Read through
/// [`lemma_tasks_reached_push`].
pub(crate) closed spec fn tasks_reached(ir: &Ir, tasks: Seq<Task>) -> bool {
    forall|j: int| 0 <= j < tasks.len() ==> task_reached(ir, #[trigger] tasks[j])
}

/// No task waits.
pub(crate) proof fn lemma_tasks_reached_empty(ir: &Ir)
    ensures
        tasks_reached(ir, Seq::empty()),
{
}

/// [`tasks_reached`] of a stack pushed onto, and of one popped.
pub(crate) proof fn lemma_tasks_reached_push(ir: &Ir, tasks: Seq<Task>, t: Task)
    ensures
        tasks_reached(ir, tasks.push(t)) == (tasks_reached(ir, tasks) && task_reached(ir, t)),
{
    let s = tasks.push(t);
    assert(s[tasks.len() as int] == t);
    if tasks_reached(ir, s) {
        assert forall|j: int| 0 <= j < tasks.len() implies task_reached(ir, #[trigger] tasks[j]) by {
            assert(s[j] == tasks[j]);
        }
    }
    if tasks_reached(ir, tasks) && task_reached(ir, t) {
        assert forall|j: int| 0 <= j < s.len() implies task_reached(ir, #[trigger] s[j]) by {
            if j < tasks.len() {
                assert(s[j] == tasks[j]);
            }
        }
    }
}

/// The compiler's invariant over its parts: every instruction emitted,
/// every task waiting and every open capture group has its operands in
/// range in `p`; every jump target emitted or still to be, and every
/// group start a call is patched to, is at most `p`'s length; every
/// class's ranges are sorted (`vm::verify::classes_sorted`, #2335); and
/// the count of open assertions is the open-group list's ([`adv::counted`]).
pub(crate) open spec fn ops_inv_of<U>(p: &Program<U>, tasks: Seq<Task>, adv: &adv::State) -> bool {
    &&& forall|i: int| 0 <= i < p.insts@.len() ==> ops_ok(p, #[trigger] p.insts@[i])
    &&& forall|i: int| 0 <= i < p.insts@.len() ==> targets_le(#[trigger] p.insts@[i], p.insts@.len() as int)
    &&& forall|i: int| 0 <= i < p.insts@.len() ==> #[trigger] item_after(p.insts@, i)
    &&& forall|i: int| 0 <= i < tasks.len() ==> task_ok(p, #[trigger] tasks[i])
    &&& adv.open_ok(p)
    &&& adv.starts_ok(p)
    &&& classes_ok(p)
    &&& vm::verify::classes_sorted(p.classes@)
    &&& lists_ok(p)
    &&& names_ok(p)
    &&& adv::counted(adv.looks, adv.open@)
}

/// The invariant holds of a program grown from one it held of, with the
/// same instructions and its classes' ranges ordered.
pub(crate) proof fn lemma_inv_grows<U>(p: &Program<U>, q: &Program<U>, tasks: Seq<Task>, adv: &adv::State)
    requires
        ops_inv_of(p, tasks, adv),
        grows(p, q),
        q.insts@ == p.insts@,
        classes_ok(q),
        vm::verify::classes_sorted(q.classes@),
        lists_ok(q),
    ensures
        ops_inv_of(q, tasks, adv),
{
    assert forall|i: int| 0 <= i < q.insts@.len() implies ops_ok(q, #[trigger] q.insts@[i]) by {
        lemma_ops_grows(p, q, p.insts@[i]);
    }
    assert forall|i: int| 0 <= i < tasks.len() implies task_ok(q, #[trigger] tasks[i]) by {
        if let Task::Emit(inst) = tasks[i] {
            lemma_ops_grows(p, q, inst);
        }
    }
}

/// The invariant holds of `p` with `extra` appended, when it held of `p`
/// and each appended instruction has its operands in range, its targets
/// at most the new length, and its item after it if it is a `RepeatOne`.
proof fn lemma_appended<U>(p: &Program<U>, q: &Program<U>, tasks: Seq<Task>, adv: &adv::State, extra: Seq<Inst>)
    requires
        ops_inv_of(p, tasks, adv),
        grows(p, q),
        classes_ok(q),
        vm::verify::classes_sorted(q.classes@),
        lists_ok(q),
        q.insts@ == p.insts@ + extra,
        forall|j: int| 0 <= j < extra.len() ==> ops_ok(p, #[trigger] extra[j]),
        forall|j: int| 0 <= j < extra.len() ==> targets_le(#[trigger] extra[j], q.insts@.len() as int),
        forall|i: int| p.insts@.len() <= i < q.insts@.len() ==> #[trigger] item_after(q.insts@, i),
    ensures
        ops_inv_of(q, tasks, adv),
{
    let n = p.insts@.len() as int;
    assert forall|i: int| 0 <= i < q.insts@.len() implies ops_ok(q, #[trigger] q.insts@[i]) && targets_le(
        q.insts@[i],
        q.insts@.len() as int,
    ) by {
        if i < n {
            assert(q.insts@[i] == p.insts@[i]);
            lemma_ops_grows(p, q, p.insts@[i]);
        } else {
            assert(q.insts@[i] == extra[i - n]);
            lemma_ops_grows(p, q, extra[i - n]);
        }
    }
    assert forall|i: int| 0 <= i < q.insts@.len() implies #[trigger] item_after(q.insts@, i) by {
        if i < n {
            assert(item_after(p.insts@, i));
            assert(q.insts@[i] == p.insts@[i]);
            if i + 1 < n {
                assert(q.insts@[i + 1] == p.insts@[i + 1]);
            }
        }
    }
    assert forall|i: int| 0 <= i < tasks.len() implies task_ok(q, #[trigger] tasks[i]) by {
        if let Task::Emit(e) = tasks[i] {
            lemma_ops_grows(p, q, e);
        }
    }
    adv::lemma_adv_grows(adv, p, q);
}

/// UB1 item 6: where the IR's only UCP `\b` is its first item, met once
/// (`linear::lead_only`), the program has the leading shape
/// (`vm::ucp_ascii::lead_shape`). [`compile`] ensures it; read it through
/// [`lemma_lead_compiled`].
pub closed spec fn lead_compiled<U>(ir: &Ir, p: Program<U>) -> bool {
    crate::linear::lead_only(ir) ==> crate::vm::ucp_ascii::lead_shape(p)
}

/// [`lead_compiled`] of a program with the same instructions
/// (`vm::verify::fit_insts`).
pub(crate) proof fn lemma_lead_same<U>(ir: &Ir, p: Program<U>, q: Program<U>)
    requires
        lead_compiled(ir, p),
        q.insts@ == p.insts@,
    ensures
        lead_compiled(ir, q),
{
}

/// [`lead_compiled`], unfolded.
pub(crate) proof fn lemma_lead_compiled<U>(ir: &Ir, p: Program<U>)
    requires
        lead_compiled(ir, p),
        crate::linear::lead_only(ir),
    ensures
        crate::vm::ucp_ascii::lead_shape(p),
{
}

/// What the compiler needs besides the IR.
#[derive(Clone, Debug, Default)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct Settings {
    /// The character tables (`\b` reads their word bits).
    pub tables: Tables,
    /// `pcre2_set_compile_recursion_guard`: asked with the nesting depth as
    /// each group is compiled (0 for the whole pattern).
    pub recursion_guard: Option<RecursionGuard>,
    /// Every lookbehind whose branches share a variable length range is
    /// compiled per branch, as upstream tries them, even where the order
    /// cannot change a complete match (`adv::order_free`): the program a
    /// partial match runs (#2437), where it can change the hitend.
    pub ordered: bool,
}

/// Compiles `ir` to a VM program over `U`'s code units (not yet verified).
/// The instructions do not depend on the width; literal runs, names, verb
/// names and callout strings are encoded in `U` (design 4.9).
///
/// Errors: `ERROR_PARENTHESES_STACK_CHECK` (133, offset 0) when the
/// recursion guard says stop, `ERROR_HEAP_FAILED` when memory runs out,
/// and `ERROR_INTERNAL_BAD_CODE` for an IR that breaks its own invariants,
/// such as a character `U` cannot encode (never truncated).
#[verifier::spinoff_prover]
pub fn compile<U: CodeUnit>(ir: &Ir, settings: &Settings) -> (r: Result<Program<U>, CompileError>)
    requires
        ir.wf(),
        cg_pcre2_syntax::ir::sets_wf(ir.nodes@),
    ensures
        // #2335: lowering's normalized class sets give sorted ranges, so
        // verification need not check them (`vm::verify::verify_compiled`).
        r matches Ok(p) ==> vm::verify::classes_sorted(p.classes@),
        ir.wf() && seq_ir::<U>(ir) && cg_pcre2_syntax::subset::ir_seq_facts(ir) && !ir.facts.has_then
            && 1 <= ir.newline <= 6 && settings.recursion_guard is None && settings.tables.spec_is_default()
            ==> subset::heap_err(r),
        r matches Ok(p) ==> p.captures == ir.captures && p.compile_options == ir.options.compile,
        r matches Ok(p) ==> forall|pc: int| 0 <= pc < p.insts@.len() ==> ops_ok(&p, #[trigger] p.insts@[pc]),
        r matches Ok(p) ==> classes_ok(&p),
        r matches Ok(p) ==> tables_ok(&p),
        r matches Ok(p) ==> p.captures <= MAX_CAPTURES,
        r matches Ok(p) ==> forall|pc: int| 0 <= pc < p.insts@.len() ==> #[trigger] targets_ok(&p, pc),
        r matches Ok(p) ==> forall|pc: int| 0 <= pc < p.insts@.len() ==> #[trigger] order_ok(&p, pc),
        r matches Ok(p) ==> p.insts@.len() > 0,
        r matches Ok(p) ==> forall|pc: int| 0 <= pc < p.insts@.len() && can_fall_through(#[trigger] p.insts@[pc]) ==> pc + 1 < p.insts@.len(),
        r matches Ok(p) ==> balanced(p.insts@),
        r matches Ok(p) ==> wf(&p),
        r matches Ok(p) ==> pos_regs_fit(&p),
        r matches Ok(p) ==> captures_disciplined(&p),
        r matches Ok(p) ==> captures_framed(&p),
        r matches Ok(p) ==> calls_framed(&p),
        // The item provenance (UB1 item 3): each item instruction names the
        // IR node it was emitted for and consumes only what that node does.
        r matches Ok(p) ==> exists|prov: Seq<int>| #[trigger] prov::items_from(ir, p.classes@, p.literals@, p.sets@, p.insts@, prov),
        r matches Ok(p) ==> p.newline as u32 == ir.newline,
        // The program keeps the compile's tables, whatever the IR.
        r matches Ok(p) ==> p.tables@ == settings.tables@,
        // UB1 item 6: for an IR whose only UCP `\b` is its first item, met
        // once, every UCP `\b` is instruction 0 and nothing moves there.
        r matches Ok(p) ==> lead_compiled(ir, p),
        r matches Ok(p) ==> (seq_ir::<U>(ir) && settings.tables.spec_is_default() ==> {
            let ts = cg_pcre2_syntax::subset::ir_rseq_toks(ir);
            &&& p.insts@ == subset::seq_prog(ts)
            &&& subset::lit_values(&p) == subset::seq_lits(ts, 0)
            &&& subset::class_values(&p) == subset::seq_classes(ts, 0)
            &&& subset::plain_classes(&p)
            &&& subset::bare(&p)
            &&& subset::settings_from(&p, ir)
        }),
        ir.wf() && gseq::gseq_ir::<U>(ir) && cg_pcre2_syntax::subset::ir_gfacts(ir) && ir.captures <= MAX_CAPTURES && 1 <= ir.newline <= 6
            && settings.recursion_guard is None && settings.tables.spec_is_default() ==> subset::heap_err(r),
        r matches Ok(p) ==> (gseq::gseq_ir::<U>(ir) && cg_pcre2_syntax::subset::ir_gfacts(ir) && settings.recursion_guard is None
            && settings.tables.spec_is_default() ==> {
            let es = gseq::ges(ir);
            &&& p.insts@ == gseq::gprog(cg_pcre2_syntax::subset::ir_cgtoks(ir))
            &&& subset::lit_values(&p) == gseq::glits(es, es.len() as int)
            &&& subset::class_values(&p) == gseq::gcls(es, es.len() as int)
            &&& subset::plain_classes(&p)
            &&& gseq::gbare(&p, cg_pcre2_syntax::subset::ncap(cg_pcre2_syntax::subset::ir_cgtoks(ir)) as int)
            &&& subset::settings_from(&p, ir)
        }),
{
    proof {
        if gseq::gseq_ir::<U>(ir) {
            cg_pcre2_syntax::subset::lemma_cgseq_inodes(ir);
            assert forall|k: int| 0 <= k < ir.nodes@.len() implies !(#[trigger] ir.nodes@[k].kind is Recurse) by {
                assert(cg_pcre2_syntax::subset::cignode(ir.nodes@, k));
            }
        }
    }
    proof {
        if cg_pcre2_syntax::subset::ir_is_pseq(ir) {
            assert forall|k: int| 0 <= k < ir.nodes@.len() implies !(#[trigger] ir.nodes@[k].kind is Recurse) by {
                if k < ir.root.spec_index() {
                    lemma_pitem_piece(ir, k);
                } else {
                    if !(ir.nodes@[k].kind is Concat) && !(ir.nodes@[k].kind is Empty) {
                        lemma_pitem_piece(ir, k);
                    }
                }
            }
        }
    }
    // PW7 (verus/theorems/PW7.md): the compile's steps, ghost, within
    // `work::compile_bound(ir) + cl.n` at every exit, `cl.n` being the
    // `(*ACCEPT)` closes emitted: at most the program's length and at
    // most `code_cap()`, on success and failure alike.
    let tracked mut m = work::Meter { n: 0 };
    let mut c = match Compiler::new(ir, settings, Tracked(&mut m)) {
        Ok(c) => c,
        Err(e) => {
            proof {
                assert(m.n <= work::compile_bound(ir));
                // In the arena's length (#1168), for an arena in which no
                // node has two parents, as lowering's is.
                work::lemma_compile_exit(ir, m.n, 0);
                assert(cg_pcre2_syntax::ir::tree(ir.nodes@) ==> m.n <= work::compile_len_bound(ir));
            }
            return Err(e);
        },
    };
    proof {
        if settings.tables.spec_is_default() {
            Tables::lemma_default_view(&settings.tables);
        }
        work::lemma_phi_empty(c.ir, c.tasks@);
    }
    // The `Capture`s `(*ACCEPT)` emits, each a step on `m` past the bound
    // (#1168): instructions of the program, and at most `code_cap()`
    // (`2^32`, the indices a `u32` holds), whether it succeeds or fails:
    // no function a task runs shrinks the program, even when it fails.
    let tracked mut cl = work::Meter { n: 0 };
    let ran = c.run(Tracked(&mut m), Tracked(&mut cl));
    proof {
        assert(m.n <= work::compile_bound(ir) + cl.n);
        assert(cl.n <= c.prog.insts@.len());
        assert(cl.n <= code_cap());
        // In the arena's length (#1168), for an arena in which no node
        // has two parents, as lowering's is.
        work::lemma_compile_exit(ir, m.n, cl.n);
        assert(cg_pcre2_syntax::ir::tree(ir.nodes@) ==> m.n <= work::compile_len_bound(ir) + cl.n);
    }
    ran?;
    let ghost p = c.prog;
    let ghost prov_map = c.prov@;
    proof {
        assert(prov::items_from(ir, p.classes@, p.literals@, p.sets@, p.insts@, prov_map));
        assert forall|pc: int| 0 <= pc < p.insts@.len() implies #[trigger] targets_ok(&p, pc) by {
            lemma_targets_ok(&p, pc);
        }
        assert forall|pc: int| 0 <= pc < p.insts@.len() implies #[trigger] order_ok(&p, pc) by {
            assert(item_after(p.insts@, pc));
        }
        assert forall|pc: int| 0 <= pc < p.insts@.len() implies #[trigger] inst_ok(&p, pc) by {
            assert(ops_ok(&p, p.insts@[pc]));
            assert(targets_ok(&p, pc));
            assert(order_ok(&p, pc));
            lemma_inst_ok_split(&p, pc);
            lemma_links_ok_split(&p, pc);
        }
        // A `Vec`'s length is a `usize`.
        assert(p.insts.len() == p.insts@.len());
        // A `Capture` reads a position register, below the register count,
        // which is at most the length; a count writes only count registers.
        let ghost kinds = c.kinds@;
        assert forall|i: int| 0 <= i < p.insts@.len() implies (#[trigger] p.insts@[i] matches Inst::Capture { reg, .. } ==> (reg as int) < p.insts@.len()) by {
            assert(ops_ok(&p, p.insts@[i]));
        }
        assert forall|i: int, j: int|
            0 <= i < p.insts@.len() && 0 <= j < p.insts@.len() && #[trigger] captures_into(&p, i, j) implies forall|k: int|
                0 <= k < p.insts@.len() ==> !#[trigger] counts_into(&p, k, j) by {
            assert forall|k: int| 0 <= k < p.insts@.len() implies !#[trigger] counts_into(&p, k, j) by {
                assert(reg_kind_ok(kinds, p.insts@[i]));
                assert(reg_kind_ok(kinds, p.insts@[k]));
            }
        }
        if crate::linear::lead_only(ir) && c.exits@.len() == 0 {
            assert(c.exits@ =~= Seq::<u32>::empty());
            lead::lemma_post_shape(ir, p);
        }
        assert(c.exits@.len() == 0 ==> lead_compiled(ir, p));
    }
    c.finish()
}

/// The size of a compiled program in bytes: the code object, the
/// instructions, every side table and the name table (`name_table`
/// bytes). Text held in code units counts `size_of::<U>()` bytes a unit.
/// With what verification adds (`vm::VerifiedProgram::side_size`: the
/// memoization plan and the class tables) it is the size
/// `max_pattern_compiled_length` limits and `Info::size` reports,
/// cg-pcre2's own measure (ABI-007). Every sum saturates.
pub fn compiled_size<U: CodeUnit>(prog: &Program<U>, name_table: usize) -> usize {
    use std::mem::size_of;
    let vec_size = size_of::<Vec<U>>();
    let words_vec = size_of::<Vec<u32>>();
    let mut classes: usize = 0;
    let mut i: usize = 0;
    while i < prog.classes.len()
        decreases prog.classes@.len() - i,
    {
        let c = &prog.classes[i];
        classes = classes
            .saturating_add(size_of::<Class>())
            .saturating_add(c.ranges.len().saturating_mul(size_of::<(u32, u32)>()))
            .saturating_add(c.props.len().saturating_mul(size_of::<ClassProp>()));
        i += 1;
    }
    let mut names: usize = 0;
    let mut i: usize = 0;
    while i < prog.names.len()
        decreases prog.names@.len() - i,
    {
        names = names
            .saturating_add(size_of::<vm::GroupName<U>>())
            .saturating_add(prog.names[i].name.len().saturating_mul(size_of::<U>()));
        i += 1;
    }
    // The parts in order, as a fold from 0 would add them.
    size_of::<Program<U>>()
        .saturating_add(prog.insts.len().saturating_mul(size_of::<Inst>()))
        .saturating_add(classes)
        .saturating_add(
            prog.literals.len().saturating_mul(vec_size).saturating_add(
                units_total(prog.literals.as_slice()),
            ),
        )
        .saturating_add(
            prog.lists.len().saturating_mul(words_vec).saturating_add(
                words_total(prog.lists.as_slice()),
            ),
        )
        .saturating_add(
            prog.sets.len().saturating_mul(words_vec).saturating_add(
                words_total(prog.sets.as_slice()),
            ),
        )
        .saturating_add(
            prog.verb_names.len().saturating_mul(vec_size).saturating_add(
                units_total(prog.verb_names.as_slice()),
            ),
        )
        .saturating_add(prog.callouts.len().saturating_mul(size_of::<vm::CalloutPoint<U>>()))
        .saturating_add(names)
        .saturating_add(name_table)
}

/// The bytes of a table of code-unit strings, saturating.
fn units_total<U: CodeUnit>(v: &[Vec<U>]) -> usize {
    let mut a: usize = 0;
    let mut i: usize = 0;
    while i < v.len()
        decreases v@.len() - i,
    {
        a = a.saturating_add(v[i].len().saturating_mul(core::mem::size_of::<U>()));
        i += 1;
    }
    a
}

/// The bytes of a table of `u32` lists, saturating.
fn words_total(v: &[Vec<u32>]) -> usize {
    let mut a: usize = 0;
    let mut i: usize = 0;
    while i < v.len()
        decreases v@.len() - i,
    {
        a = a.saturating_add(v[i].len().saturating_mul(4));
        i += 1;
    }
    a
}

/// The error for an IR or program that breaks an invariant.
pub(crate) fn internal() -> (r: CompileError)
    ensures
        r == (CompileError { code: codes::ERROR_INTERNAL_BAD_CODE, offset: 0 }),
{
    CompileError {
        code: codes::ERROR_INTERNAL_BAD_CODE,
        offset: 0,
    }
}

fn heap_failed() -> (r: CompileError)
    ensures
        r == (CompileError { code: codes::ERROR_HEAP_FAILED, offset: 0 }),
{
    CompileError {
        code: codes::ERROR_HEAP_FAILED,
        offset: 0,
    }
}

/// `v.split_off(at)`, the tail moved into a vector reserved for exactly
/// its length, so a failed allocation is `ERROR_HEAP_FAILED`, with `v` as
/// it was, rather than an abort.
fn try_split_off(v: &mut Vec<u32>, at: usize) -> (r: Result<Vec<u32>, CompileError>)
    requires
        at <= old(v)@.len(),
    ensures
        r is Ok ==> final(v)@ == old(v)@.subrange(0, at as int),
        r matches Ok(t) ==> t@ == old(v)@.subrange(at as int, old(v)@.len() as int),
        r is Err ==> final(v)@ == old(v)@,
        r matches Err(e) ==> e == heap_failed_error(),
{
    let n = v.len() - at;
    let mut t: Vec<u32> = Vec::new();
    if crate::vm::verify::vec_try_reserve_exact(&mut t, n).is_err() {
        return Err(heap_failed());
    }
    let tail = vstd::slice::slice_subrange(v.as_slice(), at, v.len());
    crate::budget::extend_within(&mut t, tail);
    assert(t@ =~= old(v)@.subrange(at as int, old(v)@.len() as int));
    v.truncate(at);
    Ok(t)
}

/// [`heap_failed`]'s value.
spec fn heap_failed_error() -> CompileError {
    CompileError { code: codes::ERROR_HEAP_FAILED, offset: 0 }
}

/// The overflow error of an instruction index or a register number.
fn code_overflow() -> (r: CompileError)
    ensures
        r == (CompileError { code: codes::ERROR_INTERNAL_CODE_OVERFLOW, offset: 0 }),
{
    CompileError {
        code: codes::ERROR_INTERNAL_CODE_OVERFLOW,
        offset: 0,
    }
}

/// Pushes onto a `Vec`, reporting allocation failure as
/// `ERROR_HEAP_FAILED`. The push goes into room `reserve_one` made, so it
/// cannot abort on an allocation failure (verus/theorems/HL5.md).
#[inline]
pub(crate) fn try_push<T>(v: &mut Vec<T>, value: T) -> (r: Result<(), CompileError>)
    ensures
        r is Ok ==> final(v)@ == old(v)@.push(value),
        r is Err ==> final(v)@ == old(v)@ && r == Err::<(), CompileError>(CompileError { code: codes::ERROR_HEAP_FAILED, offset: 0 }),
{
    if crate::budget::reserve_one(v).is_err() {
        return Err(heap_failed());
    }
    crate::budget::push_within(v, value);
    Ok(())
}

/// Adds `value` to a side table; returns its index. A side table stays
/// with the compiled program, which holds few entries in most: it grows
/// as [`push_kept`] grows it, not by [`try_push`]'s sixteen at least,
/// which a short-lived vector takes.
pub(crate) fn table<T>(v: &mut Vec<T>, value: T) -> (r: Result<u32, CompileError>)
    ensures
        old(v)@.len() <= u32::MAX ==> subset::heap_err(r),
        r matches Ok(i) ==> i == old(v)@.len() && final(v)@ == old(v)@.push(value),
{
    let i = match u32::try_from(v.len()) {
        Ok(i) => i,
        Err(_) => return Err(code_overflow()),
    };
    push_kept(v, value)?;
    Ok(i)
}

/// The entries a kept vector ([`push_kept`]) grows to one at a time.
pub(crate) const KEPT_EXACT: usize = 4;

/// [`try_push`] for a vector the compiled program keeps ([`table`]): room
/// for one more entry up to [`KEPT_EXACT`] entries, so the one or two
/// most tables hold leave no empty room (#2537), then as
/// `Vec::try_reserve(1)` makes it.
pub(crate) fn push_kept<T>(v: &mut Vec<T>, value: T) -> (r: Result<(), CompileError>)
    ensures
        r is Ok ==> final(v)@ == old(v)@.push(value),
        r is Err ==> final(v)@ == old(v)@ && r == Err::<(), CompileError>(CompileError { code: codes::ERROR_HEAP_FAILED, offset: 0 }),
{
    if v.len() >= crate::budget::capacity(v) {
        let grown = if v.len() < KEPT_EXACT {
            crate::budget::try_reserve_exact(v, 1)
        } else {
            crate::budget::try_reserve(v, 1)
        };
        if grown.is_err() {
            return Err(heap_failed());
        }
    }
    crate::budget::push_within(v, value);
    Ok(())
}

/// One unit of work. The stack runs them last in, first out; a composite
/// node pushes its children and the work that follows them.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Task {
    /// Compile a node.
    Node(NodeId),
    /// Emit one instruction.
    Emit(Inst),
    /// Emit the literal run `items[start..end]` of concatenation `node`.
    LiteralRun {
        node: NodeId,
        start: usize,
        end: usize,
    },
    /// After alternative `index` of alternation `node`, whose `Split` is at
    /// `split`; `base` is where the alternation's exit jumps start in
    /// [`Compiler::exits`].
    AltNext {
        node: NodeId,
        index: usize,
        split: u32,
        base: usize,
    },
    /// Patch the alternation's exit jumps from `base` on to here, after a
    /// `ThenGroupEnd` when `then`.
    AltEnd { base: usize, then: bool },
    /// Close capture group `group`, whose start is in register `reg`,
    /// saved by the `RegSavePos` at `start` (read only by the proofs).
    CaptureEnd {
        group: u32,
        reg: u32,
        #[allow(dead_code)]
        start: u32,
    },
    /// Leave a group (the recursion guard's depth).
    GroupExit,
    /// The end of a loop body.
    LoopEnd(Loop),
    /// Work for [`adv`].
    Adv(adv::AdvTask),
}

/// The code around a loop body, finished by [`Task::LoopEnd`].
#[derive(Clone, Copy, Debug)]
pub(crate) enum Loop {
    /// `x?`: the `Split` at `split` exits to the end.
    Optional { split: u32, greedy: bool },
    /// `x*`: the `Split` at `head` exits to the end; `null` is the
    /// iteration-start register when the body can be empty.
    /// With `used`, a possessive group repeat's whose body can be empty,
    /// each iteration ends with a used marker on `null` (#2078).
    Star {
        head: u32,
        greedy: bool,
        null: Option<u32>,
        used: bool,
    },
    /// `x+`: the body starts at `head`; `used` as for `Star`.
    Plus {
        head: u32,
        greedy: bool,
        null: Option<u32>,
        used: bool,
    },
    /// A counted loop: `head` is its `Repeat`; `min` its minimum. With
    /// `used`, a possessive group repeat's (upstream's `OP_BRAPOS`), each
    /// iteration from the `max(min, 1)`th on ends with a used marker
    /// (`used_marker`, #2078).
    Counted {
        head: u32,
        reg: u32,
        min: u32,
        null: Option<u32>,
        used: bool,
    },
}

/// The compiler's state; [`adv`] works on it too.
pub(crate) struct Compiler<'a, U> {
    pub(crate) ir: &'a Ir,
    pub(crate) prog: Program<U>,
    pub(crate) tasks: Vec<Task>,
    /// Exit jumps of the open alternations, patched at their ends.
    pub(crate) exits: Vec<u32>,
    /// `nullable[i]`: node `i` may match the empty string (conservative:
    /// true when unsure).
    pub(crate) nullable: Vec<bool>,
    /// Group nesting depth, for the recursion guard.
    pub(crate) depth: u32,
    pub(crate) guard: Option<RecursionGuard>,
    /// [`adv`]'s state.
    pub(crate) adv: adv::State,
    /// The per-branch lookbehinds being compiled whose `(*ACCEPT)` ends
    /// the whole assertion (`adv::behind_branches`, #2075): the count of
    /// open assertions at the outer one, its register, the index of the
    /// `RegSet` that starts the register, and whether an `(*ACCEPT)` in
    /// the branch being compiled set it. No invariant covers it: what it
    /// names is checked where it is used.
    pub(crate) behind: Vec<(usize, u32, u32, bool)>,
    /// The pattern has a `(*SKIP:NAME)`: each iteration of a possessive
    /// group repeat then ends by hiding its `(*MARK)`s (#2079). No
    /// invariant covers it: it only chooses whether to emit the hider.
    pub(crate) skip_name: bool,
    /// `kinds[r]`: register `r` holds a count, not a position. Read only
    /// by the proofs.
    #[allow(dead_code)]
    pub(crate) kinds: Ghost<Seq<bool>>,
    /// The capture groups closed so far, as their frames: the index of
    /// the `RegSavePos` that starts each and of the `Capture` that closes
    /// it ([`frames_ok`]). Read only by the proofs.
    #[allow(dead_code)]
    pub(crate) frames: Ghost<Seq<(int, int)>>,
    /// `prov[pc]`: the IR node the item instruction at `pc` was emitted
    /// for ([`prov::items_from`]). Read only by the proofs.
    #[allow(dead_code)]
    pub(crate) prov: Ghost<Seq<int>>,
}

/// A copy of the recursion guard (`guard.clone()`).
///
/// Trusted (verus/theorems/EN3.md, S-s3-2): `RecursionGuard`'s `Clone`
/// (an `Arc`), opaque.
#[cfg_attr(any(), discharged_by = "kani")]
#[verifier::external_body]
#[inline(always)]
pub(crate) fn clone_guard(guard: &Option<RecursionGuard>) -> Option<RecursionGuard> {
    guard.clone()
}

/// A copy of the tables, with the same bytes.
#[inline(always)]
fn clone_tables(tables: &Tables) -> (r: Tables)
    ensures
        r@ == tables@,
{
    tables.copy()
}

/// The task that compiles the piece of `items` (of items `ts`) at `i`: a
/// `LiteralRun` of node `node` for a run of two or more literal
/// characters, else the item's `Node`.
pub(crate) open spec fn seg_task(node: NodeId, items: Seq<NodeId>, ts: Seq<Tok>, i: int) -> Task {
    if subset::long_at(ts, i) {
        Task::LiteralRun { node, start: i as usize, end: subset::seg_next(ts, i) as usize }
    } else {
        Task::Node(items[i])
    }
}

/// The tasks that compile the pieces of `items` from `i` on, as
/// [`Compiler::concat`] leaves them on the stack: the first piece's on
/// top.
pub(crate) open spec fn seg_stack(node: NodeId, items: Seq<NodeId>, ts: Seq<Tok>, i: int) -> Seq<Task>
    decreases ts.len() - i,
{
    if 0 <= i < ts.len() {
        seg_stack(node, items, ts, subset::seg_next(ts, i)).push(seg_task(node, items, ts, i))
    } else {
        Seq::empty()
    }
}

/// Item `i` of `ts` is where [`Compiler::concat`]'s scan from the end can
/// be: the end, an item that is no literal, or the start of a run of
/// literal characters.
pub(crate) open spec fn seg_start(ts: Seq<Tok>, i: int) -> bool {
    i == ts.len() || !subset::lit_at(ts, i) || i == 0 || !subset::lit_at(ts, i - 1)
}

/// `ir` is a sequence of items ([`cg_pcre2_syntax::subset::ir_is_seq`]) no
/// longer than [`subset::SEQ_MAX`] that the compiler makes the program
/// [`subset::seq_prog`] of: in the 8-bit library, outside UTF, with no
/// class shape recorded but two-character classes'
/// ([`cg_pcre2_syntax::subset::pair_shapes`]).
pub open spec fn seq_ir<U: CodeUnit>(ir: &Ir) -> bool {
    &&& cg_pcre2_syntax::subset::ir_is_pseq(ir)
    &&& cg_pcre2_syntax::subset::ir_rseq_toks(ir).len() < subset::SEQ_MAX
    &&& U::WIDTH == Width::W8
    &&& ir.options.compile & UTF == 0
    &&& cg_pcre2_syntax::subset::pair_shapes(ir.class_shapes@)
    &&& cg_pcre2_syntax::subset::shapes_ok(ir.nodes@, ir.class_shapes@)
}

/// Where a class item of a sequence compiles to its bitmap alone
/// ([`Compiler::one_item`]): the 8-bit library, outside UTF, no class
/// shape recorded but two-character classes', each on its own node, the
/// default tables, and room in the class table.
pub(crate) open spec fn item_ok<U: CodeUnit>(c: Compiler<'_, U>) -> bool {
    &&& U::WIDTH == Width::W8
    &&& !c.prog.utf
    &&& cg_pcre2_syntax::subset::gshapes(c.ir.class_shapes@)
    &&& cg_pcre2_syntax::subset::shapes_ok(c.ir.nodes@, c.ir.class_shapes@)
    &&& c.prog.tables@ == crate::tables::default_block()
    &&& c.prog.classes@.len() < subset::SEQ_MAX
}

/// `r` repeats an item of a sequence by `*`, `+` or `?`: its child an
/// item node ([`cg_pcre2_syntax::subset::ir_item`]), a caseless one as
/// [`cg_pcre2_syntax::subset::case_node`] says, where [`Compiler::one_item`]
/// compiles it exactly ([`item_ok`]) and the code has room for two more
/// instructions.
pub(crate) open spec fn rep_ok<U: CodeUnit>(c: Compiler<'_, U>, r: Repeat) -> bool {
    &&& r.child.spec_index() < c.ir.nodes@.len()
    &&& cg_pcre2_syntax::subset::ir_item(&c.ir.nodes@[r.child.spec_index() as int].kind)
    &&& cg_pcre2_syntax::subset::case_node(c.ir, r.child.spec_index() as int)
    &&& cg_pcre2_syntax::subset::rep_counts(r.min, r.max)
    &&& item_ok(c)
    &&& c.prog.insts@.len() + 2 < subset::CODE_MAX
}

/// What [`Compiler::repeat`] did for such a repeat: `RepeatOne` and its
/// item's instruction, the item's class added for a class.
pub(crate) open spec fn repeated<U: CodeUnit>(c0: Compiler<'_, U>, c1: Compiler<'_, U>, r: Repeat) -> bool {
    let child = c0.ir.nodes@[r.child.spec_index() as int];
    let t = Tok::Rep(Box::new(cg_pcre2_syntax::subset::rep_tok(cg_pcre2_syntax::subset::ntok(child), child.options.compile)), r.min, r.max, r.greed);
    &&& c1.tasks == c0.tasks
    &&& c1.prog.insts@ == c0.prog.insts@ + subset::tok_code(t, c0.prog.classes@.len() as int)
    &&& c1.prog.literals@ == c0.prog.literals@
    &&& subset::same_but_tables(&c0.prog, &c1.prog)
    &&& subset::class_values(&c1.prog) == subset::class_values(&c0.prog) + subset::tok_classes(t)
    &&& (subset::plain_classes(&c0.prog) ==> subset::plain_classes(&c1.prog))
    &&& c1.adv == c0.adv
    &&& c1.depth == c0.depth && c1.exits == c0.exits
    &&& c1.guard == c0.guard
}

/// `r` makes a group optional, greedily (`(?:...)?` or `(...)?`), and
/// the code has room for the `Split` before it.
pub(crate) open spec fn opt_rep_ok<U: CodeUnit>(c: Compiler<'_, U>, r: Repeat) -> bool {
    &&& r.child.spec_index() < c.ir.nodes@.len()
    &&& (c.ir.nodes@[r.child.spec_index() as int].kind is Group || c.ir.nodes@[r.child.spec_index() as int].kind is Capture)
    &&& r.min == 0 && r.max == Some(1u32) && r.greed == Greed::Greedy
    &&& c.prog.insts@.len() + 2 < subset::CODE_MAX
}

/// What [`Compiler::repeat`] did for such a repeat ([`opt_rep_ok`]): the
/// `Split` before the group, on into it and its exit still to patch, the
/// [`Loop::Optional`] task that patches it, and the group's task.
pub(crate) open spec fn opt_repeated<U: CodeUnit>(c0: Compiler<'_, U>, c1: Compiler<'_, U>, r: Repeat) -> bool {
    let pc = c0.prog.insts@.len() as int;
    &&& c1.prog.insts@ == c0.prog.insts@.push(Inst::Split { first: (pc + 1) as u32, second: 0 })
    &&& c1.tasks@ == c0.tasks@.push(Task::LoopEnd(Loop::Optional { split: pc as u32, greedy: true })).push(Task::Node(r.child))
    &&& subset::same_but_code(&c0.prog, &c1.prog)
    &&& c1.prog.literals@ == c0.prog.literals@
    &&& c1.adv == c0.adv
    &&& c1.depth == c0.depth && c1.exits == c0.exits && c1.guard == c0.guard
}

/// What a [`Loop::Optional`] task whose `Split` is at `at` did: the
/// `Split` patched to the body or on to here, the body first when
/// greedy.
pub(crate) open spec fn opt_ended<U: CodeUnit>(c0: Compiler<'_, U>, c1: Compiler<'_, U>, at: u32, greedy: bool) -> bool {
    let pc = c0.prog.insts@.len() as int;
    &&& c1.prog.insts@ == c0.prog.insts@.update(
        at as int,
        if greedy {
            Inst::Split { first: (at + 1) as u32, second: pc as u32 }
        } else {
            Inst::Split { first: pc as u32, second: (at + 1) as u32 }
        },
    )
    &&& subset::same_but_code(&c0.prog, &c1.prog)
    &&& c1.prog.literals@ == c0.prog.literals@
    &&& c1.tasks == c0.tasks
    &&& c1.adv == c0.adv
    &&& c1.depth == c0.depth && c1.exits == c0.exits && c1.guard == c0.guard
}

/// The [`Tok`]s of the nodes `items` names, repeats included
/// ([`cg_pcre2_syntax::subset::node_tok`]).
pub(crate) open spec fn ntoks(ir: &Ir, items: Seq<NodeId>) -> Seq<Tok> {
    Seq::new(items.len(), |j: int| cg_pcre2_syntax::subset::node_tok(ir, items[j].spec_index() as int))
}

/// What [`Compiler::enter`] did to node `id` of a sequence of items
/// ([`cg_pcre2_syntax::subset::ir_is_seq`]): nothing for `Empty`, the item's
/// instruction (and its class, for a class) for an item, and its pieces'
/// tasks for a `Concat` of two or more items. Silent about every other
/// node.
pub(crate) open spec fn entered_run<U: CodeUnit>(c0: Compiler<'_, U>, c1: Compiler<'_, U>, id: NodeId) -> bool {
    match &c0.ir.nodes@[id.spec_index() as int].kind {
        NodeKind::Empty => c1.tasks == c0.tasks && c1.prog == c0.prog && c1.adv == c0.adv && c1.depth == c0.depth && c1.exits == c0.exits && c1.guard == c0.guard,
        NodeKind::Concat(items) => items@.len() >= 2 && cg_pcre2_syntax::subset::ir_pitems(c0.ir, items@) ==> {
            &&& c1.tasks@ == c0.tasks@ + seg_stack(id, items@, ntoks(c0.ir, items@), 0)
            &&& c1.prog == c0.prog
            &&& c1.adv == c0.adv
            &&& c1.depth == c0.depth && c1.exits == c0.exits && c1.guard == c0.guard
        },
        _ => cg_pcre2_syntax::subset::ir_pitem(c0.ir, id.spec_index() as int) && item_ok(c0) && c0.prog.insts@.len() + 2 < subset::CODE_MAX ==> {
            let t = cg_pcre2_syntax::subset::inode_tok(c0.ir.nodes@, id.spec_index() as int);
            &&& c1.tasks == c0.tasks
            &&& c1.prog.insts@ == c0.prog.insts@ + subset::tok_code(t, c0.prog.classes@.len() as int)
            &&& c1.prog.literals@ == c0.prog.literals@
            &&& subset::same_but_tables(&c0.prog, &c1.prog)
            &&& subset::class_values(&c1.prog) == subset::class_values(&c0.prog) + subset::tok_classes(t)
            &&& (subset::plain_classes(&c0.prog) ==> subset::plain_classes(&c1.prog))
            &&& c1.adv == c0.adv
            &&& c1.depth == c0.depth && c1.exits == c0.exits && c1.guard == c0.guard
        },
    }
}

/// Node `id` of `ir` is one [`entered_run`] describes: `Empty`, an item,
/// or a `Concat` of two or more items.
pub(crate) open spec fn run_node(ir: &Ir, id: NodeId) -> bool {
    &&& id.spec_index() < ir.nodes@.len()
    &&& match &ir.nodes@[id.spec_index() as int].kind {
        NodeKind::Empty => true,
        NodeKind::Concat(items) => items@.len() >= 2 && cg_pcre2_syntax::subset::ir_pitems(ir, items@),
        _ => cg_pcre2_syntax::subset::ir_pitem(ir, id.spec_index() as int),
    }
}

/// Each of `items` names a node of `ir`.
pub(crate) open spec fn items_in(ir: &Ir, items: Seq<NodeId>) -> bool {
    forall|k: int| 0 <= k < items.len() ==> (#[trigger] items[k]).spec_index() < ir.nodes@.len()
}

/// What [`Compiler::enter`] did to an `Alternation`, a group or a
/// `Concat` of a pattern of alternatives and groups: for an alternation
/// of two or more, its first alternative's `Split`, its exit still to
/// patch, and the tasks of that alternative and of the rest; for a
/// group, its body's task and its exit's; for a `Concat` of two or
/// more, its pieces' tasks; for a non-capturing group made optional,
/// what [`opt_repeated`] says; for `^` or `$`, its `Assert`
/// ([`gseq::vm_anc`]). Silent about every other node.
pub(crate) open spec fn gentered<U: CodeUnit>(c0: Compiler<'_, U>, c1: Compiler<'_, U>, id: NodeId) -> bool {
    let pc = c0.prog.insts@.len() as int;
    match &c0.ir.nodes@[id.spec_index() as int].kind {
        NodeKind::Alternation(alts) => alts@.len() >= 2 && c0.adv.then_alt@.len() == 0 ==> {
            &&& c1.prog.insts@ == c0.prog.insts@.push(Inst::Split { first: (pc + 1) as u32, second: 0 })
            &&& c1.tasks@ == c0.tasks@.push(Task::AltNext { node: id, index: 0, split: pc as u32, base: c0.exits@.len() as usize }).push(
                Task::Node(alts@[0]),
            )
            &&& subset::same_but_code(&c0.prog, &c1.prog)
            &&& c1.prog.literals@ == c0.prog.literals@
            &&& c1.adv == c0.adv
            &&& c1.depth == c0.depth && c1.exits == c0.exits && c1.guard == c0.guard
        },
        NodeKind::Group(child) => {
            &&& c1.tasks@ == c0.tasks@.push(Task::GroupExit).push(Task::Node(*child))
            &&& c1.prog == c0.prog
            &&& c1.adv == c0.adv
            &&& c1.depth == c0.depth + 1 && c1.exits == c0.exits && c1.guard == c0.guard
        },
        NodeKind::Capture { group, child } => {
            &&& c1.tasks@ == c0.tasks@.push(Task::GroupExit).push(Task::CaptureEnd { group: *group, reg: c0.prog.regs, start: pc as u32 }).push(
                Task::Node(*child),
            )
            &&& c1.prog.insts@ == c0.prog.insts@.push(Inst::RegSavePos { reg: c0.prog.regs })
            &&& c1.prog.regs == c0.prog.regs + 1
            &&& gseq::same_but_regs(&c0.prog, &c1.prog)
            &&& c1.prog.literals@ == c0.prog.literals@ && c1.prog.classes@ == c0.prog.classes@
            &&& gseq::adv_kept(&c0.adv, &c1.adv)
            &&& c1.depth == c0.depth + 1 && c1.exits == c0.exits && c1.guard == c0.guard
        },
        NodeKind::Concat(items) => items@.len() >= 2 ==> {
            &&& c1.tasks@ == c0.tasks@ + seg_stack(id, items@, ntoks(c0.ir, items@), 0)
            &&& c1.prog == c0.prog
            &&& c1.adv == c0.adv
            &&& c1.depth == c0.depth && c1.exits == c0.exits && c1.guard == c0.guard
        },
        NodeKind::Repeat(r) => opt_rep_ok(c0, *r) ==> opt_repeated(c0, c1, *r),
        NodeKind::Assertion(a) => a is Circ || a is Dollar ==> {
            &&& c1.prog.insts@ == c0.prog.insts@.push(Inst::Assert(gseq::vm_anc(*a)))
            &&& c1.tasks == c0.tasks
            &&& subset::same_but_code(&c0.prog, &c1.prog)
            &&& c1.prog.literals@ == c0.prog.literals@
            &&& c1.adv == c0.adv
            &&& c1.depth == c0.depth && c1.exits == c0.exits && c1.guard == c0.guard
        },
        _ => true,
    }
}

/// Node `id` is an `Alternation`, a group or a `Concat` that
/// [`Compiler::enter`] compiles meeting no error but for want of memory:
/// an alternation of two or more with no `(*THEN)` and room for its
/// `Split`, a group below the deepest nesting with no recursion guard,
/// a non-capturing group made optional with room for its `Split`
/// ([`opt_rep_ok`]), or `^` or `$` with room for its `Assert`.
pub(crate) open spec fn gnode_ready<U: CodeUnit>(c: Compiler<'_, U>, id: NodeId) -> bool {
    &&& id.spec_index() < c.ir.nodes@.len()
    &&& match &c.ir.nodes@[id.spec_index() as int].kind {
        NodeKind::Alternation(alts) => alts@.len() >= 2 && c.adv.then_alt@.len() == 0 && c.prog.insts@.len() + 2 < subset::CODE_MAX,
        NodeKind::Group(_) => c.depth < u32::MAX && c.guard is None,
        NodeKind::Capture { group, .. } => {
            &&& c.depth < u32::MAX && c.guard is None
            &&& 1 <= *group <= c.prog.captures && (*group as int) < c.adv.starts@.len()
            &&& c.prog.regs < u32::MAX && c.prog.insts@.len() + 2 < subset::CODE_MAX
        },
        NodeKind::Concat(items) => items@.len() >= 2,
        NodeKind::Repeat(r) => opt_rep_ok(c, *r),
        NodeKind::Assertion(a) => (a is Circ || a is Dollar) && c.prog.insts@.len() + 2 < subset::CODE_MAX,
        _ => false,
    }
}

/// An `AltNext` task of alternation `node` after alternative `index`,
/// whose `Split` is at `split`, that meets no error but for want of
/// memory: another alternative follows, the `Split` is there, there is
/// room for a `Jump` and a `Split`, and no `(*THEN)`.
pub(crate) open spec fn alt_ready<U: CodeUnit>(c: Compiler<'_, U>, node: NodeId, index: usize, split: u32) -> bool {
    &&& node.spec_index() < c.ir.nodes@.len()
    &&& c.ir.nodes@[node.spec_index() as int].kind matches NodeKind::Alternation(alts) && index + 1 < alts@.len()
    &&& split < c.prog.insts@.len() && c.prog.insts@[split as int] is Split
    &&& c.prog.insts@.len() + 3 < subset::CODE_MAX
    &&& c.adv.then_alt@.len() == 0
}

/// What an `AltNext` task did ([`alt_ready`]): the alternative's exit
/// `Jump`, still to patch; the `Split` before it patched to what follows;
/// the next alternative's `Split` but before the last; and the tasks of
/// the next alternative and of what follows it.
pub(crate) open spec fn alt_nexted<U: CodeUnit>(
    c0: Compiler<'_, U>,
    c1: Compiler<'_, U>,
    node: NodeId,
    index: usize,
    split: u32,
    base: usize,
) -> bool {
    let alts = alts(c0.ir, node);
    let pc = c0.prog.insts@.len() as int;
    let last = index + 2 == alts.len();
    let patched = c0.prog.insts@.push(Inst::Jump(0)).update(
        split as int,
        Inst::Split { first: c0.prog.insts@[split as int]->Split_first, second: (pc + 1) as u32 },
    );
    &&& c1.exits@ == c0.exits@.push(pc as u32)
    &&& c1.prog.insts@ == if last {
        patched
    } else {
        patched.push(Inst::Split { first: (pc + 2) as u32, second: 0 })
    }
    &&& c1.tasks@ == (if last {
        c0.tasks@.push(Task::AltEnd { base, then: false })
    } else {
        c0.tasks@.push(Task::AltNext { node, index: (index + 1) as usize, split: (pc + 1) as u32, base })
    }).push(Task::Node(alts[index + 1]))
    &&& subset::same_but_code(&c0.prog, &c1.prog)
    &&& c1.prog.literals@ == c0.prog.literals@
    &&& c1.adv == c0.adv
    &&& c1.depth == c0.depth && c1.guard == c0.guard
}

/// [`alt_ready`] after the alternative's exit `Jump` (`Compiler::alt_queue`).
pub(crate) open spec fn alt_queue_ready<U: CodeUnit>(c: Compiler<'_, U>, node: NodeId, index: usize) -> bool {
    &&& node.spec_index() < c.ir.nodes@.len()
    &&& c.ir.nodes@[node.spec_index() as int].kind matches NodeKind::Alternation(alts) && index + 1 < alts@.len()
    &&& c.prog.insts@.len() + 2 < subset::CODE_MAX
    &&& c.adv.then_alt@.len() == 0
}

/// What `Compiler::alt_queue` did ([`alt_queue_ready`]): [`alt_nexted`]
/// from the alternative's exit `Jump` on.
pub(crate) open spec fn alt_queued<U: CodeUnit>(c0: Compiler<'_, U>, c1: Compiler<'_, U>, node: NodeId, index: usize, base: usize) -> bool {
    let alts = alts(c0.ir, node);
    let pc = c0.prog.insts@.len() as int;
    let last = index + 2 == alts.len();
    &&& c1.exits == c0.exits
    &&& c1.prog.insts@ == if last {
        c0.prog.insts@
    } else {
        c0.prog.insts@.push(Inst::Split { first: (pc + 1) as u32, second: 0 })
    }
    &&& c1.tasks@ == (if last {
        c0.tasks@.push(Task::AltEnd { base, then: false })
    } else {
        c0.tasks@.push(Task::AltNext { node, index: (index + 1) as usize, split: pc as u32, base })
    }).push(Task::Node(alts[index + 1]))
    &&& subset::same_but_code(&c0.prog, &c1.prog)
    &&& c1.prog.literals@ == c0.prog.literals@
    &&& c1.adv == c0.adv
    &&& c1.depth == c0.depth && c1.guard == c0.guard
}

/// An `AltEnd` task whose exits from `base` on meet no error: each a
/// `Jump`, and room for none more.
pub(crate) open spec fn end_ready<U: CodeUnit>(c: Compiler<'_, U>, base: usize) -> bool {
    &&& base <= c.exits@.len()
    &&& forall|j: int| base <= j < c.exits@.len() ==> (#[trigger] c.exits@[j]) < c.prog.insts@.len() && c.prog.insts@[c.exits@[j] as int] is Jump
    &&& c.prog.insts@.len() + 2 < subset::CODE_MAX
}

/// What an `AltEnd` task did: each exit from `base` on a `Jump` here,
/// and those exits done.
pub(crate) open spec fn alt_ended<U: CodeUnit>(c0: Compiler<'_, U>, c1: Compiler<'_, U>, base: usize) -> bool {
    let pc = c0.prog.insts@.len() as int;
    let ex = c0.exits@.subrange(base as int, c0.exits@.len() as int);
    &&& c1.exits@ == c0.exits@.subrange(0, base as int)
    &&& c1.prog.insts@.len() == c0.prog.insts@.len()
    &&& forall|k: int| 0 <= k < pc ==> #[trigger] c1.prog.insts@[k] == if ex.contains(k as u32) {
        Inst::Jump(pc as u32)
    } else {
        c0.prog.insts@[k]
    }
    &&& subset::same_but_code(&c0.prog, &c1.prog)
    &&& c1.prog.literals@ == c0.prog.literals@
    &&& c1.tasks == c0.tasks
    &&& c1.adv == c0.adv
    &&& c1.depth == c0.depth && c1.guard == c0.guard
}

/// A `CaptureEnd` task that meets no error but for want of memory: no
/// group is called, so it emits no `GroupEnd`, and there is room for its
/// `Capture`.
pub(crate) open spec fn cend_ready<U: CodeUnit>(c: Compiler<'_, U>) -> bool {
    &&& none_called(&c.adv)
    &&& c.prog.insts@.len() + 2 < subset::CODE_MAX
}

/// What a `CaptureEnd` task of group `group`, its start in `reg`, did
/// ([`cend_ready`]): the group's `Capture`, its entry gone from the list
/// of open groups.
pub(crate) open spec fn cended<U: CodeUnit>(c0: Compiler<'_, U>, c1: Compiler<'_, U>, group: u32, reg: u32) -> bool {
    &&& c1.prog.insts@ == c0.prog.insts@.push(Inst::Capture { group, reg })
    &&& subset::same_but_code(&c0.prog, &c1.prog)
    &&& c1.prog.literals@ == c0.prog.literals@
    &&& c1.tasks == c0.tasks
    &&& gseq::adv_kept(&c0.adv, &c1.adv)
    &&& c1.depth == c0.depth && c1.exits == c0.exits && c1.guard == c0.guard
}

/// What a `LiteralRun` task of a sequence did: its characters became one
/// `Literal`, the literal table's next entry.
pub(crate) open spec fn ran_literal<U: CodeUnit>(
    c0: Compiler<'_, U>,
    c1: Compiler<'_, U>,
    node: NodeId,
    start: usize,
    end: usize,
) -> bool {
    subset::lit_task(c0.ir, node, start, end) ==> {
        let l = c0.prog.literals@.len() as int;
        &&& c1.tasks == c0.tasks
        &&& c1.prog.insts@ == c0.prog.insts@.push(Inst::Literal(l as u32))
        &&& c1.prog.literals@ == c0.prog.literals@.push(c1.prog.literals@[l])
        &&& subset::unit_values(c1.prog.literals@[l]@) == subset::task_chars(c0.ir, node, start, end)
        &&& subset::same_but_code(&c0.prog, &c1.prog)
        &&& c1.adv == c0.adv
        &&& c1.depth == c0.depth && c1.exits == c0.exits && c1.guard == c0.guard
    }
}

/// No `Recurse` calls a group: [`adv::finish`] adds nothing.
pub(crate) open spec fn none_called(s: &adv::State) -> bool {
    &&& s.calls@.len() == 0
    &&& forall|g: int| 0 <= g < s.called@.len() ==> !#[trigger] s.called@[g]
}

/// A compiler about to [`run`](Compiler::run) on a sequence of items it
/// makes [`subset::seq_prog`] of ([`seq_ir`]), with nothing emitted yet.
pub(crate) open spec fn run_start<U: CodeUnit>(c: Compiler<'_, U>) -> bool {
    &&& seq_ir::<U>(c.ir)
    &&& !c.prog.utf
    &&& c.prog.tables@ == crate::tables::default_block()
    &&& c.prog.insts@.len() == 0
    &&& c.prog.literals@.len() == 0
    &&& c.prog.classes@.len() == 0
    &&& c.tasks@.len() == 0
    &&& none_called(&c.adv)
}

/// Where [`run`](Compiler::run) is on a sequence of items that `c0`
/// started on, with the pieces before item `i` compiled: what is left of
/// the code, the literal table and the class table is the pieces' from
/// `i` on, and the root waits, or the tasks of the pieces from `i` on do,
/// or nothing does.
pub(crate) open spec fn run_state<U: CodeUnit>(c0: Compiler<'_, U>, c: Compiler<'_, U>, i: int) -> bool {
    let ts = cg_pcre2_syntax::subset::ir_rseq_toks(c0.ir);
    let root = c0.ir.root;
    &&& subset::same_but_tables(&c0.prog, &c.prog)
    &&& c.adv == c0.adv
    &&& c.depth == c0.depth && c.exits == c0.exits
    &&& 0 <= i <= ts.len()
    &&& c.prog.insts@ + subset::seq_code(ts, i, c.prog.literals@.len() as int, c.prog.classes@.len() as int)
        == subset::seq_code(ts, 0, 0, 0)
    &&& subset::lit_values(&c.prog) + subset::seq_lits(ts, i) == subset::seq_lits(ts, 0)
    &&& subset::class_values(&c.prog) + subset::seq_classes(ts, i) == subset::seq_classes(ts, 0)
    &&& subset::plain_classes(&c.prog)
    &&& {
        ||| (i == 0 && c.tasks@ == seq![Task::Node(root)])
        ||| (c0.ir.nodes@[root.spec_index() as int].kind matches NodeKind::Concat(items) && c.tasks@ == seg_stack(
            root,
            items@,
            ts,
            i,
        ))
        ||| (!(c0.ir.nodes@[root.spec_index() as int].kind is Concat) && i == ts.len() && c.tasks@.len() == 0)
    }
}

/// A sequence's items are items ([`subset::all_items`]).
pub(crate) proof fn lemma_seq_items(ir: &Ir)
    requires
        cg_pcre2_syntax::subset::ir_is_pseq(ir),
    ensures
        subset::all_pieces(cg_pcre2_syntax::subset::ir_rseq_toks(ir)),
{
    let ts = cg_pcre2_syntax::subset::ir_rseq_toks(ir);
    assert forall|k: int| 0 <= k < ts.len() implies subset::tok_piece(#[trigger] ts[k]) by {
        if let NodeKind::Concat(items) = &ir.nodes@[ir.root.spec_index() as int].kind {
            lemma_pitem_piece(ir, items@[k].spec_index() as int);
        } else {
            lemma_pitem_piece(ir, ir.root.spec_index() as int);
        }
    }
}

/// A piece of a sequence has a piece's token.
pub(crate) proof fn lemma_pitem_piece(ir: &Ir, k: int)
    requires
        cg_pcre2_syntax::subset::ir_pitem(ir, k),
    ensures
        subset::tok_piece(cg_pcre2_syntax::subset::node_tok(ir, k)),
        !(ir.nodes@[k].kind is Recurse),
{
}

/// The code, literal table and class table of a [`run_state`] are no
/// longer than the sequence.
pub(crate) proof fn lemma_run_bounds<U: CodeUnit>(c0: Compiler<'_, U>, c: Compiler<'_, U>, i: int)
    requires
        run_start(c0),
        run_state(c0, c, i),
    ensures
        c.prog.insts@.len() + 2 < subset::CODE_MAX,
        c.prog.literals@.len() < subset::SEQ_MAX,
        c.prog.classes@.len() < subset::SEQ_MAX,
        subset::all_pieces(cg_pcre2_syntax::subset::ir_rseq_toks(c0.ir)),
{
    let ts = cg_pcre2_syntax::subset::ir_rseq_toks(c0.ir);
    lemma_seq_items(c0.ir);
    subset::lemma_pseq_code(ts, 0, 0, 0);
    assert((c.prog.insts@ + subset::seq_code(ts, i, c.prog.literals@.len() as int, c.prog.classes@.len() as int)).len()
        >= c.prog.insts@.len());
    assert((subset::lit_values(&c.prog) + subset::seq_lits(ts, i)).len() >= c.prog.literals@.len());
    assert((subset::class_values(&c.prog) + subset::seq_classes(ts, i)).len() >= c.prog.classes@.len());
}

/// The task [`run`](Compiler::run) pops on a sequence of items is one
/// whose errors are only for want of memory: the root, an item, or a run
/// of literal characters.
pub(crate) proof fn lemma_run_task_pre<U: CodeUnit>(c0: Compiler<'_, U>, top: Compiler<'_, U>, mid: Compiler<'_, U>, task: Task, i: int)
    requires
        run_start(c0),
        run_state(c0, top, i),
        top.tasks@ == mid.tasks@.push(task),
        mid.prog == top.prog,
        mid.ir == c0.ir,
    ensures
        mid.prog.insts@.len() + 2 < subset::CODE_MAX,
        mid.prog.literals@.len() < subset::SEQ_MAX,
        item_ok(mid),
        task matches Task::Node(id) ==> run_node(mid.ir, id),
        task matches Task::LiteralRun { node, start, end } ==> subset::lit_task(mid.ir, node, start, end),
{
    let ts = cg_pcre2_syntax::subset::ir_rseq_toks(c0.ir);
    let root = c0.ir.root;
    lemma_run_bounds(c0, top, i);
    assert(top.tasks@.last() == task);
    if i == 0 && top.tasks@ == seq![Task::Node(root)] {
        assert(task == Task::Node(root));
    } else if let NodeKind::Concat(items) = &c0.ir.nodes@[root.spec_index() as int].kind {
        assert(top.tasks@ == seg_stack(root, items@, ts, i));
        assert(0 <= i < ts.len());
        assert(task == seg_task(root, items@, ts, i));
        assert(ts == ntoks(c0.ir, items@));
        subset::lemma_seg_next(ts, i);
        if subset::long_at(ts, i) {
            assert forall|k: int| i <= k < subset::seg_next(ts, i) implies (#[trigger] items@[k]).spec_index() < c0.ir.nodes@.len()
                && cg_pcre2_syntax::subset::ir_ascii(&c0.ir.nodes@[items@[k].spec_index() as int].kind)
                && cg_pcre2_syntax::subset::cased_lit(&c0.ir.nodes@[items@[k].spec_index() as int]) by {
                assert(subset::lit_at(ts, k));
                assert(items@[k].spec_index() < c0.ir.nodes@.len());
                assert(cg_pcre2_syntax::subset::ir_item(&c0.ir.nodes@[items@[k].spec_index() as int].kind));
            }
        } else {
            assert(items@[i].spec_index() < c0.ir.nodes@.len());
        }
    }
}

/// One task of [`run`](Compiler::run) on a sequence of items keeps
/// [`run_state`]: `top` is the compiler before it pops `task`, at item
/// `i`, `mid` after the pop, and `c` after the task, at the item this
/// returns.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_step<U: CodeUnit>(
    c0: Compiler<'_, U>,
    top: Compiler<'_, U>,
    mid: Compiler<'_, U>,
    c: Compiler<'_, U>,
    task: Task,
    i: int,
) -> (j: int)
    requires
        run_start(c0),
        run_state(c0, top, i),
        top.tasks@ == mid.tasks@.push(task),
        mid.prog == top.prog,
        mid.adv == top.adv,
        mid.depth == top.depth && mid.exits == top.exits,
        mid.ir == c0.ir,
        task matches Task::Node(id) ==> entered_run(mid, c, id),
        task matches Task::LiteralRun { node, start, end } ==> ran_literal(mid, c, node, start, end),
    ensures
        run_state(c0, c, j),
{
    // The tokens are read through `ts` alone.
    hide(cg_pcre2_syntax::subset::item_tok);
    hide(cg_pcre2_syntax::subset::cased_lit);
    let ts = cg_pcre2_syntax::subset::ir_rseq_toks(c0.ir);
    let root = c0.ir.root;
    let r = root.spec_index() as int;
    let l = top.prog.literals@.len() as int;
    let nc = top.prog.classes@.len() as int;
    lemma_run_task_pre(c0, top, mid, task, i);
    assert(top.tasks@.last() == task);
    if i == 0 && top.tasks@ == seq![Task::Node(root)] {
        assert(task == Task::Node(root));
        assert(mid.tasks@.len() == 0);
        assert(top.prog.insts@.len() == 0 && l == 0 && nc == 0) by {
            assert((top.prog.insts@ + subset::seq_code(ts, 0, l, nc)).len() == subset::seq_code(ts, 0, 0, 0).len());
            assert((subset::lit_values(&top.prog) + subset::seq_lits(ts, 0)).len() == subset::seq_lits(ts, 0).len());
            assert((subset::class_values(&top.prog) + subset::seq_classes(ts, 0)).len() == subset::seq_classes(ts, 0).len());
        }
        match &c0.ir.nodes@[r].kind {
            NodeKind::Empty => {
                assert(ts.len() == 0);
                assert(c.prog.insts@ =~= Seq::<Inst>::empty());
                assert(subset::lit_values(&c.prog) =~= Seq::<Seq<u32>>::empty());
                assert(subset::class_values(&c.prog) =~= Seq::<ISet<u32>>::empty());
                assert(subset::seq_code(ts, 0, 0, 0) =~= Seq::<Inst>::empty());
                assert(subset::seq_lits(ts, 0) =~= Seq::<Seq<u32>>::empty());
                assert(subset::seq_classes(ts, 0) =~= Seq::<ISet<u32>>::empty());
                0
            },
            NodeKind::Concat(items) => {
                assert(c.tasks@ =~= seg_stack(root, items@, ts, 0));
                assert(c.prog.insts@ =~= top.prog.insts@);
                assert(subset::lit_values(&c.prog) =~= subset::lit_values(&top.prog));
                assert(subset::class_values(&c.prog) =~= subset::class_values(&top.prog));
                0
            },
            _ => {
                let t0 = cg_pcre2_syntax::subset::node_tok(c0.ir, r);
                cg_pcre2_syntax::subset::lemma_seq_no_dig(c0.ir, r);
                assert(ts =~= seq![t0]);
                subset::lemma_run_len(ts, 0);
                assert(!subset::long_at(ts, 0));
                let d = subset::tok_classes(ts[0]).len() as int;
                assert(subset::seq_code(ts, 1, 0, d) =~= Seq::<Inst>::empty());
                assert(subset::seq_lits(ts, 1) =~= Seq::<Seq<u32>>::empty());
                assert(subset::seq_classes(ts, 1) =~= Seq::<ISet<u32>>::empty());
                assert(subset::seq_code(ts, 0, 0, 0) =~= subset::tok_code(t0, 0));
                assert(subset::seq_lits(ts, 0) =~= Seq::<Seq<u32>>::empty());
                assert(subset::seq_classes(ts, 0) =~= subset::tok_classes(t0));
                assert(c.prog.insts@ =~= subset::tok_code(t0, 0));
                assert(subset::lit_values(&c.prog) =~= Seq::<Seq<u32>>::empty());
                assert(subset::class_values(&top.prog) =~= Seq::<ISet<u32>>::empty());
                assert(subset::class_values(&c.prog) =~= subset::tok_classes(t0));
                assert(c.prog.classes@.len() == d) by {
                    assert(subset::class_values(&c.prog).len() == c.prog.classes@.len());
                }
                assert(c.tasks@.len() == 0);
                assert(c.prog.insts@ + subset::seq_code(ts, 1, 0, d) =~= subset::seq_code(ts, 0, 0, 0));
                assert(subset::class_values(&c.prog) + subset::seq_classes(ts, 1) =~= subset::seq_classes(ts, 0));
                1
            },
        }
    } else if let NodeKind::Concat(items) = &c0.ir.nodes@[r].kind {
        assert(top.tasks@ == seg_stack(root, items@, ts, i));
        assert(0 <= i < ts.len());
        let n = subset::seg_next(ts, i);
        let below = seg_stack(root, items@, ts, n);
        assert(top.tasks@ == below.push(seg_task(root, items@, ts, i)));
        assert(task == seg_task(root, items@, ts, i));
        assert(mid.tasks@ =~= top.tasks@.drop_last());
        assert(below.push(seg_task(root, items@, ts, i)).drop_last() =~= below);
        assert(mid.tasks@ == below);
        assert(ts == ntoks(c0.ir, items@));
        subset::lemma_seg_next(ts, i);
        if subset::long_at(ts, i) {
            assert(subset::task_chars(mid.ir, root, i as usize, n as usize) == subset::kind_chars(ts, i, n));
            assert(subset::seq_code(ts, i, l, nc) == seq![Inst::Literal(l as u32)] + subset::seq_code(ts, n, l + 1, nc));
            assert(subset::seq_lits(ts, i) == seq![subset::kind_chars(ts, i, n)] + subset::seq_lits(ts, n));
            assert(subset::seq_classes(ts, i) == subset::seq_classes(ts, n));
            assert(c.prog.classes@ == top.prog.classes@);
            assert(c.prog.insts@ + subset::seq_code(ts, n, l + 1, nc) =~= top.prog.insts@ + subset::seq_code(ts, i, l, nc));
            assert(subset::lit_values(&c.prog) =~= subset::lit_values(&top.prog).push(subset::kind_chars(ts, i, n)));
            assert(subset::lit_values(&c.prog) + subset::seq_lits(ts, n) =~= subset::lit_values(&top.prog) + subset::seq_lits(ts, i));
            assert(subset::class_values(&c.prog) =~= subset::class_values(&top.prog));
        } else {
            assert(items@[i].spec_index() < c0.ir.nodes@.len());
            assert(cg_pcre2_syntax::subset::ir_pitem(c0.ir, items@[i].spec_index() as int));
            assert(cg_pcre2_syntax::subset::node_tok(c0.ir, items@[i].spec_index() as int) == ts[i]);
            cg_pcre2_syntax::subset::lemma_seq_no_dig(c0.ir, items@[i].spec_index() as int);
            let d = subset::tok_classes(ts[i]).len() as int;
            assert(subset::seq_code(ts, i, l, nc) == subset::tok_code(ts[i], nc) + subset::seq_code(ts, n, l, nc + d));
            assert(subset::seq_lits(ts, i) == subset::seq_lits(ts, n));
            assert(subset::seq_classes(ts, i) == subset::tok_classes(ts[i]) + subset::seq_classes(ts, n));
            assert(c.prog.classes@.len() == nc + d) by {
                assert(subset::class_values(&c.prog).len() == c.prog.classes@.len());
                assert(subset::class_values(&top.prog).len() == top.prog.classes@.len());
            }
            assert(c.prog.insts@ + subset::seq_code(ts, n, l, nc + d) =~= top.prog.insts@ + subset::seq_code(ts, i, l, nc));
            assert(subset::lit_values(&c.prog) =~= subset::lit_values(&top.prog));
            assert(subset::class_values(&c.prog) + subset::seq_classes(ts, n) =~= subset::class_values(&top.prog)
                + subset::seq_classes(ts, i));
        }
        n
    } else {
        // Not the root's task, and no other task waits.
        assert(false);
        0
    }
}

/// A [`run_state`] with no task left has compiled every piece.
pub(crate) proof fn lemma_run_done<U: CodeUnit>(c0: Compiler<'_, U>, c: Compiler<'_, U>, i: int)
    requires
        run_start(c0),
        run_state(c0, c, i),
        c.tasks@.len() == 0,
    ensures
        c.prog.insts@ == subset::seq_code(cg_pcre2_syntax::subset::ir_rseq_toks(c0.ir), 0, 0, 0),
        subset::lit_values(&c.prog) == subset::seq_lits(cg_pcre2_syntax::subset::ir_rseq_toks(c0.ir), 0),
        subset::class_values(&c.prog) == subset::seq_classes(cg_pcre2_syntax::subset::ir_rseq_toks(c0.ir), 0),
{
    let ts = cg_pcre2_syntax::subset::ir_rseq_toks(c0.ir);
    let l = c.prog.literals@.len() as int;
    let nc = c.prog.classes@.len() as int;
    assert(i == ts.len());
    assert(subset::seq_code(ts, i, l, nc) =~= Seq::<Inst>::empty());
    assert(subset::seq_lits(ts, i) =~= Seq::<Seq<u32>>::empty());
    assert(subset::seq_classes(ts, i) =~= Seq::<ISet<u32>>::empty());
    assert(c.prog.insts@ + subset::seq_code(ts, i, l, nc) =~= c.prog.insts@);
    assert(subset::lit_values(&c.prog) + subset::seq_lits(ts, i) =~= subset::lit_values(&c.prog));
    assert(subset::class_values(&c.prog) + subset::seq_classes(ts, i) =~= subset::class_values(&c.prog));
}

/// [`Compiler::concat`]'s scan from the end, at an item `s` that is no
/// literal: its `Node` on the pieces' tasks from `s + 1` on is the
/// pieces' tasks from `s` on.
pub(crate) proof fn lemma_seg_push_one(node: NodeId, items: Seq<NodeId>, ts: Seq<Tok>, s: int)
    requires
        0 <= s < ts.len(),
        !subset::lit_at(ts, s),
    ensures
        seg_stack(node, items, ts, s) == seg_stack(node, items, ts, s + 1).push(Task::Node(items[s])),
        seg_start(ts, s),
{
    assert(subset::run_len(ts, s) == 0);
}

/// [`Compiler::concat`]'s scan from the end, at a run of literal
/// characters from `s` to `e` with none before it: its task (a
/// `LiteralRun` for two or more, else the one item's `Node`) on the
/// pieces' tasks from `e` on is the pieces' tasks from `s` on.
pub(crate) proof fn lemma_seg_push_run(node: NodeId, items: Seq<NodeId>, ts: Seq<Tok>, s: int, e: int)
    requires
        0 <= s < e <= ts.len(),
        seg_start(ts, e),
        s == 0 || !subset::lit_at(ts, s - 1),
        forall|k: int| s <= k < e ==> subset::lit_at(ts, k),
    ensures
        seg_stack(node, items, ts, s) == seg_stack(node, items, ts, e).push(
            if e - s >= 2 { Task::LiteralRun { node, start: s as usize, end: e as usize } } else { Task::Node(items[s]) },
        ),
        seg_start(ts, s),
{
    assert(subset::lit_at(ts, e - 1));
    subset::lemma_run_len_exact(ts, s, e);
}

/// The class table after [`Compiler::enter`] compiles an item of kind
/// `kind`: `p0` before [`Compiler::one_item`], `p1` after it, `p2` after
/// the instruction's `emit`. A class adds its bitmap, which holds the
/// class's characters; any other item adds nothing.
/// The code [`Compiler::repeat_one`] emits for a repeated item of a
/// sequence, `RepeatOne` and the item's instruction, is its token's
/// [`subset::tok_code`] (on its own, which keeps `repeat_one`'s context
/// small).
pub(crate) proof fn lemma_rep_code(i0: Seq<Inst>, i2: Seq<Inst>, b: Tok, item: Inst, r: Repeat, nc: int)
    requires
        i2 == i0.push(
            Inst::RepeatOne {
                min: r.min,
                max: match r.max {
                    Some(m) => m,
                    None => u32::MAX,
                },
                mode: subset::rep_mode(r.greed),
            },
        ).push(item),
        item == subset::item_inst(b, nc),
    ensures
        i2 =~= i0 + subset::tok_code(Tok::Rep(Box::new(b), r.min, r.max, r.greed), nc),
{
}

pub(crate) proof fn lemma_item_classes<U>(p0: Program<U>, p1: Program<U>, p2: Program<U>, n: Node)
    requires
        cg_pcre2_syntax::subset::ir_item(&n.kind),
        !(n.kind is Class) ==> p1 == p0,
        n.kind matches NodeKind::Class(set) ==> {
            &&& p1.classes@.len() == p0.classes@.len() + 1
            &&& p1.classes@.drop_last() == p0.classes@
            &&& subset::low_class(p1.classes@.last(), &*set)
            &&& p1.classes@.last().in_place == subset::in_place_of(subset::cls_view(n, &*set))
            &&& p1.classes@.last().class_op == (p1.classes@.last().in_place == InPlace::Never && !cg_pcre2_syntax::subset::ir_not(&n))
            &&& subset::same_but_tables(&p0, &p1)
            &&& p1.literals@ == p0.literals@
        },
        subset::same_but_code(&p1, &p2),
        p2.literals@ == p1.literals@,
    ensures
        subset::same_but_tables(&p0, &p2),
        p2.literals@ == p0.literals@,
        subset::class_values(&p2) == subset::class_values(&p0) + subset::tok_classes(cg_pcre2_syntax::subset::ntok(n)),
        !cg_pcre2_syntax::subset::ir_dig(&n) && !cg_pcre2_syntax::subset::ir_not(&n) ==> cg_pcre2_syntax::subset::ntok(n)
            == cg_pcre2_syntax::subset::item_tok(n),
        subset::plain_classes(&p0) ==> subset::plain_classes(&p2),
{
    let kind = n.kind;
    cg_pcre2_syntax::subset::lemma_ir_dig(&n);
    cg_pcre2_syntax::subset::lemma_ir_not(&n);
    cg_pcre2_syntax::subset::lemma_ntok(n);
    if let NodeKind::Class(set) = kind {
        if cg_pcre2_syntax::subset::ir_dig(&n) {
            subset::lemma_dig_in_place();
            subset::lemma_dig_class_view(p1.classes@.last(), &*set);
            subset::lemma_cview_dig();
        } else {
            subset::lemma_low_class_view(p1.classes@.last(), &*set, cg_pcre2_syntax::subset::ir_not(&n));
            if cg_pcre2_syntax::subset::ir_not(&n) {
                subset::lemma_cview_not(&n);
            } else {
                subset::lemma_cview_low(&*set);
            }
        }
        assert(p2.classes@ =~= p0.classes@.push(p1.classes@.last()));
        assert(subset::class_values(&p2) =~= subset::class_values(&p0) + subset::tok_classes(cg_pcre2_syntax::subset::ntok(n)));
        assert forall|j: int| 0 <= j < p2.classes@.len() && subset::plain_classes(&p0) implies subset::plain_class(
            #[trigger] p2.classes@[j],
        ) by {
            if j < p0.classes@.len() {
                assert(p2.classes@[j] == p0.classes@[j]);
            }
        }
    } else {
        assert(subset::class_values(&p2) =~= subset::class_values(&p0) + subset::tok_classes(cg_pcre2_syntax::subset::ntok(n)));
    }
}

impl<'a, U: CodeUnit> Compiler<'a, U> {
    /// [`ops_inv_of`] of this compiler's program, tasks and open groups,
    /// [`patches_ok`] of the positions it will patch, and [`kinds_ok`] of
    /// its registers, [`prov::items_from`] of its items, and
    /// [`tasks_reached`] of its tasks, the IR's newline convention as
    /// its program's, and the IR's class sets normalized
    /// (`cg_pcre2_syntax::ir::sets_wf`, #2335): the invariant but
    /// [`looks_ok`].
    pub(crate) open spec fn ops_core(&self) -> bool {
        &&& ops_inv_of(&self.prog, self.tasks@, &self.adv)
        &&& patches_ok(self.prog.insts@, self.tasks@, self.exits@, self.adv.exits@)
        &&& kinds_ok(self.prog.insts@, self.tasks@, self.adv.open@, self.kinds@, self.prog.regs)
        &&& prov::items_from(self.ir, self.prog.classes@, self.prog.literals@, self.prog.sets@, self.prog.insts@, self.prov@)
        &&& tasks_reached(self.ir, self.tasks@)
        &&& self.prog.newline as u32 == self.ir.newline
        &&& cg_pcre2_syntax::ir::sets_wf(self.ir.nodes@)
    }

    /// The invariant but [`opens_ok`]: [`ops_core`](Self::ops_core), and
    /// [`looks_ok`], [`balance_ok`], [`caps_ok`] and [`frames_ok`] of its
    /// program and tasks. It holds where an open group and its waiting
    /// task are added or removed one after the other.
    pub(crate) open spec fn ops_inv_but_opens(&self) -> bool {
        &&& self.ops_core()
        &&& looks_ok(self.prog.insts@, self.tasks@)
        &&& balance_ok(self.prog.insts@, self.tasks@)
        &&& caps_ok(self.prog.insts@, self.tasks@)
        &&& frames_ok(self.prog.insts@, self.tasks@, self.exits@, self.adv.exits@, self.frames@)
        &&& nest_ok(self.prog.insts@, self.tasks@, self.frames@)
        &&& calls_ok(self.prog.insts@, self.tasks@, self.frames@, self.adv.starts@, self.adv.calls@)
    }

    /// The compiler's invariant: [`ops_inv_but_opens`](Self::ops_inv_but_opens),
    /// and [`opens_ok`] of its open groups and tasks.
    pub(crate) open spec fn ops_inv(&self) -> bool {
        &&& self.ops_inv_but_opens()
        &&& opens_ok(self.adv.open@, self.tasks@)
    }

    /// [`ops_inv_with`](Self::ops_inv_with) but [`opens_ok`].
    pub(crate) open spec fn ops_inv_with_but_opens(&self, current: Task) -> bool {
        &&& self.ops_core()
        &&& looks_ok(self.prog.insts@, self.tasks@.push(current))
        &&& balance_ok(self.prog.insts@, self.tasks@.push(current))
        &&& caps_ok(self.prog.insts@, self.tasks@.push(current))
        &&& frames_ok(self.prog.insts@, self.tasks@.push(current), self.exits@, self.adv.exits@, self.frames@)
        &&& nest_ok(self.prog.insts@, self.tasks@.push(current), self.frames@)
        &&& calls_ok(self.prog.insts@, self.tasks@.push(current), self.frames@, self.adv.starts@, self.adv.calls@)
    }

    /// The invariant while task `current` runs, which `run` has popped:
    /// it still counts as waiting for [`looks_ok`], [`balance_ok`],
    /// [`caps_ok`], [`frames_ok`] and [`opens_ok`].
    pub(crate) open spec fn ops_inv_with(&self, current: Task) -> bool {
        &&& self.ops_inv_with_but_opens(current)
        &&& opens_ok(self.adv.open@, self.tasks@.push(current))
    }

    fn new(ir: &'a Ir, settings: &Settings, Tracked(m): Tracked<&mut work::Meter>) -> (r: Result<Compiler<'a, U>, CompileError>)
        requires
            ir.wf(),
            cg_pcre2_syntax::ir::sets_wf(ir.nodes@),
        ensures
            final(m).n <= old(m).n + work::new_bound(ir),
            r matches Ok(c) ==> c.adv.calls@.len() == 0,
            r matches Ok(c) ==> c.adv.open@.len() == 0 && c.adv.exits@.len() == 0,
            r matches Ok(c) ==> (!ir.facts.has_then ==> c.adv.then_alt@.len() == 0),
            ir.captures <= MAX_CAPTURES && !ir.facts.has_then && 1 <= ir.newline <= 6 && ir.names.spec_entries().len() == 0
                && (forall|k: int| 0 <= k < ir.nodes@.len() ==> !(#[trigger] ir.nodes@[k].kind is Recurse)) ==> subset::heap_err(r),
            r matches Ok(c) ==> (settings.recursion_guard is None ==> c.guard is None),
            r matches Ok(c) ==> c.ir == ir && c.prog.captures == ir.captures
                && c.prog.compile_options == ir.options.compile && c.depth == 0
                && c.exits@.len() == 0 && c.tasks@.len() == 0 && c.ops_inv(),
            r is Ok ==> ir.captures <= MAX_CAPTURES,
            r matches Ok(c) ==> c.prog.insts@.len() == 0 && c.prog.literals@.len() == 0 && c.prog.classes@.len() == 0 && subset::bare(&c.prog)
                && subset::settings_from(&c.prog, ir),
            r matches Ok(c) ==> c.prog.tables@ == settings.tables@,
            r matches Ok(c) ==> ((forall|k: int| 0 <= k < ir.nodes@.len() ==> !(#[trigger] ir.nodes@[k].kind is Recurse))
                ==> none_called(&c.adv)),
            r matches Ok(c) ==> c.adv.starts@.len() == ir.captures + 1,
    {
        // More groups than upstream allows breaks the IR's own invariant:
        // the lowering refuses them (`ERROR_TOO_MANY_CAPTURES`), but
        // `Ir::wf` does not say so.
        if ir.captures > MAX_CAPTURES {
            return Err(internal());
        }
        // About one instruction per node; the vectors grow past that.
        let n = ir.nodes.len();
        let mut insts = Vec::new();
        if insts.try_reserve(n.saturating_add(1)).is_err() {
            return Err(heap_failed());
        }
        let mut tasks = Vec::new();
        if tasks.try_reserve(if n < 64 { n } else { 64 }).is_err() {
            return Err(heap_failed());
        }
        let mut prog = Program::new(insts, ir.captures);
        prog.utf = ir.options.compile & UTF != 0;
        prog.ucp = ir.options.compile & UCP != 0;
        prog.newline = match Newline::from_pcre2(ir.newline) {
            Some(n) => n,
            None => {
                return Err(CompileError {
                    code: codes::ERROR_INTERNAL_UNKNOWN_NEWLINE,
                    offset: 0,
                })
            },
        };
        prog.bsr = match ir.bsr {
            2 => Bsr::AnyCrLf,
            _ => Bsr::Unicode,
        };
        prog.compile_options = ir.options.compile;
        prog.extra_options = ir.options.extra;
        prog.tables = clone_tables(&settings.tables);
        let entries = ir.names.entries();
        let ghost p0 = prog;
        let mut k = 0;
        while k < entries.len()
            invariant
                subset::same_but_names(&p0, &prog),
                prog.names@.len() == k,
                k <= entries@.len(),
                entries@ == ir.names.spec_entries(),
                ir.captures <= MAX_CAPTURES,
                prog.captures == ir.captures,
                prog.compile_options == ir.options.compile,
                prog.insts@.len() == 0,
                prog.regs == 0,
                prog.classes@.len() == 0,
                prog.lists@.len() == 0,
                names_ok(&prog),
                m.n <= old(m).n + work::names_work(entries@, k as int),
            decreases entries@.len() - k,
        {
            proof {
                m.n = m.n + 1;
                work::lemma_names_work_mono(entries@, k + 1, entries@.len() as int);
            }
            let entry = &entries[k];
            let mut name = Vec::new();
            if vec_try_reserve_exact(&mut name, entry.name.len()).is_err() {
                return Err(heap_failed());
            }
            // Names are widened code units (design 4.9).
            let mut j = 0;
            while j < entry.name.len()
                invariant
                    subset::same_but_names(&p0, &prog),
                    prog.names@.len() == k,
                    k < entries@.len(),
                    entries@ == ir.names.spec_entries(),
                    ir.captures <= MAX_CAPTURES,
                    prog.captures == ir.captures,
                    prog.compile_options == ir.options.compile,
                    prog.insts@.len() == 0,
                    prog.regs == 0,
                    prog.classes@.len() == 0,
                    prog.lists@.len() == 0,
                    names_ok(&prog),
                    j <= entry.name@.len(),
                    name@.len() == j,
                    crate::budget::spec_capacity(&name) >= entry.name@.len(),
                    *entry == entries@[k as int],
                    m.n <= old(m).n + work::names_work(entries@, k as int) + 1 + j,
                    work::names_work(entries@, k + 1) <= work::names_work(entries@, entries@.len() as int),
                decreases entry.name@.len() - j,
            {
                proof {
                    m.n = m.n + 1;
                }
                match U::from_value(entry.name[j]) {
                    Some(u) => crate::budget::push_within(&mut name, u),
                    None => return Err(internal()),
                }
                j += 1;
            }
            // A name for a group outside 1..=captures breaks the IR's own
            // invariant.
            if entry.group == 0 || entry.group > ir.captures {
                return Err(internal());
            }
            try_push(
                &mut prog.names,
                vm::GroupName {
                    name,
                    group: entry.group,
                },
            )?;
            k += 1;
        }
        let (nullable, skip_name) = nullable(ir, Tracked(m))?;
        let adv = adv::State::new(ir, settings.ordered, Tracked(m))?;
        proof {
            lemma_opens_empty(adv.open@, tasks@);
            prov::lemma_items_empty(ir, prog.classes@, prog.literals@, prog.sets@);
            assert(prog.insts@ =~= Seq::<Inst>::empty());
            lemma_tasks_reached_empty(ir);
            assert(tasks@ =~= Seq::<Task>::empty());
            vm::verify::lemma_classes_sorted_empty(prog.classes@);
        }
        Ok(Compiler {
            ir,
            prog,
            tasks,
            exits: Vec::new(),
            nullable,
            depth: 0,
            // No guard is copied as `None`, which the direct emit's proof reads.
            guard: match &settings.recursion_guard {
                None => None,
                Some(_) => clone_guard(&settings.recursion_guard),
            },
            adv,
            behind: Vec::new(),
            skip_name,
            kinds: Ghost(Seq::empty()),
            frames: Ghost(Seq::empty()),
            prov: Ghost(Seq::empty()),
        })
    }

    /// Runs the work stack until it is empty, then the end of the
    /// pattern. It ends: every task leaves the stack lighter, or as heavy
    /// and lower in rank ([`sw`], [`sr`]).
    // A `loop`, not `while let`, so that the loop's `ensures` can say the
    // stack is empty after it.
    #[allow(clippy::while_let_loop)]
    fn run(&mut self, Tracked(m): Tracked<&mut work::Meter>, Tracked(cl): Tracked<&mut work::Meter>) -> (r: Result<
        (),
        CompileError,
    >)
        requires
            old(self).ir.wf(),
            old(self).ops_inv(),
        ensures
            // PW7: the rounds and what the tasks do are paid by the root's
            // share and what was waiting; one more for the round that
            // finds the stack empty, and one per close `(*ACCEPT)` emits,
            // counted on `cl`: instructions of the program, on success or
            // failure.
            final(m).n <= old(m).n + cpot(*old(self)) + work::tcost(old(self).ir, Task::Node(old(self).ir.root)) + 1 + (final(cl).n
                - old(cl).n),
            old(cl).n <= final(cl).n,
            closes_capped(old(cl).n, final(cl).n, old(self).prog.insts@.len()),
            final(cl).n - old(cl).n <= final(self).prog.insts@.len() - old(self).prog.insts@.len(),
            run_start(*old(self)) && old(self).guard is None && old(self).adv.open@.len() == 0 && old(self).adv.exits@.len() == 0
                ==> subset::heap_err(r),
            r is Ok && run_start(*old(self)) ==> final(self).depth == old(self).depth && final(self).exits == old(self).exits,
            r is Ok ==> final(self).ops_inv(),
            r is Ok ==> final(self).tasks@.len() == 0,
            r is Ok ==> final(self).adv.calls@.len() == 0,
            r is Ok ==> final(self).prog.insts@.len() > 0 && final(self).prog.insts@.last() == Inst::Match,
            r is Ok ==> forall|pc: int| 0 <= pc < final(self).prog.insts@.len() ==> targets_le(
                #[trigger] final(self).prog.insts@[pc],
                final(self).prog.insts@.len() - 1,
            ),
            r is Ok ==> forall|pc: int| 0 <= pc < final(self).prog.insts@.len() ==> (#[trigger] final(self).prog.insts@[pc] matches Inst::LookStart { end, .. } ==> pc < end),
            r is Ok ==> balanced(final(self).prog.insts@),
            r is Ok ==> final(self).prog.tables@ == old(self).prog.tables@,
            final(self).ir == old(self).ir,
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            r is Ok && run_start(*old(self)) ==> {
                let ts = cg_pcre2_syntax::subset::ir_rseq_toks(old(self).ir);
                &&& final(self).prog.insts@ == subset::seq_prog(ts)
                &&& subset::lit_values(&final(self).prog) == subset::seq_lits(ts, 0)
                &&& subset::class_values(&final(self).prog) == subset::seq_classes(ts, 0)
                &&& subset::plain_classes(&final(self).prog)
                &&& subset::same_but_tables(&old(self).prog, &final(self).prog)
            },
            gseq::grun_start(*old(self)) && old(self).adv.open@.len() == 0 && old(self).adv.exits@.len() == 0
                ==> subset::heap_err(r),
            r is Ok && gseq::grun_start(*old(self)) ==> {
                let es = gseq::ges(old(self).ir);
                &&& final(self).prog.insts@ == gseq::gprog(cg_pcre2_syntax::subset::ir_cgtoks(old(self).ir))
                &&& subset::lit_values(&final(self).prog) == gseq::glits(es, es.len() as int)
                &&& subset::class_values(&final(self).prog) == gseq::gcls(es, es.len() as int)
                &&& subset::plain_classes(&final(self).prog)
                &&& gseq::same_but_regs(&old(self).prog, &final(self).prog)
                &&& final(self).prog.regs == cg_pcre2_syntax::subset::ncap(cg_pcre2_syntax::subset::ir_cgtoks(old(self).ir))
                &&& final(self).depth == 0 && final(self).exits@.len() == 0
            },
            r is Ok && old(self).prog.insts@.len() == 0 && old(self).tasks@.len() == 0 && old(self).exits@.len() == 0
                && crate::linear::lead_only(old(self).ir) ==> lead::post(
                old(self).ir,
                final(self).prog.insts@,
                Seq::empty(),
                final(self).exits@,
            ),
    {
        let ghost c0 = *self;
        let ghost lead_init = self.prog.insts@.len() == 0 && self.tasks@.len() == 0 && self.exits@.len() == 0;
        let ghost ts = cg_pcre2_syntax::subset::ir_rseq_toks(c0.ir);
        let ghost running = run_start(c0);
        let ghost grunning = gseq::grun_start(c0);
        let ghost mut pos: int = 0;
        let ghost mut gpos: int = 0;
        let ghost mut gfl: Seq<(bool, int, int)> = seq![(true, 0int, 2int)];
        let ghost mut gh: int = 0;
        // PW7: what the run may count, `m.n` and the potential together.
        let ghost n0 = m.n;
        let ghost b = cpot(*self) + work::tcost(self.ir, Task::Node(self.ir.root));
        let ghost k0 = cl.n;
        self.check_guard()?;
        proof {
            prov::lemma_reached_root(self.ir);
        }
        self.push(Task::Node(self.ir.root))?;
        proof {
            if lead_init {
                assert(self.tasks@ =~= seq![Task::Node(self.ir.root)]);
                assert(self.prog.insts@ =~= Seq::<Inst>::empty());
                lead::lemma_state_start(self.ir, self.prog.insts@, self.tasks@, self.exits@);
            }
            if grunning {
                assert(self.tasks@ =~= seq![Task::Node(c0.ir.root)]);
                gseq::lemma_g_start(c0, *self);
            }
            if running {
                assert(self.tasks@ =~= seq![Task::Node(c0.ir.root)]);
                assert(self.prog.insts@ + subset::seq_code(ts, 0, 0, 0) =~= subset::seq_code(ts, 0, 0, 0));
                assert(subset::lit_values(&self.prog) + subset::seq_lits(ts, 0) =~= subset::seq_lits(ts, 0));
                assert(subset::class_values(&self.prog) + subset::seq_classes(ts, 0) =~= subset::seq_classes(ts, 0));
            }
        }
        loop
            invariant_except_break
                m.n + cpot(*self) <= n0 + b + (cl.n - k0),
            invariant
                k0 == old(cl).n,
                k0 <= cl.n,
                cl.n - k0 <= self.prog.insts@.len() - old(self).prog.insts@.len(),
                closes_capped(k0, cl.n, old(self).prog.insts@.len()),
                self.ir == old(self).ir,
                self.ir.wf(),
                self.prog.captures == old(self).prog.captures,
                self.prog.compile_options == old(self).prog.compile_options,
                self.prog.tables@ == old(self).prog.tables@,
                self.ops_inv(),
                c0 == *old(self),
                running == run_start(c0),
                ts == cg_pcre2_syntax::subset::ir_rseq_toks(c0.ir),
                running ==> run_state(c0, *self, pos),
                grunning == gseq::grun_start(c0),
                grunning ==> gseq::gstate(c0, *self, gpos, gfl, gh),
                lead_init == (c0.prog.insts@.len() == 0 && c0.tasks@.len() == 0 && c0.exits@.len() == 0),
                lead_init && crate::linear::lead_only(self.ir) ==> lead::lead_state(
                    self.ir,
                    self.prog.insts@,
                    self.tasks@,
                    self.exits@,
                ),
                n0 == old(m).n,
                b == cpot(*old(self)) + work::tcost(old(self).ir, Task::Node(old(self).ir.root)),
                m.n + cpot(*self) <= n0 + b + 1 + (cl.n - k0),
            ensures
                m.n + cpot(*self) <= n0 + b + 1 + (cl.n - k0),
                self.ir == old(self).ir,
                self.prog.captures == old(self).prog.captures,
                self.prog.compile_options == old(self).prog.compile_options,
                self.prog.tables@ == old(self).prog.tables@,
                self.ops_inv(),
                self.tasks@.len() == 0,
                running ==> run_state(c0, *self, pos),
                grunning ==> gseq::gstate(c0, *self, gpos, gfl, gh),
                lead_init && crate::linear::lead_only(self.ir) ==> lead::lead_state(
                    self.ir,
                    self.prog.insts@,
                    self.tasks@,
                    self.exits@,
                ),
            decreases sw(self.ir, self.tasks@), sr(self.ir, self.tasks@),
        {
            // PW7: the round, counted before the task it runs can fail.
            proof {
                m.n = m.n + 1;
            }
            let ghost tasks0 = self.tasks@;
            let ghost top = *self;
            let task = match self.tasks.pop() {
                Some(t) => t,
                None => break,
            };
            proof {
                lemma_push(self.ir, self.tasks@, task);
                work::lemma_phi_push(self.ir, self.tasks@, task);
                // The popped task still counts as waiting while it runs.
                assert(self.tasks@.push(task) =~= tasks0);
                lemma_tasks_reached_push(self.ir, self.tasks@, task);
            }
            let ghost mid = *self;
            proof {
                if running {
                    lemma_run_task_pre(c0, top, mid, task, pos);
                }
                if grunning {
                    gseq::lemma_g_pre(c0, top, mid, task, gpos, gfl, gh);
                }
            }
            self.task(task, Tracked(m), Tracked(cl))?;
            proof {
                if !(task is Node) {
                    lead::lemma_step_not_node(
                        self.ir,
                        mid.prog.insts@,
                        mid.tasks@,
                        mid.exits@,
                        task,
                        self.prog.insts@,
                        self.tasks@,
                        self.exits@,
                    );
                }
                if running {
                    pos = lemma_run_step(c0, top, mid, *self, task, pos);
                }
                if grunning {
                    let r = gseq::lemma_g_step(c0, top, mid, *self, task, gpos, gfl, gh);
                    gpos = r.0;
                    gfl = r.1;
                    gh = r.2;
                }
            }
        }
        proof {
            if running {
                lemma_run_done(c0, *self, pos);
                lemma_run_bounds(c0, *self, pos);
            }
            if grunning {
                gseq::lemma_g_done(c0, *self, gpos, gfl, gh);
                // No task is left, so no group is open.
                assert(self.adv.open@.len() == 0) by {
                    reveal(opens_ok);
                }
            }
        }
        let ghost before_finish = self.prog;
        let ghost exits_finish = self.exits@;
        proof {
            if lead_init && crate::linear::lead_only(self.ir) {
                assert(self.tasks@ =~= Seq::<Task>::empty());
                lead::lemma_state_done(self.ir, before_finish.insts@, self.tasks@, exits_finish);
                lead::lemma_post_no_recurse(self.ir, before_finish.insts@, Seq::empty(), exits_finish);
            }
        }
        adv::finish(self, Tracked(m))?;
        // Every target is at most the index `Match` gets, so below the
        // length once it is there.
        let ghost before = self.prog.insts@;
        self.emit(Inst::Match)?;
        proof {
            if lead_init && crate::linear::lead_only(self.ir) {
                let e = exits_finish;
                if before != before_finish.insts@ {
                    lead::lemma_emit(self.ir, before_finish.insts@, Seq::empty(), e, -1, Inst::GroupEnd { group: 0 });
                }
                lead::lemma_emit(self.ir, before, Seq::empty(), e, -1, Inst::Match);
            }
        }
        proof {
            assert forall|pc: int| 0 <= pc < self.prog.insts@.len() implies targets_le(
                #[trigger] self.prog.insts@[pc],
                self.prog.insts@.len() - 1,
            ) by {
                if pc < before.len() {
                    assert(self.prog.insts@[pc] == before[pc]);
                }
            }
            // No task is left to patch a `LookStart`.
            assert forall|pc: int| 0 <= pc < self.prog.insts@.len() implies (#[trigger] self.prog.insts@[pc] matches Inst::LookStart { end, .. } ==> pc < end) by {
                assert(look_ok_at(self.prog.insts@, self.tasks@, pc));
            }
            // No task is left to close a begin, so none is open.
            let insts = self.prog.insts@;
            lemma_gscan_open_after(insts, insts.len());
            assert(gscan(insts, insts.len())->Some_0.map_values(|b: Option<int>| open_of(insts, b)) =~= Seq::<vm::verify::Open>::empty());
            vm::verify::lemma_balanced_intro(insts);
            if grunning {
                assert(self.prog.insts@ =~= gseq::gprog(cg_pcre2_syntax::subset::ir_cgtoks(c0.ir)));
                assert(self.prog.literals@ == before_finish.literals@);
                assert(subset::lit_values(&self.prog) =~= subset::lit_values(&before_finish));
                assert(self.prog.classes@ == before_finish.classes@);
                assert(subset::class_values(&self.prog) =~= subset::class_values(&before_finish));
            }
            if running {
                assert(self.prog.insts@ =~= subset::seq_prog(ts));
                assert(self.prog.literals@ == before_finish.literals@);
                assert(subset::lit_values(&self.prog) =~= subset::lit_values(&before_finish));
                assert(self.prog.classes@ == before_finish.classes@);
                assert(subset::class_values(&self.prog) =~= subset::class_values(&before_finish));
            }
        }
        Ok(())
    }

    fn finish(self) -> (r: Result<Program<U>, CompileError>)
        requires
            self.ops_inv(),
            self.tasks@.len() == 0,
            self.adv.calls@.len() == 0,
            forall|pc: int| 0 <= pc < self.prog.insts@.len() ==> (#[trigger] self.prog.insts@[pc] matches Inst::LookStart { end, .. } ==> pc < end),
        ensures
            self.depth == 0 && self.exits@.len() == 0 ==> r is Ok,
            r is Ok ==> self.exits@.len() == 0,
            r matches Ok(p) ==> p == self.prog,
            r matches Ok(p) ==> captures_framed(&p),
            r matches Ok(p) ==> calls_framed(&p),
            r matches Err(e) ==> e == internal_spec(),
    {
        proof {
            // No task is left, so every frame is closed.
            assert(self.tasks@ =~= Seq::<Task>::empty());
            lemma_frames_done(&self.prog, self.exits@, self.adv.exits@, self.frames@);
            assert(self.adv.calls@ =~= Seq::<u32>::empty());
            lemma_calls_done(&self.prog, self.exits@, self.adv.exits@, self.frames@, self.adv.starts@);
        }
        if self.depth != 0 || !self.exits.is_empty() {
            return Err(internal());
        }
        Ok(self.prog)
    }

    // ---- helpers ----

    /// Pushes `task`. A `CaptureEnd` comes before its group's entry in the
    /// open-group list ([`adv::capture_open`]), which then counts it.
    pub(crate) fn push(&mut self, task: Task) -> (r: Result<(), CompileError>)
        requires
            old(self).ops_inv(),
            closer(task) is None,
            task_reached(old(self).ir, task),
            task_ok(&old(self).prog, task),
            task_patch(old(self).prog.insts@, task),
            task_kind_ok(old(self).kinds@, task),
            task matches Task::Emit(i) ==> !(i is Save) && !(i is Capture),
            task matches Task::CaptureEnd { reg, .. } ==> visible(cs_of(old(self).prog.insts@)).contains(reg),
            task matches Task::CaptureEnd { reg, start, .. } ==> {
                &&& start < old(self).prog.insts@.len()
                &&& start + 1 == old(self).prog.insts@.len()
                &&& old(self).prog.insts@[start as int] == (Inst::RegSavePos { reg })
                &&& open_entry(old(self).prog.insts@, start as int)
                &&& marks_le(old(self).tasks@, start as int)
            },
            !(task is CaptureEnd) ==> held_new(
                old(self).prog.insts@.len() as int,
                old(self).frames@,
                old(self).tasks@,
                old(self).exits@,
                old(self).adv.exits@,
                task,
            ),
        ensures
            subset::heap_err(r),
            r is Ok && !(task is CaptureEnd) ==> final(self).ops_inv(),
            r is Ok && task is CaptureEnd ==> final(self).ops_inv_but_opens(),
            r is Ok ==> (task matches Task::CaptureEnd { group, reg, .. } ==> opens_ok(
                final(self).adv.open@.push(Some((group, reg))),
                final(self).tasks@,
            )),
            r is Ok ==> final(self).tasks@ == old(self).tasks@.push(task),
            final(self).kinds == old(self).kinds,
            final(self).frames == old(self).frames,
            r is Ok ==> sw(final(self).ir, final(self).tasks@) == sw(old(self).ir, old(self).tasks@) + tw(old(self).ir, task),
            r is Ok ==> work::phi(final(self).ir, final(self).tasks@) == work::phi(old(self).ir, old(self).tasks@) + work::tcost(old(self).ir, task),
            r is Ok ==> sr(final(self).ir, final(self).tasks@) == sr(old(self).ir, old(self).tasks@) + tr(old(self).ir, task) + 1,
            final(self).ir == old(self).ir,
            final(self).prog == old(self).prog,
            final(self).depth == old(self).depth,
            final(self).exits == old(self).exits,
            final(self).adv == old(self).adv,
            final(self).guard == old(self).guard,
    {
        proof {
            lemma_push(self.ir, self.tasks@, task);
            work::lemma_phi_push(self.ir, self.tasks@, task);
            lemma_looks_task(self.prog.insts@, self.tasks@, task);
            lemma_closers_push(self.tasks@, task);
            lemma_caps_push(self.prog.insts@, self.tasks@, task);
            if let Task::CaptureEnd { group, reg, start } = task {
                lemma_frames_open(self.prog.insts@, self.tasks@, group, reg, start, self.exits@, self.adv.exits@, self.frames@);
                lemma_nest_open(self.prog.insts@, self.tasks@, group, reg, start, self.frames@);
            } else {
                lemma_nest_task(self.prog.insts@, self.tasks@, task, self.frames@);
                lemma_held_new(self.prog.insts@, self.tasks@, task, self.exits@, self.adv.exits@, self.frames@);
                lemma_frames_push(self.prog.insts@, self.tasks@, task, self.exits@, self.adv.exits@, self.frames@);
            }
            lemma_opens_push(self.adv.open@, self.tasks@, task);
            lemma_calls_task(self.prog.insts@, self.tasks@, task, self.frames@, self.adv.starts@, self.adv.calls@);
            lemma_tasks_reached_push(self.ir, self.tasks@, task);
        }
        try_push(&mut self.tasks, task)
    }

    /// The index the next instruction gets.
    pub(crate) fn pc(&self) -> (r: Result<u32, CompileError>)
        ensures
            self.prog.insts@.len() <= u32::MAX ==> r is Ok,
            r matches Ok(pc) ==> pc == self.prog.insts@.len(),
    {
        match u32::try_from(self.prog.insts.len()) {
            Ok(pc) => Ok(pc),
            Err(_) => Err(code_overflow()),
        }
    }

    /// Appends an instruction; returns its index. A target is at most the
    /// index after it: a forward one is 0 until it is patched. A
    /// `RepeatOne` goes with its item through [`emit_two`](Self::emit_two).
    pub(crate) fn emit(&mut self, inst: Inst) -> (r: Result<u32, CompileError>)
        requires
            inst is AtomicEnd ==> old(self).ops_inv_with(Task::Emit(Inst::AtomicEnd)),
            !(inst is AtomicEnd) ==> old(self).ops_inv(),
            ops_ok(&old(self).prog, inst),
            targets_le(inst, old(self).prog.insts@.len() + 1 as int),
            !(inst is RepeatOne),
            !(inst is AtomicStart || inst is LookStart || inst is LookEnd),
            reg_kind_ok(old(self).kinds@, inst),
            !(inst is Save),
            inst matches Inst::Capture { reg, .. } ==> visible(cs_of(old(self).prog.insts@)).contains(reg),
            forall|t: int|
                inst_live(inst, old(self).prog.insts@.len() as int, t) && t < old(self).prog.insts@.len() ==> t == 0
                    || unstraddled(old(self).frames@, t),
            inst is Capture ==> exists|j: int|
                #![trigger old(self).tasks@[j]]
                0 <= j < old(self).tasks@.len() && cap_of(old(self).tasks@[j], inst, old(self).prog.insts@.len() as int),
            inst is Recurse ==> listed(old(self).adv.calls@, old(self).prog.insts@.len() as int),
            prov::traced(inst) ==> exists|n: int| #[trigger] prov::item_from(old(self).ir, old(self).prog.classes@, old(self).prog.literals@, old(self).prog.sets@, n, inst)
                && prov::reached_by(old(self).ir, n),
        ensures
            old(self).prog.insts@.len() + 2 < subset::CODE_MAX ==> subset::heap_err(r),
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).frames == old(self).frames,
            r matches Ok(pc) ==> unstraddled(final(self).frames@, pc as int) && starts_le(final(self).tasks@, pc as int),
            r is Ok && !(inst is RegSavePos || inst is AtomicEnd) ==> cs_of(final(self).prog.insts@) == cs_of(
                old(self).prog.insts@,
            ),
            final(self).tasks == old(self).tasks,
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            final(self).prog.utf == old(self).prog.utf,
            final(self).prog.extra_options == old(self).prog.extra_options,
            final(self).adv == old(self).adv,
            final(self).kinds == old(self).kinds,
            final(self).exits == old(self).exits,
            final(self).depth == old(self).depth,
            r matches Ok(pc) ==> pc == old(self).prog.insts@.len()
                && final(self).prog.insts@ == old(self).prog.insts@.push(inst),
            r is Ok ==> subset::same_but_code(&old(self).prog, &final(self).prog)
                && final(self).prog.literals@ == old(self).prog.literals@,
            final(self).guard == old(self).guard,
    {
        let pc = self.pc()?;
        let ghost p0 = self.prog;
        let ghost n = if prov::traced(inst) {
            choose|n: int| #[trigger] prov::item_from(self.ir, p0.classes@, p0.literals@, p0.sets@, n, inst) && prov::reached_by(self.ir, n)
        } else {
            0
        };
        try_push(&mut self.prog.insts, inst)?;
        proof {
            assert(self.prog.insts@ =~= p0.insts@.push(inst));
            prov::lemma_items_push(self.ir, p0.classes@, p0.literals@, p0.sets@, p0.insts@, self.prov@, inst, n);
        }
        self.prov = Ghost(self.prov@.push(n));
        proof {
            assert(self.prog.insts@ =~= p0.insts@ + seq![inst]);
            assert(item_after(self.prog.insts@, p0.insts@.len() as int));
            lemma_appended(&p0, &self.prog, self.tasks@, &self.adv, seq![inst]);
            lemma_patches_push(p0.insts@, seq![inst], self.tasks@, self.exits@, self.adv.exits@);
            lemma_kinds_push(p0.insts@, seq![inst], self.tasks@, self.adv.open@, self.kinds@, self.prog.regs);
            if inst is AtomicEnd {
                // The running `AtomicEnd` task patches no `LookStart`.
                lemma_looks_drop(p0.insts@, self.tasks@, Task::Emit(Inst::AtomicEnd));
                lemma_opens_drop(self.adv.open@, self.tasks@, Task::Emit(Inst::AtomicEnd));
            }
            lemma_looks_insts(p0.insts@, seq![inst], self.tasks@);
            lemma_balance_emit(p0.insts@, self.tasks@, inst);
            assert(self.prog.insts@ =~= p0.insts@.push(inst));
            if inst is AtomicEnd {
                lemma_caps_close(p0.insts@, self.tasks@, Task::Emit(Inst::AtomicEnd), inst);
            } else {
                lemma_caps_emit(p0.insts@, self.tasks@, inst);
            }
            if inst is AtomicEnd {
                lemma_frames_drop(p0.insts@, self.tasks@, Task::Emit(Inst::AtomicEnd), self.exits@, self.adv.exits@, self.frames@);
            }
            lemma_frames_bound(p0.insts@, self.tasks@, self.exits@, self.adv.exits@, self.frames@);
            lemma_frames_emit(p0.insts@, inst, self.tasks@, self.exits@, self.adv.exits@, self.frames@);
            if inst is AtomicEnd {
                lemma_nest_task(p0.insts@, self.tasks@, Task::Emit(Inst::AtomicEnd), self.frames@);
            }
            lemma_nest_push1(p0.insts@, inst, self.tasks@, self.frames@);
            if inst is AtomicEnd {
                lemma_calls_task(p0.insts@, self.tasks@, Task::Emit(Inst::AtomicEnd), self.frames@, self.adv.starts@, self.adv.calls@);
            }
            lemma_calls_append(p0.insts@, self.prog.insts@, self.tasks@, self.exits@, self.adv.exits@, self.frames@, self.adv.starts@, self.adv.calls@);
        }
        Ok(pc)
    }

    /// [`emit`](Self::emit) of `a` and then `b`, where `a` may target the
    /// index after `b` (a loop's `NullCheck` or `Repeat` exit before its
    /// jump back) or be the `RepeatOne` that repeats `b`; returns `a`'s
    /// index.
    // In a z3 instance of its own: in the module's shared one, what the
    // functions verified before it leave behind takes it past its rlimit.
    #[verifier::spinoff_prover]
    pub(crate) fn emit_two(&mut self, a: Inst, b: Inst) -> (r: Result<u32, CompileError>)
        requires
            old(self).ops_inv(),
            ops_ok(&old(self).prog, a),
            ops_ok(&old(self).prog, b),
            targets_le(a, old(self).prog.insts@.len() + 2 as int),
            targets_le(b, old(self).prog.insts@.len() + 2 as int),
            !(b is RepeatOne),
            !(a is AtomicStart || a is AtomicEnd || a is LookStart || a is LookEnd),
            !(b is AtomicStart || b is AtomicEnd || b is LookStart || b is LookEnd),
            reg_kind_ok(old(self).kinds@, a),
            reg_kind_ok(old(self).kinds@, b),
            !(a is Save || a is Capture),
            !(b is Save || b is Capture),
            !(a is Recurse || b is Recurse),
            a is RepeatOne ==> b.repeatable() || b is ExtGrapheme,
            forall|t: int|
                inst_live(a, old(self).prog.insts@.len() as int, t) && t < old(self).prog.insts@.len() ==> t == 0
                    || unstraddled(old(self).frames@, t),
            forall|t: int|
                inst_live(b, (old(self).prog.insts@.len() + 1) as int, t) && t < old(self).prog.insts@.len() ==> t == 0
                    || unstraddled(old(self).frames@, t),
            !prov::traced(a),
            prov::traced(b) ==> exists|n: int| #[trigger] prov::item_from(old(self).ir, old(self).prog.classes@, old(self).prog.literals@, old(self).prog.sets@, n, b)
                && prov::reached_by(old(self).ir, n),
        ensures
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).frames == old(self).frames,
            final(self).tasks == old(self).tasks,
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            final(self).adv == old(self).adv,
            final(self).kinds == old(self).kinds,
            r matches Ok(pc) ==> pc == old(self).prog.insts@.len()
                && final(self).prog.insts@ == old(self).prog.insts@.push(a).push(b),
            old(self).prog.insts@.len() + 2 < subset::CODE_MAX ==> subset::heap_err(r),
            r is Ok ==> subset::same_but_code(&old(self).prog, &final(self).prog) && final(self).prog.literals@ == old(self).prog.literals@,
            final(self).exits == old(self).exits && final(self).depth == old(self).depth,
            final(self).guard == old(self).guard,
    {
        let pc = self.pc()?;
        let ghost p0 = self.prog;
        let ghost n = if prov::traced(b) {
            choose|n: int| #[trigger] prov::item_from(self.ir, p0.classes@, p0.literals@, p0.sets@, n, b) && prov::reached_by(self.ir, n)
        } else {
            0
        };
        try_push(&mut self.prog.insts, a)?;
        self.pc()?;
        try_push(&mut self.prog.insts, b)?;
        proof {
            assert(self.prog.insts@ =~= p0.insts@.push(a).push(b));
            prov::lemma_items_push(self.ir, p0.classes@, p0.literals@, p0.sets@, p0.insts@, self.prov@, a, 0);
            prov::lemma_items_push(self.ir, p0.classes@, p0.literals@, p0.sets@, p0.insts@.push(a), self.prov@.push(0), b, n);
        }
        self.prov = Ghost(self.prov@.push(0).push(n));
        proof {
            assert(self.prog.insts@ =~= p0.insts@ + seq![a, b]);
            assert(item_after(self.prog.insts@, p0.insts@.len() as int));
            assert(item_after(self.prog.insts@, p0.insts@.len() + 1 as int));
            lemma_appended(&p0, &self.prog, self.tasks@, &self.adv, seq![a, b]);
            lemma_patches_push(p0.insts@, seq![a, b], self.tasks@, self.exits@, self.adv.exits@);
            lemma_kinds_push(p0.insts@, seq![a, b], self.tasks@, self.adv.open@, self.kinds@, self.prog.regs);
            lemma_looks_insts(p0.insts@, seq![a, b], self.tasks@);
            lemma_balance_emit(p0.insts@, self.tasks@, a);
            assert(self.prog.insts@ =~= p0.insts@.push(a).push(b));
            lemma_balance_emit(p0.insts@.push(a), self.tasks@, b);
            lemma_caps_emit(p0.insts@, self.tasks@, a);
            lemma_caps_emit(p0.insts@.push(a), self.tasks@, b);
            let e = seq![a, b];
            assert(e[0] == a && e[1] == b);
            assert(self.prog.insts@ =~= p0.insts@ + e);
            lemma_frames_emits(p0.insts@, e, self.tasks@, self.exits@, self.adv.exits@, self.frames@);
            lemma_nest_push2(p0.insts@, a, b, self.tasks@, self.frames@);
            lemma_calls_append(p0.insts@, self.prog.insts@, self.tasks@, self.exits@, self.adv.exits@, self.frames@, self.adv.starts@, self.adv.calls@);
        }
        Ok(pc)
    }

    /// Appends the `LookStart` `inst`, with its end the placeholder 0, and
    /// pushes `task`, which patches that end ([`look_task`]): emitted
    /// together, so that a task always waits to patch it ([`looks_ok`]).
    /// Returns the `LookStart`'s index. The open-group list already counts
    /// `task` ([`opens_ok`]).
    pub(crate) fn emit_look(&mut self, inst: Inst, task: Task) -> (r: Result<u32, CompileError>)
        requires
            old(self).ops_inv_but_opens(),
            opens_ok(old(self).adv.open@, old(self).tasks@.push(task)),
            inst is LookStart,
            ops_ok(&old(self).prog, inst),
            targets_le(inst, old(self).prog.insts@.len() + 1 as int),
            look_task(task, old(self).prog.insts@.len() as int),
            task_reached(old(self).ir, task),
            inst matches Inst::LookStart { end, cond_no, .. } ==> end == 0 && (cond_no matches Some(x) ==> x == 0),
            held_new(
                old(self).prog.insts@.len() as int,
                old(self).frames@,
                old(self).tasks@,
                old(self).exits@,
                old(self).adv.exits@,
                task,
            ),
        ensures
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).frames == old(self).frames,
            r is Ok ==> final(self).tasks@ == old(self).tasks@.push(task),
            r is Ok ==> sw(final(self).ir, final(self).tasks@) == sw(old(self).ir, old(self).tasks@) + tw(old(self).ir, task),
            r is Ok ==> work::phi(final(self).ir, final(self).tasks@) == work::phi(old(self).ir, old(self).tasks@) + work::tcost(old(self).ir, task),
            r is Ok ==> sr(final(self).ir, final(self).tasks@) == sr(old(self).ir, old(self).tasks@) + tr(old(self).ir, task) + 1,
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            final(self).adv == old(self).adv,
            final(self).kinds == old(self).kinds,
            final(self).exits == old(self).exits,
            final(self).depth == old(self).depth,
            r matches Ok(pc) ==> pc == old(self).prog.insts@.len()
                && final(self).prog.insts@ == old(self).prog.insts@.push(inst),
    {
        let pc = self.pc()?;
        let ghost p0 = self.prog;
        let ghost t0 = self.tasks@;
        try_push(&mut self.prog.insts, inst)?;
        proof {
            prov::lemma_items_push(self.ir, p0.classes@, p0.literals@, p0.sets@, p0.insts@, self.prov@, inst, 0);
        }
        self.prov = Ghost(self.prov@.push(0));
        proof {
            assert(self.prog.insts@ =~= p0.insts@ + seq![inst]);
            assert(item_after(self.prog.insts@, p0.insts@.len() as int));
            lemma_appended(&p0, &self.prog, self.tasks@, &self.adv, seq![inst]);
            lemma_patches_push(p0.insts@, seq![inst], self.tasks@, self.exits@, self.adv.exits@);
            lemma_kinds_push(p0.insts@, seq![inst], self.tasks@, self.adv.open@, self.kinds@, self.prog.regs);
            lemma_push(self.ir, t0, task);
            work::lemma_phi_push(self.ir, t0, task);
        }
        try_push(&mut self.tasks, task)?;
        proof {
            lemma_looks_open(p0.insts@, inst, t0, task);
            lemma_balance_open(p0.insts@, t0, inst, task);
            lemma_caps_open(p0.insts@, t0, inst, task);
            lemma_frames_emit(p0.insts@, inst, t0, self.exits@, self.adv.exits@, self.frames@);
            assert(p0.insts@.push(inst) =~= self.prog.insts@);
            assert(held_new(self.prog.insts@.len() as int, self.frames@, t0, self.exits@, self.adv.exits@, task));
            lemma_held_new(self.prog.insts@, t0, task, self.exits@, self.adv.exits@, self.frames@);
            lemma_frames_push(self.prog.insts@, t0, task, self.exits@, self.adv.exits@, self.frames@);
            lemma_nest_task(p0.insts@, t0, task, self.frames@);
            lemma_nest_push1(p0.insts@, inst, t0.push(task), self.frames@);
            lemma_calls_append(p0.insts@, self.prog.insts@, t0, self.exits@, self.adv.exits@, self.frames@, self.adv.starts@, self.adv.calls@);
            lemma_calls_task(self.prog.insts@, t0, task, self.frames@, self.adv.starts@, self.adv.calls@);
            lemma_tasks_reached_push(self.ir, t0, task);
        }
        Ok(pc)
    }

    /// Appends an `AtomicStart` and pushes the `Task::Emit(AtomicEnd)`
    /// that closes it: emitted together, so that a task always waits to
    /// close it ([`balance_ok`]).
    pub(crate) fn emit_atomic(&mut self) -> (r: Result<(), CompileError>)
        requires
            old(self).ops_inv(),
        ensures
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            r is Ok ==> final(self).tasks@ == old(self).tasks@.push(Task::Emit(Inst::AtomicEnd)),
            r is Ok ==> final(self).prog.insts@ == old(self).prog.insts@.push(Inst::AtomicStart),
            r is Ok ==> sw(final(self).ir, final(self).tasks@) == sw(old(self).ir, old(self).tasks@) + tw(old(self).ir, Task::Emit(Inst::AtomicEnd)),
            r is Ok ==> sr(final(self).ir, final(self).tasks@) == sr(old(self).ir, old(self).tasks@) + tr(old(self).ir, Task::Emit(Inst::AtomicEnd)) + 1,
            r is Ok ==> work::phi(final(self).ir, final(self).tasks@) == work::phi(old(self).ir, old(self).tasks@) + 1,
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            final(self).adv == old(self).adv,
            final(self).kinds == old(self).kinds,
            final(self).exits == old(self).exits,
            final(self).frames == old(self).frames,
            final(self).depth == old(self).depth,
    {
        self.pc()?;
        let ghost p0 = self.prog;
        let ghost t0 = self.tasks@;
        let task = Task::Emit(Inst::AtomicEnd);
        try_push(&mut self.prog.insts, Inst::AtomicStart)?;
        proof {
            prov::lemma_items_push(self.ir, p0.classes@, p0.literals@, p0.sets@, p0.insts@, self.prov@, Inst::AtomicStart, 0);
        }
        self.prov = Ghost(self.prov@.push(0));
        proof {
            let e = seq![Inst::AtomicStart];
            assert(self.prog.insts@ =~= p0.insts@ + e);
            assert(item_after(self.prog.insts@, p0.insts@.len() as int));
            lemma_appended(&p0, &self.prog, self.tasks@, &self.adv, e);
            lemma_patches_push(p0.insts@, e, self.tasks@, self.exits@, self.adv.exits@);
            lemma_kinds_push(p0.insts@, e, self.tasks@, self.adv.open@, self.kinds@, self.prog.regs);
            lemma_looks_insts(p0.insts@, e, t0);
            lemma_looks_task(self.prog.insts@, t0, task);
            lemma_push(self.ir, t0, task);
            work::lemma_phi_push(self.ir, t0, task);
        }
        try_push(&mut self.tasks, task)?;
        proof {
            lemma_balance_open(p0.insts@, t0, Inst::AtomicStart, task);
            assert(self.prog.insts@ =~= p0.insts@.push(Inst::AtomicStart));
            lemma_caps_open(p0.insts@, t0, Inst::AtomicStart, task);
            lemma_opens_push(self.adv.open@, t0, task);
            lemma_frames_emit(p0.insts@, Inst::AtomicStart, t0, self.exits@, self.adv.exits@, self.frames@);
            lemma_frames_push(self.prog.insts@, t0, task, self.exits@, self.adv.exits@, self.frames@);
            lemma_nest_task(p0.insts@, t0, task, self.frames@);
            lemma_nest_push1(p0.insts@, Inst::AtomicStart, t0.push(task), self.frames@);
            lemma_calls_append(p0.insts@, self.prog.insts@, t0, self.exits@, self.adv.exits@, self.frames@, self.adv.starts@, self.adv.calls@);
            lemma_calls_task(self.prog.insts@, t0, task, self.frames@, self.adv.starts@, self.adv.calls@);
            lemma_tasks_reached_push(self.ir, t0, task);
        }
        Ok(())
    }

    /// Patches the end of the `LookStart` at `start`, whose end task
    /// `current` is running, to the index of the `LookEnd` it then
    /// appends; returns that index. The open-group list still counts
    /// `current` (the caller drops its entry).
    pub(crate) fn close_look(&mut self, start: u32, Ghost(current): Ghost<Task>) -> (r: Result<u32, CompileError>)
        requires
            old(self).ops_inv_with(current),
            look_task(current, start as int),
        ensures
            r is Ok ==> final(self).ops_inv_but_opens() && grows(&old(self).prog, &final(self).prog),
            final(self).tasks == old(self).tasks,
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            final(self).adv == old(self).adv,
            final(self).kinds == old(self).kinds,
            final(self).exits == old(self).exits,
            final(self).depth == old(self).depth,
            r matches Ok(end) ==> start < end && end == old(self).prog.insts@.len(),
            final(self).frames == old(self).frames,
            r is Ok ==> held(
                final(self).prog.insts@.len() as int,
                final(self).frames@,
                final(self).tasks@,
                final(self).exits@,
                final(self).adv.exits@,
                current,
            ),
    {
        proof {
            lemma_frames_drop(self.prog.insts@, self.tasks@, current, self.exits@, self.adv.exits@, self.frames@);
        }
        let Inst::LookStart { look: kept_look, cond_no: kept_cond, .. } = self.inst_at(start)? else {
            return Err(internal());
        };
        let end = self.pc()?;
        let ghost i0 = self.prog.insts@;
        let inst = Inst::LookStart { look: kept_look, end, cond_no: kept_cond };
        proof {
            assert(ops_ok(&self.prog, i0[start as int]));
            assert(targets_le(i0[start as int], i0.len() as int));
        }
        self.patch(start, inst)?;
        proof {
            lemma_looks_close(i0, self.tasks@, current, start as int, inst);
            // `start` is the innermost begin open, and no `LookEnd` has closed
            // it, so its new end changes nothing scanned so far.
            lemma_closers_push(self.tasks@, current);
            lemma_gscan_close(i0, start as int, inst);
            lemma_cscan_kept(i0, start as int, inst, i0.len());
        }
        let ghost p1 = self.prog;
        try_push(&mut self.prog.insts, Inst::LookEnd)?;
        proof {
            prov::lemma_items_push(self.ir, p1.classes@, p1.literals@, p1.sets@, p1.insts@, self.prov@, Inst::LookEnd, 0);
        }
        self.prov = Ghost(self.prov@.push(0));
        proof {
            let e = seq![Inst::LookEnd];
            assert(self.prog.insts@ =~= p1.insts@ + e);
            assert(item_after(self.prog.insts@, p1.insts@.len() as int));
            lemma_appended(&p1, &self.prog, self.tasks@, &self.adv, e);
            lemma_patches_push(p1.insts@, e, self.tasks@, self.exits@, self.adv.exits@);
            lemma_kinds_push(p1.insts@, e, self.tasks@, self.adv.open@, self.kinds@, self.prog.regs);
            lemma_looks_insts(p1.insts@, e, self.tasks@);
            lemma_gscan_extend(p1.insts@, e, p1.insts@.len());
            assert(self.prog.insts@[end as int] == Inst::LookEnd);
            assert(self.prog.insts@[start as int] == inst);
            assert(closers(self.tasks@).push(Some(start as int)).drop_last() =~= closers(self.tasks@));
            // The patch left the levels alone.
            let w = self.tasks@.push(current);
            assert(cs_of(p1.insts@) == cs_of(i0));
            assert forall|j: int| 0 <= j < w.len() implies #[trigger] cap_task_ok(cs_of(p1.insts@), w, j) by {
                assert(cap_task_ok(cs_of(i0), w, j));
            }
            assert(self.prog.insts@ =~= p1.insts@.push(Inst::LookEnd));
            lemma_caps_close(p1.insts@, self.tasks@, current, Inst::LookEnd);
            // The frames: the `LookEnd` first, then the end it gives the
            // `LookStart`, one past it.
            let (t, ex, aex, fr) = (self.tasks@, self.exits@, self.adv.exits@, self.frames@);
            let i1 = i0.push(Inst::LookEnd);
            lemma_frames_emit(i0, Inst::LookEnd, t, ex, aex, fr);
            assert(has_mark(current, start as int));
            assert(starts_le(t, start as int));
            assert forall|x: int| inst_live(inst, start as int, x) && !live(i1, start as int, x) implies edge_fine(
                i1.len() as int,
                fr,
                t,
                start as int,
                x,
            ) by {
                assert(i1[start as int] == i0[start as int]);
                lemma_edge_patch(i1, t, ex, aex, fr, start as int, x);
            }
            lemma_frames_patch(i1, start as int, inst, t, ex, aex, fr);
            assert(i1.update(start as int, inst) =~= self.prog.insts@);
            lemma_held_grow(i0.len() as int, self.prog.insts@.len() as int, fr, t, ex, aex, current);
            // The begins: the end leaves the scan alone, and the `LookEnd`
            // closes the begin the running task closes.
            lemma_nest_task(i0, t, current, fr);
            assert forall|k: nat| k <= i0.len() implies #[trigger] gscan(i0.update(start as int, inst), k) == gscan(i0, k) by {
                lemma_gscan_close_to(i0, i0.len(), start as int, inst, k);
            }
            lemma_nest_patch(i0, start as int, inst, t, fr);
            assert(i0.update(start as int, inst) == p1.insts@);
            assert(balance_ok(self.prog.insts@, t));
            lemma_nest_push1(p1.insts@, Inst::LookEnd, t, fr);
            lemma_calls_task(i0, t, current, fr, self.adv.starts@, self.adv.calls@);
            lemma_calls_append(i0, self.prog.insts@, t, ex, aex, fr, self.adv.starts@, self.adv.calls@);
        }
        Ok(end)
    }

    /// The end of capture group `group`, whose `CaptureEnd` is running:
    /// its `GroupEnd` when it is called, then the `Capture` that closes its
    /// frame, from the `RegSavePos` its `CaptureEnd` (`current`) names
    /// ([`frames_ok`]). The group's entry has left the open-group list
    /// ([`adv::capture_close`]).
    fn capture_end(&mut self, group: u32, reg: u32, Ghost(current): Ghost<Task>, called: bool) -> (r: Result<(), CompileError>)
        requires
            current matches Task::CaptureEnd { group: g, reg: r, .. } && g == group && r == reg,
            old(self).ops_inv_with_but_opens(current),
            opens_ok(old(self).adv.open@, old(self).tasks@),
            task_ok(&old(self).prog, current),
            task_kind_ok(old(self).kinds@, current),
        ensures
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).tasks == old(self).tasks,
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            !called && old(self).prog.insts@.len() < u32::MAX ==> subset::heap_err(r),
            r is Ok && !called ==> final(self).prog.insts@ == old(self).prog.insts@.push(Inst::Capture { group, reg }),
            r is Ok ==> subset::same_but_code(&old(self).prog, &final(self).prog) && final(self).prog.literals == old(self).prog.literals,
            final(self).adv == old(self).adv,
            final(self).depth == old(self).depth && final(self).exits == old(self).exits && final(self).guard == old(self).guard,
            r is Ok ==> lead::post_step(
                old(self).ir,
                old(self).prog.insts@,
                old(self).tasks@,
                old(self).exits@,
                current,
                final(self).prog.insts@,
                final(self).tasks@,
                final(self).exits@,
            ),
    {
        let ghost (li0, lt0, le0) = (self.prog.insts@, self.tasks@, self.exits@);
        let ghost start = match current {
            Task::CaptureEnd { start, .. } => start,
            _ => 0,
        };
        let ghost ce = Task::CaptureEnd { group, reg, start };
        proof {
            assert(ce == current);
            lemma_looks_drop(self.prog.insts@, self.tasks@, ce);
            lemma_balance_drop(self.prog.insts@, self.tasks@, ce);
            lemma_caps_drop(self.prog.insts@, self.tasks@, ce);
        }
        if called {
            self.pc()?;
            let ghost p0 = self.prog;
            let inst = Inst::GroupEnd { group };
            try_push(&mut self.prog.insts, inst)?;
            proof {
                prov::lemma_items_push(self.ir, p0.classes@, p0.literals@, p0.sets@, p0.insts@, self.prov@, inst, 0);
            }
            self.prov = Ghost(self.prov@.push(0));
            proof {
                assert(self.prog.insts@ =~= p0.insts@ + seq![inst]);
                assert(item_after(self.prog.insts@, p0.insts@.len() as int));
                lemma_appended(&p0, &self.prog, self.tasks@, &self.adv, seq![inst]);
                lemma_patches_push(p0.insts@, seq![inst], self.tasks@, self.exits@, self.adv.exits@);
                lemma_kinds_push(p0.insts@, seq![inst], self.tasks@, self.adv.open@, self.kinds@, self.prog.regs);
                lemma_looks_insts(p0.insts@, seq![inst], self.tasks@);
                lemma_balance_emit(p0.insts@, self.tasks@, inst);
                assert(self.prog.insts@ =~= p0.insts@.push(inst));
                lemma_caps_emit(p0.insts@, self.tasks@, inst);
                lemma_frames_emit(p0.insts@, inst, self.tasks@.push(ce), self.exits@, self.adv.exits@, self.frames@);
                lemma_closers_push(self.tasks@, ce);
                assert(balance_ok(p0.insts@.push(inst), self.tasks@.push(ce)));
                lemma_nest_push1(p0.insts@, inst, self.tasks@.push(ce), self.frames@);
                lemma_calls_append(p0.insts@, self.prog.insts@, self.tasks@.push(ce), self.exits@, self.adv.exits@, self.frames@, self.adv.starts@, self.adv.calls@);
            }
        }
        self.pc()?;
        let ghost p1 = self.prog;
        let ghost pc = p1.insts@.len();
        let inst = Inst::Capture { group, reg };
        try_push(&mut self.prog.insts, inst)?;
        proof {
            prov::lemma_items_push(self.ir, p1.classes@, p1.literals@, p1.sets@, p1.insts@, self.prov@, inst, 0);
        }
        self.prov = Ghost(self.prov@.push(0));
        proof {
            assert(self.prog.insts@ =~= p1.insts@ + seq![inst]);
            assert(item_after(self.prog.insts@, p1.insts@.len() as int));
            lemma_appended(&p1, &self.prog, self.tasks@, &self.adv, seq![inst]);
            lemma_patches_push(p1.insts@, seq![inst], self.tasks@, self.exits@, self.adv.exits@);
            lemma_kinds_push(p1.insts@, seq![inst], self.tasks@, self.adv.open@, self.kinds@, self.prog.regs);
            lemma_looks_insts(p1.insts@, seq![inst], self.tasks@);
            lemma_balance_emit(p1.insts@, self.tasks@, inst);
            assert(self.prog.insts@ =~= p1.insts@.push(inst));
            lemma_caps_emit(p1.insts@, self.tasks@, inst);
            lemma_frames_close(p1.insts@, self.tasks@, group, reg, start, self.exits@, self.adv.exits@, self.frames@);
            lemma_nest_close(p1.insts@, self.tasks@, group, reg, start, self.frames@);
            assert forall|i: int| 0 <= i < self.frames@.len() implies #[trigger] self.frames@[i].1 < p1.insts@.len() by {
                assert(frame_shape(p1.insts@, self.frames@[i]));
            }
            lemma_calls_close(p1.insts@, self.tasks@, group, reg, start, self.frames@, self.adv.starts@, self.adv.calls@);
        }
        self.frames = Ghost(self.frames@.push((start as int, pc as int)));
        proof {
            if crate::linear::lead_only(self.ir) && lead::post(self.ir, li0, lt0.push(current), le0) {
                lead::lemma_drop(self.ir, li0, lt0, le0, current);
                if called {
                    lead::lemma_emit(self.ir, li0, lt0, le0, -1, Inst::GroupEnd { group });
                    lead::lemma_emit(self.ir, li0.push(Inst::GroupEnd { group }), lt0, le0, -1, inst);
                } else {
                    lead::lemma_emit(self.ir, li0, lt0, le0, -1, inst);
                }
            }
        }
        Ok(())
    }

    /// The instruction at `at`, to patch a jump target.
    pub(crate) fn inst_at(&self, at: u32) -> (r: Result<Inst, CompileError>)
        ensures
            r matches Ok(i) ==> at < self.prog.insts@.len() && i == self.prog.insts@[at as int],
            r matches Err(e) ==> e == internal_spec(),
            at < self.prog.insts@.len() ==> r is Ok,
    {
        let at = match usize::try_from(at) {
            Ok(a) => a,
            Err(_) => return Err(internal()),
        };
        match self.prog.insts.get(at) {
            Some(i) => Ok(*i),
            None => Err(internal()),
        }
    }

    /// Patches the instruction at `at` (a jump target, once known): an
    /// instruction with targets, never an item a `RepeatOne` repeats, and
    /// of the kind it replaces. A `LookStart` keeps its end, which only
    /// [`close_look`](Self::close_look) sets.
    pub(crate) fn set_inst(&mut self, at: u32, inst: Inst) -> (r: Result<(), CompileError>)
        requires
            old(self).ops_inv(),
            ops_ok(&old(self).prog, inst),
            targets_le(inst, old(self).prog.insts@.len() as int),
            at < old(self).prog.insts@.len() ==> same_kind(old(self).prog.insts@[at as int], inst),
            at < old(self).prog.insts@.len() ==> keeps_end(old(self).prog.insts@[at as int], inst),
            inst is Recurse ==> listed(old(self).adv.calls@, at as int),
            forall|t: int|
                inst_live(inst, at as int, t) && !live(old(self).prog.insts@, at as int, t) ==> t == at + 1 || (t
                    <= old(self).prog.insts@.len() && (t == old(self).prog.insts@.len() || unstraddled(old(self).frames@, t))
                    && starts_le(old(self).tasks@, at as int)),
        ensures
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            at < old(self).prog.insts@.len() ==> r is Ok,
            r is Ok ==> at < old(self).prog.insts@.len(),
            r is Ok ==> keeps_patches(old(self).prog.insts@, final(self).prog.insts@),
            final(self).frames == old(self).frames,
            final(self).tasks == old(self).tasks,
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            final(self).prog.utf == old(self).prog.utf,
            final(self).prog.extra_options == old(self).prog.extra_options,
            final(self).prog.regs == old(self).prog.regs,
            final(self).depth == old(self).depth,
            final(self).adv == old(self).adv,
            final(self).kinds == old(self).kinds,
            final(self).prog.insts@.len() == old(self).prog.insts@.len(),
            final(self).exits == old(self).exits,
            r is Ok ==> final(self).prog.insts@ == old(self).prog.insts@.update(at as int, inst),
            r is Ok ==> subset::same_but_code(&old(self).prog, &final(self).prog) && final(self).prog.literals@ == old(self).prog.literals@,
            r is Err ==> *final(self) == *old(self) && r == Err::<(), CompileError>(internal_spec()),
            final(self).guard == old(self).guard,
    {
        self.patch(at, inst)?;
        proof {
            lemma_looks_update(old(self).prog.insts@, at as int, inst, self.tasks@);
            lemma_gscan_kept(old(self).prog.insts@, at as int, inst, old(self).prog.insts@.len());
            lemma_cscan_kept(old(self).prog.insts@, at as int, inst, old(self).prog.insts@.len());
            assert forall|j: int| 0 <= j < self.tasks@.len() implies #[trigger] cap_task_ok(cs_of(self.prog.insts@), self.tasks@, j) by {
                assert(cap_task_ok(cs_of(old(self).prog.insts@), self.tasks@, j));
            }
            let (i0, t, ex, aex, fr) = (old(self).prog.insts@, self.tasks@, self.exits@, self.adv.exits@, self.frames@);
            assert forall|x: int| inst_live(inst, at as int, x) && !live(i0, at as int, x) implies edge_fine(
                i0.len() as int,
                fr,
                t,
                at as int,
                x,
            ) by {
                lemma_edge_patch(i0, t, ex, aex, fr, at as int, x);
            }
            lemma_frames_patch(i0, at as int, inst, t, ex, aex, fr);
            assert forall|k: nat| k <= i0.len() implies #[trigger] gscan(i0.update(at as int, inst), k) == gscan(i0, k) by {
                lemma_gscan_kept(i0, at as int, inst, k);
            }
            lemma_nest_patch(i0, at as int, inst, t, fr);
            lemma_calls_append(i0, self.prog.insts@, t, ex, aex, fr, self.adv.starts@, self.adv.calls@);
        }
        Ok(())
    }

    /// [`set_inst`](Self::set_inst) with what holds of everything but the
    /// `LookStart` ends ([`ops_core`](Self::ops_core)).
    fn patch(&mut self, at: u32, inst: Inst) -> (r: Result<(), CompileError>)
        requires
            old(self).ops_core(),
            ops_ok(&old(self).prog, inst),
            targets_le(inst, old(self).prog.insts@.len() as int),
            at < old(self).prog.insts@.len() ==> same_kind(old(self).prog.insts@[at as int], inst),
        ensures
            r is Ok ==> final(self).ops_core() && grows(&old(self).prog, &final(self).prog),
            r is Ok ==> at < old(self).prog.insts@.len(),
            at < old(self).prog.insts@.len() ==> r is Ok,
            r is Ok ==> keeps_patches(old(self).prog.insts@, final(self).prog.insts@),
            final(self).tasks == old(self).tasks,
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            final(self).prog.utf == old(self).prog.utf,
            final(self).prog.extra_options == old(self).prog.extra_options,
            final(self).prog.regs == old(self).prog.regs,
            final(self).depth == old(self).depth,
            final(self).adv == old(self).adv,
            final(self).kinds == old(self).kinds,
            final(self).prog.insts@.len() == old(self).prog.insts@.len(),
            final(self).exits == old(self).exits,
            final(self).frames == old(self).frames,
            r is Ok ==> final(self).prog.insts@ == old(self).prog.insts@.update(at as int, inst),
            r is Ok ==> subset::same_but_code(&old(self).prog, &final(self).prog) && final(self).prog.literals@ == old(self).prog.literals@,
            r is Err ==> *final(self) == *old(self) && r == Err::<(), CompileError>(internal_spec()),
            final(self).guard == old(self).guard,
    {
        let at = match usize::try_from(at) {
            Ok(a) => a,
            Err(_) => return Err(internal()),
        };
        if at >= self.prog.insts.len() {
            return Err(internal());
        }
        let ghost p0 = self.prog;
        self.prog.insts.set(at, inst);
        proof {
            // A patch changes a jump's targets, never an item.
            prov::lemma_items_update(self.ir, p0.classes@, p0.literals@, p0.sets@, p0.insts@, self.prov@, at as int, inst);
            assert(self.prog.insts@ =~= p0.insts@.update(at as int, inst));
            assert forall|i: int| 0 <= i < self.prog.insts@.len() implies ops_ok(&self.prog, #[trigger] self.prog.insts@[i]) by {
                if i != at {
                    assert(self.prog.insts@[i] == p0.insts@[i]);
                    lemma_ops_grows(&p0, &self.prog, p0.insts@[i]);
                } else {
                    lemma_ops_grows(&p0, &self.prog, inst);
                }
            }
            assert forall|i: int| 0 <= i < self.prog.insts@.len() implies targets_le(#[trigger] self.prog.insts@[i], self.prog.insts@.len() as int) by {
                if i != at {
                    assert(self.prog.insts@[i] == p0.insts@[i]);
                }
            }
            assert forall|i: int| 0 <= i < self.tasks@.len() implies task_ok(&self.prog, #[trigger] self.tasks@[i]) by {
                if let Task::Emit(e) = self.tasks@[i] {
                    lemma_ops_grows(&p0, &self.prog, e);
                }
            }
            adv::lemma_adv_grows(&self.adv, &p0, &self.prog);
            // A patched instruction is not an item, so no `RepeatOne` precedes it.
            assert forall|i: int| 0 <= i < self.prog.insts@.len() implies #[trigger] item_after(self.prog.insts@, i) by {
                assert(item_after(p0.insts@, i));
                if i != at {
                    assert(self.prog.insts@[i] == p0.insts@[i]);
                }
                if i + 1 < self.prog.insts@.len() && i + 1 != at {
                    assert(self.prog.insts@[i + 1] == p0.insts@[i + 1]);
                }
            }
            assert(self.prog.insts@ == p0.insts@.update(at as int, inst));
            lemma_patches_update(p0.insts@, at as int, inst, self.tasks@, self.exits@, self.adv.exits@);
            lemma_kinds_update(p0.insts@, at as int, inst, self.tasks@, self.adv.open@, self.kinds@, self.prog.regs);
        }
        Ok(())
    }

    /// A new register and the instruction that first writes it, appended:
    /// `RegSet { reg, value: 0 }` for a count (`count`), else
    /// `RegSavePos { reg }` for a position. Returns the register and the
    /// instruction's index.
    #[verifier::spinoff_prover]
    pub(crate) fn reg(&mut self, count: bool) -> (r: Result<(u32, u32), CompileError>)
        requires
            old(self).ops_inv(),
        ensures
            old(self).prog.regs < u32::MAX && old(self).prog.insts@.len() < u32::MAX ==> subset::heap_err(r),
            r is Ok ==> gseq::same_but_regs(&old(self).prog, &final(self).prog) && final(self).prog.literals == old(self).prog.literals
                && final(self).prog.classes == old(self).prog.classes,
            final(self).guard == old(self).guard,
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).adv == old(self).adv,
            final(self).exits == old(self).exits,
            final(self).tasks == old(self).tasks,
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            final(self).prog.utf == old(self).prog.utf,
            final(self).prog.extra_options == old(self).prog.extra_options,
            final(self).depth == old(self).depth,
            r matches Ok((reg, pc)) ==> {
                &&& reg == old(self).prog.regs
                &&& final(self).prog.regs == reg + 1
                &&& pc == old(self).prog.insts@.len()
                &&& final(self).prog.insts@ == old(self).prog.insts@.push(
                    if count { Inst::RegSet { reg, value: 0 } } else { Inst::RegSavePos { reg } },
                )
                &&& final(self).kinds@ == old(self).kinds@.push(count)
            },
            r matches Ok((reg, _)) ==> !count ==> visible(cs_of(final(self).prog.insts@)).contains(reg),
            final(self).frames == old(self).frames,
            r matches Ok((_, pc)) ==> !count ==> open_entry(final(self).prog.insts@, pc as int),
            r matches Ok((_, pc)) ==> marks_le(final(self).tasks@, pc as int),
    {
        // The begins' nesting goes through `lemma_nest_push1` whole;
        // unfolded, its scan quantifier swamps this proof.
        hide(nest_ok);
        let reg = self.prog.regs;
        let regs = match reg.checked_add(1) {
            Some(n) => n,
            None => return Err(code_overflow()),
        };
        let pc = self.pc()?;
        let ghost p0 = self.prog;
        self.prog.regs = regs;
        let ghost p1 = self.prog;
        let inst = if count {
            Inst::RegSet { reg, value: 0 }
        } else {
            Inst::RegSavePos { reg }
        };
        try_push(&mut self.prog.insts, inst)?;
        proof {
            prov::lemma_items_push(self.ir, p1.classes@, p1.literals@, p1.sets@, p1.insts@, self.prov@, inst, 0);
        }
        self.prov = Ghost(self.prov@.push(0));
        proof {
            lemma_inv_grows(&p0, &p1, self.tasks@, &self.adv);
            assert(self.prog.insts@ =~= p1.insts@ + seq![inst]);
            assert(item_after(self.prog.insts@, p1.insts@.len() as int));
            lemma_appended(&p1, &self.prog, self.tasks@, &self.adv, seq![inst]);
            lemma_patches_push(p1.insts@, seq![inst], self.tasks@, self.exits@, self.adv.exits@);
            lemma_kinds_new(p0.insts@, inst, self.tasks@, self.adv.open@, self.kinds@, p0.regs, count);
            assert(p0.insts@.push(inst) =~= p0.insts@ + seq![inst]);
            lemma_looks_insts(p0.insts@, seq![inst], self.tasks@);
            lemma_balance_emit(p0.insts@, self.tasks@, inst);
            lemma_caps_emit(p0.insts@, self.tasks@, inst);
            lemma_frames_bound(p0.insts@, self.tasks@, self.exits@, self.adv.exits@, self.frames@);
            lemma_frames_emit(p0.insts@, inst, self.tasks@, self.exits@, self.adv.exits@, self.frames@);
            if !count {
                lemma_open_entry_new(p0.insts@, reg);
            }
            lemma_nest_push1(p0.insts@, inst, self.tasks@, self.frames@);
            lemma_calls_append(p0.insts@, self.prog.insts@, self.tasks@, self.exits@, self.adv.exits@, self.frames@, self.adv.starts@, self.adv.calls@);
        }
        self.kinds = Ghost(self.kinds@.push(count));
        Ok((reg, pc))
    }

    pub(crate) fn node(&self, id: NodeId) -> (r: Result<&'a Node, CompileError>)
        ensures
            id.spec_index() < self.ir.nodes@.len() ==> r is Ok,
            r matches Err(e) ==> e == internal_spec(),
            r matches Ok(n) ==> id.spec_index() < self.ir.nodes@.len() && *n == self.ir.nodes@[id.spec_index() as int],
    {
        match self.ir.get(id) {
            Some(n) => Ok(n),
            None => Err(internal()),
        }
    }

    fn is_nullable(&self, id: NodeId) -> bool {
        match self.nullable.get(id.index()) {
            Some(n) => *n,
            None => true,
        }
    }

    /// Enters a group: one level deeper for the recursion guard. Pushes
    /// the matching [`Task::GroupExit`], so call it before pushing the
    /// group's own tasks.
    pub(crate) fn enter_group(&mut self) -> (r: Result<(), CompileError>)
        requires
            old(self).ops_inv(),
        ensures
            r is Ok ==> final(self).ops_inv(),
            final(self).ir == old(self).ir,
            final(self).prog == old(self).prog,
            final(self).adv == old(self).adv,
            final(self).kinds == old(self).kinds,
            r is Ok ==> final(self).tasks@ == old(self).tasks@.push(Task::GroupExit),
            r is Ok ==> sw(final(self).ir, final(self).tasks@) == sw(old(self).ir, old(self).tasks@),
            r is Ok ==> work::phi(final(self).ir, final(self).tasks@) == work::phi(old(self).ir, old(self).tasks@) + 1,
            r is Ok ==> final(self).depth == old(self).depth + 1 && final(self).exits == old(self).exits,
            old(self).depth < u32::MAX && old(self).guard is None ==> subset::heap_err(r),
            final(self).guard == old(self).guard,
    {
        self.depth = match self.depth.checked_add(1) {
            Some(d) => d,
            None => return Err(internal()),
        };
        self.check_guard()?;
        self.push(Task::GroupExit)
    }

    /// Asks the recursion guard about the current depth (upstream does
    /// this as `compile_regex` starts, for the pattern and each group).
    fn check_guard(&self) -> (r: Result<(), CompileError>)
        ensures
            self.guard is None ==> r is Ok,
            r matches Err(e) ==> e == (CompileError { code: codes::ERROR_PARENTHESES_STACK_CHECK, offset: 0 }),
    {
        match &self.guard {
            Some(g) => {
                if g.check(self.depth) {
                    return Err(CompileError {
                        code: codes::ERROR_PARENTHESES_STACK_CHECK,
                        offset: 0,
                    });
                }
                Ok(())
            },
            None => Ok(()),
        }
    }

    /// Asks the recursion guard about a group one level below the current
    /// depth, without entering it: a quantified empty negative lookahead,
    /// which upstream compiles as a group with nothing inside
    /// ([`adv::repeat`]; an unquantified one is upstream's `(*FAIL)`).
    pub(crate) fn check_guard_below(&self) -> (r: Result<(), CompileError>)
        ensures
            self.guard is None ==> r is Ok,
            r matches Err(e) ==> e == (CompileError { code: codes::ERROR_PARENTHESES_STACK_CHECK, offset: 0 }),
    {
        match &self.guard {
            Some(g) => {
                if g.check(self.depth.saturating_add(1)) {
                    return Err(CompileError {
                        code: codes::ERROR_PARENTHESES_STACK_CHECK,
                        offset: 0,
                    });
                }
                Ok(())
            },
            None => Ok(()),
        }
    }

    // ---- tasks ----

    #[verifier::spinoff_prover]
    fn task(&mut self, task: Task, Tracked(m): Tracked<&mut work::Meter>, Tracked(cl): Tracked<&mut work::Meter>) -> (r: Result<
        (),
        CompileError,
    >)
        requires
            old(self).ir.wf(),
            old(self).ops_inv_with(task),
            task_reached(old(self).ir, task),
            task_ok(&old(self).prog, task),
            task_patch(old(self).prog.insts@, task),
            task_kind_ok(old(self).kinds@, task),
        ensures
            // PW7: the task's work and what it pushes are within its cost,
            // less the round that runs it, and one step per close
            // `(*ACCEPT)` emits.
            paid_closes(
                *old(self),
                *final(self),
                old(m).n,
                final(m).n,
                old(cl).n,
                final(cl).n,
                r is Ok,
                work::tcost(old(self).ir, task) - 1,
            ),
            task matches Task::Node(id) ==> (run_node(old(self).ir, id) && old(self).prog.insts@.len() + 2 < subset::CODE_MAX && item_ok(*old(self))
                ==> subset::heap_err(r)),
            task matches Task::LiteralRun { node, start, end } ==> (subset::lit_task(old(self).ir, node, start, end)
                && old(self).prog.insts@.len() + 2 < subset::CODE_MAX && old(self).prog.literals@.len() < subset::SEQ_MAX
                ==> subset::heap_err(r)),
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).ir == old(self).ir,
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            r is Ok ==> sw(final(self).ir, final(self).tasks@) < sw(old(self).ir, old(self).tasks@) + tw(old(self).ir, task)
                || (sw(final(self).ir, final(self).tasks@) == sw(old(self).ir, old(self).tasks@) + tw(old(self).ir, task)
                && sr(final(self).ir, final(self).tasks@) < sr(old(self).ir, old(self).tasks@) + tr(old(self).ir, task) + 1),
            task matches Task::Node(id) ==> (r is Ok ==> entered_run(*old(self), *final(self), id)),
            task matches Task::LiteralRun { node, start, end } ==> (r is Ok ==> ran_literal(*old(self), *final(self), node, start, end)),
            task matches Task::Node(id) ==> (gnode_ready(*old(self), id) ==> subset::heap_err(r)),
            task matches Task::Node(id) ==> (r is Ok ==> gentered(*old(self), *final(self), id)),
            task matches Task::AltNext { node, index, split, base } ==> (alt_ready(*old(self), node, index, split)
                ==> subset::heap_err(r) && (r is Ok ==> alt_nexted(*old(self), *final(self), node, index, split, base))),
            task matches Task::AltEnd { base, then } ==> (!then && end_ready(*old(self), base) ==> subset::heap_err(r) && (r is Ok
                ==> alt_ended(*old(self), *final(self), base))),
            task is GroupExit ==> (old(self).depth > 0 ==> r is Ok) && (r is Ok ==> *final(self) == (Compiler {
                depth: (old(self).depth - 1) as u32,
                ..*old(self)
            })),
            task matches Task::CaptureEnd { group, reg, .. } ==> (cend_ready(*old(self)) ==> subset::heap_err(r) && (r is Ok
                ==> cended(*old(self), *final(self), group, reg))),
            task matches Task::LoopEnd(Loop::Optional { split, greedy }) ==> (split < old(self).prog.insts@.len()
                && old(self).prog.insts@.len() < subset::CODE_MAX ==> r is Ok) && (r is Ok ==> opt_ended(
                *old(self),
                *final(self),
                split,
                greedy,
            )),
            r is Ok && task is Node ==> lead::lead_step(
                old(self).ir,
                old(self).prog.insts@,
                old(self).tasks@,
                old(self).exits@,
                task,
                final(self).prog.insts@,
                final(self).tasks@,
                final(self).exits@,
            ),
            r is Ok && !(task is Node) ==> lead::post_step(
                old(self).ir,
                old(self).prog.insts@,
                old(self).tasks@,
                old(self).exits@,
                task,
                final(self).prog.insts@,
                final(self).tasks@,
                final(self).exits@,
            ),
    {
        let ghost (i0, t0, e0) = (self.prog.insts@, self.tasks@, self.exits@);
        let ghost lead_on = crate::linear::lead_only(self.ir) && lead::post(self.ir, i0, t0.push(task), e0);
        proof {
            if lead_on {
                lead::lemma_top(self.ir, i0, t0, e0, task);
            }
            // Only an `Adv` task patches a `LookStart`, and only an `Adv` task
            // or an `AtomicEnd` closes a begin.
            // A `CaptureEnd` still counts as waiting until its `Capture` closes
            // its frame ([`Compiler::capture_end`]).
            if !(task is Adv) && closer(task) is None && !(task is CaptureEnd) {
                lemma_looks_drop(self.prog.insts@, self.tasks@, task);
                lemma_balance_drop(self.prog.insts@, self.tasks@, task);
                lemma_caps_drop(self.prog.insts@, self.tasks@, task);
                lemma_frames_drop(self.prog.insts@, self.tasks@, task, self.exits@, self.adv.exits@, self.frames@);
                lemma_opens_drop(self.adv.open@, self.tasks@, task);
                lemma_nest_task(self.prog.insts@, self.tasks@, task, self.frames@);
                lemma_calls_task(self.prog.insts@, self.tasks@, task, self.frames@, self.adv.starts@, self.adv.calls@);
            }
        }
        match task {
            Task::Node(id) => self.enter(id, Tracked(m), Tracked(cl)),
            Task::Emit(inst) => match self.emit(inst) {
                Ok(_) => {
                    proof {
                        if lead_on {
                            lead::lemma_drop(self.ir, i0, t0, e0, task);
                            lead::lemma_emit(self.ir, i0, t0, e0, -1, inst);
                        }
                    }
                    Ok(())
                },
                Err(e) => Err(e),
            },
            Task::LiteralRun { node, start, end } => self.literal_run(node, start, end, Tracked(m)),
            Task::AltNext {
                node,
                index,
                split,
                base,
            } => self.alt_next(node, index, split, base),
            Task::AltEnd { base, then } => self.alt_end(base, then, Tracked(m)),
            Task::CaptureEnd { group, reg, .. } => {
                proof {
                    // The group's entry is the last on the list of open groups.
                    assert(self.tasks@.push(task).drop_last() =~= self.tasks@);
                    assert(self.adv.open@.len() > 0 && self.adv.open@.last() == Some((group, reg))) by {
                        reveal(opens_ok);
                    }
                }
                let called = adv::capture_close(self, group, Ghost(task))?;
                self.capture_end(group, reg, Ghost(task), called)
            },
            Task::GroupExit => {
                self.depth = match self.depth.checked_sub(1) {
                    Some(d) => d,
                    None => return Err(internal()),
                };
                proof {
                    if lead_on {
                        lead::lemma_drop(self.ir, i0, t0, e0, task);
                    }
                }
                Ok(())
            },
            Task::LoopEnd(l) => self.loop_end(l),
            Task::Adv(t) => adv::task(self, t, Tracked(m)),
        }
    }

    /// [`Compiler::enter`] on a one-character node: its instruction
    /// ([`Compiler::one_item`]), emitted.
    #[verifier::spinoff_prover]
    fn enter_item(&mut self, id: NodeId, node: &Node, Tracked(m): Tracked<&mut work::Meter>) -> (r: Result<(), CompileError>)
        requires
            old(self).ir.wf(),
            old(self).ops_inv(),
            prov::reached_by(old(self).ir, id.spec_index() as int),
            id.spec_index() < old(self).ir.nodes@.len() && old(self).ir.nodes@[id.spec_index() as int] == *node,
            node.kind is Literal || node.kind is CaselessLiteral || node.kind is Class || node.kind is Property
                || node.kind is AnyChar || node.kind is AnyNotNewline || node.kind is AnyCodeUnit || node.kind is AnyNewline
                || node.kind is ExtendedGrapheme,
        ensures
            final(m).n <= old(m).n + 4 + work::own(old(self).ir.nodes@, id.spec_index() as int),
            r is Ok ==> cpot(*final(self)) == cpot(*old(self)),
            run_node(old(self).ir, id) && old(self).prog.insts@.len() + 2 < subset::CODE_MAX && item_ok(*old(self)) ==> subset::heap_err(r),
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            r is Ok ==> sw(final(self).ir, final(self).tasks@) < sw(old(self).ir, old(self).tasks@) + cw(old(self).ir, id),
            r is Ok ==> entered_run(*old(self), *final(self), id),
            gnode_ready(*old(self), id) ==> subset::heap_err(r),
            r is Ok ==> gentered(*old(self), *final(self), id),
            r is Ok ==> lead::lead_step(
                old(self).ir,
                old(self).prog.insts@,
                old(self).tasks@,
                old(self).exits@,
                Task::Node(id),
                final(self).prog.insts@,
                final(self).tasks@,
                final(self).exits@,
            ),
    {
        // The token is read through `one_item` and the lemmas.
        hide(cg_pcre2_syntax::subset::item_tok);
        let ghost k = id.spec_index() as int;
        let ghost (i0, t0, e0) = (self.prog.insts@, self.tasks@, self.exits@);
        proof {
            assert(children_below(&self.ir.nodes@[k].kind, k));
            lemma_cw_pos(self.ir, id);
        }
        let ghost p0 = self.prog;
        let inst = self.one_item(id, node, Tracked(m))?;
        let ghost p1 = self.prog;
        self.emit(inst)?;
        proof {
            lead::lemma_item_next(inst, i0.len() as int);
            lead::lemma_enter_emit(self.ir, i0, t0, e0, id, inst);
            if cg_pcre2_syntax::subset::ir_item(&node.kind) && item_ok(*old(self)) {
                lemma_item_classes(p0, p1, self.prog, *node);
                cg_pcre2_syntax::subset::lemma_ntok(*node);
                cg_pcre2_syntax::subset::lemma_item_tok_one(*node);
                assert(self.prog.insts@ =~= p0.insts@ + subset::tok_code(cg_pcre2_syntax::subset::inode_tok(self.ir.nodes@, k), p0.classes@.len() as int));
            }
        }
        Ok(())
    }

    #[verifier::spinoff_prover]
    fn enter(&mut self, id: NodeId, Tracked(m): Tracked<&mut work::Meter>, Tracked(cl): Tracked<&mut work::Meter>) -> (r: Result<
        (),
        CompileError,
    >)
        requires
            old(self).ir.wf(),
            old(self).ops_inv(),
            prov::reached_by(old(self).ir, id.spec_index() as int),
        ensures
            paid_closes(
                *old(self),
                *final(self),
                old(m).n,
                final(m).n,
                old(cl).n,
                final(cl).n,
                r is Ok,
                work::tcost(old(self).ir, Task::Node(id)) - 1,
            ),
            run_node(old(self).ir, id) && old(self).prog.insts@.len() + 2 < subset::CODE_MAX && item_ok(*old(self)) ==> subset::heap_err(r),
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).ir == old(self).ir,
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            r is Ok ==> sw(final(self).ir, final(self).tasks@) < sw(old(self).ir, old(self).tasks@) + cw(old(self).ir, id),
            r is Ok ==> entered_run(*old(self), *final(self), id),
            gnode_ready(*old(self), id) ==> subset::heap_err(r),
            r is Ok ==> gentered(*old(self), *final(self), id),
            r is Ok ==> lead::lead_step(
                old(self).ir,
                old(self).prog.insts@,
                old(self).tasks@,
                old(self).exits@,
                Task::Node(id),
                final(self).prog.insts@,
                final(self).tasks@,
                final(self).exits@,
            ),
    {
        // The arena's shape is read once, below; unfolded, its quantifier
        // fires on every node the proofs name.
        hide(Ir::wf);
        proof {
            work::lemma_usz(self.ir.nodes@, id.spec_index() as int);
        }
        let node = self.node(id)?;
        let ghost k = id.spec_index() as int;
        let ghost (i0, t0, e0) = (self.prog.insts@, self.tasks@, self.exits@);
        proof {
            work::lemma_children_below(self.ir, k);
            lemma_cw_pos(self.ir, id);
            work::lemma_node_share(self.ir, k);
        }
        match &node.kind {
            NodeKind::Empty => {
                proof {
                    lead::lemma_enter_inner(self.ir, i0, t0, e0, id, i0, t0, e0);
                }
            },
            NodeKind::Literal(_)
            | NodeKind::CaselessLiteral(_)
            | NodeKind::Class(_)
            | NodeKind::Property(_)
            | NodeKind::AnyChar
            | NodeKind::AnyNotNewline
            | NodeKind::AnyCodeUnit
            | NodeKind::AnyNewline
            | NodeKind::ExtendedGrapheme => {
                self.enter_item(id, node, Tracked(m))?;
            },
            NodeKind::Assertion(a) => {
                let inst = anchor(*a, node);
                self.emit(inst)?;
                proof {
                    lead::lemma_enter_emit(self.ir, i0, t0, e0, id, inst);
                }
            },
            NodeKind::ResetMatchStart => {
                adv::reset_match_start(self)?;
                self.emit(Inst::SetStart)?;
                proof {
                    lead::lemma_enter_odd(self.ir, id);
                }
            },
            NodeKind::Concat(items) => {
                proof {
                    lemma_items_lighter(self.ir, k, items@);
                    assert(items_in(self.ir, items@));
                    lemma_kids_reached(self.ir, k, items@);
                    assert forall|i: int| 0 <= i < items@.len() implies (#[trigger] items@[i]).spec_index() < id.spec_index() by {
                        assert(child_seq(&self.ir.nodes@[k].kind)[i] == items@[i]);
                    }
                }
                self.concat(id, items, Tracked(m))?;
                proof {
                    lead::lemma_enter_concat(self.ir, i0, t0, e0, id, items@, self.tasks@);
                }
            },
            NodeKind::Alternation(alts) => {
                proof {
                    lemma_items_lighter(self.ir, k, alts@);
                    lemma_kids_reached(self.ir, k, alts@);
                    assert forall|i: int| 0 <= i < alts@.len() implies (#[trigger] alts@[i]).spec_index() < id.spec_index() by {
                        assert(child_seq(&self.ir.nodes@[k].kind)[i] == alts@[i]);
                    }
                }
                self.alternation(id, alts)?;
                proof {
                    lead::lemma_enter_inner(self.ir, i0, t0, e0, id, self.prog.insts@, self.tasks@, self.exits@);
                }
            },
            NodeKind::Group(_) | NodeKind::Capture { .. } | NodeKind::Repeat(_) => {
                self.enter_nest(Ghost(id), node, Tracked(m))?;
            },
            NodeKind::Atomic(_)
            | NodeKind::Lookaround(_)
            | NodeKind::ScanSubstring { .. }
            | NodeKind::ScriptRun { .. }
            | NodeKind::Conditional(_)
            | NodeKind::Backref(_)
            | NodeKind::Recurse(_)
            | NodeKind::Verb(_)
            | NodeKind::Callout(_) => {
                adv::enter(self, id, node, Tracked(m), Tracked(cl))?;
                proof {
                    lead::lemma_enter_odd(self.ir, id);
                }
            },
        }
        Ok(())
    }

    /// [`Compiler::enter`] on a node with one child: a group, a capture
    /// group or a repeat. Its own function so that each query stays
    /// within its share (#1406).
    #[verifier::spinoff_prover]
    fn enter_nest(&mut self, Ghost(id): Ghost<NodeId>, node: &Node, Tracked(m): Tracked<&mut work::Meter>) -> (r: Result<(), CompileError>)
        requires
            old(self).ir.wf(),
            old(self).ops_inv(),
            prov::reached_by(old(self).ir, id.spec_index() as int),
            id.spec_index() < old(self).ir.nodes@.len() && old(self).ir.nodes@[id.spec_index() as int] == *node,
            node.kind is Group || node.kind is Capture || node.kind is Repeat,
        ensures
            paid(*old(self), *final(self), old(m).n, final(m).n, r is Ok, work::tcost(old(self).ir, Task::Node(id)) - 1),
            run_node(old(self).ir, id) && old(self).prog.insts@.len() + 2 < subset::CODE_MAX && item_ok(*old(self)) ==> subset::heap_err(r),
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            r is Ok ==> sw(final(self).ir, final(self).tasks@) < sw(old(self).ir, old(self).tasks@) + cw(old(self).ir, id),
            r is Ok ==> entered_run(*old(self), *final(self), id),
            gnode_ready(*old(self), id) ==> subset::heap_err(r),
            r is Ok ==> gentered(*old(self), *final(self), id),
            r is Ok ==> lead::lead_step(
                old(self).ir,
                old(self).prog.insts@,
                old(self).tasks@,
                old(self).exits@,
                Task::Node(id),
                final(self).prog.insts@,
                final(self).tasks@,
                final(self).exits@,
            ),
    {
        hide(Ir::wf);
        let ghost k = id.spec_index() as int;
        let ghost (i0, t0, e0) = (self.prog.insts@, self.tasks@, self.exits@);
        proof {
            work::lemma_children_below(self.ir, k);
            lemma_cw_pos(self.ir, id);
            work::lemma_node_share(self.ir, k);
        }
        match &node.kind {
            NodeKind::Group(child) => {
                proof {
                    lemma_one_lighter(self.ir, *child, id);
                    prov::lemma_reached_child(self.ir, k, *child);
                    work::lemma_one_share(self.ir, k, *child);
                }
                self.enter_group()?;
                self.push(Task::Node(*child))?;
                proof {
                    if crate::linear::lead_only(self.ir) && lead::post(self.ir, i0, t0, e0) && lead::kids_ok(self.ir, i0, node.kind) {
                        lead::lemma_group_step(self.ir, i0, t0, e0, node.kind, *child);
                    }
                    lead::lemma_enter_inner(self.ir, i0, t0, e0, id, self.prog.insts@, self.tasks@, self.exits@);
                }
            },
            NodeKind::Capture { group, child } => {
                proof {
                    lemma_one_lighter(self.ir, *child, id);
                    prov::lemma_reached_child(self.ir, k, *child);
                    work::lemma_one_share(self.ir, k, *child);
                }
                self.enter_group()?;
                let (reg, start) = self.reg(false)?;
                // A group number outside 1..=captures breaks the IR's own
                // invariant. The `CaptureEnd` waits before the start is
                // recorded, so a call's target is always a frame's.
                if *group == 0 || *group > self.prog.captures {
                    return Err(internal());
                }
                self.push(Task::CaptureEnd { group: *group, reg, start })?;
                adv::capture_open(self, *group, reg, start)?;
                self.push(Task::Node(*child))?;
                proof {
                    if crate::linear::lead_only(self.ir) && lead::post(self.ir, i0, t0, e0) && lead::kids_ok(self.ir, i0, node.kind) {
                        lead::lemma_capture_step(
                            self.ir,
                            i0,
                            t0,
                            e0,
                            node.kind,
                            *child,
                            Inst::RegSavePos { reg },
                            Task::CaptureEnd { group: *group, reg, start },
                        );
                    }
                    lead::lemma_enter_inner(self.ir, i0, t0, e0, id, self.prog.insts@, self.tasks@, self.exits@);
                }
            },
            NodeKind::Repeat(r) => {
                proof {
                    lemma_one_lighter(self.ir, r.child, id);
                    prov::lemma_reached_child(self.ir, k, r.child);
                    work::lemma_one_share(self.ir, k, r.child);
                    work::lemma_own(self.ir.nodes@, k);
                    if cg_pcre2_syntax::subset::ir_pitem(self.ir, k) && item_ok(*old(self)) && old(self).prog.insts@.len() + 2 < subset::CODE_MAX {
                        assert(rep_ok(*old(self), *r));
                    }
                }
                let ghost c0 = *self;
                self.repeat(r, Tracked(m))?;
                proof {
                    if cg_pcre2_syntax::subset::ir_pitem(self.ir, k) && item_ok(c0) && c0.prog.insts@.len() + 2 < subset::CODE_MAX {
                        let child = self.ir.nodes@[r.child.spec_index() as int];
                        assert(cg_pcre2_syntax::subset::inode_tok(self.ir.nodes@, k) == Tok::Rep(Box::new(cg_pcre2_syntax::subset::rep_tok(cg_pcre2_syntax::subset::ntok(child), child.options.compile)), r.min, r.max, r.greed));
                    }
                    lead::lemma_enter_inner(self.ir, i0, t0, e0, id, self.prog.insts@, self.tasks@, self.exits@);
                }
            },
            // Not one of the three, which the precondition rules out.
            _ => return Err(internal()),
        }
        Ok(())
    }

    /// The one instruction a one-character node compiles to (a character,
    /// caseless character, class, property, `.`, `\C`, `\R` or `\X`), with
    /// what it needs added to the side tables. Each is an item a
    /// `RepeatOne` can repeat. Its own prover, to keep its rlimit share
    /// within verus/RLIMIT's max-share.
    #[verifier::spinoff_prover]
    fn one_item(&mut self, id: NodeId, node: &Node, Tracked(m): Tracked<&mut work::Meter>) -> (r: Result<Inst, CompileError>)
        requires
            old(self).ops_inv(),
            id.spec_index() < old(self).ir.nodes@.len() && old(self).ir.nodes@[id.spec_index() as int] == *node,
        ensures
            final(m).n <= old(m).n + 4 + work::own(old(self).ir.nodes@, id.spec_index() as int),
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            r matches Ok(i) ==> ops_ok(&final(self).prog, i),
            r matches Ok(i) ==> i.repeatable() || (node.kind is ExtendedGrapheme && i is ExtGrapheme),
            r matches Ok(i) ==> (prov::traced(i) ==> prov::item_from(
                final(self).ir,
                final(self).prog.classes@,
                final(self).prog.literals@,
                final(self).prog.sets@,
                id.spec_index() as int,
                i,
            )),
            final(self).prov == old(self).prov,
            final(self).prog.insts@ == old(self).prog.insts@,
            final(self).tasks == old(self).tasks,
            final(self).exits == old(self).exits,
            final(self).adv == old(self).adv,
            final(self).kinds == old(self).kinds,
            final(self).ir == old(self).ir,
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            final(self).prog.utf == old(self).prog.utf,
            final(self).depth == old(self).depth,
            cg_pcre2_syntax::subset::ir_item(&node.kind) && !(node.kind is Class) ==> r == Ok::<Inst, CompileError>(subset::item_inst(
                cg_pcre2_syntax::subset::item_tok(*node),
                old(self).prog.classes@.len() as int,
            )) && final(self).prog == old(self).prog,
            node.kind matches NodeKind::Class(set) ==> (subset::low_set(&*set) && !old(self).prog.utf && U::WIDTH == Width::W8
                && cg_pcre2_syntax::subset::gshapes(old(self).ir.class_shapes@) && old(self).prog.tables@
                == crate::tables::default_block() && old(self).prog.classes@.len() < subset::SEQ_MAX
                && cg_pcre2_syntax::subset::shapes_ok(old(self).ir.nodes@, old(self).ir.class_shapes@) && id.spec_index() < old(self).ir.nodes@.len()
                && old(self).ir.nodes@[id.spec_index() as int] == *node ==> {
                &&& subset::heap_err(r)
                &&& r is Ok ==> {
                    &&& r == Ok::<Inst, CompileError>(Inst::Class(old(self).prog.classes@.len() as u32))
                    &&& final(self).prog.classes@.len() == old(self).prog.classes@.len() + 1
                    &&& final(self).prog.classes@.drop_last() == old(self).prog.classes@
                    &&& subset::low_class(final(self).prog.classes@.last(), &*set)
                    &&& final(self).prog.classes@.last().in_place == subset::in_place_of(subset::cls_view(*node, &*set))
                    &&& final(self).prog.classes@.last().class_op == (final(self).prog.classes@.last().in_place == InPlace::Never
                        && !cg_pcre2_syntax::subset::ir_not(&*node))
                    &&& subset::same_but_tables(&old(self).prog, &final(self).prog)
                    &&& final(self).prog.literals@ == old(self).prog.literals@
                }
            }),
            final(self).guard == old(self).guard,
    {
        let ghost nk = id.spec_index() as int;
        proof {
            work::lemma_own(self.ir.nodes@, nk);
        }
        Ok(match &node.kind {
            // Upstream compiles any character written under `(?i)` to
            // `OP_CHARI`, even one with no other case (`(?i)1`), whose
            // failure counts for the recursion loop check as a
            // `CharCaseless`'s does, not as a `Char`'s, which moves past
            // the character (#549).
            NodeKind::Literal(c) if node.options.compile & CASELESS != 0 => {
                Inst::CharCaseless(*c, *c)
            },
            NodeKind::Literal(c) => {
                let i = self.literal(*c, Tracked(m))?;
                proof {
                    assert(prov::node_in(self.ir, nk, nk));
                }
                i
            },
            NodeKind::CaselessLiteral(cc) => if cc.others.len() == 1 {
                Inst::CharCaseless(cc.c, cc.others[0])
            } else {
                let mut set = Vec::new();
                // No vector holds `usize::MAX` units, so `None` is not
                // reached; a reservation that large would fail the same way.
                let room = match cc.others.len().checked_add(1) {
                    Some(n) => n,
                    None => return Err(heap_failed()),
                };
                // One step per unit pushed or copied (PW7, #1168),
                // counted before the reservation that may fail.
                proof {
                    m.n = m.n + room as nat;
                }
                if vec_try_reserve_exact(&mut set, room).is_err() {
                    return Err(heap_failed());
                }
                crate::budget::push_within(&mut set, cc.c);
                crate::budget::extend_within(&mut set, &cc.others);
                proof {
                    // VS-cset: the set holds the node's characters.
                    assert(set@ == seq![cc.c] + cc.others@);
                    assert forall|j: int| 0 <= j < cc.others@.len() implies cc.others@.contains(#[trigger] cc.others@[j]) by {}
                    vm::spec_cset::lemma_cset_from(set@, cc.c, cc.others@, node.kind);
                }
                let ghost p0 = self.prog;
                let ghost added = set;
                let i = table(&mut self.prog.sets, set)?;
                proof {
                    lemma_inv_grows(&p0, &self.prog, self.tasks@, &self.adv);
                    prov::lemma_push_keeps(p0.sets@, added);
                    prov::lemma_items_grows(self.ir, p0.classes@, p0.literals@, p0.sets@, self.prog.classes@, self.prog.literals@, self.prog.sets@, p0.insts@, self.prov@);
                    assert(self.prog.sets@[i as int] == added);
                }
                Inst::CaselessSet(i)
            },
            // In UTF mode upstream compiles a class of every character and
            // `\p{Any}` to OP_ALLANY, which steps over the stray
            // continuation units of an unchecked subject as a dotall `.`
            // does (design 6 rule 6, #375). So do the 16- and 32-bit
            // libraries outside UTF mode, where OP_ALLANY's repeat checks
            // its minimum against the units left before taking any (#280,
            // #669). (The 8-bit library's classes keep `Inst::Class`, which
            // `any_unit_item` reads.)
            NodeKind::Class(_) if allany_item(self.ir, id, &node.kind, self.prog.utf, U::WIDTH, Tracked(m)) => {
                Inst::Any
            },
            NodeKind::Property(_) if allany_item(self.ir, id, &node.kind, self.prog.utf, U::WIDTH, Tracked(m)) => {
                Inst::Any
            },
            NodeKind::Class(set) => {
                let mut class = class(set, Tracked(m))?;
                let ghost made = class;
                let (place, op) = in_place(self.ir, id, node, set, &self.prog.tables, Tracked(m));
                class.in_place = place;
                class.class_op = op;
                let ghost p0 = self.prog;
                let ghost added = class;
                proof {
                    assert(class_ok(added));
                    if subset::low_set(set) && cg_pcre2_syntax::subset::gshapes(self.ir.class_shapes@) && self.prog.tables@
                        == crate::tables::default_block() {
                        subset::lemma_low_class_never(made, added, set);
                    }
                }
                let i = table(&mut self.prog.classes, class)?;
                proof {
                    // #2335: lowering normalized the set, so the copy's
                    // ranges are sorted.
                    assert(cg_pcre2_syntax::ir::kind_sets_wf(&self.ir.nodes@[id.spec_index() as int].kind));
                    assert(added.ranges@ == made.ranges@);
                    vm::verify::lemma_classes_sorted_push(p0.classes@, added);
                    assert(self.prog.classes@ == p0.classes@.push(added));
                    assert forall|k: int, j: int|
                        0 <= k < self.prog.classes@.len() && 0 <= j < self.prog.classes@[k].ranges@.len()
                        implies (#[trigger] self.prog.classes@[k].ranges@[j]).0 <= self.prog.classes@[k].ranges@[j].1 by {
                        if k < p0.classes@.len() {
                            assert(self.prog.classes@[k] == p0.classes@[k]);
                        } else {
                            assert(self.prog.classes@[k] == added);
                            assert(added.ranges@[j].0 <= added.ranges@[j].1);
                        }
                    }
                    lemma_inv_grows(&p0, &self.prog, self.tasks@, &self.adv);
                    assert(self.prog.classes@.drop_last() =~= p0.classes@);
                    assert(self.prog.classes@.last() == added);
                    prov::lemma_push_keeps(p0.classes@, added);
                    prov::lemma_items_grows(self.ir, p0.classes@, p0.literals@, p0.sets@, self.prog.classes@, self.prog.literals@, self.prog.sets@, p0.insts@, self.prov@);
                    assert(self.prog.classes@[i as int] == added);
                    assert forall|x: u32| x < 0x80 implies #[trigger] vm::verify::class_member(self.prog.classes@[i as int], x)
                        == set.spec_contains(x) by {
                        assert(vm::verify::class_member(made, x) == set.spec_contains(x));
                    }
                }
                Inst::Class(i)
            },
            NodeKind::Property(p) => {
                let prop = property(p.prop);
                proof {
                    // VS-prop: the item tests the node's property.
                    vm::spec_prop::lemma_prop_from(prop, *p);
                }
                Inst::Prop {
                    prop,
                    negated: p.negated,
                }
            },
            NodeKind::AnyChar => {
                Inst::Any
            },
            NodeKind::AnyNotNewline => {
                Inst::AnyNotNewline
            },
            NodeKind::AnyCodeUnit => {
                Inst::AnyUnit
            },
            NodeKind::AnyNewline => {
                Inst::AnyNewline
            },
            NodeKind::ExtendedGrapheme => {
                Inst::ExtGrapheme
            },
            _ => return Err(internal()),
        })
    }

    /// One literal character: a `Char`, or a `Literal` run for a UTF
    /// character longer than one code unit. A character `U` cannot hold
    /// is an internal error.
    fn literal(&mut self, c: u32, Tracked(m): Tracked<&mut work::Meter>) -> (r: Result<Inst, CompileError>)
        requires
            old(self).ops_inv(),
        ensures
            final(m).n <= old(m).n + 4,
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            r matches Ok(i) ==> (i is Char || i is Literal) && ops_ok(&final(self).prog, i),
            final(self).prog.insts@ == old(self).prog.insts@,
            final(self).exits == old(self).exits,
            final(self).adv == old(self).adv,
            final(self).kinds == old(self).kinds,
            final(self).prog.utf == old(self).prog.utf,
            final(self).tasks == old(self).tasks,
            final(self).ir == old(self).ir,
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            final(self).depth == old(self).depth,
            c < 0x80 ==> r == Ok::<Inst, CompileError>(Inst::Char(c)) && final(self).prog == old(self).prog,
            final(self).guard == old(self).guard,
            r matches Ok(Inst::Char(x)) ==> x == c,
            r matches Ok(Inst::Literal(i)) ==> i < final(self).prog.literals@.len() && forall|j: int|
                0 <= j < final(self).prog.literals@[i as int]@.len() && #[trigger] final(self).prog.literals@[i as int]@[j].spec_value()
                    < 0x80 ==> final(self).prog.literals@[i as int]@[j].spec_value() == c,
            final(self).prov == old(self).prov,
    {
        proof {
            U::lemma_max();
        }
        let (units, n) = char_units(c, self.prog.utf, U::WIDTH)?;
        if n == 1 {
            if U::from_value(c).is_none() {
                return Err(internal());
            }
            return Ok(Inst::Char(c));
        }
        let mut run = Vec::new();
        push_units(&mut run, &units, n, Tracked(m))?;
        let ghost p0 = self.prog;
        let ghost added = run;
        let i = table(&mut self.prog.literals, run)?;
        proof {
            lemma_inv_grows(&p0, &self.prog, self.tasks@, &self.adv);
            prov::lemma_push_keeps(p0.literals@, added);
            prov::lemma_items_grows(self.ir, p0.classes@, p0.literals@, p0.sets@, self.prog.classes@, self.prog.literals@, self.prog.sets@, p0.insts@, self.prov@);
            assert(self.prog.literals@[i as int] == added);
        }
        Ok(Inst::Literal(i))
    }

    /// True if `item` is a literal character node written with case, one
    /// a run of literal characters can hold (a caseless one is a
    /// `CharCaseless` of its own, see [`Compiler::one_item`]).
    fn is_lit(&self, item: NodeId) -> (r: bool)
        ensures
            r == (item.spec_index() < self.ir.nodes@.len()
                && self.ir.nodes@[item.spec_index() as int].kind is Literal
                && self.ir.nodes@[item.spec_index() as int].options.compile & CASELESS == 0),
    {
        match self.ir.get(item) {
            Some(n) => matches!(n.kind, NodeKind::Literal(_)) && n.options.compile & CASELESS == 0,
            None => false,
        }
    }

    /// A sequence: runs of two or more literal characters written with
    /// case become one `Literal`.
    fn concat(&mut self, id: NodeId, items: &[NodeId], Tracked(m): Tracked<&mut work::Meter>) -> (r: Result<(), CompileError>)
        requires
            old(self).ops_inv(),
            prov::reached_by(old(self).ir, id.spec_index() as int),
            forall|i: int| 0 <= i < items@.len() ==> prov::reached_by(old(self).ir, (#[trigger] items@[i]).spec_index() as int),
            forall|i: int| 0 <= i < items@.len() ==> (#[trigger] items@[i]).spec_index() < id.spec_index(),
        ensures
            paid(*old(self), *final(self), old(m).n, final(m).n, r is Ok,
                (8 * work::rsum(old(self).ir.nodes@, id.spec_index() as int, items@, 0)) as int),
            subset::heap_err(r),
            final(self).depth == old(self).depth && final(self).exits == old(self).exits,
            r is Ok ==> final(self).ops_inv(),
            final(self).ir == old(self).ir,
            final(self).prog == old(self).prog,
            r is Ok ==> sw(final(self).ir, final(self).tasks@) <= sw(old(self).ir, old(self).tasks@) + csum(old(self).ir, items@),
            final(self).adv == old(self).adv,
            r is Ok && items@.len() >= 2 && items_in(old(self).ir, items@) ==> final(self).tasks@
                == old(self).tasks@ + seg_stack(id, items@, ntoks(old(self).ir, items@), 0),
            final(self).guard == old(self).guard,
            r is Ok ==> lead::concat_pushes(old(self).ir, id, items@, old(self).tasks@, final(self).tasks@),
    {
        let ghost seqp = items@.len() >= 2 && items_in(self.ir, items@);
        let ghost ks = ntoks(self.ir, items@);
        let ghost tk0 = self.tasks@;
        // Tasks run last in, first out: push the items from the end.
        let mut end = items.len();
        proof {
            if seqp {
                assert(self.tasks@ + seg_stack(id, items@, ks, end as int) =~= self.tasks@);
            }
        }
        while end > 0
            invariant
                tk0 == old(self).tasks@,
                lead::concat_from(self.ir, id, items@, tk0, self.tasks@, end as int),
                seqp == (items@.len() >= 2 && items_in(self.ir, items@)),
                ks == ntoks(self.ir, items@),
                self.adv == old(self).adv,
                self.depth == old(self).depth && self.exits == old(self).exits,
                self.guard == old(self).guard,
                seqp ==> seg_start(ks, end as int) && self.tasks@ == old(self).tasks@ + seg_stack(id, items@, ks, end as int),
                end <= items@.len(),
                self.ir == old(self).ir,
                self.prog == old(self).prog,
                self.ops_inv(),
                sw(self.ir, self.tasks@) <= sw(old(self).ir, old(self).tasks@) + tail(self.ir, items@, end as int),
                prov::reached_by(old(self).ir, id.spec_index() as int),
                forall|i: int| 0 <= i < items@.len() ==> prov::reached_by(old(self).ir, (#[trigger] items@[i]).spec_index() as int),
                forall|i: int| 0 <= i < items@.len() ==> (#[trigger] items@[i]).spec_index() < id.spec_index(),
                m.n + work::phi(self.ir, self.tasks@) <= old(m).n + work::phi(old(self).ir, old(self).tasks@) + 8 * work::rsum(
                    self.ir.nodes@,
                    id.spec_index() as int,
                    items@,
                    end as int,
                ),
            decreases end,
        {
            // PW7: the round, counted before anything in it can fail.
            proof {
                m.n = m.n + 1;
                work::lemma_rsum_range(self.ir.nodes@, id.spec_index() as int, items@, 0, end as int);
                work::lemma_rsum(self.ir.nodes@, id.spec_index() as int, items@, end - 1);
                work::lemma_csz(self.ir.nodes@, id.spec_index() as int, items@[end - 1]);
            }
            let last = match items.get(end - 1) {
                Some(l) => *l,
                None => return Err(internal()),
            };
            proof {
                lemma_tail_step(self.ir, items@, end - 1);
            }
            if !self.is_lit(last) {
                let ghost t0 = self.tasks@;
                self.push(Task::Node(last))?;
                proof {
                    lead::lemma_concat_node(self.ir, id, items@, tk0, t0, end as int);
                    if seqp {
                        assert(!subset::lit_at(ks, end - 1));
                        lemma_seg_push_one(id, items@, ks, end - 1);
                        assert(self.tasks@ =~= old(self).tasks@ + seg_stack(id, items@, ks, end - 1));
                    }
                }
                end -= 1;
                continue;
            }
            let mut start = end - 1;
            while start > 0 && match items.get(start - 1) {
                Some(i) => self.is_lit(*i),
                None => false,
            }
                invariant
                    start < end,
                    end <= items@.len(),
                    tk0 == old(self).tasks@,
                    lead::concat_from(self.ir, id, items@, tk0, self.tasks@, end as int),
                    lead::is_lit_spec(self.ir, items@[start as int]),
                    last == items@[end - 1],
                    self.adv == old(self).adv,
                    self.depth == old(self).depth && self.exits == old(self).exits,
                    self.guard == old(self).guard,
                    seqp == (items@.len() >= 2 && items_in(self.ir, items@)),
                    ks == ntoks(self.ir, items@),
                    seqp ==> seg_start(ks, end as int) && self.tasks@ == old(self).tasks@ + seg_stack(id, items@, ks, end as int),
                    seqp ==> forall|k: int| start <= k < end ==> subset::lit_at(ks, k),
                    self.ir == old(self).ir,
                    self.prog == old(self).prog,
                    self.ops_inv(),
                    sw(self.ir, self.tasks@) <= sw(old(self).ir, old(self).tasks@) + tail(self.ir, items@, end as int),
                    prov::reached_by(old(self).ir, id.spec_index() as int),
                    forall|i: int| 0 <= i < items@.len() ==> prov::reached_by(old(self).ir, (#[trigger] items@[i]).spec_index() as int),
                    forall|i: int| 0 <= i < items@.len() ==> (#[trigger] items@[i]).spec_index() < id.spec_index(),
                    m.n + work::phi(self.ir, self.tasks@) <= old(m).n + work::phi(old(self).ir, old(self).tasks@) + 8
                        * work::rsum(self.ir.nodes@, id.spec_index() as int, items@, end as int) + (end - start),
                decreases start,
            {
                start -= 1;
                proof {
                    m.n = m.n + 1;
                }
            }
            proof {
                work::lemma_rsum_range(self.ir.nodes@, id.spec_index() as int, items@, start as int, end as int);
                work::lemma_rsum_range(self.ir.nodes@, id.spec_index() as int, items@, 0, start as int);
                lemma_tail_mono(self.ir, items@, start as int, end as int);
                if seqp {
                    assert(start == 0 || !subset::lit_at(ks, start - 1));
                    lemma_seg_push_run(id, items@, ks, start as int, end as int);
                }
            }
            let ghost t1 = self.tasks@;
            if end - start == 1 {
                self.push(Task::Node(last))?;
            } else {
                self.push(Task::LiteralRun {
                    node: id,
                    start,
                    end,
                })?;
            }
            proof {
                lead::lemma_concat_run(self.ir, id, items@, tk0, t1, end as int, start as int, self.tasks@.last());
                assert(self.tasks@ == t1.push(self.tasks@.last()));
                if seqp {
                    assert(self.tasks@ =~= old(self).tasks@ + seg_stack(id, items@, ks, start as int));
                }
            }
            end = start;
        }
        proof {
            lemma_tail_all(self.ir, items@);
            lead::lemma_concat_done(self.ir, id, items@, tk0, self.tasks@);
        }
        Ok(())
    }

    fn literal_run(&mut self, node: NodeId, start: usize, end: usize, Tracked(m): Tracked<&mut work::Meter>) -> (r: Result<(), CompileError>)
        requires
            old(self).ops_inv(),
            prov::reached_by(old(self).ir, node.spec_index() as int),
        ensures
            paid(*old(self), *final(self), old(m).n, final(m).n, r is Ok, work::tcost(old(self).ir, Task::LiteralRun { node, start, end }) - 1),
            subset::lit_task(old(self).ir, node, start, end) && old(self).prog.insts@.len() + 2 < subset::CODE_MAX
                && old(self).prog.literals@.len() < subset::SEQ_MAX ==> subset::heap_err(r),
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).tasks == old(self).tasks,
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            r is Ok ==> ran_literal(*old(self), *final(self), node, start, end),
            final(self).guard == old(self).guard,
            r is Ok ==> lead::post_step(
                old(self).ir,
                old(self).prog.insts@,
                old(self).tasks@,
                old(self).exits@,
                Task::LiteralRun { node, start, end },
                final(self).prog.insts@,
                final(self).tasks@,
                final(self).exits@,
            ),
    {
        let ghost run_case = subset::lit_task(self.ir, node, start, end);
        let ghost (i0, t0, e0) = (self.prog.insts@, self.tasks@, self.exits@);
        let NodeKind::Concat(whole) = &self.node(node)?.kind else {
            return Err(internal());
        };
        let ghost ks = ntoks(self.ir, whole@);
        let items = match whole.get(start..end) {
            Some(s) => s,
            None => return Err(internal()),
        };
        if items.is_empty() {
            return Err(internal());
        }
        let mut run: Vec<U> = Vec::new();
        // A capacity hint: one unit per character, outside UTF.
        let _ = run.try_reserve(items.len());
        let mut k = 0;
        while k < items.len()
            invariant
                self.ir == old(self).ir,
                self.prog == old(self).prog,
                self.tasks == old(self).tasks,
                self.adv == old(self).adv,
                k <= items@.len(),
                k > 0 ==> run@.len() > 0,
                run_case == subset::lit_task(old(self).ir, node, start, end),
                self.depth == old(self).depth && self.exits == old(self).exits,
                self.guard == old(self).guard,
                ks == ntoks(self.ir, whole@),
                run_case ==> self.ir.nodes@[node.spec_index() as int].kind == NodeKind::Concat(*whole),
                run_case ==> items@ == whole@.subrange(start as int, end as int) && start < end <= whole@.len(),
                run_case ==> subset::unit_values(run@) == subset::kind_chars(ks, start as int, start + k),
                node.spec_index() < self.ir.nodes@.len(),
                self.ir.nodes@[node.spec_index() as int].kind == NodeKind::Concat(*whole),
                start <= end <= whole@.len(),
                items@ == whole@.subrange(start as int, end as int),
                prov::reached_by(old(self).ir, node.spec_index() as int),
                forall|j: int| 0 <= j < run@.len() && #[trigger] run@[j].spec_value() < 0x80 ==> prov::lit_in(
                    self.ir,
                    node.spec_index() as int,
                    run@[j].spec_value(),
                ),
                m.n <= old(m).n + 5 * k,
            decreases items@.len() - k,
        {
            // PW7: the round, counted before anything in it can fail.
            proof {
                m.n = m.n + 1;
            }
            let ghost run0 = run@;
            proof {
                if run_case {
                    assert(items@[k as int] == whole@[start + k]);
                    assert(whole@[start + k].spec_index() < self.ir.nodes@.len());
                    assert(cg_pcre2_syntax::subset::ir_ascii(&self.ir.nodes@[whole@[start + k].spec_index() as int].kind));
                }
            }
            let NodeKind::Literal(c) = self.node(items[k])?.kind else {
                return Err(internal());
            };
            push_char(&mut run, c, self.prog.utf, Tracked(m))?;
            proof {
                let m = items@[k as int].spec_index() as int;
                assert(whole@[start + k] == items@[k as int]);
                assert(prov::node_in(self.ir, node.spec_index() as int, m));
                assert(prov::lit_in(self.ir, node.spec_index() as int, c));
                assert forall|j: int| 0 <= j < run@.len() && #[trigger] run@[j].spec_value() < 0x80 implies prov::lit_in(
                    self.ir,
                    node.spec_index() as int,
                    run@[j].spec_value(),
                ) by {
                    if j < run0.len() {
                        assert(run@[j] == run@.subrange(0, run0.len() as int)[j]);
                    }
                }
                if run_case {
                    assert(cg_pcre2_syntax::subset::ir_ascii(&self.ir.nodes@[whole@[start + k].spec_index() as int].kind));
                    assert(ks[start + k] == Tok::Char(c));
                    assert(run@ =~= run0.push(run@[run0.len() as int]));
                    assert(subset::unit_values(run@) =~= subset::unit_values(run0).push(c));
                    assert(subset::kind_chars(ks, start as int, start + k + 1) =~= subset::kind_chars(ks, start as int, start + k).push(c));
                }
            }
            k += 1;
        }
        let ghost p0 = self.prog;
        let ghost added = run;
        let i = table(&mut self.prog.literals, run)?;
        proof {
            lemma_inv_grows(&p0, &self.prog, self.tasks@, &self.adv);
            prov::lemma_push_keeps(p0.literals@, added);
            prov::lemma_items_grows(self.ir, p0.classes@, p0.literals@, p0.sets@, self.prog.classes@, self.prog.literals@, self.prog.sets@, p0.insts@, self.prov@);
            assert(self.prog.literals@[i as int] == added);
            assert(prov::item_from(self.ir, self.prog.classes@, self.prog.literals@, self.prog.sets@, node.spec_index() as int, Inst::Literal(i)));
        }
        self.emit(Inst::Literal(i))?;
        proof {
            let cur = Task::LiteralRun { node, start, end };
            if crate::linear::lead_only(self.ir) && lead::post(self.ir, i0, t0.push(cur), e0) {
                assert(p0.insts@ == i0);
                lead::lemma_drop(self.ir, i0, t0, e0, cur);
                lead::lemma_emit(self.ir, i0, t0, e0, -1, Inst::Literal(i));
            }
        }
        proof {
            if run_case {
                assert(self.prog.literals@ == p0.literals@.push(added));
                assert(self.prog.literals@[p0.literals@.len() as int] == added);
            }
        }
        Ok(())
    }

    fn alternation(&mut self, id: NodeId, alts: &[NodeId]) -> (r: Result<(), CompileError>)
        requires
            alts@ == crate::compile::alts(old(self).ir, id),
            old(self).ops_inv(),
            prov::reached_by(old(self).ir, id.spec_index() as int),
            forall|i: int| 0 <= i < alts@.len() ==> prov::reached_by(old(self).ir, (#[trigger] alts@[i]).spec_index() as int),
            forall|i: int| 0 <= i < alts@.len() ==> (#[trigger] alts@[i]).spec_index() < id.spec_index(),
        ensures
            r is Ok ==> cpot(*final(self)) <= cpot(*old(self)) + 8 * work::rsum(old(self).ir.nodes@, id.spec_index() as int, alts@, 0),
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            r is Ok ==> sw(final(self).ir, final(self).tasks@) <= sw(old(self).ir, old(self).tasks@) + csum(old(self).ir, alts@),
            alts@.len() >= 2 && old(self).adv.then_alt@.len() == 0 && old(self).prog.insts@.len() + 2 < subset::CODE_MAX
                ==> subset::heap_err(r),
            r is Ok && alts@.len() >= 2 && old(self).adv.then_alt@.len() == 0 ==> {
                let pc = old(self).prog.insts@.len() as int;
                &&& final(self).prog.insts@ == old(self).prog.insts@.push(Inst::Split { first: (pc + 1) as u32, second: 0 })
                &&& final(self).tasks@ == old(self).tasks@.push(
                    Task::AltNext { node: id, index: 0, split: pc as u32, base: old(self).exits@.len() as usize },
                ).push(Task::Node(alts@[0]))
                &&& subset::same_but_code(&old(self).prog, &final(self).prog)
                &&& final(self).prog.literals@ == old(self).prog.literals@
                &&& final(self).adv == old(self).adv
                &&& final(self).depth == old(self).depth && final(self).exits == old(self).exits
            },
            final(self).guard == old(self).guard,
            r is Ok && crate::linear::lead_only(old(self).ir) && lead::post(old(self).ir, old(self).prog.insts@, old(self).tasks@, old(self).exits@)
                && lead::kids_ok(old(self).ir, old(self).prog.insts@, old(self).ir.nodes@[id.spec_index() as int].kind) ==> lead::post(
                old(self).ir,
                final(self).prog.insts@,
                final(self).tasks@,
                final(self).exits@,
            ),
    {
        let ghost (i0, t0, e0) = (self.prog.insts@, self.tasks@, self.exits@);
        let ghost lead_on = crate::linear::lead_only(self.ir) && lead::post(self.ir, i0, t0, e0) && lead::kids_ok(
            self.ir,
            i0,
            self.ir.nodes@[id.spec_index() as int].kind,
        );
        if alts.is_empty() {
            return Ok(());
        }
        proof {
            work::lemma_rsum(self.ir.nodes@, id.spec_index() as int, alts@, 0);
            work::lemma_csz(self.ir.nodes@, id.spec_index() as int, alts@[0]);
            lemma_tail_all(self.ir, alts@);
            lemma_tail_step(self.ir, alts@, 0);
            if lead_on {
                let kind = self.ir.nodes@[id.spec_index() as int].kind;
                assert(kind is Alternation);
                assert(kind->Alternation_0@[0] == alts@[0]);
                assert(cg_pcre2_syntax::ir::is_child(&kind, alts@[0]));
            }
        }
        if alts.len() == 1 {
            proof {
                if lead_on {
                    lead::lemma_push_but(self.ir, i0, t0, e0, -1, Task::Node(alts@[0]));
                }
            }
            return self.push(Task::Node(alts[0]));
        }
        let body = match self.pc()?.checked_add(1) {
            Some(b) => b,
            None => return Err(internal()),
        };
        let split = self.emit(Inst::Split {
            first: body,
            second: 0,
        })?;
        proof {
            if lead_on {
                lead::lemma_emit_ph(self.ir, i0, t0, e0, Inst::Split { first: body, second: 0 });
            }
        }
        if self.adv.then_alt(id) {
            let ghost i1 = self.prog.insts@;
            self.emit(then_marker(Verb::ThenBranch))?;
            proof {
                if lead_on {
                    lead::lemma_emit(self.ir, i1, t0, e0, split as int, Inst::Verb { verb: Verb::ThenBranch, name: None });
                }
            }
        }
        let ghost alt_next = Task::AltNext {
            node: id,
            index: 0,
            split,
            base: self.exits.len() as usize,
        };
        proof {
            if lead_on {
                assert(self.prog.insts@[split as int] == Inst::Split { first: body, second: 0 });
                lead::lemma_but_push(self.ir, self.prog.insts@, t0, e0, split as int, alt_next);
                lead::lemma_push_but(self.ir, self.prog.insts@, t0.push(alt_next), e0, -1, Task::Node(alts@[0]));
            }
        }
        self.push(Task::AltNext {
            node: id,
            index: 0,
            split,
            base: self.exits.len(),
        })?;
        self.push(Task::Node(alts[0]))
    }

    /// An `AltEnd` task: the alternation's exit jumps from `base` on to
    /// here, after a `ThenGroupEnd` when `then`. Its own function, out of
    /// [`task`](Self::task), to keep that one within Verus's resource
    /// limit.
    #[verifier::spinoff_prover]
    fn alt_end(&mut self, base: usize, then: bool, Tracked(m): Tracked<&mut work::Meter>) -> (r: Result<(), CompileError>)
        requires
            old(self).ir.wf(),
            old(self).ops_inv(),
            old(self).ops_inv_with(Task::AltEnd { base, then }),
        ensures
            paid(*old(self), *final(self), old(m).n, final(m).n, r is Ok, 0),
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).tasks == old(self).tasks,
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            !then && end_ready(*old(self), base) ==> subset::heap_err(r),
            r is Ok && !then && end_ready(*old(self), base) ==> alt_ended(*old(self), *final(self), base),
            final(self).guard == old(self).guard,
            r is Ok ==> lead::post_step(
                old(self).ir,
                old(self).prog.insts@,
                old(self).tasks@,
                old(self).exits@,
                Task::AltEnd { base, then },
                final(self).prog.insts@,
                final(self).tasks@,
                final(self).exits@,
            ),
    {
        let ghost c0 = *self;
        let ghost lead_on = crate::linear::lead_only(self.ir) && lead::post(
            self.ir,
            self.prog.insts@,
            self.tasks@.push(Task::AltEnd { base, then }),
            self.exits@,
        );
        proof {
            if lead_on {
                lead::lemma_drop(self.ir, self.prog.insts@, self.tasks@, self.exits@, Task::AltEnd { base, then });
            }
        }
        proof {
            // What the running task's base holds of the exits from it on.
            let t = Task::AltEnd { base, then };
            let ts = self.tasks@.push(t);
            assert(ts[self.tasks@.len() as int] == t);
            assert(ts.take(self.tasks@.len() as int) =~= self.tasks@);
            assert(held(self.prog.insts@.len() as int, self.frames@, self.tasks@, self.exits@, self.adv.exits@, t));
        }
        let end = self.pc()?;
        proof {
            lemma_frames_bound(self.prog.insts@, self.tasks@, self.exits@, self.adv.exits@, self.frames@);
        }
        if then {
            let ghost i1 = self.prog.insts@;
            self.emit(then_marker(Verb::ThenGroupEnd))?;
            proof {
                if lead_on {
                    lead::lemma_emit(self.ir, i1, self.tasks@, self.exits@, -1, Inst::Verb { verb: Verb::ThenGroupEnd, name: None });
                }
            }
        }
        if base > self.exits.len() {
            return Err(internal());
        }
        let ghost ex0 = self.exits@;
        let ghost p0 = self.prog;
        let jumps = try_split_off(&mut self.exits, base)?;
        proof {
            if lead_on {
                assert(ex0 =~= self.exits@ + jumps@.subrange(0, jumps@.len() as int));
            }
            // The jumps are the alternation's: at or after the start of
            // every open frame.
            assert forall|j: int| 0 <= j < jumps@.len() implies starts_le(self.tasks@, #[trigger] jumps@[j] as int) by {
                assert(jumps@[j] == ex0[base + j]);
            }
            lemma_frames_exits(
                self.prog.insts@,
                self.tasks@,
                ex0,
                self.adv.exits@,
                self.exits@,
                self.adv.exits@,
                self.frames@,
            );
        }
        let ghost ready = !then && end_ready(c0, base);
        let mut k = 0;
        while k < jumps.len()
            invariant
                self.exits@.len() + jumps@.len() == old(self).exits@.len(),
                self.adv == old(self).adv,
                m.n == old(m).n + k,
                self.tasks == old(self).tasks,
                self.ir == old(self).ir,
                self.prog.captures == old(self).prog.captures,
                self.prog.compile_options == old(self).prog.compile_options,
                self.ops_inv(),
                grows(&old(self).prog, &self.prog),
                end <= self.prog.insts@.len(),
                forall|j: int| 0 <= j < jumps@.len() ==> jump_at(self.prog.insts@, #[trigger] jumps@[j] as int),
                forall|j: int| 0 <= j < jumps@.len() ==> starts_le(self.tasks@, #[trigger] jumps@[j] as int),
                unstraddled(self.frames@, end as int),
                k <= jumps@.len(),
                ready == (!then && end_ready(c0, base)),
                self.guard == old(self).guard,
                c0 == *old(self),
                ready ==> {
                    &&& end == c0.prog.insts@.len()
                    &&& p0 == c0.prog
                    &&& ex0 == c0.exits@
                    &&& jumps@ == ex0.subrange(base as int, ex0.len() as int)
                    &&& self.exits@ == ex0.subrange(0, base as int)
                    &&& self.prog.insts@.len() == p0.insts@.len()
                    &&& forall|q: int| 0 <= q < p0.insts@.len() ==> #[trigger] self.prog.insts@[q] == if jumps@.subrange(0, k as int).contains(q as u32) {
                        Inst::Jump(end)
                    } else {
                        p0.insts@[q]
                    }
                    &&& subset::same_but_code(&p0, &self.prog)
                    &&& self.prog.literals@ == p0.literals@
                    &&& self.adv == c0.adv
                    &&& self.depth == c0.depth
                },
                lead_on ==> end >= 1 && lead::post(
                    self.ir,
                    self.prog.insts@,
                    self.tasks@,
                    self.exits@ + jumps@.subrange(k as int, jumps@.len() as int),
                ),
                lead_on == (crate::linear::lead_only(self.ir) && lead::post(
                    c0.ir,
                    c0.prog.insts@,
                    c0.tasks@.push(Task::AltEnd { base, then }),
                    c0.exits@,
                )),
            decreases jumps@.len() - k,
        {
            // PW7: the round, counted before its patch can fail; paid by
            // the exit jump it patches.
            proof {
                m.n = m.n + 1;
            }
            let ghost i0 = self.prog.insts@;
            proof {
                if ready {
                    assert(jumps@[k as int] == ex0[base + k]);
                }
            }
            self.set_inst(jumps[k], Inst::Jump(end))?;
            proof {
                if lead_on {
                    let e = self.exits@ + jumps@.subrange(k as int, jumps@.len() as int);
                    lead::lemma_patch(self.ir, i0, self.tasks@, e, jumps@[k as int] as int, Inst::Jump(end));
                    lead::lemma_exits_step(self.ir, self.prog.insts@, self.tasks@, self.exits@, jumps@, k as int);
                }
            }
            proof {
                if ready {
                    let sub0 = jumps@.subrange(0, k as int);
                    let sub1 = jumps@.subrange(0, k + 1);
                    assert(sub1 =~= sub0.push(jumps@[k as int]));
                    assert forall|q: int| 0 <= q < p0.insts@.len() implies #[trigger] self.prog.insts@[q] == if sub1.contains(q as u32) {
                        Inst::Jump(end)
                    } else {
                        p0.insts@[q]
                    } by {
                        if q == jumps@[k as int] as int {
                            assert(sub1.contains(q as u32)) by {
                                assert(sub1[k as int] == jumps@[k as int]);
                            }
                        } else {
                            assert(self.prog.insts@[q] == i0[q]);
                            if sub1.contains(q as u32) {
                                let w = choose|w: int| 0 <= w < sub1.len() && sub1[w] == q as u32;
                                assert(w < k);
                                assert(sub0[w] == q as u32);
                                assert(sub0.contains(q as u32));
                            }
                            if sub0.contains(q as u32) {
                                let w = choose|w: int| 0 <= w < sub0.len() && sub0[w] == q as u32;
                                assert(sub1[w] == q as u32);
                            }
                        }
                    }
                }
            }
            k += 1;
        }
        proof {
            if ready {
                assert(jumps@.subrange(0, k as int) =~= jumps@);
            }
            if lead_on {
                assert(self.exits@ + jumps@.subrange(k as int, jumps@.len() as int) =~= self.exits@);
            }
        }
        Ok(())
    }

    /// [`alt_next`](Self::alt_next)'s first half, for the `AltNext` task
    /// `cur` whose `Split` is at `split`: the alternative's exit `Jump`,
    /// held among the exits, and that `Split` patched to the index after
    /// it, which it returns.
    #[verifier::spinoff_prover]
    fn alt_exit(&mut self, split: u32, Ghost(cur): Ghost<Task>) -> (r: Result<u32, CompileError>)
        requires
            old(self).ops_inv(),
            cur matches Task::AltNext { split: s, .. } && s == split,
            held(old(self).prog.insts@.len() as int, old(self).frames@, old(self).tasks@, old(self).exits@, old(self).adv.exits@, cur),
        ensures
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            final(self).tasks == old(self).tasks,
            final(self).adv == old(self).adv,
            final(self).depth == old(self).depth,
            final(self).guard == old(self).guard,
            split < old(self).prog.insts@.len() && old(self).prog.insts@[split as int] is Split && old(self).prog.insts@.len() + 3
                < subset::CODE_MAX ==> subset::heap_err(r),
            r matches Ok(here) ==> {
                let i0 = old(self).prog.insts@;
                &&& here == i0.len() + 1
                &&& split < i0.len() && i0[split as int] is Split
                &&& final(self).prog.insts@ == i0.push(Inst::Jump(0)).update(
                    split as int,
                    Inst::Split { first: i0[split as int]->Split_first, second: here },
                )
                &&& final(self).exits@ == old(self).exits@.push(i0.len() as u32)
                &&& subset::same_but_code(&old(self).prog, &final(self).prog)
                &&& final(self).prog.literals@ == old(self).prog.literals@
                &&& held(
                    final(self).prog.insts@.len() as int,
                    final(self).frames@,
                    final(self).tasks@,
                    final(self).exits@,
                    final(self).adv.exits@,
                    Task::AltEnd { base: cur->AltNext_base, then: false },
                )
            },
    {
        proof {
            assert(has_mark(cur, split as int));
        }
        let jump = self.emit(Inst::Jump(0))?;
        let ghost ex0 = self.exits@;
        try_push(&mut self.exits, jump)?;
        proof {
            lemma_frames_exits(
                self.prog.insts@,
                self.tasks@,
                ex0,
                self.adv.exits@,
                self.exits@,
                self.adv.exits@,
                self.frames@,
            );
        }
        let here = self.pc()?;
        let Inst::Split { first: kept, .. } = self.inst_at(split)? else {
            return Err(internal());
        };
        self.set_inst(split, Inst::Split {
            first: kept,
            second: here,
        })?;
        Ok(here)
    }

    #[verifier::spinoff_prover]
    fn alt_next(
        &mut self,
        node: NodeId,
        index: usize,
        split: u32,
        base: usize,
    ) -> (r: Result<(), CompileError>)
        requires
            old(self).ir.wf(),
            old(self).ops_inv(),
            prov::reached_by(old(self).ir, node.spec_index() as int),
            held(
                old(self).prog.insts@.len() as int,
                old(self).frames@,
                old(self).tasks@,
                old(self).exits@,
                old(self).adv.exits@,
                Task::AltNext { node, index, split, base },
            ),
        ensures
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            r is Ok ==> sw(final(self).ir, final(self).tasks@) == sw(old(self).ir, old(self).tasks@) + tail(old(self).ir, alts(old(self).ir, node), index + 1),
            r is Ok ==> sr(final(self).ir, final(self).tasks@) < sr(old(self).ir, old(self).tasks@) + left2(alts(old(self).ir, node).len(), index as int) + 1,
            r is Ok ==> cpot(*final(self)) + 1 <= cpot(*old(self)) + work::tcost(old(self).ir, Task::AltNext { node, index, split, base }),
            alt_ready(*old(self), node, index, split) ==> subset::heap_err(r),
            r is Ok && alt_ready(*old(self), node, index, split) ==> alt_nexted(*old(self), *final(self), node, index, split, base),
            final(self).guard == old(self).guard,
            r is Ok ==> lead::post_step(
                old(self).ir,
                old(self).prog.insts@,
                old(self).tasks@,
                old(self).exits@,
                Task::AltNext { node, index, split, base },
                final(self).prog.insts@,
                final(self).tasks@,
                final(self).exits@,
            ),
    {
        // Only the lead lemmas read the arena's well-formedness. The
        // invariant passes from callee to callee unread (headroom, #2063).
        hide(Ir::wf);
        hide(Compiler::ops_inv);
        let ghost ready = alt_ready(*old(self), node, index, split);
        let ghost cur = Task::AltNext { node, index, split, base };
        let ghost (i0, t0, e0) = (self.prog.insts@, self.tasks@, self.exits@);
        let ghost lead_on = crate::linear::lead_only(self.ir) && lead::post(self.ir, i0, t0.push(cur), e0);
        let here = self.alt_exit(split, Ghost(cur))?;
        let ghost kept = i0[split as int]->Split_first;
        proof {
            if lead_on {
                lead::lemma_alt_next_head(self.ir, i0, t0, e0, node, index, split, base, kept, here);
            }
        }
        self.alt_queue(node, index, base, here, Ghost(split))
    }

    /// [`Self::alt_next`] after the alternative's exit `Jump`: the next
    /// alternative's `Split` but before the last, the task after it, a
    /// `(*THEN)` marker where the alternation has them, and the next
    /// alternative's task. A function of its own, on a prover of its own,
    /// so that `alt_next` verifies with headroom under its rlimit (#2078).
    #[verifier::spinoff_prover]
    fn alt_queue(&mut self, node: NodeId, index: usize, base: usize, here: u32, Ghost(split): Ghost<u32>) -> (r: Result<
        (),
        CompileError,
    >)
        requires
            old(self).ir.wf(),
            old(self).ops_inv(),
            prov::reached_by(old(self).ir, node.spec_index() as int),
            held(
                old(self).prog.insts@.len() as int,
                old(self).frames@,
                old(self).tasks@,
                old(self).exits@,
                old(self).adv.exits@,
                Task::AltEnd { base, then: false },
            ),
            here == old(self).prog.insts@.len(),
        ensures
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            r is Ok ==> sw(final(self).ir, final(self).tasks@) == sw(old(self).ir, old(self).tasks@) + tail(old(self).ir, alts(old(self).ir, node), index + 1),
            r is Ok ==> sr(final(self).ir, final(self).tasks@) < sr(old(self).ir, old(self).tasks@) + left2(alts(old(self).ir, node).len(), index as int) + 1,
            r is Ok ==> cpot(*final(self)) + 2 <= cpot(*old(self)) + work::tcost(old(self).ir, Task::AltNext { node, index, split, base }),
            alt_queue_ready(*old(self), node, index) ==> subset::heap_err(r),
            r is Ok && alt_queue_ready(*old(self), node, index) ==> alt_queued(*old(self), *final(self), node, index, base),
            final(self).guard == old(self).guard,
            r is Ok && crate::linear::lead_only(old(self).ir) && lead::post(old(self).ir, old(self).prog.insts@, old(self).tasks@, old(self).exits@)
                ==> lead::post(old(self).ir, final(self).prog.insts@, final(self).tasks@, final(self).exits@),
    {
        // Only the lead lemmas read the arena's well-formedness.
        hide(Ir::wf);
        let ghost ready = alt_queue_ready(*old(self), node, index);
        let ghost (i1, t1, e1) = (self.prog.insts@, self.tasks@, self.exits@);
        let ghost lead_on = crate::linear::lead_only(self.ir) && lead::post(self.ir, i1, t1, e1);
        let NodeKind::Alternation(alts) = &self.node(node)?.kind else {
            return Err(internal());
        };
        proof {
            if ready {
                assert(alts@ == crate::compile::alts(self.ir, node));
                assert(index + 1 < alts@.len());
                assert(alts@.len() == alts.len());
            }
        }
        let next = match index.checked_add(1) {
            Some(n) => n,
            None => return Err(internal()),
        };
        let alt = match alts.get(next) {
            Some(a) => *a,
            None => return Err(internal()),
        };
        let then = self.adv.then_alt(node);
        proof {
            assert(next < alts@.len() == alts.len());
            assert(alts@ == crate::compile::alts(self.ir, node));
            lemma_tail_step(self.ir, alts@, next as int);
            work::lemma_kids_below(self.ir, node.spec_index() as int);
            assert(child_seq(&self.ir.nodes@[node.spec_index() as int].kind) == alts@);
            assert(alts@[next as int] == child_seq(&self.ir.nodes@[node.spec_index() as int].kind)[next as int]);
            work::lemma_rsum(self.ir.nodes@, node.spec_index() as int, alts@, next as int);
            work::lemma_csz(self.ir.nodes@, node.spec_index() as int, alts@[next as int]);
        }
        if next + 1 == alts.len() {
            self.push(Task::AltEnd { base, then })?;
        } else {
            let first = match here.checked_add(1) {
                Some(f) => f,
                None => return Err(internal()),
            };
            proof {
                prov::lemma_ctl_untraced(Inst::Split { first, second: 0 });
            }
            let split = self.emit(Inst::Split { first, second: 0 })?;
            self.push(Task::AltNext {
                node,
                index: next,
                split,
                base,
            })?;
        }
        let ghost t2 = self.tasks@;
        if then {
            proof {
                prov::lemma_ctl_untraced(Inst::Verb { verb: Verb::ThenBranch, name: None });
            }
            self.emit(then_marker(Verb::ThenBranch))?;
        }
        proof {
            assert(alts@[next as int] == alt);
            prov::lemma_reached_child(self.ir, node.spec_index() as int, alt);
            if lead_on {
                let n = node.spec_index() as int;
                assert(cg_pcre2_syntax::ir::is_child(&self.ir.nodes@[n].kind, alt));
                lead::lemma_alt_next_tail(self.ir, i1, t1, e1, node, next, base, then, next + 1 == alts.len(), alt, self.prog.insts@, t2);
            }
        }
        self.push(Task::Node(alt))
    }

    // ---- quantifiers ----

    #[verifier::spinoff_prover]
    fn repeat(&mut self, r: &Repeat, Tracked(m): Tracked<&mut work::Meter>) -> (res: Result<(), CompileError>)
        requires
            old(self).ops_inv(),
            prov::reached_by(old(self).ir, r.child.spec_index() as int),
        ensures
            final(m).n <= old(m).n + work::tcost(old(self).ir, Task::Node(r.child)) + 4 + 2 * work::bref(old(self).ir.nodes@, r.child.spec_index() as int),
            res is Ok ==> final(m).n + cpot(*final(self)) <= old(m).n + cpot(*old(self)) + work::tcost(old(self).ir, Task::Node(r.child)) + 4
                + 2 * work::bref(old(self).ir.nodes@, r.child.spec_index() as int),
            rep_ok(*old(self), *r) ==> subset::heap_err(res) && (res is Ok ==> repeated(*old(self), *final(self), *r)),
            opt_rep_ok(*old(self), *r) ==> subset::heap_err(res) && (res is Ok ==> opt_repeated(*old(self), *final(self), *r)),
            res is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            res is Ok ==> sw(final(self).ir, final(self).tasks@) <= sw(old(self).ir, old(self).tasks@) + cw(old(self).ir, r.child),
            res is Ok && crate::linear::lead_only(old(self).ir) && lead::post(old(self).ir, old(self).prog.insts@, old(self).tasks@, old(self).exits@)
                && lead::kids_ok(old(self).ir, old(self).prog.insts@, NodeKind::Repeat(*r)) ==> lead::post(
                old(self).ir,
                final(self).prog.insts@,
                final(self).tasks@,
                final(self).exits@,
            ),
    {
        let ghost lead_on = crate::linear::lead_only(self.ir) && lead::post(self.ir, self.prog.insts@, self.tasks@, self.exits@)
            && lead::kids_ok(self.ir, self.prog.insts@, NodeKind::Repeat(*r));
        let ghost child = r.child;
        proof {
            if lead_on {
                assert(cg_pcre2_syntax::ir::is_child(&NodeKind::Repeat(*r), child));
            }
        }
        // Quantified assertions, `{0}` (and anything else adv adjusts).
        let Some(mut r) = adv::repeat(self, r, Tracked(m))? else {
            return Ok(());
        };
        // A fixed count of a group of anchors is the group once: each
        // anchor tests the position and moves nothing, so every copy
        // answers as the first. Upstream copies the group, each copy a
        // one-branch `OP_BRA` that costs no match call, where a counted
        // loop would charge each iteration's jump back (#1711).
        if r.max == Some(r.min) && r.min >= 2 && self.is_anchor_group(r.child) {
            r.min = 1;
            r.max = Some(1u32);
        }
        let r = &r;
        proof {
            assert(r.child == child);
            work::lemma_usz(self.ir.nodes@, child.spec_index() as int);
            work::lemma_own(self.ir.nodes@, child.spec_index() as int);
        }
        // A maximum below the minimum breaks the IR's own invariant.
        if r.min > r.max.unwrap_or(u32::MAX) {
            return Err(internal());
        }
        // A call repeated possessively without limit from two on is
        // upstream's `min` plain calls, which what follows can backtrack
        // into, and a possessive group for the rest, not one atomic group
        // (#2124; `dfa::prog`'s `pos_calls` is the same shape, #2072).
        if matches!(r.greed, Greed::Possessive) && r.max.is_none() && r.min >= 2 {
            let child = self.node(r.child)?;
            if let NodeKind::Recurse(call) = &child.kind {
                proof {
                    // A call is no lead item: the pattern is not lead_only.
                    lead::lemma_enter_odd(self.ir, r.child);
                    work::lemma_usz(self.ir.nodes@, r.child.spec_index() as int);
                    work::lemma_own(self.ir.nodes@, r.child.spec_index() as int);
                }
                let nullable = self.is_nullable(r.child);
                return self.pos_calls(call, r.min, nullable, Tracked(m));
            }
        }
        // `\R` repeats as upstream's `OP_ANYNL` repeats, whose partial
        // rules differ from a group's (#281), and `\X` as its `OP_EXTUNI`
        // repeats, one call per count tried (#1332).
        let one_item = self.is_one_char(r.child) || self.is_newline_or_cluster(r.child);
        if !(r.min == 1 && r.max == Some(1u32)) && one_item {
            return self.repeat_one(r, Tracked(m));
        }
        let greedy = !matches!(r.greed, Greed::Lazy);
        if matches!(r.greed, Greed::Possessive) {
            self.possessive_start(r.max.is_none() && r.min >= 2 && self.skip_name)?;
        }
        let nullable = self.is_nullable(r.child);
        self.marked_loop_start(r, greedy, nullable)?;
        if matches!(r.greed, Greed::Possessive) && r.max.is_none() && r.min <= 1 && self.skip_name {
            // Upstream's `OP_KETRPOS` returns from each iteration, which
            // drops its frames, so a later `(*SKIP:NAME)` finds none of
            // its `(*MARK)`s (#2079): the marker that hides them, after
            // the body and before the loop's end.
            self.hider_task()?;
        }
        proof {
            if lead_on {
                lead::lemma_push_but(self.ir, self.prog.insts@, self.tasks@, self.exits@, -1, Task::Node(child));
            }
        }
        self.push(Task::Node(r.child))
    }

    /// [`Self::loop_start`] for `r`, with the used markers it carries
    /// (#2078, [`Self::loop_marks`]), in a function of its own so that
    /// [`Self::repeat`] verifies with headroom under its rlimit.
    #[verifier::spinoff_prover]
    fn marked_loop_start(&mut self, r: &Repeat, greedy: bool, nullable: bool) -> (res: Result<(), CompileError>)
        requires
            old(self).ops_inv(),
            r.min <= r.max.unwrap_or(u32::MAX),
        ensures
            res is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            res is Ok ==> sw(final(self).ir, final(self).tasks@) == sw(old(self).ir, old(self).tasks@),
            res is Ok ==> cpot(*final(self)) <= cpot(*old(self)) + 1,
            ({
                let k = r.child.spec_index() as int;
                k < old(self).ir.nodes@.len() && !(old(self).ir.nodes@[k].kind is Backref) && r.min == 0 && r.max == Some(1u32)
            }) ==> {
                &&& (old(self).prog.insts@.len() + 2 < subset::CODE_MAX ==> subset::heap_err(res))
                &&& (res is Ok ==> {
                    let pc = old(self).prog.insts@.len() as int;
                    &&& final(self).prog.insts@ == old(self).prog.insts@.push(Inst::Split { first: (pc + 1) as u32, second: 0 })
                    &&& final(self).tasks@ == old(self).tasks@.push(Task::LoopEnd(Loop::Optional { split: pc as u32, greedy }))
                    &&& subset::same_but_code(&old(self).prog, &final(self).prog)
                    &&& final(self).prog.literals@ == old(self).prog.literals@
                    &&& final(self).adv == old(self).adv
                    &&& final(self).depth == old(self).depth && final(self).exits == old(self).exits
                    &&& final(self).guard == old(self).guard
                })
            },
            res is Ok && crate::linear::lead_only(old(self).ir) && lead::post(old(self).ir, old(self).prog.insts@, old(self).tasks@, old(self).exits@)
                ==> lead::post(old(self).ir, final(self).prog.insts@, final(self).tasks@, final(self).exits@),
    {
        let (used, quiet) = self.loop_marks(r, nullable)?;
        // A star whose body can be empty has the register; any other
        // repeated reference is made a counted loop.
        let star = r.min == 0 && r.max.is_none() && nullable;
        let marked = self.loop_start(r.min, r.max, greedy, nullable, quiet && !star, used)?;
        if quiet {
            self.quiet_marker(marked, star, r.min)?;
        }
        Ok(())
    }

    /// Which used markers a repeat carries (#2078): whether each iteration
    /// records its end as used, and whether a reference's tries past the
    /// minimum fail recording nothing. Only where a call can make the
    /// recursion loop check: a possessive group repeated without limit is
    /// upstream's `OP_BRAPOS`, each iteration's end used, and a greedy or
    /// possessive repeated reference is upstream's `OP_REF` repeat, which
    /// stops in place past its minimum. The markers read the loop's
    /// counter or a star's or plus's iteration-start register. Only a
    /// group whose body can be empty is marked: one that cannot ends each
    /// iteration on what it matched, used already, and keeps its shape,
    /// so that native code takes it as before.
    fn loop_marks(&self, r: &Repeat, nullable: bool) -> (res: Result<(bool, bool), CompileError>)
        ensures
            r.child.spec_index() < self.ir.nodes@.len() ==> res is Ok,
            res matches Err(e) ==> e == internal_spec(),
            res matches Ok((u, q)) ==> (u || q ==> self.ir.facts.has_recursion) && (u ==> r.greed == Greed::Possessive && r.max is None) && (q
                ==> r.child.spec_index() < self.ir.nodes@.len() && self.ir.nodes@[r.child.spec_index() as int].kind is Backref && r.max != Some(
                r.min,
            )),
    {
        if !self.ir.facts.has_recursion || matches!(r.greed, Greed::Lazy) {
            return Ok((false, false));
        }
        let child = self.node(r.child)?;
        Ok(match &child.kind {
            NodeKind::Backref(_) => (false, r.max != Some(r.min)),
            NodeKind::ScriptRun { .. } => (false, false),
            _ => (matches!(r.greed, Greed::Possessive) && r.max.is_none() && nullable, false),
        })
    }

    /// The lazy used marker before a repeated reference (#2078,
    /// [`Self::loop_marks`]), on the loop's register `marked`: past the
    /// reference's `min` tries (any of a star's), its failure records
    /// nothing (`Machine::quiet_fail`).
    #[verifier::spinoff_prover]
    fn quiet_marker(&mut self, marked: Option<u32>, star: bool, min: u32) -> (res: Result<(), CompileError>)
        requires
            old(self).ops_inv(),
            marked matches Some(reg) ==> reg_ok(&old(self).prog, reg),
        ensures
            res is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).tasks == old(self).tasks,
            final(self).exits == old(self).exits,
            final(self).adv == old(self).adv,
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            res is Ok && crate::linear::lead_only(old(self).ir) && lead::post(old(self).ir, old(self).prog.insts@, old(self).tasks@, old(self).exits@)
                ==> lead::post(old(self).ir, final(self).prog.insts@, final(self).tasks@, final(self).exits@),
    {
        let ghost (i0, t0, e0) = (self.prog.insts@, self.tasks@, self.exits@);
        let reg = match marked {
            Some(reg) => reg,
            None => return Ok(()),
        };
        // The tries past the minimum: the counter is above it.
        let t = if star {
            0
        } else {
            match min.checked_add(1) {
                Some(t) => t,
                None => return Ok(()),
            }
        };
        let next = match self.pc()?.checked_add(1) {
            Some(n) => n,
            None => return Err(internal()),
        };
        self.emit(used_marker(reg, t, false, next))?;
        proof {
            if crate::linear::lead_only(self.ir) && lead::post(self.ir, i0, t0, e0) {
                lead::lemma_emit(self.ir, i0, t0, e0, -1, Inst::Repeat { reg, min: t, max: t, greedy: false, exit: next });
            }
        }
        Ok(())
    }

    /// The greedy used marker that ends an iteration of a possessive
    /// group repeat (#2078, [`Self::loop_marks`]), on the loop's register
    /// `reg` from its count `t`, for [`Self::loop_end`], whose task stack
    /// as [`lead::post`] sees it is `ts`. A function of its own, on a
    /// prover of its own, so that `loop_end` verifies with headroom under
    /// its rlimit.
    #[verifier::spinoff_prover]
    fn iter_marker(&mut self, reg: u32, t: u32, Ghost(ts): Ghost<Seq<Task>>) -> (r: Result<(), CompileError>)
        requires
            old(self).ops_inv(),
            reg_ok(&old(self).prog, reg),
        ensures
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).frames == old(self).frames,
            r is Ok ==> unstraddled(final(self).frames@, old(self).prog.insts@.len() as int) && starts_le(
                final(self).tasks@,
                old(self).prog.insts@.len() as int,
            ),
            r is Ok ==> cs_of(final(self).prog.insts@) == cs_of(old(self).prog.insts@),
            final(self).tasks == old(self).tasks,
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            final(self).prog.utf == old(self).prog.utf,
            final(self).prog.extra_options == old(self).prog.extra_options,
            final(self).adv == old(self).adv,
            final(self).kinds == old(self).kinds,
            final(self).exits == old(self).exits,
            final(self).depth == old(self).depth,
            r is Ok ==> final(self).prog.insts@ == old(self).prog.insts@.push(
                Inst::Repeat { reg, min: t, max: t, greedy: true, exit: (old(self).prog.insts@.len() + 1) as u32 },
            ),
            r is Ok ==> subset::same_but_code(&old(self).prog, &final(self).prog) && final(self).prog.literals@ == old(self).prog.literals@,
            final(self).guard == old(self).guard,
            r is Ok && crate::linear::lead_only(old(self).ir) && lead::post(old(self).ir, old(self).prog.insts@, ts, old(self).exits@) ==> lead::post(
                old(self).ir,
                final(self).prog.insts@,
                ts,
                final(self).exits@,
            ),
    {
        let ghost (i0, e0) = (self.prog.insts@, self.exits@);
        let next = match self.pc()?.checked_add(1) {
            Some(n) => n,
            None => return Err(internal()),
        };
        self.emit(used_marker(reg, t, true, next))?;
        proof {
            if crate::linear::lead_only(self.ir) && lead::post(self.ir, i0, ts, e0) {
                lead::lemma_emit(self.ir, i0, ts, e0, -1, Inst::Repeat { reg, min: t, max: t, greedy: true, exit: next });
            }
        }
        Ok(())
    }

    /// The start of a possessive group repeat, for [`Self::repeat`]: an
    /// `AtomicStart` and the task that closes it ([`Self::emit_atomic`]).
    /// With `hide`, for `{n,}+` from two in a pattern with a
    /// `(*SKIP:NAME)`, a hider follows (#2079): upstream's `n - 1` copies
    /// keep their marks, then `OP_BRAPOS` drops each iteration's. This
    /// hider, on the atomic frame just pushed, hides nothing and tells
    /// [`Self::loop_end_counted`] to hide each iteration's marks from the
    /// `n`th on. A function of its own, on a prover of its own, so that
    /// `repeat` verifies with headroom under its rlimit.
    #[verifier::spinoff_prover]
    fn possessive_start(&mut self, hide: bool) -> (r: Result<(), CompileError>)
        requires
            old(self).ops_inv(),
        ensures
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            r is Ok ==> final(self).tasks@ == old(self).tasks@.push(Task::Emit(Inst::AtomicEnd)),
            r is Ok && !hide ==> final(self).prog.insts@ == old(self).prog.insts@.push(Inst::AtomicStart),
            r is Ok && hide ==> final(self).prog.insts@ == old(self).prog.insts@.push(Inst::AtomicStart).push(
                Inst::Verb { verb: Verb::Mark, name: None },
            ),
            r is Ok ==> sw(final(self).ir, final(self).tasks@) == sw(old(self).ir, old(self).tasks@) + tw(old(self).ir, Task::Emit(Inst::AtomicEnd)),
            r is Ok ==> sr(final(self).ir, final(self).tasks@) == sr(old(self).ir, old(self).tasks@) + tr(old(self).ir, Task::Emit(Inst::AtomicEnd)) + 1,
            r is Ok ==> work::phi(final(self).ir, final(self).tasks@) == work::phi(old(self).ir, old(self).tasks@) + 1,
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            final(self).adv == old(self).adv,
            final(self).kinds == old(self).kinds,
            final(self).exits == old(self).exits,
            final(self).frames == old(self).frames,
            final(self).depth == old(self).depth,
            r is Ok && crate::linear::lead_only(old(self).ir) && lead::post(
                old(self).ir,
                old(self).prog.insts@,
                old(self).tasks@,
                old(self).exits@,
            ) ==> lead::post(final(self).ir, final(self).prog.insts@, final(self).tasks@, final(self).exits@),
    {
        let ghost (i1, t1, e1) = (self.prog.insts@, self.tasks@, self.exits@);
        let ghost lead_on = crate::linear::lead_only(self.ir) && lead::post(self.ir, i1, t1, e1);
        self.emit_atomic()?;
        proof {
            if lead_on {
                lead::lemma_emit(self.ir, i1, t1, e1, -1, Inst::AtomicStart);
                lead::lemma_push_but(self.ir, i1.push(Inst::AtomicStart), t1, e1, -1, Task::Emit(Inst::AtomicEnd));
            }
        }
        if hide {
            self.hider(Ghost(self.tasks@))?;
        }
        Ok(())
    }

    /// Pushes the task that emits the hider ([`mark_hider`]) after a
    /// `*+` or `++` group's body (#2079), for [`Self::repeat`]. A
    /// function of its own, on a prover of its own, so that `repeat`
    /// verifies with headroom under its rlimit.
    #[verifier::spinoff_prover]
    fn hider_task(&mut self) -> (r: Result<(), CompileError>)
        requires
            old(self).ops_inv(),
        ensures
            subset::heap_err(r),
            r is Ok ==> final(self).ops_inv(),
            r is Ok ==> final(self).tasks@ == old(self).tasks@.push(Task::Emit(Inst::Verb { verb: Verb::Mark, name: None })),
            r is Ok ==> sw(final(self).ir, final(self).tasks@) == sw(old(self).ir, old(self).tasks@) + tw(old(self).ir, Task::Emit(Inst::Verb { verb: Verb::Mark, name: None })),
            r is Ok ==> sr(final(self).ir, final(self).tasks@) == sr(old(self).ir, old(self).tasks@) + tr(old(self).ir, Task::Emit(Inst::Verb { verb: Verb::Mark, name: None })) + 1,
            r is Ok ==> work::phi(final(self).ir, final(self).tasks@) == work::phi(old(self).ir, old(self).tasks@) + work::tcost(old(self).ir, Task::Emit(Inst::Verb { verb: Verb::Mark, name: None })),
            final(self).ir == old(self).ir,
            final(self).prog == old(self).prog,
            final(self).adv == old(self).adv,
            final(self).kinds == old(self).kinds,
            final(self).exits == old(self).exits,
            final(self).frames == old(self).frames,
            final(self).depth == old(self).depth,
            final(self).guard == old(self).guard,
            r is Ok && crate::linear::lead_only(old(self).ir) && lead::post(
                old(self).ir,
                old(self).prog.insts@,
                old(self).tasks@,
                old(self).exits@,
            ) ==> lead::post(final(self).ir, final(self).prog.insts@, final(self).tasks@, final(self).exits@),
    {
        let hide = mark_hider();
        proof {
            prov::lemma_ctl_untraced(hide);
            if crate::linear::lead_only(self.ir) && lead::post(self.ir, self.prog.insts@, self.tasks@, self.exits@) {
                lead::lemma_push_but(self.ir, self.prog.insts@, self.tasks@, self.exits@, -1, Task::Emit(hide));
            }
        }
        self.push(Task::Emit(hide))
    }

    /// The hider ([`mark_hider`]) that ends an iteration of a possessive
    /// group repeat in a pattern with a `(*SKIP:NAME)` (#2079), for a
    /// caller whose task stack as [`lead::post`] sees it is `ts`. A
    /// function of its own, on a prover of its own, so that its callers
    /// verify with headroom under their rlimits.
    #[verifier::spinoff_prover]
    fn hider(&mut self, Ghost(ts): Ghost<Seq<Task>>) -> (r: Result<(), CompileError>)
        requires
            old(self).ops_inv(),
        ensures
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).frames == old(self).frames,
            r is Ok ==> unstraddled(final(self).frames@, old(self).prog.insts@.len() as int) && starts_le(
                final(self).tasks@,
                old(self).prog.insts@.len() as int,
            ),
            r is Ok ==> cs_of(final(self).prog.insts@) == cs_of(old(self).prog.insts@),
            final(self).tasks == old(self).tasks,
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            final(self).prog.utf == old(self).prog.utf,
            final(self).prog.extra_options == old(self).prog.extra_options,
            final(self).adv == old(self).adv,
            final(self).kinds == old(self).kinds,
            final(self).exits == old(self).exits,
            final(self).depth == old(self).depth,
            r is Ok ==> final(self).prog.insts@ == old(self).prog.insts@.push(Inst::Verb { verb: Verb::Mark, name: None }),
            r is Ok ==> subset::same_but_code(&old(self).prog, &final(self).prog) && final(self).prog.literals@ == old(self).prog.literals@,
            final(self).guard == old(self).guard,
            r is Ok && crate::linear::lead_only(old(self).ir) && lead::post(old(self).ir, old(self).prog.insts@, ts, old(self).exits@) ==> lead::post(
                old(self).ir,
                final(self).prog.insts@,
                ts,
                final(self).exits@,
            ),
    {
        let ghost (i0, e0) = (self.prog.insts@, self.exits@);
        let h = mark_hider();
        proof {
            prov::lemma_ctl_untraced(h);
        }
        self.emit(h)?;
        proof {
            if crate::linear::lead_only(self.ir) && lead::post(self.ir, i0, ts, e0) {
                lead::lemma_emit(self.ir, i0, ts, e0, -1, h);
            }
        }
        Ok(())
    }

    /// The exit check of a possessive `{n,}+` loop that hides its marks
    /// (#2079, [`Self::loop_end_counted`]): `Repeat { reg, n, n, exit: E }`
    /// then `Fail`, with `E` the index after them, so that fewer than `n`
    /// iterations fail. For a caller whose task stack as [`lead::post`]
    /// sees it is `ts`; a function of its own, on a prover of its own.
    #[verifier::spinoff_prover]
    fn exit_check(&mut self, reg: u32, n: u32, Ghost(ts): Ghost<Seq<Task>>) -> (r: Result<(), CompileError>)
        requires
            old(self).ops_inv(),
            reg_ok(&old(self).prog, reg),
        ensures
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).frames == old(self).frames,
            final(self).tasks == old(self).tasks,
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            final(self).adv == old(self).adv,
            final(self).kinds == old(self).kinds,
            final(self).exits == old(self).exits,
            final(self).depth == old(self).depth,
            r is Ok ==> final(self).prog.insts@ == old(self).prog.insts@.push(
                Inst::Repeat { reg, min: n, max: n, greedy: true, exit: (old(self).prog.insts@.len() + 2) as u32 },
            ).push(Inst::Fail),
            r is Ok && crate::linear::lead_only(old(self).ir) && lead::post(old(self).ir, old(self).prog.insts@, ts, old(self).exits@) ==> lead::post(
                old(self).ir,
                final(self).prog.insts@,
                ts,
                final(self).exits@,
            ),
    {
        let ghost (i0, e0) = (self.prog.insts@, self.exits@);
        let past = match self.pc()?.checked_add(2) {
            Some(p) => p,
            None => return Err(internal()),
        };
        let a = Inst::Repeat { reg, min: n, max: n, greedy: true, exit: past };
        self.emit_two(a, Inst::Fail)?;
        proof {
            if crate::linear::lead_only(self.ir) && lead::post(self.ir, i0, ts, e0) {
                lead::lemma_emit(self.ir, i0, ts, e0, -1, a);
                lead::lemma_emit(self.ir, i0.push(a), ts, e0, -1, Inst::Fail);
            }
        }
        Ok(())
    }

    /// `(?n){min,}+` with `min` from two (#2124): upstream's `min` plain
    /// calls, which what follows can backtrack into, then a possessive
    /// group of the rest (`OP_BRAPOSZERO`). The plain calls are a counted
    /// loop tested at its foot, `RegSet c 0; L: RegIncr c; Recurse;
    /// Repeat { c, min, min, exit: E }; Jump L; E:`, so no target waits for
    /// a patch; the rest is `AtomicStart`, a star loop's head and the
    /// call, whose loop end and `AtomicEnd` the tasks pushed emit.
    #[verifier::spinoff_prover]
    fn pos_calls(&mut self, call: &cg_pcre2_syntax::ir::Recurse, min: u32, nullable: bool, Tracked(m): Tracked<&mut work::Meter>) -> (res:
        Result<(), CompileError>)
        requires
            old(self).ops_inv(),
        ensures
            final(m).n <= old(m).n + 4 * work::ret_groups(*call),
            res is Ok ==> final(m).n + cpot(*final(self)) <= old(m).n + cpot(*old(self)) + 4 * work::ret_groups(*call) + 4,
            res is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            res is Ok ==> sw(final(self).ir, final(self).tasks@) == sw(old(self).ir, old(self).tasks@),
    {
        let (reg, _) = self.reg(true)?;
        // `emit` says `body` is unstraddled, which the `Jump` back needs.
        let body = self.emit(Inst::RegIncr { reg })?;
        adv::recurse(self, call, Tracked(m))?;
        let foot = self.pc()?;
        let exit = match foot.checked_add(2) {
            Some(e) => e,
            None => return Err(internal()),
        };
        self.emit_two(Inst::Repeat { reg, min, max: min, greedy: true, exit }, Inst::Jump(body))?;
        self.emit_atomic()?;
        // Upstream's `OP_BRAPOSZERO` group: each iteration's end is used
        // (#2078); only an empty one's can be above what the call recorded.
        self.loop_start(0, None, true, nullable, false, true)?;
        adv::recurse(self, call, Tracked(m))
    }

    /// The code before a loop body, for `min` to `max` iterations, and
    /// the [`Task::LoopEnd`] that finishes it (module documentation).
    /// With `count` it is a counted loop whatever the counts. The result
    /// is the register a used marker reads (#2078): a counted loop's
    /// counter, or a star's or plus's iteration-start register. With
    /// `used`, each iteration from the `max(min, 1)`th on records its end
    /// as used, as upstream's `OP_KETRPOS` does (`Loop`).
    #[verifier::spinoff_prover]
    fn loop_start(&mut self, min: u32, max: Option<u32>, greedy: bool, nullable: bool, count: bool, used: bool) -> (res: Result<
        Option<u32>,
        CompileError,
    >)
        requires
            old(self).ops_inv(),
            min <= max.unwrap_or(u32::MAX),
        ensures
            res matches Ok(Some(r)) ==> reg_ok(&final(self).prog, r),
            res is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            res is Ok ==> sw(final(self).ir, final(self).tasks@) == sw(old(self).ir, old(self).tasks@),
            res is Ok ==> cpot(*final(self)) <= cpot(*old(self)) + 1,
            !count && min == 0 && max == Some(1u32) && old(self).prog.insts@.len() + 2 < subset::CODE_MAX ==> subset::heap_err(res),
            res is Ok && !count && min == 0 && max == Some(1u32) ==> {
                let pc = old(self).prog.insts@.len() as int;
                &&& final(self).prog.insts@ == old(self).prog.insts@.push(Inst::Split { first: (pc + 1) as u32, second: 0 })
                &&& final(self).tasks@ == old(self).tasks@.push(Task::LoopEnd(Loop::Optional { split: pc as u32, greedy }))
                &&& subset::same_but_code(&old(self).prog, &final(self).prog)
                &&& final(self).prog.literals@ == old(self).prog.literals@
                &&& final(self).adv == old(self).adv
                &&& final(self).depth == old(self).depth && final(self).exits == old(self).exits
                &&& final(self).guard == old(self).guard
            },
            res is Ok && crate::linear::lead_only(old(self).ir) && lead::post(old(self).ir, old(self).prog.insts@, old(self).tasks@, old(self).exits@)
                ==> lead::post(old(self).ir, final(self).prog.insts@, final(self).tasks@, final(self).exits@),
    {
        // The begins' nesting goes through the calls below whole;
        // unfolded, its scan quantifier swamps this proof.
        hide(nest_ok);
        let ghost lead_on = crate::linear::lead_only(self.ir) && lead::post(self.ir, self.prog.insts@, self.tasks@, self.exits@);
        let ghost (i0, t0, e0) = (self.prog.insts@, self.tasks@, self.exits@);
        match (min, max) {
            (1, Some(1)) if !count => {},
            (0, Some(1)) if !count => {
                // The body's target is known already, as an alternation's
                // first `Split`'s is; the exit waits for the `LoopEnd`.
                let body = match self.pc()?.checked_add(1) {
                    Some(b) => b,
                    None => return Err(internal()),
                };
                let split = self.emit(Inst::Split {
                    first: body,
                    second: 0,
                })?;
                proof {
                    if lead_on {
                        lead::lemma_loop_opt(self.ir, i0, t0, e0, split, greedy);
                    }
                }
                self.push(Task::LoopEnd(Loop::Optional { split, greedy }))?;
            },
            (0, None) if !count => {
                let head = self.emit(Inst::Split {
                    first: 0,
                    second: 0,
                })?;
                proof {
                    assert(split_at(self.prog.insts@, head as int));
                }
                let null = self.null_start(nullable)?;
                proof {
                    if lead_on {
                        lead::lemma_loop_star(self.ir, i0, t0, e0, head, greedy, null, used);
                    }
                }
                self.push(Task::LoopEnd(Loop::Star { head, greedy, null, used }))?;
                return Ok(null);
            },
            (1, None) if !count => {
                let head = self.pc()?;
                proof {
                    lemma_frames_bound(self.prog.insts@, self.tasks@, self.exits@, self.adv.exits@, self.frames@);
                }
                let null = self.null_start(nullable)?;
                proof {
                    if lead_on {
                        lead::lemma_loop_plus(self.ir, i0, t0, e0, head, greedy, null, used);
                    }
                }
                self.push(Task::LoopEnd(Loop::Plus { head, greedy, null, used }))?;
                return Ok(null);
            },
            (min, max) => {
                let (reg, _) = self.reg(true)?;
                let head = self.emit(Inst::Repeat {
                    reg,
                    min,
                    max: max.unwrap_or(u32::MAX),
                    greedy,
                    exit: 0,
                })?;
                self.emit(Inst::RegIncr { reg })?;
                let null = if max.is_none() {
                    self.null_start(nullable)?
                } else {
                    None
                };
                proof {
                    if lead_on {
                        lead::lemma_loop_counted(self.ir, i0, t0, e0, reg, min, max.unwrap_or(u32::MAX), greedy, head, null, used);
                    }
                }
                self.push(Task::LoopEnd(Loop::Counted {
                    head,
                    reg,
                    min,
                    null,
                    used,
                }))?;
                return Ok(Some(reg));
            },
        }
        Ok(None)
    }

    /// A one-character item under a quantifier other than `{1}`:
    /// `RepeatOne` and the item.
    #[verifier::spinoff_prover]
    fn repeat_one(&mut self, r: &Repeat, Tracked(m): Tracked<&mut work::Meter>) -> (res: Result<(), CompileError>)
        requires
            old(self).ops_inv(),
            r.min <= r.max.unwrap_or(u32::MAX),
            prov::reached_by(old(self).ir, r.child.spec_index() as int),
        ensures
            final(m).n <= old(m).n + 4 + work::own(old(self).ir.nodes@, r.child.spec_index() as int),
            res is Ok ==> cpot(*final(self)) == cpot(*old(self)),
            rep_ok(*old(self), *r) ==> subset::heap_err(res) && (res is Ok ==> repeated(*old(self), *final(self), *r)),
            res is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            res is Ok ==> sw(final(self).ir, final(self).tasks@) <= sw(old(self).ir, old(self).tasks@) + cw(old(self).ir, r.child),
            final(self).guard == old(self).guard,
            res is Ok && crate::linear::lead_only(old(self).ir) && lead::post(old(self).ir, old(self).prog.insts@, old(self).tasks@, old(self).exits@)
                ==> lead::post(old(self).ir, final(self).prog.insts@, final(self).tasks@, final(self).exits@),
    {
        // A class character's range is not read here.
        hide(cg_pcre2_syntax::subset::cls_char);
        let ghost (i0, t0, e0) = (self.prog.insts@, self.tasks@, self.exits@);
        let mode = match r.greed {
            Greed::Greedy => RepeatMode::Greedy,
            Greed::Lazy => RepeatMode::Lazy,
            Greed::Possessive => RepeatMode::Possessive,
        };
        let child = self.node(r.child)?;
        let utf = self.prog.utf;
        let ucp = self.ir.options.compile & UCP != 0;
        let ghost p0 = self.prog;
        let units = match &child.kind {
            NodeKind::Literal(c) => char_units(*c, utf, U::WIDTH)?.1,
            _ => 1,
        };
        let item = if let Some((c, other, clist)) = caseless_repeat_item(child, utf, ucp, units) {
            if clist {
                let mut set = Vec::new();
                if vec_try_reserve_exact(&mut set, 2).is_err() {
                    return Err(heap_failed());
                }
                crate::budget::push_within(&mut set, c);
                if let Some(o) = other {
                    crate::budget::push_within(&mut set, o);
                }
                proof {
                    // VS-cset: the set holds the node's characters.
                    let others = match other {
                        Some(o) => seq![o],
                        None => Seq::<u32>::empty(),
                    };
                    assert(set@ == seq![c] + others);
                    if child.kind is CaselessLiteral {
                        let cc = child.kind->CaselessLiteral_0;
                        assert(cc.others@.contains(cc.others@[0]));
                    }
                    vm::spec_cset::lemma_cset_from(set@, c, others, child.kind);
                }
                let ghost p0 = self.prog;
                let ghost added = set;
                let i = table(&mut self.prog.sets, set)?;
                proof {
                    lemma_inv_grows(&p0, &self.prog, self.tasks@, &self.adv);
                    prov::lemma_push_keeps(p0.sets@, added);
                    prov::lemma_items_grows(self.ir, p0.classes@, p0.literals@, p0.sets@, self.prog.classes@, self.prog.literals@, self.prog.sets@, p0.insts@, self.prov@);
                    assert(self.prog.sets@[i as int] == added);
                }
                Inst::CaselessSet(i)
            } else {
                // (`literal` checks a lone character fits a unit.)
                proof {
                    U::lemma_max();
                }
                if other.is_none() && U::from_value(c).is_none() {
                    return Err(internal());
                }
                Inst::CharCaseless(
                    c,
                    match other {
                        Some(o) => o,
                        None => c,
                    },
                )
            }
        } else {
            self.one_item(r.child, child, Tracked(m))?
        };
        let ghost p1 = self.prog;
        proof {
            if prov::traced(item) {
                assert(prov::item_from(self.ir, self.prog.classes@, self.prog.literals@, self.prog.sets@, r.child.spec_index() as int, item));
            }
        }
        self.emit_two(
            Inst::RepeatOne {
                min: r.min,
                max: r.max.unwrap_or(u32::MAX),
                mode,
            },
            item,
        )?;
        proof {
            if crate::linear::lead_only(self.ir) && lead::post(self.ir, i0, t0, e0) {
                assert(p1.insts@ == i0);
                assert(self.prog.insts@ == i0.push(self.prog.insts@[i0.len() as int]).push(item));
                lead::lemma_emit_rep(self.ir, i0, t0, e0, self.prog.insts@[i0.len() as int], item);
            }
            if rep_ok(*old(self), *r) {
                lemma_item_classes(p0, p1, self.prog, *child);
                cg_pcre2_syntax::subset::lemma_ntok(*child);
                let b = cg_pcre2_syntax::subset::rep_tok(cg_pcre2_syntax::subset::ntok(*child), child.options.compile);
                assert(item == subset::item_inst(b, p0.classes@.len() as int));
                lemma_rep_code(p0.insts@, self.prog.insts@, b, item, *r, p0.classes@.len() as int);
            }
        }
        Ok(())
    }

    /// True if node `id` compiles to one instruction that matches one
    /// character ([`Inst::is_repeatable`]).
    fn is_one_char(&self, id: NodeId) -> (r: bool)
        ensures
            r ==> !(kind_of(self.ir, id) matches Some(NodeKind::ExtendedGrapheme)),
            r ==> !(kind_of(self.ir, id) matches Some(NodeKind::Group(_))),
            r ==> !(kind_of(self.ir, id) matches Some(NodeKind::Capture { .. })),
            id.spec_index() < self.ir.nodes@.len() && cg_pcre2_syntax::subset::ir_item(&self.ir.nodes@[id.spec_index() as int].kind) ==> r,
    {
        match self.ir.get(id) {
            Some(n) => matches!(
                n.kind,
                NodeKind::Literal(_)
                    | NodeKind::CaselessLiteral(_)
                    | NodeKind::Class(_)
                    | NodeKind::Property(_)
                    | NodeKind::AnyChar
                    | NodeKind::AnyNotNewline
                    | NodeKind::AnyCodeUnit
            ),
            None => false,
        }
    }

    /// True if node `id` is `\R` or `\X`: one instruction that matches one
    /// character or more and never backtracks, which a `RepeatOne` repeats
    /// ([`Inst::is_repeatable_possessive`]) as one run: one frame for the
    /// counts not tried, one match call per count tried (#240, #1332). A
    /// greedy run gives back one newline or one cluster
    /// (`Machine::item_back`).
    fn is_newline_or_cluster(&self, id: NodeId) -> (r: bool)
        ensures
            r ==> !(kind_of(self.ir, id) matches Some(NodeKind::Group(_))),
            r ==> !(kind_of(self.ir, id) matches Some(NodeKind::Capture { .. })),
    {
        match self.ir.get(id) {
            Some(n) => matches!(n.kind, NodeKind::AnyNewline | NodeKind::ExtendedGrapheme),
            None => false,
        }
    }

    /// True if node `id` is a non-capturing group whose body is nothing,
    /// one assertion that needs no lookaround (`^`, `$`, `\A`, `\z`, `\Z`,
    /// `\G`, `\b`, `\B`) or a sequence of those: a test of the position
    /// that moves nothing, sets nothing and leaves no choice, so the group
    /// run again where it matched matches again (#1711).
    fn is_anchor_group(&self, id: NodeId) -> (r: bool)
        ensures
            r ==> kind_of(self.ir, id) matches Some(NodeKind::Group(_)),
    {
        let Some(n) = self.ir.get(id) else {
            return false;
        };
        let body = match &n.kind {
            NodeKind::Group(b) => *b,
            _ => return false,
        };
        let Some(b) = self.ir.get(body) else {
            return false;
        };
        match &b.kind {
            NodeKind::Empty | NodeKind::Assertion(_) => true,
            NodeKind::Concat(items) => {
                let mut k: usize = 0;
                while k < items.len()
                    decreases items.len() - k,
                {
                    match self.ir.get(items[k]) {
                        Some(x) => {
                            if !matches!(x.kind, NodeKind::Empty | NodeKind::Assertion(_)) {
                                return false;
                            }
                        },
                        None => return false,
                    }
                    k += 1;
                }
                true
            },
            _ => false,
        }
    }

    /// For an unbounded loop whose body can be empty: a register holding
    /// the iteration's start position, saved here.
    fn null_start(&mut self, nullable: bool) -> (r: Result<Option<u32>, CompileError>)
        requires
            old(self).ops_inv(),
        ensures
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            r matches Ok(Some(n)) ==> reg_ok(&final(self).prog, n),
            r matches Ok(Some(n)) ==> final(self).prog.insts@ == old(self).prog.insts@.push(Inst::RegSavePos { reg: n }),
            r matches Ok(None) ==> final(self).prog.insts@ == old(self).prog.insts@,
            r is Ok ==> keeps_patches(old(self).prog.insts@, final(self).prog.insts@),
            final(self).tasks == old(self).tasks,
            final(self).frames == old(self).frames,
            final(self).exits == old(self).exits,
            final(self).adv == old(self).adv,
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            final(self).depth == old(self).depth,
    {
        if !nullable {
            return Ok(None);
        }
        let (reg, _) = self.reg(false)?;
        Ok(Some(reg))
    }

    #[verifier::spinoff_prover]
    fn loop_end(&mut self, l: Loop) -> (r: Result<(), CompileError>)
        requires
            old(self).ops_inv(),
            held(
                old(self).prog.insts@.len() as int,
                old(self).frames@,
                old(self).tasks@,
                old(self).exits@,
                old(self).adv.exits@,
                Task::LoopEnd(l),
            ),
            loop_ok(&old(self).prog, l),
            task_patch(old(self).prog.insts@, Task::LoopEnd(l)),
        ensures
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).tasks == old(self).tasks,
            final(self).exits == old(self).exits,
            final(self).adv == old(self).adv,
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            l matches Loop::Optional { split, .. } ==> (split < old(self).prog.insts@.len() && old(self).prog.insts@.len()
                < subset::CODE_MAX ==> r is Ok),
            r is Ok ==> (l matches Loop::Optional { split, greedy } ==> opt_ended(*old(self), *final(self), split, greedy)),
            r is Ok ==> lead::post_step(
                old(self).ir,
                old(self).prog.insts@,
                old(self).tasks@,
                old(self).exits@,
                Task::LoopEnd(l),
                final(self).prog.insts@,
                final(self).tasks@,
                final(self).exits@,
            ),
    {
        let ghost cur = Task::LoopEnd(l);
        let ghost (i0, t0, e0) = (self.prog.insts@, self.tasks@, self.exits@);
        let ghost lead_on = crate::linear::lead_only(self.ir) && lead::post(self.ir, i0, t0.push(cur), e0);
        proof {
            if lead_on {
                lead::lemma_top(self.ir, i0, t0, e0, cur);
            }
        }
        match l {
            Loop::Optional { split: at, greedy } => {
                proof {
                    assert(has_mark(Task::LoopEnd(l), at as int));
                }
                let body = match at.checked_add(1) {
                    Some(b) => b,
                    None => return Err(internal()),
                };
                let end = self.pc()?;
                self.set_inst(at, split(greedy, body, end))?;
                proof {
                    if lead_on {
                        lead::lemma_patch(self.ir, i0, t0.push(cur), e0, at as int, split_spec(greedy, body, end));
                        lead::lemma_drop(self.ir, self.prog.insts@, t0, e0, cur);
                    }
                }
            },
            Loop::Star { head, greedy, null, used } => {
                proof {
                    assert(has_mark(Task::LoopEnd(l), head as int));
                }
                let mark = used && null.is_some();
                // NullCheck (if any) and the jump back, then the end.
                let extra = if mark {
                    3
                } else if null.is_some() {
                    2
                } else {
                    1
                };
                let end = match self.pc()?.checked_add(extra) {
                    Some(e) => e,
                    None => return Err(internal()),
                };
                match null {
                    Some(reg) => {
                        if mark {
                            // Upstream's `OP_KETRPOS` returns from the
                            // iteration, which records its end as used
                            // (#2078): a greedy used marker on the empty
                            // check's register (`Machine::counted`).
                            self.iter_marker(reg, 0, Ghost(t0.push(cur)))?;
                        }
                        let ghost i3 = self.prog.insts@;
                        self.emit_two(Inst::NullCheck { reg, exit: end }, Inst::Jump(head))?;
                        proof {
                            if lead_on {
                                lead::lemma_emit(self.ir, i3, t0.push(cur), e0, -1, Inst::NullCheck { reg, exit: end });
                                lead::lemma_emit(self.ir, i3.push(Inst::NullCheck { reg, exit: end }), t0.push(cur), e0, -1, Inst::Jump(head));
                            }
                        }
                    },
                    None => {
                        self.emit(Inst::Jump(head))?;
                        proof {
                            if lead_on {
                                lead::lemma_emit(self.ir, i0, t0.push(cur), e0, -1, Inst::Jump(head));
                            }
                        }
                    },
                }
                let body = match head.checked_add(1) {
                    Some(b) => b,
                    None => return Err(internal()),
                };
                let ghost i1 = self.prog.insts@;
                self.set_inst(head, split(greedy, body, end))?;
                proof {
                    if lead_on {
                        lead::lemma_patch(self.ir, i1, t0.push(cur), e0, head as int, split_spec(greedy, body, end));
                        lead::lemma_drop(self.ir, self.prog.insts@, t0, e0, cur);
                    }
                }
            },
            Loop::Plus { head, greedy, null, used } => {
                proof {
                    assert(has_mark(Task::LoopEnd(l), head as int));
                }
                let mark = used && null.is_some();
                let extra = if mark {
                    3
                } else if null.is_some() {
                    2
                } else {
                    1
                };
                let end = match self.pc()?.checked_add(extra) {
                    Some(e) => e,
                    None => return Err(internal()),
                };
                match null {
                    Some(reg) => {
                        if mark {
                            // As a star's (#2078).
                            self.iter_marker(reg, 0, Ghost(t0.push(cur)))?;
                        }
                        let ghost i3 = self.prog.insts@;
                        self.emit_two(Inst::NullCheck { reg, exit: end }, split(greedy, head, end))?;
                        proof {
                            if lead_on {
                                lead::lemma_emit(self.ir, i3, t0.push(cur), e0, -1, Inst::NullCheck { reg, exit: end });
                                lead::lemma_emit(
                                    self.ir,
                                    i3.push(Inst::NullCheck { reg, exit: end }),
                                    t0.push(cur),
                                    e0,
                                    -1,
                                    split_spec(greedy, head, end),
                                );
                            }
                        }
                    },
                    None => {
                        self.emit(split(greedy, head, end))?;
                        proof {
                            if lead_on {
                                lead::lemma_emit(self.ir, i0, t0.push(cur), e0, -1, split_spec(greedy, head, end));
                            }
                        }
                    },
                }
                proof {
                    if lead_on {
                        lead::lemma_drop(self.ir, self.prog.insts@, t0, e0, cur);
                    }
                }
            },
            Loop::Counted { .. } => {
                if self.hides(&l) {
                    return self.loop_end_hidden(l);
                }
                return self.loop_end_counted(l);
            },
        }
        Ok(())
    }

    /// [`Self::loop_end`] for a `Loop::Counted`, in a function of its own so
    /// that each verifies with headroom under its rlimit (#2030).
    #[verifier::spinoff_prover]
    fn loop_end_counted(&mut self, l: Loop) -> (r: Result<(), CompileError>)
        requires
            l is Counted,
            old(self).ops_inv(),
            held(
                old(self).prog.insts@.len() as int,
                old(self).frames@,
                old(self).tasks@,
                old(self).exits@,
                old(self).adv.exits@,
                Task::LoopEnd(l),
            ),
            loop_ok(&old(self).prog, l),
            task_patch(old(self).prog.insts@, Task::LoopEnd(l)),
        ensures
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).tasks == old(self).tasks,
            final(self).exits == old(self).exits,
            final(self).adv == old(self).adv,
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            r is Ok ==> lead::post_step(
                old(self).ir,
                old(self).prog.insts@,
                old(self).tasks@,
                old(self).exits@,
                Task::LoopEnd(l),
                final(self).prog.insts@,
                final(self).tasks@,
                final(self).exits@,
            ),
    {
        let ghost cur = Task::LoopEnd(l);
        let ghost (i0, t0, e0) = (self.prog.insts@, self.tasks@, self.exits@);
        let ghost lead_on = crate::linear::lead_only(self.ir) && lead::post(self.ir, i0, t0.push(cur), e0);
        proof {
            if lead_on {
                lead::lemma_top(self.ir, i0, t0, e0, cur);
            }
        }
        match l {
            Loop::Optional { .. } | Loop::Star { .. } | Loop::Plus { .. } => {},
            Loop::Counted {
                head,
                reg,
                min,
                null,
                used,
            } => {
                proof {
                    assert(has_mark(Task::LoopEnd(l), head as int));
                }
                if used {
                    // Upstream's `OP_KETRPOS` returns from the iteration,
                    // which records its end as used (#2078): from the
                    // `min`th iteration on (a marked loop is counted only
                    // from two; a star's or plus's marker is its own), the
                    // counter's value here, a used marker
                    // (`Machine::counted`).
                    self.iter_marker(reg, min, Ghost(t0.push(cur)))?;
                }
                let ghost i0 = self.prog.insts@;
                match null {
                    None => {
                        self.emit(Inst::Jump(head))?;
                        proof {
                            if lead_on {
                                lead::lemma_emit(self.ir, i0, t0.push(cur), e0, -1, Inst::Jump(head));
                            }
                        }
                    },
                    Some(start) => {
                        // Below `min` iterations go straight back; from
                        // then on an empty iteration leaves the loop.
                        let check = match self.pc()?.checked_add(2) {
                            Some(c) => c,
                            None => return Err(internal()),
                        };
                        self.emit_two(
                            Inst::Repeat {
                                reg,
                                min,
                                max: min,
                                greedy: true,
                                exit: check,
                            },
                            Inst::Jump(head),
                        )?;
                        let ghost i1 = self.prog.insts@;
                        proof {
                            if lead_on {
                                let a = Inst::Repeat { reg, min, max: min, greedy: true, exit: check };
                                lead::lemma_emit(self.ir, i0, t0.push(cur), e0, -1, a);
                                lead::lemma_emit(self.ir, i0.push(a), t0.push(cur), e0, -1, Inst::Jump(head));
                            }
                        }
                        let end = match check.checked_add(2) {
                            Some(e) => e,
                            None => return Err(internal()),
                        };
                        self.emit_two(
                            Inst::NullCheck {
                                reg: start,
                                exit: end,
                            },
                            Inst::Jump(head),
                        )?;
                        proof {
                            if lead_on {
                                let a = Inst::NullCheck { reg: start, exit: end };
                                lead::lemma_emit(self.ir, i1, t0.push(cur), e0, -1, a);
                                lead::lemma_emit(self.ir, i1.push(a), t0.push(cur), e0, -1, Inst::Jump(head));
                            }
                        }
                    },
                }
                let ghost i2 = self.prog.insts@;
                let end = self.pc()?;
                let Inst::Repeat {
                    reg: r_reg,
                    min: r_min,
                    max: r_max,
                    greedy: r_greedy,
                    ..
                } = self.inst_at(head)?
                else {
                    return Err(internal());
                };
                self.set_inst(head, Inst::Repeat {
                    reg: r_reg,
                    min: r_min,
                    max: r_max,
                    greedy: r_greedy,
                    exit: end,
                })?;
                proof {
                    if lead_on {
                        let a = Inst::Repeat { reg: r_reg, min: r_min, max: r_max, greedy: r_greedy, exit: end };
                        lead::lemma_patch(self.ir, i2, t0.push(cur), e0, head as int, a);
                        lead::lemma_drop(self.ir, self.prog.insts@, t0, e0, cur);
                    }
                }
            },
        }
        Ok(())
    }

    /// Whether counted loop `l` hides its iterations' marks (#2079): a
    /// hider ([`mark_hider`]) two instructions before its head, which
    /// only [`Self::possessive_start`] puts there.
    fn hides(&self, l: &Loop) -> bool {
        match *l {
            Loop::Counted { head, .. } => head >= 2 && matches!(
                self.inst_at(head - 2),
                Ok(Inst::Verb { verb: Verb::Mark, name: None })
            ),
            _ => false,
        }
    }

    /// [`Self::loop_end_counted`] for a possessive `{n,}+` loop in a
    /// pattern with a `(*SKIP:NAME)` (#2079), whose head
    /// [`Self::possessive_start`] put a hider two instructions before
    /// (before the counter's `RegSet`). From the `n`th iteration on, each
    /// ends with a hider, which makes its marks inert down to the
    /// iteration's start: the loop's choice point, its head waiting from
    /// `n - 1` on, resuming at an exit check that refuses fewer than `n`
    /// (`verbs::hide_marks`). A function of its own, on a prover of its
    /// own, so that each verifies with headroom under its rlimit.
    #[verifier::spinoff_prover]
    fn loop_end_hidden(&mut self, l: Loop) -> (r: Result<(), CompileError>)
        requires
            l is Counted,
            old(self).ops_inv(),
            held(
                old(self).prog.insts@.len() as int,
                old(self).frames@,
                old(self).tasks@,
                old(self).exits@,
                old(self).adv.exits@,
                Task::LoopEnd(l),
            ),
            loop_ok(&old(self).prog, l),
            task_patch(old(self).prog.insts@, Task::LoopEnd(l)),
        ensures
            r is Ok ==> final(self).ops_inv() && grows(&old(self).prog, &final(self).prog),
            final(self).tasks == old(self).tasks,
            final(self).exits == old(self).exits,
            final(self).adv == old(self).adv,
            final(self).ir == old(self).ir,
            old(self).prog.insts@.len() <= final(self).prog.insts@.len(),
            final(self).prog.captures == old(self).prog.captures,
            final(self).prog.compile_options == old(self).prog.compile_options,
            r is Ok ==> lead::post_step(
                old(self).ir,
                old(self).prog.insts@,
                old(self).tasks@,
                old(self).exits@,
                Task::LoopEnd(l),
                final(self).prog.insts@,
                final(self).tasks@,
                final(self).exits@,
            ),
    {
        let ghost cur = Task::LoopEnd(l);
        let ghost (i0, t0, e0) = (self.prog.insts@, self.tasks@, self.exits@);
        let ghost lead_on = crate::linear::lead_only(self.ir) && lead::post(self.ir, i0, t0.push(cur), e0);
        proof {
            if lead_on {
                lead::lemma_top(self.ir, i0, t0, e0, cur);
            }
        }
        match l {
            Loop::Optional { .. } | Loop::Star { .. } | Loop::Plus { .. } => {},
            Loop::Counted {
                head,
                reg,
                min,
                null,
                used,
            } => {
                proof {
                    assert(has_mark(Task::LoopEnd(l), head as int));
                }
                if used {
                    // Upstream's `OP_KETRPOS` returns from the iteration,
                    // which records its end as used (#2078): from the
                    // `min`th iteration on (a marked loop is counted only
                    // from two; a star's or plus's marker is its own), the
                    // counter's value here, a used marker
                    // (`Machine::counted`).
                    self.iter_marker(reg, min, Ghost(t0.push(cur)))?;
                }
                // Below `min` iterations go straight back; from then on
                // the iteration hides its marks, and an empty one leaves
                // the loop.
                let ghost i0 = self.prog.insts@;
                let check = match self.pc()?.checked_add(2) {
                    Some(c) => c,
                    None => return Err(internal()),
                };
                self.emit_two(
                    Inst::Repeat {
                        reg,
                        min,
                        max: min,
                        greedy: true,
                        exit: check,
                    },
                    Inst::Jump(head),
                )?;
                proof {
                    if lead_on {
                        let a = Inst::Repeat { reg, min, max: min, greedy: true, exit: check };
                        lead::lemma_emit(self.ir, i0, t0.push(cur), e0, -1, a);
                        lead::lemma_emit(self.ir, i0.push(a), t0.push(cur), e0, -1, Inst::Jump(head));
                    }
                }
                self.hider(Ghost(t0.push(cur)))?;
                let ghost i1 = self.prog.insts@;
                match null {
                    Some(start) => {
                        let end = match self.pc()?.checked_add(2) {
                            Some(e) => e,
                            None => return Err(internal()),
                        };
                        self.emit_two(
                            Inst::NullCheck {
                                reg: start,
                                exit: end,
                            },
                            Inst::Jump(head),
                        )?;
                        proof {
                            if lead_on {
                                let a = Inst::NullCheck { reg: start, exit: end };
                                lead::lemma_emit(self.ir, i1, t0.push(cur), e0, -1, a);
                                lead::lemma_emit(self.ir, i1.push(a), t0.push(cur), e0, -1, Inst::Jump(head));
                            }
                        }
                    },
                    None => {
                        self.emit(Inst::Jump(head))?;
                        proof {
                            if lead_on {
                                lead::lemma_emit(self.ir, i1, t0.push(cur), e0, -1, Inst::Jump(head));
                            }
                        }
                    },
                }
                let ghost i2 = self.prog.insts@;
                let end = self.pc()?;
                let Inst::Repeat {
                    reg: r_reg,
                    min: r_min,
                    max: r_max,
                    greedy: r_greedy,
                    ..
                } = self.inst_at(head)?
                else {
                    return Err(internal());
                };
                // The head waits from `n - 1` on, so that the `n`th
                // iteration starts with its choice point.
                let r_min = match r_min.checked_sub(1) {
                    Some(v) => v,
                    None => return Err(internal()),
                };
                self.set_inst(head, Inst::Repeat {
                    reg: r_reg,
                    min: r_min,
                    max: r_max,
                    greedy: r_greedy,
                    exit: end,
                })?;
                proof {
                    if lead_on {
                        let a = Inst::Repeat { reg: r_reg, min: r_min, max: r_max, greedy: r_greedy, exit: end };
                        lead::lemma_patch(self.ir, i2, t0.push(cur), e0, head as int, a);
                    }
                }
                // The exit check: fewer than `n` iterations fail.
                self.exit_check(reg, min, Ghost(t0.push(cur)))?;
                proof {
                    if lead_on {
                        lead::lemma_drop(self.ir, self.prog.insts@, t0, e0, cur);
                    }
                }
            },
        }
        Ok(())
    }
}

/// [`internal`], as a spec.
pub(crate) open spec fn internal_spec() -> CompileError {
    CompileError { code: codes::ERROR_INTERNAL_BAD_CODE, offset: 0 }
}

/// A used marker (#2078): a `Repeat` whose exit is the next instruction,
/// so either way it goes on there, which nothing else emits. Reached with
/// its counter at `t` or more, a `greedy` one records the position as
/// used for the recursion loop check, as upstream's `OP_KETRPOS` does
/// (the end of a possessive group repeat's iteration); a lazy one before
/// a backreference makes that reference's failure record nothing, as
/// upstream's repeated `OP_REF` does past its minimum
/// (`Machine::counted`, `Machine::quiet_fail`).
pub(crate) fn used_marker(reg: u32, t: u32, greedy: bool, next: u32) -> (r: Inst)
    ensures
        r == (Inst::Repeat { reg, min: t, max: t, greedy, exit: next }),
{
    Inst::Repeat { reg, min: t, max: t, greedy, exit: next }
}

/// The end of an iteration of a possessive group repeat in a pattern with
/// a `(*SKIP:NAME)` (#2079): an unnamed `(*MARK)`, which no pattern
/// gives, makes the iteration's `(*MARK)`s invisible to a `(*SKIP:NAME)`
/// (`vm/verbs.rs`, `hide_marks`).
pub(crate) fn mark_hider() -> (r: Inst)
    ensures
        r == (Inst::Verb { verb: Verb::Mark, name: None }),
{
    Inst::Verb { verb: Verb::Mark, name: None }
}

/// A `(*THEN)` scope marker (`vm/verbs.rs`).
fn then_marker(verb: Verb) -> (r: Inst)
    ensures
        r == (Inst::Verb { verb, name: None }),
{
    Inst::Verb { verb, name: None }
}

/// [`split`], as a spec.
pub(crate) open spec fn split_spec(greedy: bool, body: u32, exit: u32) -> Inst {
    if greedy {
        Inst::Split { first: body, second: exit }
    } else {
        Inst::Split { first: exit, second: body }
    }
}

/// A choice between the loop body and its exit, the body first when
/// greedy.
fn split(greedy: bool, body: u32, exit: u32) -> (r: Inst)
    ensures
        r == (if greedy { Inst::Split { first: body, second: exit } } else { Inst::Split { first: exit, second: body } }),
        r == split_spec(greedy, body, exit),
{
    if greedy {
        Inst::Split {
            first: body,
            second: exit,
        }
    } else {
        Inst::Split {
            first: exit,
            second: body,
        }
    }
}

/// Node `id` is nullable by what is known so far (nodes not yet seen
/// count as nullable).
fn nullable_of(out: &[bool], id: NodeId) -> bool {
    match out.get(id.index()) {
        Some(n) => *n,
        None => true,
    }
}

/// Which nodes may match the empty string, bottom up (children come before
/// their parents in the arena). Nodes this module does not compile count
/// as nullable, which only adds an empty-iteration check. One entry per
/// node. The same walk says whether the pattern has a `(*SKIP:NAME)`
/// ([`Compiler::skip_name`]).
fn nullable(ir: &Ir, Tracked(m): Tracked<&mut work::Meter>) -> (r: Result<(Vec<bool>, bool), CompileError>)
    ensures
        final(m).n <= old(m).n + ir.nodes@.len() + work::kids_total(ir.nodes@, ir.nodes@.len() as int),
        subset::heap_err(r),
        r matches Ok((v, _)) ==> v@.len() == ir.nodes@.len(),
{
    let mut out: Vec<bool> = Vec::new();
    if vec_try_reserve_exact(&mut out, ir.nodes.len()).is_err() {
        return Err(heap_failed());
    }
    let mut skip_name = false;
    let mut k = 0;
    while k < ir.nodes.len()
        invariant
            out@.len() == k,
            k <= ir.nodes@.len(),
            crate::budget::spec_capacity(&out) >= ir.nodes@.len(),
            m.n <= old(m).n + k + work::kids_total(ir.nodes@, k as int),
        decreases ir.nodes@.len() - k,
    {
        proof {
            m.n = m.n + 1;
        }
        let n = match &ir.nodes[k].kind {
            NodeKind::Literal(_)
            | NodeKind::CaselessLiteral(_)
            | NodeKind::Class(_)
            | NodeKind::Property(_)
            | NodeKind::AnyChar
            | NodeKind::AnyNotNewline
            | NodeKind::AnyCodeUnit
            | NodeKind::AnyNewline
            | NodeKind::ExtendedGrapheme => false,
            NodeKind::Concat(items) => {
                let mut all = true;
                let mut j = 0;
                while j < items.len()
                    invariant_except_break
                        m.n <= old(m).n + k + 1 + work::kids_total(ir.nodes@, k as int) + j,
                    invariant
                        j <= items@.len(),
                        m.n <= old(m).n + k + 1 + work::kids_total(ir.nodes@, k as int) + items@.len(),
                    decreases items@.len() - j,
                {
                    proof {
                        m.n = m.n + 1;
                    }
                    if !nullable_of(&out, items[j]) {
                        all = false;
                        break;
                    }
                    j += 1;
                }
                all
            },
            NodeKind::Alternation(alts) => {
                let mut any = alts.is_empty();
                let mut j = 0;
                while !any && j < alts.len()
                    invariant
                        j <= alts@.len(),
                        m.n <= old(m).n + k + 1 + work::kids_total(ir.nodes@, k as int) + j,
                    decreases alts@.len() - j,
                {
                    proof {
                        m.n = m.n + 1;
                    }
                    if nullable_of(&out, alts[j]) {
                        any = true;
                    }
                    j += 1;
                }
                any
            },
            NodeKind::Group(child) => nullable_of(&out, *child),
            NodeKind::Capture { child, .. } => nullable_of(&out, *child),
            NodeKind::Atomic(child) => nullable_of(&out, *child),
            NodeKind::Repeat(r) => r.min == 0 || nullable_of(&out, r.child),
            NodeKind::Verb(v) => {
                if matches!(v.kind, VerbKind::Skip) && v.name.is_some() {
                    skip_name = true;
                }
                true
            },
            _ => true,
        };
        crate::budget::push_within(&mut out, n);
        k += 1;
    }
    Ok((out, skip_name))
}

/// The code units of character `c` in a library of `width`, as values,
/// and how many there are: in UTF mode its encoding as upstream's
/// `PRIV(ord2utf)` writes it, otherwise the one unit holding it.
///
/// - UTF-8: one to four bytes; a surrogate (only reachable with
///   `PCRE2_EXTRA_ALLOW_SURROGATE_ESCAPES`) gets the three-byte `ED xx xx`
///   form (#123).
/// - UTF-16: one unit up to 0xffff, a surrogate pair above.
/// - UTF-32: one unit.
///
/// A value above U+10FFFF in UTF-8 or UTF-16 is an internal error; outside
/// UTF mode the caller checks that the unit fits (`CodeUnit::from_value`).
pub(crate) fn char_units(
    c: u32,
    utf: bool,
    width: Width,
) -> (r: Result<([u32; 4], usize), CompileError>)
    ensures
        r matches Ok((u, n)) ==> 1 <= n <= 4 && (n == 1 ==> u[0] == c),
        (!utf || width == Width::W32) ==> r == Ok::<([u32; 4], usize), CompileError>(([c, 0, 0, 0], 1)),
        c <= 0x7f ==> r == Ok::<([u32; 4], usize), CompileError>(([c, 0, 0, 0], 1)),
        utf && width != Width::W32 && c > 0x10_ffff ==> r == Err::<([u32; 4], usize), CompileError>(internal_spec()),
        // A unit below 0x80 is the character itself: every unit of a
        // longer encoding has its top bit set.
        r matches Ok((u, n)) ==> forall|j: int| 0 <= j < n && #[trigger] u@[j] < 0x80 ==> u@[j] == c,
{
    proof {
        assert(forall|x: u32| #[trigger] (0x80u32 | x) >= 0x80u32) by (bit_vector);
        assert(forall|x: u32| #[trigger] (0xc0u32 | x) >= 0x80u32) by (bit_vector);
        assert(forall|x: u32| #[trigger] (0xe0u32 | x) >= 0x80u32) by (bit_vector);
        assert(forall|x: u32| #[trigger] (0xf0u32 | x) >= 0x80u32) by (bit_vector);
        assert(forall|x: u32| #[trigger] (0xd800u32 | x) >= 0x80u32) by (bit_vector);
        assert(forall|x: u32| #[trigger] (0xdc00u32 | x) >= 0x80u32) by (bit_vector);
    }
    if !utf || width == Width::W32 {
        return Ok(([c, 0, 0, 0], 1));
    }
    if width == Width::W16 {
        return if c <= 0xffff {
            Ok(([c, 0, 0, 0], 1))
        } else if c <= 0x10_ffff {
            let v = c - 0x1_0000;
            Ok(([0xd800 | (v >> 10), 0xdc00 | (v & 0x3ff), 0, 0], 2))
        } else {
            Err(internal())
        };
    }
    Ok(if c <= 0x7f {
        ([c, 0, 0, 0], 1)
    } else if c <= 0x7ff {
        ([0xc0 | (c >> 6), 0x80 | (c & 0x3f), 0, 0], 2)
    } else if c <= 0xffff {
        (
            [
                0xe0 | (c >> 12),
                0x80 | ((c >> 6) & 0x3f),
                0x80 | (c & 0x3f),
                0,
            ],
            3,
        )
    } else if c <= 0x10_ffff {
        (
            [
                0xf0 | (c >> 18),
                0x80 | ((c >> 12) & 0x3f),
                0x80 | ((c >> 6) & 0x3f),
                0x80 | (c & 0x3f),
            ],
            4,
        )
    } else {
        return Err(internal());
    })
}

/// Appends the first `n` unit values of `units` to a run of `U`; a value
/// `U` cannot hold, or more than four, is an internal error, never
/// truncated.
fn push_units<U: CodeUnit>(out: &mut Vec<U>, units: &[u32; 4], n: usize, Tracked(m): Tracked<&mut work::Meter>) -> (r: Result<
    (),
    CompileError,
>)
    ensures
        final(m).n <= old(m).n + 4,
        n <= 4 && (forall|j: int| 0 <= j < n ==> units@[j] <= U::MAX) ==> subset::heap_err(r),
        r is Ok ==> final(out)@.len() == old(out)@.len() + n,
        r is Ok ==> final(out)@.subrange(0, old(out)@.len() as int) == old(out)@,
        r is Ok ==> forall|j: int| old(out)@.len() <= j < old(out)@.len() + n ==> #[trigger] final(out)@[j].spec_value() == units@[j - old(out)@.len()],
{
    if n > 4 {
        return Err(internal());
    }
    if crate::budget::try_reserve(out, n).is_err() {
        return Err(heap_failed());
    }
    let ghost before = out@;
    let mut k = 0;
    while k < n
        invariant
            n <= 4,
            k <= n,
            out@.len() == before.len() + k,
            out@.subrange(0, before.len() as int) == before,
            forall|j: int| before.len() <= j < before.len() + k ==> #[trigger] out@[j].spec_value() == units@[j - before.len()],
            crate::budget::spec_capacity(out) >= before.len() + n,
            m.n == old(m).n + k,
        decreases n - k,
    {
        proof {
            m.n = m.n + 1;
        }
        match U::from_value(units[k]) {
            Some(u) => crate::budget::push_within(out, u),
            None => return Err(internal()),
        }
        proof {
            assert(out@.subrange(0, before.len() as int) =~= before);
        }
        k += 1;
    }
    Ok(())
}

/// Appends the code units of character `c` ([`char_units`]) to a run of
/// `U`.
pub(crate) fn push_char<U: CodeUnit>(
    out: &mut Vec<U>,
    c: u32,
    utf: bool,
    Tracked(m): Tracked<&mut work::Meter>,
) -> (r: Result<(), CompileError>)
    ensures
        final(m).n <= old(m).n + 4,
        c <= 0x7f ==> subset::heap_err(r),
        r is Ok ==> final(out)@.len() > old(out)@.len(),
        c <= 0x7f ==> (r is Ok ==> final(out)@.len() == old(out)@.len() + 1
            && final(out)@.subrange(0, old(out)@.len() as int) == old(out)@
            && final(out)@[old(out)@.len() as int].spec_value() == c),
        r is Ok ==> final(out)@.subrange(0, old(out)@.len() as int) == old(out)@,
        r is Ok ==> forall|j: int| old(out)@.len() <= j < final(out)@.len() && #[trigger] final(out)@[j].spec_value() < 0x80
            ==> final(out)@[j].spec_value() == c,
{
    proof {
        U::lemma_max();
    }
    let (units, n) = char_units(c, utf, U::WIDTH)?;
    proof {
        broadcast use vstd::array::group_array_axioms;
        if c <= 0x7f {
            assert(units@[0] == c && units@[1] == 0 && units@[2] == 0 && units@[3] == 0);
        }
    }
    push_units(out, &units, n, Tracked(m))
}

/// The VM form of a zero-width assertion. `\b` uses Unicode word
/// characters under `PCRE2_UCP` unless `PCRE2_EXTRA_ASCII_BSW` keeps it to
/// the tables.
fn anchor(a: Anchor, node: &Node) -> (r: Inst)
    ensures
        r is Assert || r is UcpWordBoundary || r is WordBoundary,
        a is Circ || a is Dollar ==> r == Inst::Assert(gseq::vm_anc(a)),
        r is UcpWordBoundary ==> a is WordBoundary && node.options.compile & UCP != 0,
{
    let ucp_word = node.options.compile & UCP != 0 && node.options.extra & EXTRA_ASCII_BSW == 0;
    Inst::Assert(match a {
        Anchor::SubjectStart => vm::Anchor::SubjectStart,
        Anchor::SubjectEnd => vm::Anchor::SubjectEnd,
        Anchor::SubjectEndOrNewline => vm::Anchor::SubjectEndOrNewline,
        Anchor::Circ => vm::Anchor::Circ,
        Anchor::CircMultiline { alt_circumflex } => vm::Anchor::CircMultiline { alt_circumflex },
        Anchor::Dollar { endonly } => vm::Anchor::Dollar { endonly },
        Anchor::DollarMultiline => vm::Anchor::DollarMultiline,
        Anchor::MatchStart => vm::Anchor::MatchStart,
        Anchor::WordBoundary { negated } => {
            return if ucp_word {
                Inst::UcpWordBoundary { negated }
            } else {
                Inst::WordBoundary { negated }
            };
        },
    })
}

/// Whether [`Compiler::one_item`] compiles node `id` (a class or a
/// property, of kind `kind`) to [`Inst::Any`]: in UTF mode
/// [`utf_allany_counted`], and outside it a class in the 16- and 32-bit
/// libraries [`allany_upto_counted`] up to their largest code unit. Its
/// rounds are theirs, at most [`work::allany_work`] (PW7, #1168).
fn allany_item(ir: &Ir, id: NodeId, kind: &NodeKind, utf: bool, width: Width, Tracked(m): Tracked<&mut work::Meter>) -> (r: bool)
    ensures
        r ==> (*kind is Class || *kind is Property),
        r && !utf ==> *kind is Class && width != Width::W8,
        r ==> match *kind {
            NodeKind::Class(s) => forall|x: u32| x < 0x80 ==> #[trigger] s.spec_contains(x),
            NodeKind::Property(p) => forall|x: u32| x < 0x80 ==> #[trigger] p.spec_holds(x),
            _ => true,
        },
        final(m).n <= old(m).n + work::allany_work(kind),
{
    match kind {
        NodeKind::Class(_) if utf => utf_allany_counted(ir, id, kind, Tracked(m)),
        NodeKind::Property(_) if utf => utf_allany_counted(ir, id, kind, Tracked(m)),
        NodeKind::Class(_) if width != Width::W8 => allany_upto_counted(ir, id, kind, max_char_for(false, width), Tracked(m)),
        _ => false,
    }
}

/// UTF mode: whether upstream compiles node `id` (of kind `kind`) to
/// `OP_ALLANY`, as `Study`'s leaves do: `\p{Any}`, a class without
/// property tests of every character (`full_or_empty`), or a folded class
/// with property tests whose bitmap is full and whose ranges hold every
/// character from 256 up (`folded_full`). An extended class kept as
/// `OP_ECLASS` is not. The VM runs it as `.` in dotall mode, which takes
/// the stray continuation units of an unchecked subject (#375).
pub(crate) fn utf_allany(ir: &Ir, id: NodeId, kind: &NodeKind) -> (r: bool)
    ensures
        r ==> (*kind is Class || *kind is Property),
        r ==> match *kind {
            NodeKind::Class(s) => forall|x: u32| x < 0x80 ==> #[trigger] s.spec_contains(x),
            NodeKind::Property(p) => forall|x: u32| x < 0x80 ==> #[trigger] p.spec_holds(x),
            _ => true,
        },
{
    let tracked mut m = work::Meter { n: 0 };
    utf_allany_counted(ir, id, kind, Tracked(&mut m))
}

/// [`utf_allany`], its rounds counted (PW7 and PW9, #1168): at most
/// [`work::allany_work`] of the node.
pub(crate) fn utf_allany_counted(ir: &Ir, id: NodeId, kind: &NodeKind, Tracked(m): Tracked<&mut work::Meter>) -> (r: bool)
    ensures
        r ==> (*kind is Class || *kind is Property),
        r ==> match *kind {
            NodeKind::Class(s) => forall|x: u32| x < 0x80 ==> #[trigger] s.spec_contains(x),
            NodeKind::Property(p) => forall|x: u32| x < 0x80 ==> #[trigger] p.spec_holds(x),
            _ => true,
        },
        final(m).n <= old(m).n + work::allany_work(kind),
{
    // Tests count the calls (the DFA builder asks once per node, #1419).
    #[cfg(test)]
    allany_calls::bump();
    allany_upto_counted(ir, id, kind, 0x10_ffff, Tracked(m))
}

/// [`utf_allany`] for a mode whose largest character is `max`: whether
/// upstream compiles node `id` to `OP_ALLANY`. Outside UTF mode it is
/// asked of the 16- and 32-bit libraries only, where a class holds every
/// code unit when its bitmap is full and its ranges or a negated special
/// such as `\S` take every character from 256 up (#669). Its rounds are
/// counted (PW7, #1168): the search for the class's shape, the scan of
/// its ranges and its bitmap's, at most [`work::allany_work`].
fn allany_upto_counted(ir: &Ir, id: NodeId, kind: &NodeKind, max: u32, Tracked(m): Tracked<&mut work::Meter>) -> (r: bool)
    ensures
        r ==> (*kind is Class || *kind is Property),
        // Every ASCII character is in it.
        r && max >= 0x7f ==> match *kind {
            NodeKind::Class(s) => forall|x: u32| x < 0x80 ==> #[trigger] s.spec_contains(x),
            NodeKind::Property(p) => forall|x: u32| x < 0x80 ==> #[trigger] p.spec_holds(x),
            _ => true,
        },
        final(m).n <= old(m).n + work::allany_work(kind),
{
    let set = match kind {
        NodeKind::Property(p) => {
            proof {
                assert forall|x: u32| x < 0x80 implies cg_pcre2_unicode::props::spec_has_property(x, UProp::Any) by {
                    cg_pcre2_unicode::props::lemma_has_property_def(x, UProp::Any);
                }
            }
            return !p.negated && matches!(p.prop, UProp::Any);
        },
        NodeKind::Class(set) => set,
        _ => return false,
    };
    let ghost m0 = m.n;
    let tracked mut st = cg_pcre2_syntax::sort::Steps { n: 0 };
    let shape = ir.class_shape_counted(id, Tracked(&mut st));
    proof {
        m.n = m.n + st.n;
    }
    if matches!(shape, Some(ClassShape::Eclass)) {
        return false;
    }
    if set.props.is_empty() {
        let ranges = set.ranges.as_slice();
        proof {
            if ranges@.len() > 0 {
                assert forall|x: u32| x <= ranges@[0].1 && ranges@[0].0 == 0 implies cg_pcre2_syntax::ir::covers(set.ranges@, x as int) by {
                    assert(cg_pcre2_syntax::ir::in_range(set.ranges@[0], x as int));
                }
            }
        }
        return match (ranges.len(), ranges.first()) {
            (0, _) => set.negated,
            (1, Some(&(0, hi))) => hi >= max && !set.negated,
            _ => false,
        };
    }
    if !matches!(shape, Some(ClassShape::Folded)) || set.negated {
        return false;
    }
    if !crate::analysis::study::covers_from_256_counted(set.ranges.as_slice(), max, Tracked(m)) {
        return false;
    }
    let tracked mut st = cg_pcre2_syntax::sort::Steps { n: 0 };
    let words = set.bitmap_below_256_counted(Tracked(&mut st));
    proof {
        m.n = m.n + st.n;
        assert(m.n <= m0 + work::allany_work(kind));
    }
    proof {
        assert(forall|s: u64| s < 64 ==> #[trigger] ((0xffff_ffff_ffff_ffffu64 >> s) & 1u64) == 1u64) by (bit_vector);
        assert forall|x: u32| x < 0x80 && words[0] == u64::MAX && words[1] == u64::MAX implies set.spec_contains(x) by {
            assert(words[(x as int / 64) as int] == u64::MAX);
            assert(((0xffff_ffff_ffff_ffffu64 >> ((x as int % 64) as u64)) & 1u64) == 1u64);
            assert(cg_pcre2_syntax::ir::bit(words, x as int));
        }
    }
    words[0] == u64::MAX && words[1] == u64::MAX && words[2] == u64::MAX && words[3] == u64::MAX
}

/// A [`ClassSet`] as a VM class: code points below 256 in the bitmap, the
/// rest as ranges; an inverted range is an internal error.
// In a z3 instance of its own, as `set_bits` is: their bitmap facts would
// otherwise weigh on the functions verified after them in the module.
#[verifier::spinoff_prover]
fn class(set: &ClassSet, Tracked(m): Tracked<&mut work::Meter>) -> (r: Result<Class, CompileError>)
    ensures
        final(m).n <= old(m).n + 33 * set.ranges@.len() + set.props@.len(),
        r matches Ok(c) ==> c.negated == set.negated && class_ok(c),
        // #2335: the ranges at or above 256, in order, the first clipped
        // to start at 256, so a normalized set's are sorted.
        r matches Ok(c) ==> (cg_pcre2_syntax::ir::wf(set.ranges@) ==> vm::verify::ranges_sorted(c.ranges@)),
        subset::low_set(set) ==> (r matches Ok(c) && subset::low_class(c, set)),
        r matches Ok(c) ==> forall|x: u32| x < 0x80 ==> #[trigger] vm::verify::class_member(c, x) == set.spec_contains(x),
{
    let mut class = Class {
        bits: [0; 32],
        ranges: Vec::new(),
        props: Vec::new(),
        negated: false,
        in_place: InPlace::Never,
        class_op: false,
    };
    let ghost low = subset::low_set(set);
    proof {
        broadcast use vstd::array::group_array_axioms;
        assert forall|c: u32| c < 256 implies !(#[trigger] subset::bit_set(class.bits, c)) by {
            assert((c >> 3u32) < 32u32) by (bit_vector)
                requires
                    c < 256u32;
            assert(class.bits[(c >> 3) as int] == 0u8);
            assert((0u8 & (1u8 << (c & 7u32))) == 0u8) by (bit_vector);
        }
    }
    let ghost norm = cg_pcre2_syntax::ir::wf(set.ranges@);
    let mut k = 0;
    while k < set.ranges.len()
        invariant
            class_ok(class),
            low == subset::low_set(set),
            norm == cg_pcre2_syntax::ir::wf(set.ranges@),
            norm ==> vm::verify::ranges_sorted(class.ranges@),
            norm && k > 0 ==> forall|j: int| 0 <= j < class.ranges@.len() ==> (#[trigger] class.ranges@[j]).1 <= set.ranges@[k - 1].1,
            k == 0 ==> class.ranges@.len() == 0,
            k <= set.ranges@.len(),
            low ==> class.ranges@.len() == 0 && class.props@.len() == 0 && !class.negated
                && class.in_place == InPlace::Never,
            forall|c: u32| c < 256 ==> (#[trigger] subset::bit_set(class.bits, c)
                <==> subset::covers_upto(set.ranges@, k as int, c as int)),
            forall|j: int| 0 <= j < class.ranges@.len() ==> (#[trigger] class.ranges@[j]).0 >= 256,
            m.n <= old(m).n + 33 * k,
        decreases set.ranges@.len() - k,
    {
        proof {
            m.n = m.n + 1;
        }
        let (lo, hi) = set.ranges[k];
        if lo > hi {
            return Err(internal());
        }
        let ghost b0 = class.bits;
        let ghost r0 = class.ranges@;
        if lo < 256 {
            set_bits_counted(&mut class.bits, lo, if hi < 255 { hi } else { 255 }, Tracked(m));
        }
        if hi >= 256 {
            try_push(&mut class.ranges, (if lo > 256 { lo } else { 256 }, hi))?;
        }
        proof {
            assert(set.ranges@[k as int] == (lo, hi));
            assert forall|c: u32| c < 256 implies (#[trigger] subset::bit_set(class.bits, c)
                <==> subset::covers_upto(set.ranges@, k + 1, c as int)) by {
                subset::lemma_covers_upto_step(set.ranges@, k as int, c as int);
                if lo >= 256 {
                    assert(class.bits == b0);
                }
            }
            assert forall|j: int| 0 <= j < class.ranges@.len() implies (#[trigger] class.ranges@[j]).0 >= 256 by {
                if j < r0.len() {
                    assert(class.ranges@[j] == r0[j]);
                }
            }
            if norm {
                if k > 0 {
                    assert(set.ranges@[k - 1].1 + 1 < set.ranges@[k as int].0);
                }
                // A range at or above 256 is kept with its start
                // clipped to 256, after every range kept so far (the
                // invariant's ends); one below 256 is dropped.
                if hi < 256 {
                    assert(class.ranges@ == r0);
                    assert forall|j: int| 0 <= j < class.ranges@.len() implies (#[trigger] class.ranges@[j]).1 <= set.ranges@[k as int].1 by {
                        assert(class.ranges@[j].1 <= set.ranges@[k - 1].1);
                    }
                }
            }
        }
        k += 1;
    }
    let ghost bits_done = class.bits;
    let ghost ranges_done = class.ranges@;
    let mut k = 0;
    while k < set.props.len()
        invariant
            class_ok(class),
            low == subset::low_set(set),
            low ==> set.props@.len() == 0,
            k <= set.props@.len(),
            class.props@.len() == k,
            class.bits == bits_done,
            class.ranges@ == ranges_done,
            norm == cg_pcre2_syntax::ir::wf(set.ranges@),
            norm ==> vm::verify::ranges_sorted(ranges_done),
            class.in_place == InPlace::Never,
            low ==> ranges_done.len() == 0 && !class.negated,
            forall|c: u32| c < 256 ==> (#[trigger] subset::bit_set(bits_done, c)
                <==> subset::covers_upto(set.ranges@, set.ranges@.len() as int, c as int)),
            forall|j: int| 0 <= j < ranges_done.len() ==> (#[trigger] ranges_done[j]).0 >= 256,
            forall|j: int, x: u32| 0 <= j < k ==> #[trigger] vm::verify::prop_spec(class.props@[j], x) == set.props@[j].spec_holds(x),
            m.n <= old(m).n + 33 * set.ranges@.len() + k,
        decreases set.props@.len() - k,
    {
        proof {
            m.n = m.n + 1;
        }
        let ghost ps0 = class.props@;
        try_push(&mut class.props, class_prop(set.props[k]))?;
        proof {
            assert forall|j: int, x: u32| 0 <= j < k + 1 implies #[trigger] vm::verify::prop_spec(class.props@[j], x)
                == set.props@[j].spec_holds(x) by {
                if j < k {
                    assert(class.props@[j] == ps0[j]);
                }
            }
        }
        k += 1;
    }
    class.negated = set.negated;
    proof {
        assert forall|c: u32| c < 256 implies (#[trigger] subset::bit_set(class.bits, c)
            <==> cg_pcre2_syntax::ir::covers(set.ranges@, c as int)) by {
            subset::lemma_covers_upto_all(set.ranges@, c as int);
        }
        if low {
            reveal(subset::low_class);
        }
        assert forall|x: u32| x < 0x80 implies #[trigger] vm::verify::class_member(class, x) == set.spec_contains(x) by {
            assert(subset::bit_set(class.bits, x) <==> cg_pcre2_syntax::ir::covers(set.ranges@, x as int));
            assert(!vm::verify::in_ranges(class.ranges@, x));
            if vm::verify::in_props(class.props@, x) {
                let j = choose|j: int| 0 <= j < class.props@.len() && #[trigger] vm::verify::prop_spec(class.props@[j], x);
                assert(set.props@[j].spec_holds(x));
            }
            if cg_pcre2_syntax::ir::props_hold(set.props@, x) {
                let j = choose|j: int| 0 <= j < set.props@.len() && (#[trigger] set.props@[j]).spec_holds(x);
                assert(vm::verify::prop_spec(class.props@[j], x));
            }
        }
    }
    Ok(class)
}

/// Sets the bits of `lo..=hi` (below 256) in a class bitmap, a byte at a
/// time, over the bytes the range covers.
#[inline(always)]
pub(crate) fn set_bits(bits: &mut [u8; 32], lo: u32, hi: u32)
    requires
        lo <= hi <= 255,
    ensures
        forall|c: u32| c < 256 ==> (#[trigger] subset::bit_set(*final(bits), c) <==> subset::bit_set(*old(bits), c)
            || (lo <= c && c <= hi)),
{
    let tracked mut m = work::Meter { n: 0 };
    set_bits_counted(bits, lo, hi, Tracked(&mut m));
}

/// [`set_bits`], its rounds counted (PW7): at most 32, a byte each.
#[verifier::spinoff_prover]
fn set_bits_counted(bits: &mut [u8; 32], lo: u32, hi: u32, Tracked(m): Tracked<&mut work::Meter>)
    requires
        lo <= hi <= 255,
    ensures
        forall|c: u32| c < 256 ==> (#[trigger] subset::bit_set(*final(bits), c) <==> subset::bit_set(*old(bits), c)
            || (lo <= c && c <= hi)),
        final(m).n <= old(m).n + 32,
{
    // A byte below `lo`'s holds no character of the range.
    proof {
        assert(lo <= hi <= 255 ==> (lo >> 3u32) < (hi >> 3u32) + 1 && (hi >> 3u32) + 1 <= 32) by (bit_vector);
    }
    let mut i: u32 = lo >> 3;
    let end: u32 = (hi >> 3) + 1;
    proof {
        assert forall|c: u32| c < 256 && (c >> 3) < (lo >> 3) implies c < lo by {
            assert((c >> 3u32) < (lo >> 3u32) ==> c < lo) by (bit_vector);
        }
    }
    while i < end
        invariant
            lo <= hi <= 255,
            i <= end <= 32,
            end == (hi >> 3) + 1,
            forall|c: u32| c < 256 ==> (#[trigger] subset::bit_set(*bits, c) <==> subset::bit_set(*old(bits), c)
                || ((c >> 3) < i && lo <= c && c <= hi)),
            m.n + (lo >> 3) == old(m).n + i,
        decreases 32 - i,
    {
        proof {
            m.n = m.n + 1;
        }
        let (first, last) = (i * 8, i * 8 + 7);
        let ghost b0 = *bits;
        if !(hi < first || lo > last) {
            let from = (if lo > first { lo } else { first }) - first;
            let to = (if hi < last { hi } else { last }) - first;
            // Bits `from..=to` of the byte.
            let sh = 7 - to;
            let mask = (0xffu8 << from) & (0xffu8 >> sh);
            bits[i as usize] |= mask;
            proof {
                broadcast use vstd::array::group_array_axioms;
                assert forall|c: u32| c < 256 implies (#[trigger] subset::bit_set(*bits, c) <==> subset::bit_set(*old(bits), c)
                    || ((c >> 3) < i + 1 && lo <= c && c <= hi)) by {
                    assert(c < 256u32 ==> (c >> 3u32) < 32u32) by (bit_vector);
                    if c >> 3 == i {
                        let j = c & 7;
                        let x = b0[i as int];
                        assert(c == i * 8 + (c & 7u32)) by (bit_vector)
                            requires
                                c >> 3u32 == i;
                        assert(j < 8u32) by (bit_vector)
                            requires
                                j == c & 7u32;
                        assert(subset::bit_set(b0, c) <==> subset::bit_set(*old(bits), c));
                        assert(bits[i as int] == x | mask);
                        assert(lo <= c <==> from <= j);
                        assert(c <= hi <==> j + sh <= 7);
                        subset::lemma_mask_bit(x, from, sh, j);
                        assert(subset::bit_set(*bits, c) == (((x | mask) & (1u8 << j)) != 0u8));
                        assert(subset::bit_set(b0, c) == ((x & (1u8 << j)) != 0u8));
                    } else {
                        assert(bits[(c >> 3) as int] == b0[(c >> 3) as int]);
                        assert(subset::bit_set(*bits, c) == subset::bit_set(b0, c));
                        assert((c >> 3) < i + 1 <==> (c >> 3) < i);
                    }
                }
            }
        } else {
            proof {
                assert forall|c: u32| c < 256 implies (#[trigger] subset::bit_set(*bits, c) <==> subset::bit_set(*old(bits), c)
                    || ((c >> 3) < i + 1 && lo <= c && c <= hi)) by {
                    if c >> 3 == i {
                        assert(c >= i * 8 && c <= i * 8 + 7) by (bit_vector)
                            requires
                                c >> 3u32 == i,
                                i < 32u32;
                    }
                }
            }
        }
        i += 1;
    }
    proof {
        // A byte past `hi`'s holds no character of the range.
        assert forall|c: u32| c < 256 && c <= hi implies (c >> 3) < i by {
            assert(c <= hi ==> (c >> 3u32) < (hi >> 3u32) + 1) by (bit_vector);
        }
    }
}

fn class_prop(p: PropItem) -> (r: ClassProp)
    ensures
        r.negated == p.negated,
        forall|x: u32| #[trigger] vm::verify::prop_spec(r, x) == p.spec_holds(x),
{
    ClassProp {
        prop: property(p.prop),
        negated: p.negated,
    }
}

/// Where upstream's repeat of class node `id` tests a failing character
/// in place ([`InPlace`], #430), and whether it is a class opcode
/// (`Class::class_op`, #417), from the opcode upstream compiles the
/// class to ([`ClassShape`]). Its rounds are the search for the shape's,
/// at most [`work::shape_work`] (PW7, #1168); the rest
/// (`analysis::study::case_set` and `case_pair`, the tables' `flip`) has
/// no loop.
// `as u8` below 256 keeps the value.
#[allow(clippy::cast_possible_truncation)]
fn in_place(
    ir: &Ir,
    id: NodeId,
    node: &Node,
    set: &ClassSet,
    tables: &Tables,
    Tracked(m): Tracked<&mut work::Meter>,
) -> (r: (InPlace, bool))
    ensures
        final(m).n <= old(m).n + work::shape_work(),
        ir.class_shapes@.len() == 0 ==> r == (InPlace::Never, true),
        // A sequence's class, or a pattern of alternatives and groups': in
        // place just for a case pair's characters, and in a repeat's
        // minimum for `\d`; a class opcode just when in place nowhere and
        // not `[^c]`.
        cg_pcre2_syntax::subset::gshapes(ir.class_shapes@) && cg_pcre2_syntax::subset::shapes_ok(ir.nodes@, ir.class_shapes@)
            && cg_pcre2_syntax::subset::low_set(set) && tables@ == crate::tables::default_block() && id.spec_index() < ir.nodes@.len()
            && (ir.nodes@[id.spec_index() as int].kind matches NodeKind::Class(s) && *s == *set) && *node == ir.nodes@[id.spec_index()
            as int] ==> r.0 == subset::in_place_of(subset::cls_view(ir.nodes@[id.spec_index() as int], set)) && r.1 == (r.0
            == InPlace::Never && !cg_pcre2_syntax::subset::ir_not(&ir.nodes@[id.spec_index() as int])),
{
    let utf = ir.options.compile & UTF != 0;
    let ucp = ir.options.compile & UCP != 0;
    let extra = node.options.extra;
    let tracked mut st = cg_pcre2_syntax::sort::Steps { n: 0 };
    let shape = ir.class_shape_counted(id, Tracked(&mut st));
    proof {
        m.n = m.n + st.n;
    }
    let ghost x = id.spec_index() as int;
    let ghost pairs = cg_pcre2_syntax::subset::gshapes(ir.class_shapes@) && cg_pcre2_syntax::subset::shapes_ok(ir.nodes@, ir.class_shapes@)
        && cg_pcre2_syntax::subset::low_set(set) && tables@ == crate::tables::default_block() && 0 <= x < ir.nodes@.len() && (
    ir.nodes@[x].kind matches NodeKind::Class(s) && *s == *set) && *node == ir.nodes@[x];
    let ghost dig = pairs && cg_pcre2_syntax::subset::ir_dig(&ir.nodes@[x]);
    // The shape found is node `id`'s own: a two-character class's, a case
    // pair's just when its characters are one's, `\d`'s just for `\d`.
    let ghost mut found: int = -1;
    proof {
        if pairs {
            assert(ir.shapes_sorted());
            cg_pcre2_syntax::subset::lemma_ir_dig(&ir.nodes@[x]);
            if let Some(sh) = shape {
                found = choose|k: int| 0 <= k < ir.class_shapes@.len() && #[trigger] ir.class_shapes@[k].1 == sh
                    && ir.class_shapes@[k].0.spec_index() == x;
                assert(cg_pcre2_syntax::subset::gshape(ir.class_shapes@[found].1));
                assert(cg_pcre2_syntax::subset::shape_node(ir.nodes@, ir.class_shapes@[found]));
            }
            if dig {
                let i = choose|i: int| 0 <= i < ir.class_shapes@.len() && (#[trigger] ir.class_shapes@[i]).0.spec_index() == x
                    && ir.class_shapes@[i].1 == ClassShape::Type(CharType::Digit);
                assert(shape is Some);
                if found != i {
                    if found < i {
                        assert(ir.class_shapes@[found].0.spec_index() < ir.class_shapes@[i].0.spec_index());
                    } else {
                        assert(ir.class_shapes@[i].0.spec_index() < ir.class_shapes@[found].0.spec_index());
                    }
                }
                assert(shape == Some(ClassShape::Type(CharType::Digit)));
                subset::lemma_dig_in_place();
            } else {
                cg_pcre2_syntax::subset::lemma_low_not_dig(set);
                if let Some(sh) = shape {
                    if cg_pcre2_syntax::subset::not_shape(sh) {
                        // `[^c]`, written with case: never in place, as a
                        // negated set of characters below 256 is not.
                        cg_pcre2_syntax::subset::lemma_ir_not(&ir.nodes@[x]);
                        assert(node.options.compile & CASELESS == 0);
                        subset::lemma_cview_low(set);
                        assert(cg_pcre2_syntax::subset::set_chars(set).contains(256u32));
                        if cg_pcre2_syntax::subset::pair_set(cg_pcre2_syntax::subset::set_chars(set)) {
                            let a = choose|a: u32| cg_pcre2_syntax::subset::letter(a) && !cg_pcre2_syntax::subset::odd_case(a)
                                && #[trigger] cg_pcre2_syntax::subset::pair_of(a) == cg_pcre2_syntax::subset::set_chars(set);
                            assert(cg_pcre2_syntax::subset::pair_of(a).contains(256u32));
                        }
                    } else {
                        assert(cg_pcre2_syntax::subset::pair_shape(sh));
                    }
                }
                if cg_pcre2_syntax::subset::ir_not(&ir.nodes@[x]) {
                    // `[^c]`'s shape is the one recorded for it.
                    let i = choose|i: int| 0 <= i < ir.class_shapes@.len() && (#[trigger] ir.class_shapes@[i]).0.spec_index() == x
                        && cg_pcre2_syntax::subset::not_shape(ir.class_shapes@[i].1);
                    assert(shape is Some);
                    if found != i {
                        if found < i {
                            assert(ir.class_shapes@[found].0.spec_index() < ir.class_shapes@[i].0.spec_index());
                        } else {
                            assert(ir.class_shapes@[i].0.spec_index() < ir.class_shapes@[found].0.spec_index());
                        }
                    }
                    assert(cg_pcre2_syntax::subset::not_shape(shape->Some_0));
                }
            }
            if cg_pcre2_syntax::subset::pair_set(cg_pcre2_syntax::subset::set_chars(set)) && !dig {
                assert(cg_pcre2_syntax::subset::pair_node(ir.nodes@[x]));
                let i = choose|i: int| 0 <= i < ir.class_shapes@.len() && (#[trigger] ir.class_shapes@[i]).0.spec_index() == x
                    && cg_pcre2_syntax::subset::partner_shape(ir.class_shapes@[i].1);
                assert(shape is Some);
                if found != i {
                    if found < i {
                        assert(ir.class_shapes@[found].0.spec_index() < ir.class_shapes@[i].0.spec_index());
                    } else {
                        assert(ir.class_shapes@[i].0.spec_index() < ir.class_shapes@[found].0.spec_index());
                    }
                }
                assert(cg_pcre2_syntax::subset::partner_shape(shape->Some_0));
            }
        }
    }
    match shape {
        // `OP_DIGIT` and friends test in place in the minimum (except
        // `OP_NOT_DIGIT` in UTF mode); under UCP they are property tests,
        // which move past the character, as `\h` and `\v` do.
        Some(ClassShape::Type(t)) => {
            let ctype = matches!(
                t,
                CharType::Digit
                    | CharType::NotDigit
                    | CharType::Space
                    | CharType::NotSpace
                    | CharType::Word
                    | CharType::NotWord
            );
            if ctype && set.props.is_empty() && !(utf && matches!(t, CharType::NotDigit)) {
                (InPlace::Minimum, false)
            } else {
                (InPlace::Never, false)
            }
        },
        // compile_branch(): `[^a]` is `OP_NOTI` when caseless, unless UTF
        // or UCP mode makes a character with a caseless set `OP_NOTPROP`;
        // outside UTF mode `OP_NOTI` tests in place.
        Some(ClassShape::Literals { first: c, second: None }) => {
            if !utf && node.options.compile & CASELESS != 0 && case_set(c, extra, utf, ucp).is_none() {
                (InPlace::Always, false)
            } else {
                (InPlace::Never, false)
            }
        },
        // compile_branch(): a positive class of two case partners is the
        // first one matched caselessly (`OP_CHARI`), which tests in place.
        Some(ClassShape::Literals { first: c, second: Some(d2) }) => {
            let flip_c = if c <= 0xff {
                tables.flip(c as u8) as u32
            } else {
                c
            };
            proof {
                if pairs {
                    subset::lemma_pair_flip(c, d2, tables@);
                    if cg_pcre2_syntax::subset::case_partners(c, d2) {
                        // A case pair's class holds the pair's characters.
                        assert(cg_pcre2_syntax::subset::letter(c) && !cg_pcre2_syntax::subset::odd_case(c)
                            && cg_pcre2_syntax::subset::pair_of(c) == cg_pcre2_syntax::subset::set_chars(set));
                    }
                }
            }
            if case_pair(c, d2, extra, utf, ucp, flip_c).is_some() {
                (InPlace::Always, false)
            } else {
                (InPlace::Never, true)
            }
        },
        _ => (InPlace::Never, true),
    }
}

/// The item of a `RepeatOne` for a character written caselessly, where
/// the instruction [`Compiler::enter`] emits would not say how upstream's
/// repeat of it records a failure (#430): upstream compiles any
/// character written under `(?i)` to `OP_CHARI` (which tests in place),
/// or in UTF or UCP mode one with a caseless set to a `PT_CLIST` property
/// test (which moves past the character). The first is a
/// [`Inst::CharCaseless`], even for a character with no other case
/// (`(?i)1`, both cases equal), and the second an [`Inst::CaselessSet`]
/// of the characters the node matches, so what matches is unchanged.
/// `None` for anything else, which `enter` compiles.
fn caseless_repeat_item(node: &Node, utf: bool, ucp: bool, units: usize) -> (r: Option<(u32, Option<u32>, bool)>)
    ensures
        node.options.compile & CASELESS == 0 ==> r is None,
        // A repeated item of a sequence written caselessly, outside UTF
        // and UCP: a character is itself and itself, a caseless one it and
        // its other case, and anything else is left to `enter`.
        node.options.compile & CASELESS != 0 && !utf && !ucp && units == 1 && cg_pcre2_syntax::subset::ir_item(&node.kind) ==> r
            == match node.kind {
            NodeKind::Literal(c) => Some((c, None::<u32>, false)),
            NodeKind::CaselessLiteral(cc) => Some((cc.c, Some(cc.others@[0]), false)),
            _ => None::<(u32, Option<u32>, bool)>,
        },
        // The character and its other case are the node's.
        r matches Some((c, other, _)) ==> match node.kind {
            NodeKind::Literal(x) => c == x && other is None,
            NodeKind::CaselessLiteral(cc) => cc.others@.len() == 1 && c == cc.c && other == Some(cc.others@[0]),
            _ => false,
        },
{
    if node.options.compile & CASELESS == 0 {
        return None;
    }
    let (c, other) = match &node.kind {
        NodeKind::Literal(c) => (*c, None),
        NodeKind::CaselessLiteral(cc) => {
            if cc.others.len() != 1 {
                return None;
            }
            (cc.c, Some(cc.others[0]))
        },
        _ => return None,
    };
    let clist = case_set(c, node.options.extra, utf, ucp).is_some();
    // A longer character in UTF mode stays a `Literal` (compared whole
    // and in place), and a caseless one a `CharCaseless`.
    if !clist && other.is_none() && units != 1 {
        return None;
    }
    Some((c, other, clist))
}

/// The VM's property operand for a Unicode property; the values are
/// PCRE2's `ucp_*` numbers, which the generated enums share, so the VM
/// reads back the property it was given.
#[verifier::spinoff_prover]
fn property(p: UProp) -> (r: Property)
    ensures
        vm::unicode::operand(r) == p,
{
    proof {
        lemma_property_numbers(p);
    }
    let (kind, value) = match p {
        UProp::Any => (PropKind::Any, 0),
        UProp::LAmp => (PropKind::LetterCased, 0),
        UProp::Group(g) => (PropKind::GeneralCategory, g as u8),
        UProp::Category(c) => (PropKind::Category, c as u8),
        UProp::Script(s) => (PropKind::Script, s as u8),
        UProp::ScriptExtensions(s) => (PropKind::ScriptExtensions, s as u8),
        UProp::Bidi(b) => (PropKind::BidiClass, b as u8),
        UProp::Bool(b) => (PropKind::Binary, b as u8),
        UProp::Xan => (PropKind::Xan, 0),
        UProp::Xps => (PropKind::Xps, 0),
        UProp::Xsp => (PropKind::Xsp, 0),
        UProp::Xwd => (PropKind::Xwd, 0),
        UProp::Xuc => (PropKind::Xuc, 0),
    };
    Property {
        kind,
        value: value as u16,
    }
}

/// Each value of a property's enum is the generated tables' `from_u8` of
/// its number, which [`property`] stores.
proof fn lemma_property_numbers(p: UProp)
    ensures
        p matches UProp::Group(g) ==> cg_pcre2_unicode::props::CategoryGroup::spec_from_u8(g as u8) == Some(g),
        p matches UProp::Category(c) ==> cg_pcre2_unicode::props::GeneralCategory::spec_from_u8(c as u8) == Some(c),
        p matches UProp::Script(s) ==> cg_pcre2_unicode::props::Script::spec_from_u8(s as u8) == Some(s),
        p matches UProp::ScriptExtensions(s) ==> cg_pcre2_unicode::props::Script::spec_from_u8(s as u8) == Some(s),
        p matches UProp::Bidi(b) ==> cg_pcre2_unicode::props::BidiClass::spec_from_u8(b as u8) == Some(b),
        p matches UProp::Bool(b) ==> cg_pcre2_unicode::props::BoolProp::spec_from_u8(b as u8) == Some(b),
{
    match p {
        UProp::Group(g) => lemma_group_number(g),
        UProp::Category(c) => lemma_category_number(c),
        UProp::Script(s) => lemma_script_number(s),
        UProp::ScriptExtensions(s) => lemma_script_number(s),
        UProp::Bidi(b) => lemma_bidi_number(b),
        UProp::Bool(b) => lemma_bool_number(b),
        _ => {},
    }
}

proof fn lemma_group_number(g: cg_pcre2_unicode::props::CategoryGroup)
    ensures
        cg_pcre2_unicode::props::CategoryGroup::spec_from_u8(g as u8) == Some(g),
{
}

proof fn lemma_category_number(c: cg_pcre2_unicode::props::GeneralCategory)
    ensures
        cg_pcre2_unicode::props::GeneralCategory::spec_from_u8(c as u8) == Some(c),
{
}

proof fn lemma_script_number(s: cg_pcre2_unicode::props::Script)
    ensures
        cg_pcre2_unicode::props::Script::spec_from_u8(s as u8) == Some(s),
{
}

proof fn lemma_bidi_number(b: cg_pcre2_unicode::props::BidiClass)
    ensures
        cg_pcre2_unicode::props::BidiClass::spec_from_u8(b as u8) == Some(b),
{
}

proof fn lemma_bool_number(b: cg_pcre2_unicode::props::BoolProp)
    ensures
        cg_pcre2_unicode::props::BoolProp::spec_from_u8(b as u8) == Some(b),
{
}

} // verus!

/// Tests only: the [`utf_allany`] calls made on this thread, so that a
/// test can pin how often a build asks (#1419).
#[cfg(test)]
pub(crate) mod allany_calls {
    use std::cell::Cell;

    thread_local! {
        static CALLS: Cell<usize> = const { Cell::new(0) };
    }

    pub(crate) fn bump() {
        CALLS.set(CALLS.get() + 1);
    }

    pub(crate) fn get() -> usize {
        CALLS.get()
    }
}

#[cfg(test)]
mod kept_tests {
    use super::{KEPT_EXACT, push_kept};

    // A kept vector grows one entry at a time up to `KEPT_EXACT`, then
    // doubles as `Vec::try_reserve(1)` does (#2537).
    #[test]
    fn push_kept_grows_exactly_then_doubles() {
        let mut v: Vec<u64> = Vec::new();
        let mut caps = Vec::new();
        for i in 0..KEPT_EXACT + 1 {
            push_kept(&mut v, i as u64).unwrap();
            caps.push(v.capacity());
        }
        assert_eq!(caps, [1, 2, 3, 4, 8]);
        assert_eq!(v, [0, 1, 2, 3, 4]);
    }
}

// Kani harnesses for this file's seams (`make kani`); never part of a
// build.
#[cfg(kani)]
#[path = "../kani/compile.rs"]
mod kani_proofs;
