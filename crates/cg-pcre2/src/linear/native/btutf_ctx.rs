//! The verbs' contexts through the read-set bridge (BT-verbs-u S2a, #1989,
//! docs/jit.md section 3.12): the facts over context maps
//! (`spec::run_ctx`, `spec::stack_ctx`) that the bridge over `vm_run_cv`
//! ([`btutf::lemma_run_view_cv`](super::btutf::lemma_run_view_cv)) carries,
//! for every map the code could have been built with.
//!
//! The native code of a UTF program cuts a cutting verb at its static
//! boundary over the context map `l.ctx` of its layout
//! (`spec::static_boundary`), the read set at its dynamic one
//! (`spec::verb_boundary`). The two agree over a stack of `run_ctx`
//! (`spec::lemma_then_boundary_ctx`, `spec::lemma_static_boundary_ctx`),
//! but the bridge cannot know which map the code used. So it carries the
//! invariant over all of them: [`ctx_all`] (control at `pc` over `stack`)
//! and [`ctx_back`] (backtracking over `stack`), each a `forall` over the
//! maps `spec::ctx_ok` admits, and at a cutting verb it gets
//! [`cut_static`], the two boundaries' agreement for every such map
//! ([`lemma_ca_cut`]), which the code's side instantiates at its own map
//! ([`lemma_cut_static`]).
//!
//! The three predicates are opaque and closed: outside this module they
//! are atoms, and each lemma here is an `assert forall` around the
//! existing `vm::spec` lemma that `spec::lemma_run_cs` uses for the same
//! step. Nothing here is a seam.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Inst, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    ChoiceC, Config, MarkKind, RepNext, VerbKind, atomic_ch, ctx_ok, lemma_ctx_go, lemma_ctx_moves,
    lemma_ctx_top, lemma_marks_ok, lemma_open_push_end, lemma_open_push_opener,
    lemma_open_push_plain, lemma_stack_ctx_at, lemma_stack_ctx_prefix, lemma_stack_ctx_push,
    lemma_static_boundary_ctx, lemma_then_boundary_ctx, lemma_verb_kind_m, lemma_verb_ok_m,
    look_g_at, look1_at, mark_ok, no_recurse, open_idx, open_top, push_lift, rep_at, run_ctx, snap,
    stack_ctx, static_boundary, top_mark, verb_boundary, verb_kind,
};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{cond_target, look_c_at};

verus! {

// ---- The predicates ----

/// Control may stand at `pc` over `stack` for every context map of `q`
/// (`spec::run_ctx` under each map `spec::ctx_ok` admits), when `pc` is
/// one of `q`'s instructions.
#[verifier::opaque]
pub(crate) closed spec fn ctx_all<U>(q: Program<U>, pc: int, stack: Seq<ChoiceC>) -> bool {
    forall|ctx: Seq<int>| #[trigger] ctx_ok(q, ctx) && 0 <= pc < q.insts@.len() ==> run_ctx(q, ctx, pc, stack)
}

/// Every choice point of `stack` was pushed where control may stand, for
/// every context map of `q` (`spec::stack_ctx` under each map
/// `spec::ctx_ok` admits): what backtracking over `stack` needs.
#[verifier::opaque]
pub(crate) closed spec fn ctx_back<U>(q: Program<U>, stack: Seq<ChoiceC>) -> bool {
    forall|ctx: Seq<int>| #[trigger] ctx_ok(q, ctx) ==> stack_ctx(q, ctx, stack)
}

/// The cutting verb whose choice point snapshotted `x`, over `rest`, has
/// its static boundary (`spec::static_boundary`) as its dynamic one
/// (`spec::verb_boundary`) under every context map of `q`: a `(*THEN)`'s
/// (S2b), and since BT-look-cond-u S3 a `(*COMMIT)`'s, `(*PRUNE)`'s or
/// `(*SKIP)`'s, whose boundary may be a lookaround's or a condition's mark.
#[verifier::opaque]
pub(crate) closed spec fn cut_static<U>(q: Program<U>, rest: Seq<ChoiceC>, x: Config) -> bool {
    let k = verb_kind(q, x.pc)->0;
    forall|ctx: Seq<int>| #[trigger]
        ctx_ok(q, ctx) ==> verb_boundary(q, rest, k is Then, x.pc, 0) == static_boundary(q, ctx, rest, k, x.pc)
}

/// [`cut_static`] for the verb kind the run with marks gives
/// (`spec::verb_kind_m`, BT-verbs-mu): a named `(*COMMIT)`, `(*PRUNE)` or
/// `(*THEN)` too.
#[verifier::opaque]
pub(crate) closed spec fn cut_static_m<U>(q: Program<U>, rest: Seq<ChoiceC>, x: Config) -> bool {
    let k = crate::vm::spec::verb_kind_m(q, x.pc)->0;
    forall|ctx: Seq<int>| #[trigger]
        ctx_ok(q, ctx) ==> verb_boundary(q, rest, k is Then, x.pc, 0) == static_boundary(q, ctx, rest, k, x.pc)
}

/// The run going on at `t` from `pc` keeps `pc`'s context
/// (`spec::ctx_moves`): a jump, either way of a split, a condition, a
/// counted group's test or an empty-iteration check, past a repeat's item,
/// past a one-step lookaround, past a cutting verb, and the next
/// instruction of any instruction that opens, closes or ends nothing.
pub(crate) open spec fn keeps<U>(q: Program<U>, pc: int, t: int) -> bool {
    &&& 0 <= pc < q.insts@.len()
    &&& match q.insts@[pc] {
        Inst::Jump(x) => t == x as int,
        Inst::Split { first, second } => t == first as int || t == second as int,
        Inst::Cond { no, .. } => t == pc + 1 || t == no as int,
        Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => t == pc + 1 || t == exit as int,
        Inst::RepeatOne { .. } => t == pc + 2,
        Inst::LookStart { .. } => look1_at(q, pc) && t == pc + 3,
        Inst::Verb { .. } => verb_kind(q, pc) is Some && verb_kind(q, pc) != Some(VerbKind::Branch) && verb_kind(q, pc)
            != Some(VerbKind::GroupEnd) && t == pc + 1,
        Inst::Fail | Inst::Match | Inst::LookEnd | Inst::AtomicStart | Inst::AtomicEnd => false,
        _ => t == pc + 1,
    }
}

// ---- Starting, going on and pushing ----

/// The attempt's start: control at instruction 0 over the empty stack,
/// as `spec::lemma_run_cs_start` establishes it.
pub(crate) proof fn lemma_ca_start<U>(q: Program<U>)
    ensures
        ctx_all(q, 0, Seq::<ChoiceC>::empty()),
{
    reveal(ctx_all);
    let e = Seq::<ChoiceC>::empty();
    assert forall|ctx: Seq<int>| #[trigger] ctx_ok(q, ctx) && 0 <= 0 < q.insts@.len() implies run_ctx(q, ctx, 0, e) by {
        reveal(crate::vm::spec::stack_ctx);
        lemma_marks_ok(q, e);
        assert(open_idx(q, e).len() == 0);
        assert(stack_ctx(q, ctx, e));
    }
}

/// A move that [`keeps`] the context (`spec::lemma_ctx_go`).
pub(crate) proof fn lemma_ca_go<U>(q: Program<U>, stack: Seq<ChoiceC>, pc: int, t: int)
    requires
        ctx_all(q, pc, stack),
        keeps(q, pc, t),
    ensures
        ctx_all(q, t, stack),
{
    reveal(ctx_all);
    assert forall|ctx: Seq<int>| #[trigger] ctx_ok(q, ctx) && 0 <= t < q.insts@.len() implies run_ctx(q, ctx, t, stack) by {
        lemma_go_one(q, ctx, stack, pc, t);
    }
}

/// [`lemma_ca_go`] under one map.
proof fn lemma_go_one<U>(q: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>, pc: int, t: int)
    requires
        ctx_ok(q, ctx),
        crate::vm::spec::pt_ctx(q, ctx, stack, pc),
        keeps(q, pc, t),
    ensures
        crate::vm::spec::pt_ctx(q, ctx, stack, t),
{
    lemma_ctx_moves(q, ctx, pc);
    reveal(crate::vm::spec::ctx_moves);
    if q.insts@[pc] is LookStart {
        assert(!crate::vm::spec::look_g_at(q, pc));
    }
    lemma_ctx_go(q, ctx, stack, pc, t);
}

/// A move that [`keeps`] the context with a place or (at the repeat's own
/// instruction) a repeat's choice point pushed, the place one where
/// control may stand: `spec::lemma_stack_ctx_push`,
/// `spec::lemma_open_push_plain`.
pub(crate) proof fn lemma_ca_push<U>(q: Program<U>, stack: Seq<ChoiceC>, pc: int, ch: ChoiceC, t: int)
    requires
        ctx_all(q, pc, stack),
        keeps(q, pc, t),
        ch is At || ch is Rep && snap(ch).pc == pc,
        snap(ch).pc == pc || keeps(q, pc, snap(ch).pc),
    ensures
        ctx_all(q, t, stack.push(ch)),
{
    reveal(ctx_all);
    assert forall|ctx: Seq<int>| #[trigger] ctx_ok(q, ctx) && 0 <= t < q.insts@.len() implies run_ctx(
        q,
        ctx,
        t,
        stack.push(ch),
    ) by {
        if snap(ch).pc != pc {
            lemma_go_one(q, ctx, stack, pc, snap(ch).pc);
        }
        lemma_go_one(q, ctx, stack, pc, t);
        assert(mark_ok(q, ch));
        lemma_stack_ctx_push(q, ctx, stack, ch);
        lemma_open_push_plain(q, ctx, stack, ch);
    }
}

/// A repeat's answer `rn` at `c.pc` (`spec::rep_at`): on past its item,
/// its choice point, if any, at the repeat's own instruction.
pub(crate) proof fn lemma_ca_rep<U>(q: Program<U>, stack: Seq<ChoiceC>, c: Config, rn: RepNext)
    requires
        ctx_all(q, c.pc, stack),
        rep_at(q, rn, c.pc),
    ensures
        rn matches RepNext::Go(_, ch) ==> ctx_all(q, c.pc + 2, push_lift(stack, ch, c)),
{
    if let RepNext::Go(_, ch) = rn {
        assert(keeps(q, c.pc, c.pc + 2));
        if let Some(x) = ch {
            let l = crate::vm::spec::lift(x, c);
            assert(snap(l).pc == c.pc);
            lemma_ca_push(q, stack, c.pc, l, c.pc + 2);
        } else {
            lemma_ca_go(q, stack, c.pc, c.pc + 2);
        }
    }
}

/// A verb's choice point pushed, on past it (`spec::lemma_run_cs_verb`):
/// a cutting verb's keeps the contexts, a `ThenBranch`'s opens its
/// alternative's, a `ThenGroupEnd`'s closes it.
pub(crate) proof fn lemma_ca_verb<U>(q: Program<U>, stack: Seq<ChoiceC>, c: Config)
    requires
        ctx_all(q, c.pc, stack),
        verb_kind(q, c.pc) is Some,
    ensures
        ctx_all(q, c.pc + 1, stack.push(ChoiceC::Verb(c))),
{
    reveal(ctx_all);
    let ch = ChoiceC::Verb(c);
    assert forall|ctx: Seq<int>| #[trigger] ctx_ok(q, ctx) && 0 <= c.pc + 1 < q.insts@.len() implies run_ctx(
        q,
        ctx,
        c.pc + 1,
        stack.push(ch),
    ) by {
        lemma_ctx_moves(q, ctx, c.pc);
        reveal(crate::vm::spec::ctx_moves);
        assert(q.insts@[c.pc] is Verb);
        lemma_verb_kind_m(q, c.pc);
        lemma_verb_ok_m(q, c.pc);
        assert(mark_ok(q, ch));
        lemma_stack_ctx_push(q, ctx, stack, ch);
        if verb_kind(q, c.pc) == Some(VerbKind::GroupEnd) {
            lemma_open_push_end(q, ctx, stack, c);
        } else if verb_kind(q, c.pc) == Some(VerbKind::Branch) {
            lemma_open_push_opener(q, ctx, stack, ch);
        } else {
            lemma_ctx_go(q, ctx, stack, c.pc, c.pc + 1);
            lemma_open_push_plain(q, ctx, stack, ch);
        }
    }
}

/// An atomic group's start: its mark pushed, on into its body in the
/// context it opens (`spec::lemma_run_cs_group`).
pub(crate) proof fn lemma_ca_atomic_start<U>(q: Program<U>, stack: Seq<ChoiceC>, c: Config)
    requires
        ctx_all(q, c.pc, stack),
        0 <= c.pc < q.insts@.len(),
        q.insts@[c.pc] is AtomicStart,
    ensures
        ctx_all(q, c.pc + 1, stack.push(ChoiceC::Mark(c, MarkKind::Atomic))),
{
    reveal(ctx_all);
    let ch = ChoiceC::Mark(c, MarkKind::Atomic);
    assert forall|ctx: Seq<int>| #[trigger] ctx_ok(q, ctx) && 0 <= c.pc + 1 < q.insts@.len() implies run_ctx(
        q,
        ctx,
        c.pc + 1,
        stack.push(ch),
    ) by {
        lemma_ctx_moves(q, ctx, c.pc);
        reveal(crate::vm::spec::ctx_moves);
        lemma_stack_ctx_push(q, ctx, stack, ch);
        lemma_open_push_opener(q, ctx, stack, ch);
    }
}

/// An atomic group's end: the stack cut to below its topmost mark, on
/// past the group in the context outside it (`spec::lemma_run_cs_group`).
pub(crate) proof fn lemma_ca_atomic_end<U>(q: Program<U>, stack: Seq<ChoiceC>, pc: int)
    requires
        ctx_all(q, pc, stack),
        0 <= pc < q.insts@.len(),
        q.insts@[pc] is AtomicEnd,
    ensures
        ctx_all(q, pc + 1, stack.subrange(0, top_mark(stack, false))),
{
    reveal(ctx_all);
    let i = top_mark(stack, false);
    assert forall|ctx: Seq<int>| #[trigger] ctx_ok(q, ctx) && 0 <= pc + 1 < q.insts@.len() implies run_ctx(
        q,
        ctx,
        pc + 1,
        stack.subrange(0, i),
    ) by {
        lemma_ctx_moves(q, ctx, pc);
        reveal(crate::vm::spec::ctx_moves);
        let o = ctx[pc];
        lemma_ctx_go(q, ctx, stack, pc, pc);
        lemma_ctx_top(q, ctx, stack);
        lemma_ctx_moves(q, ctx, o);
        lemma_ctx_go(q, ctx, stack.subrange(0, i), o, pc + 1);
    }
}

/// A lookaround group's start (BT-look-cond-u S1, #2016), or an assertion
/// condition's (S2a, #2022): its mark pushed, on into its body in the
/// context it opens (`spec::lemma_run_cs_group`).
pub(crate) proof fn lemma_ca_look_start<U>(q: Program<U>, stack: Seq<ChoiceC>, c: Config)
    requires
        ctx_all(q, c.pc, stack),
        look_g_at(q, c.pc) || look_c_at(q, c.pc),
    ensures
        ctx_all(q, c.pc + 1, stack.push(ChoiceC::Mark(c, MarkKind::Look))),
{
    reveal(ctx_all);
    let ch = ChoiceC::Mark(c, MarkKind::Look);
    assert forall|ctx: Seq<int>| #[trigger] ctx_ok(q, ctx) && 0 <= c.pc + 1 < q.insts@.len() implies run_ctx(
        q,
        ctx,
        c.pc + 1,
        stack.push(ch),
    ) by {
        lemma_ctx_moves(q, ctx, c.pc);
        reveal(crate::vm::spec::ctx_moves);
        lemma_stack_ctx_push(q, ctx, stack, ch);
        lemma_open_push_opener(q, ctx, stack, ch);
    }
}

/// On past a lookaround group from its start, in the context outside it
/// (BT-look-cond-u S1): where a negative lookbehind too near the floor
/// goes at once, and where a negative group's body failing sends the run
/// from its mark (`spec::lemma_run_cs_group`, `spec::lemma_back_cs`).
pub(crate) proof fn lemma_ca_look_past<U>(q: Program<U>, stack: Seq<ChoiceC>, pc: int)
    requires
        ctx_all(q, pc, stack),
        look_g_at(q, pc),
    ensures
        ctx_all(q, q.insts@[pc]->end as int + 1, stack),
{
    reveal(ctx_all);
    let e = q.insts@[pc]->end as int;
    assert forall|ctx: Seq<int>| #[trigger] ctx_ok(q, ctx) && 0 <= e + 1 < q.insts@.len() implies run_ctx(
        q,
        ctx,
        e + 1,
        stack,
    ) by {
        lemma_ctx_moves(q, ctx, pc);
        reveal(crate::vm::spec::ctx_moves);
        lemma_ctx_go(q, ctx, stack, pc, e + 1);
    }
}

/// On from an assertion condition's start in the context outside it
/// (BT-look-cond-u S2a): past its `LookEnd` or into its "no" branch
/// (`spec::cond_target`), where a lookbehind too near the floor goes at
/// once and where a failed body sends the run from its mark
/// (`spec::lemma_run_cs_group`, `spec::lemma_back_cs`).
pub(crate) proof fn lemma_ca_cond_past<U>(q: Program<U>, stack: Seq<ChoiceC>, pc: int, h: bool)
    requires
        ctx_all(q, pc, stack),
        look_c_at(q, pc),
    ensures
        ctx_all(q, cond_target(q, pc, h), stack),
{
    reveal(ctx_all);
    let t = cond_target(q, pc, h);
    assert forall|ctx: Seq<int>| #[trigger] ctx_ok(q, ctx) && 0 <= t < q.insts@.len() implies run_ctx(q, ctx, t, stack) by {
        lemma_ctx_moves(q, ctx, pc);
        reveal(crate::vm::spec::ctx_moves);
        lemma_ctx_go(q, ctx, stack, pc, t);
    }
}

/// A lookaround group's end (BT-look-cond-u S1), or an assertion
/// condition's (S2a): the stack cut to below its mark, the topmost
/// lookaround's, on past the group in the context outside it, or into a
/// condition's "no" branch there, and a stack to backtrack over
/// (`spec::lemma_run_cs_group`).
pub(crate) proof fn lemma_ca_look_end<U>(q: Program<U>, stack: Seq<ChoiceC>, pc: int)
    requires
        ctx_all(q, pc, stack),
        0 <= pc < q.insts@.len(),
        q.insts@[pc] is LookEnd,
        ({
            let i = top_mark(stack, true);
            &&& 0 <= i < stack.len()
            &&& stack[i] matches ChoiceC::Mark(m, _) && (look_g_at(q, m.pc) || look_c_at(q, m.pc)) && q.insts@[m.pc]->end as int
                == pc
        }),
    ensures
        ctx_all(q, pc + 1, stack.subrange(0, top_mark(stack, true))),
        ctx_back(q, stack.subrange(0, top_mark(stack, true))),
        look_c_at(q, snap(stack[top_mark(stack, true)]).pc) ==> ctx_all(
            q,
            cond_target(q, snap(stack[top_mark(stack, true)]).pc, false),
            stack.subrange(0, top_mark(stack, true)),
        ),
{
    reveal(ctx_all);
    reveal(ctx_back);
    let i = top_mark(stack, true);
    let mp = snap(stack[i]).pc;
    assert forall|ctx: Seq<int>| #[trigger] ctx_ok(q, ctx) implies stack_ctx(q, ctx, stack.subrange(0, i)) && (0 <= pc + 1
        < q.insts@.len() ==> run_ctx(q, ctx, pc + 1, stack.subrange(0, i))) && (look_c_at(q, mp) && 0 <= cond_target(q, mp, false)
        < q.insts@.len() ==> run_ctx(q, ctx, cond_target(q, mp, false), stack.subrange(0, i))) by {
        lemma_look_end_one(q, ctx, stack, pc);
    }
}

/// [`lemma_ca_look_end`] under one map, as `spec::lemma_run_cs_group`'s
/// `LookEnd` arm.
proof fn lemma_look_end_one<U>(q: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>, pc: int)
    requires
        ctx_ok(q, ctx),
        run_ctx(q, ctx, pc, stack),
        0 <= pc < q.insts@.len(),
        q.insts@[pc] is LookEnd,
        ({
            let i = top_mark(stack, true);
            &&& 0 <= i < stack.len()
            &&& stack[i] matches ChoiceC::Mark(m, _) && (look_g_at(q, m.pc) || look_c_at(q, m.pc)) && q.insts@[m.pc]->end as int
                == pc
        }),
    ensures
        stack_ctx(q, ctx, stack.subrange(0, top_mark(stack, true))),
        0 <= pc + 1 < q.insts@.len() ==> run_ctx(q, ctx, pc + 1, stack.subrange(0, top_mark(stack, true))),
        ({
            let mp = snap(stack[top_mark(stack, true)]).pc;
            look_c_at(q, mp) && 0 <= cond_target(q, mp, false) < q.insts@.len() ==> run_ctx(
                q,
                ctx,
                cond_target(q, mp, false),
                stack.subrange(0, top_mark(stack, true)),
            )
        }),
{
    let i = top_mark(stack, true);
    crate::vm::spec::lemma_top_mark(stack, true);
    let m = snap(stack[i]);
    lemma_ctx_moves(q, ctx, m.pc);
    reveal(crate::vm::spec::ctx_moves);
    lemma_ctx_go(q, ctx, stack, pc, pc);
    assert(open_top(q, stack) == m.pc);
    lemma_ctx_top(q, ctx, stack);
    let j = open_idx(q, stack).last();
    assert(!atomic_ch(stack[j]));
    assert(j == i);
    if 0 <= pc + 1 < q.insts@.len() {
        lemma_ctx_go(q, ctx, stack.subrange(0, i), m.pc, pc + 1);
    }
    // BT-look-cond-u S2a: a condition's "no" branch, in the context
    // outside it.
    if look_c_at(q, m.pc) && 0 <= cond_target(q, m.pc, false) < q.insts@.len() {
        lemma_ctx_go(q, ctx, stack.subrange(0, i), m.pc, cond_target(q, m.pc, false));
    }
}

/// An unnamed `(*ACCEPT)` in a program with no recursion (BT-accept-u S1,
/// #2092; `spec::accept_step`): on past a positive lookaround it ends, or
/// to where a condition's matched body sends it, over the stack cut to
/// below the topmost lookaround's mark, in the context outside it; a
/// stack to backtrack over where it backtracks, that cut one or the stack
/// as it is (`spec::lemma_run_cs_accept`).
pub(crate) proof fn lemma_ca_accept<U>(
    q: Program<U>,
    v: crate::vm::spec::AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
)
    requires
        ctx_all(q, c.pc, stack),
        no_recurse(q),
        crate::vm::spec::accept_at(q, c.pc),
    ensures
        crate::vm::spec::accept_step(q, v, c, stack) matches crate::vm::spec::GroupNext::Go(n, st) ==> ctx_all(q, n.pc, st),
        crate::vm::spec::accept_step(q, v, c, stack) matches crate::vm::spec::GroupNext::Back(st) ==> ctx_back(q, st),
{
    reveal(ctx_all);
    reveal(ctx_back);
    let a = crate::vm::spec::accept_step(q, v, c, stack);
    assert forall|ctx: Seq<int>| #[trigger] ctx_ok(q, ctx) implies (a matches crate::vm::spec::GroupNext::Go(n, st) ==> (0
        <= n.pc < q.insts@.len() ==> run_ctx(q, ctx, n.pc, st))) && (a matches crate::vm::spec::GroupNext::Back(st)
        ==> stack_ctx(q, ctx, st)) by {
        lemma_accept_one(q, ctx, v, c, stack);
    }
}

/// [`lemma_ca_accept`] under one map, as `spec::lemma_run_cs_accept`.
#[verifier::spinoff_prover]
proof fn lemma_accept_one<U>(
    q: Program<U>,
    ctx: Seq<int>,
    v: crate::vm::spec::AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
)
    requires
        ctx_ok(q, ctx),
        run_ctx(q, ctx, c.pc, stack),
        no_recurse(q),
        crate::vm::spec::accept_at(q, c.pc),
    ensures
        crate::vm::spec::accept_step(q, v, c, stack) matches crate::vm::spec::GroupNext::Go(n, st) ==> (0 <= n.pc
            < q.insts@.len() ==> run_ctx(q, ctx, n.pc, st)),
        crate::vm::spec::accept_step(q, v, c, stack) matches crate::vm::spec::GroupNext::Back(st) ==> stack_ctx(q, ctx, st),
{
    let pc = c.pc;
    crate::vm::spec::lemma_accept_to_norec(q, stack, pc);
    let i = crate::vm::spec::accept_to(q, stack, pc, 0);
    if i >= 0 {
        let t = top_mark(stack, true);
        crate::vm::spec::lemma_top_mark(stack, true);
        assert(t >= i) by {
            if t < i {
                assert(crate::vm::spec::passed(stack[i], true));
            }
        }
        lemma_stack_ctx_at(q, ctx, stack, t);
        lemma_stack_ctx_prefix(q, ctx, stack, t);
        assert(mark_ok(q, stack[t]));
        let m = snap(stack[t]);
        let cut = stack.subrange(0, t);
        if let ChoiceC::Mark(mm, k) = stack[t] {
            assert(mm == m);
            assert(k is Look);
            crate::vm::spec::lemma_look_g_not_c(q, m.pc);
            if look_c_at(q, m.pc) {
                lemma_ctx_moves(q, ctx, m.pc);
                reveal(crate::vm::spec::ctx_moves);
                lemma_ctx_go(q, ctx, cut, m.pc, q.insts@[m.pc]->end as int + 1);
                if let Some(t2) = q.insts@[m.pc]->cond_no {
                    lemma_ctx_go(q, ctx, cut, m.pc, t2 as int);
                }
            } else if look_g_at(q, m.pc) && !crate::vm::spec::mark_neg(q, m, MarkKind::Look) {
                lemma_ctx_moves(q, ctx, m.pc);
                reveal(crate::vm::spec::ctx_moves);
                lemma_ctx_go(q, ctx, cut, m.pc, q.insts@[m.pc]->end as int + 1);
            }
        }
    }
}

// ---- Backtracking ----

/// Control at an instruction gives what backtracking needs.
pub(crate) proof fn lemma_ca_fail<U>(q: Program<U>, pc: int, stack: Seq<ChoiceC>)
    requires
        ctx_all(q, pc, stack),
        0 <= pc < q.insts@.len(),
    ensures
        ctx_back(q, stack),
{
    reveal(ctx_all);
    reveal(ctx_back);
}

/// Backtracking onto the top of `stack`: the stack below it is one to
/// backtrack over, and control may stand over it where the top was pushed
/// (`spec::lemma_stack_ctx_at`, `spec::lemma_stack_ctx_prefix`).
pub(crate) proof fn lemma_ca_pop<U>(q: Program<U>, stack: Seq<ChoiceC>)
    requires
        ctx_back(q, stack),
        stack.len() > 0,
    ensures
        ctx_back(q, stack.drop_last()),
        ctx_all(q, snap(stack.last()).pc, stack.drop_last()),
{
    reveal(ctx_all);
    reveal(ctx_back);
    let n = stack.len() - 1;
    let d = stack.drop_last();
    assert(d =~= stack.subrange(0, n));
    assert(stack.last() == stack[n]);
    assert forall|ctx: Seq<int>| #[trigger] ctx_ok(q, ctx) implies stack_ctx(q, ctx, d) && crate::vm::spec::pt_ctx(
        q,
        ctx,
        d,
        snap(stack.last()).pc,
    ) by {
        lemma_stack_ctx_at(q, ctx, stack, n);
        lemma_stack_ctx_prefix(q, ctx, stack, n);
    }
}

/// A prefix of a stack to backtrack over is one
/// (`spec::lemma_stack_ctx_prefix`): where a cutting verb cuts the stack.
pub(crate) proof fn lemma_cb_prefix<U>(q: Program<U>, stack: Seq<ChoiceC>, n: int)
    requires
        ctx_back(q, stack),
        0 <= n <= stack.len(),
    ensures
        ctx_back(q, stack.subrange(0, n)),
{
    reveal(ctx_back);
    assert forall|ctx: Seq<int>| #[trigger] ctx_ok(q, ctx) implies stack_ctx(q, ctx, stack.subrange(0, n)) by {
        lemma_stack_ctx_prefix(q, ctx, stack, n);
    }
}

// ---- The cutting verbs' boundary ----

/// Backtracking onto a cutting verb's choice point (`(*COMMIT)`,
/// `(*PRUNE)`, `(*SKIP)` or `(*THEN)`) in a program with no recursion: its
/// static boundary is its dynamic one under every context map
/// (`spec::lemma_then_boundary_ctx` for `(*THEN)`,
/// `spec::lemma_static_boundary_ctx` for the others, BT-look-cond-u S3;
/// `spec::static_boundary`'s branches with no recursion).
pub(crate) proof fn lemma_ca_cut<U>(q: Program<U>, rest: Seq<ChoiceC>, x: Config)
    requires
        ctx_back(q, rest.push(ChoiceC::Verb(x))),
        no_recurse(q),
        verb_kind(q, x.pc) is Some,
        verb_kind(q, x.pc) != Some(VerbKind::Branch),
        verb_kind(q, x.pc) != Some(VerbKind::GroupEnd),
    ensures
        cut_static(q, rest, x),
{
    reveal(ctx_back);
    reveal(cut_static);
    let st = rest.push(ChoiceC::Verb(x));
    let n = rest.len() as int;
    let k = verb_kind(q, x.pc)->0;
    assert(st.subrange(0, n) =~= rest);
    assert(st[n] == ChoiceC::Verb(x));
    assert forall|ctx: Seq<int>| #[trigger] ctx_ok(q, ctx) implies verb_boundary(q, rest, k is Then, x.pc, 0) == static_boundary(
        q,
        ctx,
        rest,
        k,
        x.pc,
    ) by {
        lemma_stack_ctx_at(q, ctx, st, n);
        lemma_stack_ctx_prefix(q, ctx, st, n);
        if k is Then {
            lemma_then_boundary_ctx(q, ctx, rest, x.pc);
        } else {
            lemma_static_boundary_ctx(q, ctx, rest, x.pc);
        }
    }
}

/// [`cut_static`] under one context map: what the code's side, which
/// knows its own map, takes from it.
pub(crate) proof fn lemma_cut_static<U>(q: Program<U>, rest: Seq<ChoiceC>, x: Config, ctx: Seq<int>)
    requires
        cut_static(q, rest, x),
        ctx_ok(q, ctx),
    ensures
        ({
            let k = verb_kind(q, x.pc)->0;
            verb_boundary(q, rest, k is Then, x.pc, 0) == static_boundary(q, ctx, rest, k, x.pc)
        }),
{
    reveal(cut_static);
}

/// BT-verbs-ur (#2171): a cutting verb that `spec::rv_verb` admits, in a
/// program with recursion or not, has its static boundary as its dynamic
/// one under every context map over any stack (`spec::lemma_rv_boundary`):
/// [`cut_static`] with no context invariant, for the bridge with
/// recursion (`btutf_rec::lemma_verb_back_cvr`), which carries none.
pub(crate) proof fn lemma_cut_static_rv<U>(q: Program<U>, rest: Seq<ChoiceC>, x: Config)
    requires
        crate::vm::spec::rv_verb(q, x.pc),
    ensures
        cut_static(q, rest, x),
{
    reveal(cut_static);
    let k = verb_kind(q, x.pc)->0;
    assert forall|ctx: Seq<int>| #[trigger] ctx_ok(q, ctx) implies verb_boundary(q, rest, k is Then, x.pc, 0) == static_boundary(
        q,
        ctx,
        rest,
        k,
        x.pc,
    ) by {
        crate::vm::spec::lemma_rv_boundary(q, ctx, rest, k, x.pc);
    }
}

/// [`lemma_cut_static`] for [`cut_static_m`] (BT-verbs-mu).
pub(crate) proof fn lemma_cut_static_m<U>(q: Program<U>, rest: Seq<ChoiceC>, x: Config, ctx: Seq<int>)
    requires
        cut_static_m(q, rest, x),
        ctx_ok(q, ctx),
    ensures
        ({
            let k = crate::vm::spec::verb_kind_m(q, x.pc)->0;
            verb_boundary(q, rest, k is Then, x.pc, 0) == static_boundary(q, ctx, rest, k, x.pc)
        }),
{
    reveal(cut_static_m);
}

/// BT-verbs-mu: a cutting verb of the run with marks, named or not, that
/// no lookaround encloses (`spec::rv_free`), or a `(*THEN)` that
/// `spec::rv_then` holds at, has its static boundary as its dynamic one
/// over any stack ([`cut_static_m`] with no context invariant), as
/// [`lemma_cut_static_rv`]: the boundaries do not read the verb's kind
/// beyond whether it is a `(*THEN)`.
pub(crate) proof fn lemma_cut_static_rv_m<U>(q: Program<U>, rest: Seq<ChoiceC>, x: Config)
    requires
        0 <= x.pc < q.insts@.len(),
        ({
            let k = crate::vm::spec::verb_kind_m(q, x.pc);
            ||| (k == Some(VerbKind::Commit) || k == Some(VerbKind::Prune) || k == Some(VerbKind::Skip))
                && crate::vm::spec::rv_free(q, x.pc)
            ||| k == Some(VerbKind::Then) && crate::vm::spec::rv_then(q, x.pc)
        }),
    ensures
        cut_static_m(q, rest, x),
{
    reveal(cut_static_m);
    let k = crate::vm::spec::verb_kind_m(q, x.pc)->0;
    assert forall|ctx: Seq<int>| #[trigger] ctx_ok(q, ctx) implies verb_boundary(q, rest, k is Then, x.pc, 0) == static_boundary(
        q,
        ctx,
        rest,
        k,
        x.pc,
    ) by {
        if k is Then {
            crate::vm::spec::lemma_rv_then_scope(q, ctx, x.pc);
            crate::vm::spec::lemma_rv_vb_then(q, rest, x.pc, 0, 1);
        } else {
            crate::vm::spec::lemma_rv_scope(q, x.pc);
            crate::vm::spec::lemma_rv_vb(q, rest, x.pc, 0, 1);
        }
        if crate::vm::spec::no_recurse(q) {
            crate::vm::spec::lemma_rec_open_nr(q, rest, 0);
        }
    }
}

} // verus!
