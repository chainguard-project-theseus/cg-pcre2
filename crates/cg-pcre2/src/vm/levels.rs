//! Calls' levels (VS-recurse-b, third slice, #1475): the static premise
//! under which an atomic group's or a lookaround's end, in a program with
//! recursion, cuts only what was pushed in the call level it runs in, and
//! the state model's run invariant that carries it (proof and spec only).
//!
//! An `AtomicEnd` or a `LookEnd` cuts the stack above its mark at once and
//! keeps the VM's recursion register (`vm/assert.rs`). The state model's
//! innermost call ([`rec_open`]) agrees with the register after the cut
//! only if the cut segment is balanced: every call in it returned, and
//! every return in it pairs with a call in it. Nothing the VM checks gives
//! that; it relies on the compiler's nesting (`recurse.rs`'s header). Here
//! that nesting is a ghost map, a chain of open contexts for each
//! instruction ([`chain_ok`]), and the run keeps the marks of the call
//! level it runs in equal to the chain's openers of that level
//! ([`lv_c`], [`lv_stack`]). Then the mark a group's end finds is of the
//! current level and the cut is balanced ([`lemma_lv_close`]).
//!
//! A chain lists, outermost first, the contexts open at an instruction:
//! an opener (an `AtomicStart`, or the `LookStart` of a lookaround the
//! state model runs as a group, [`look_g_at`]) as its index, and a called
//! group `g`'s body as the node [`gnode`]`(g)`, below -1. Openers push a
//! mark when they run; a group's node pushes nothing, but a call into
//! group `g` starts a level whose base is `g`'s node, and the `GroupEnd`
//! of `g` closes it, so a return happens only with no mark of its level
//! open.

#[cfg(verus_keep_ghost)]
use super::prog::{Inst, Program};
#[cfg(verus_keep_ghost)]
use super::spec::{
    ChoiceC, Config, MarkKind, accept_ret, calls_c, lemma_marks_ok, lemma_rec_chain,
    lemma_rec_open, lemma_rec_open_ret, lemma_specified_cm_rec, lemma_top_mark, lemma_top_mark_is,
    look_g_at, look1_at, mark_ok, marks_ok, no_recurse, rec_open, ret_step, snap, specified_cm,
    top_mark, verb_kind,
};
use vstd::prelude::*;

verus! {

// ---- The chains ----

/// A called group's node in a chain (VS-recurse-b): group `g` is
/// `-g - 2`, below -1, so apart from every opener (an instruction index).
pub(crate) open spec fn gnode(g: int) -> int {
    -g - 2
}

/// The openers of a chain, outermost first: its entries that are not a
/// group's node.
pub(crate) open spec fn opens(c: Seq<int>) -> Seq<int>
    decreases c.len(),
{
    if c.len() == 0 {
        Seq::empty()
    } else {
        let o = opens(c.drop_last());
        if c.last() >= 0 {
            o.push(c.last())
        } else {
            o
        }
    }
}

/// The part of the chain `c` after its last node of group `g`, or none
/// when it has none.
pub(crate) open spec fn after_node(c: Seq<int>, g: int) -> Option<Seq<int>>
    decreases c.len(),
{
    if c.len() == 0 {
        None
    } else if c.last() == gnode(g) {
        Some(Seq::empty())
    } else {
        match after_node(c.drop_last(), g) {
            Some(t) => Some(t.push(c.last())),
            None => None,
        }
    }
}

/// A move from a chain `c` to the chain `d` of where it goes: the same
/// chain, or one more group's node not already in it (an edge into a
/// called group's first instruction opens the group's body).
pub(crate) open spec fn grow(c: Seq<int>, d: Seq<int>) -> bool {
    ||| d == c
    ||| d.len() == c.len() + 1 && d.drop_last() == c && d.last() <= -2 && !c.contains(d.last())
}

/// A move to instruction `t` from the chain `c` is right in `ch`.
pub(crate) open spec fn to<U>(prog: Program<U>, ch: Seq<Seq<int>>, c: Seq<int>, t: int) -> bool {
    0 <= t < prog.insts@.len() && t < ch.len() && grow(c, ch[t])
}

/// A call into group `g` may go into the chain `c` (BT-rec-shared,
/// #1843): `c` holds the group's node, and no opener follows its last
/// one, so the new level's part of the chain has no opener. A target
/// two groups call (`(?R)` and the group whose first instruction is the
/// program's first) holds both nodes, the outer's first.
pub(crate) open spec fn call_in(c: Seq<int>, g: int) -> bool {
    after_node(c, g) matches Some(t) && opens(t).len() == 0
}

/// The `GroupEnd` an `(*ACCEPT)` inside the call at `k` into `group`
/// returns through ([`accept_ret`], VS-accept-c) has the group's node
/// last in its chain, where there is one.
pub(crate) open spec fn acc_ret_ok<U>(prog: Program<U>, ch: Seq<Seq<int>>, k: int, group: u32) -> bool {
    let e = accept_ret(prog, k);
    e < 0 || (e < ch.len() && ch[e].len() > 0 && ch[e].last() == gnode(group as int))
}

/// [`chain_ok`]'s rule for the moves from instruction `k` (VS-recurse-b),
/// as `spec::vm_run_cv` makes them:
///
/// - an opener's body starts with the opener pushed, and a lookaround's
///   `LookEnd` is in its body; past the lookaround (its end, or a
///   negative lookbehind with too little before it) the chain is the
///   `LookStart`'s;
/// - an `AtomicEnd` has its `AtomicStart` last, and goes on in that
///   `AtomicStart`'s chain;
/// - a call `Recurse { group, target }` goes into a chain that holds its
///   group's node with no opener after the last one ([`call_in`]), and
///   on after the return (at the next instruction) in its own; the
///   `GroupEnd` an `(*ACCEPT)` inside the
///   call returns through ([`accept_ret`], VS-accept-c) has the group's
///   node last too, as one in the group's body, so that the level the
///   `(*ACCEPT)` leaves for it has no mark;
/// - a `GroupEnd { group }` in its group's body has the group's node
///   last, and goes on past it without it; one outside it (a `(?|`
///   group's later namesake, which no call reaches) keeps the chain, and
///   never returns, since a call into `group` runs in its body;
/// - every other move keeps the chain ([`grow`]).
#[verifier::opaque]
pub(crate) open spec fn chain_moves<U>(prog: Program<U>, ch: Seq<Seq<int>>, k: int) -> bool {
    let c = ch[k];
    let n = prog.insts@.len();
    match prog.insts@[k] {
        Inst::Jump(t) => to(prog, ch, c, t as int),
        Inst::Split { first, second } => to(prog, ch, c, first as int) && to(prog, ch, c, second as int),
        Inst::Cond { no, .. } => to(prog, ch, c, k + 1) && to(prog, ch, c, no as int),
        Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => to(prog, ch, c, k + 1) && to(
            prog,
            ch,
            c,
            exit as int,
        ),
        Inst::Fail | Inst::Match | Inst::LookEnd => true,
        Inst::RepeatOne { .. } => to(prog, ch, c, k + 2),
        Inst::AtomicStart => to(prog, ch, c.push(k), k + 1),
        Inst::AtomicEnd => c.len() > 0 && 0 <= c.last() < n && prog.insts@[c.last()] is AtomicStart && to(
            prog,
            ch,
            ch[c.last()],
            k + 1,
        ),
        Inst::LookStart { end, .. } => if look_g_at(prog, k) {
            to(prog, ch, c.push(k), k + 1) && ch[end as int] == c.push(k) && to(prog, ch, c, end + 1)
        } else if look1_at(prog, k) {
            to(prog, ch, c, k + 3)
        } else {
            true
        },
        Inst::Recurse { group, target, .. } => to(prog, ch, c, k + 1) && 0 <= target < n && call_in(
            ch[target as int],
            group as int,
        ) && acc_ret_ok(prog, ch, k, group),
        Inst::GroupEnd { group } => if c.contains(gnode(group as int)) {
            c.len() > 0 && c.last() == gnode(group as int) && to(prog, ch, c.drop_last(), k + 1)
        } else {
            to(prog, ch, c, k + 1)
        },
        Inst::Verb { .. } => if verb_kind(prog, k) is Some {
            to(prog, ch, c, k + 1)
        } else {
            true
        },
        _ => to(prog, ch, c, k + 1),
    }
}

/// `ch` maps each instruction of `prog` to the chain of contexts open at
/// it (VS-recurse-b): the attempt starts at instruction 0 with no opener
/// open, and every move is right ([`chain_moves`]).
pub(crate) open spec fn chain_ok<U>(prog: Program<U>, ch: Seq<Seq<int>>) -> bool {
    &&& ch.len() == prog.insts@.len()
    &&& prog.insts@.len() > 0 ==> opens(ch[0]).len() == 0
    &&& forall|k: int| 0 <= k < prog.insts@.len() ==> #[trigger] chain_moves(prog, ch, k)
}

/// A program with a chain map ([`chain_ok`]).
pub(crate) open spec fn chained<U>(prog: Program<U>) -> bool {
    exists|ch: Seq<Seq<int>>| chain_ok(prog, ch)
}

/// The chain map the run's invariant is stated over: one
/// [`chain_ok`] gives, for a [`chained`] program
/// (`spec::lemma_rec_chain`).
pub(crate) open spec fn rec_chain<U>(prog: Program<U>) -> Seq<Seq<int>> {
    choose|ch: Seq<Seq<int>>| chain_ok(prog, ch)
}

/// What [`chain_ok`] says of instruction `k`'s moves.
pub(crate) proof fn lemma_chain_moves<U>(prog: Program<U>, ch: Seq<Seq<int>>, k: int)
    requires
        chain_ok(prog, ch),
        0 <= k < prog.insts@.len(),
    ensures
        chain_moves(prog, ch, k),
{
}

// ---- The marks of a level ----

/// The pcs of the marks of `stack` above index `r`, bottom first.
pub(crate) open spec fn marks_above(stack: Seq<ChoiceC>, r: int) -> Seq<int>
    decreases stack.len(),
{
    if stack.len() == 0 || stack.len() - 1 <= r {
        Seq::empty()
    } else {
        let m = marks_above(stack.drop_last(), r);
        match stack.last() {
            ChoiceC::Mark(x, _) => m.push(x.pc),
            _ => m,
        }
    }
}

/// The group a call's mark `ch` calls, or -1.
pub(crate) open spec fn call_group<U>(prog: Program<U>, ch: ChoiceC) -> int {
    match ch {
        ChoiceC::Rec(x) => if 0 <= x.pc < prog.insts@.len() {
            match prog.insts@[x.pc] {
                Inst::Recurse { group, .. } => group as int,
                _ => -1,
            }
        } else {
            -1
        },
        _ => -1,
    }
}

/// The part of the chain `c` that belongs to the call level `stack` runs
/// in: all of it with no call open, and after the innermost call's
/// group's node in a call (none when the chain has no such node).
pub(crate) open spec fn level_part<U>(prog: Program<U>, stack: Seq<ChoiceC>, c: Seq<int>) -> Option<Seq<int>> {
    let r = rec_open(prog, stack, 0);
    if r < 0 {
        Some(c)
    } else {
        after_node(c, call_group(prog, stack[r]))
    }
}

/// Control may stand where the chain is `c` over `stack` (VS-recurse-b):
/// the openers of the chain's part in the current call level are the
/// marks above the innermost call ([`rec_open`]), in order.
pub(crate) open spec fn lv_c<U>(prog: Program<U>, stack: Seq<ChoiceC>, c: Seq<int>) -> bool {
    match level_part(prog, stack, c) {
        Some(t) => opens(t) == marks_above(stack, rec_open(prog, stack, 0)),
        None => false,
    }
}

/// What the choice point at `j` of `stack` was pushed under: its
/// instruction's chain held over the stack below it ([`lv_c`]), and a
/// return's mark has no mark between it and the call it returned from.
pub(crate) open spec fn lv_entry<U>(prog: Program<U>, ch: Seq<Seq<int>>, stack: Seq<ChoiceC>, j: int) -> bool {
    let x = snap(stack[j]);
    let p = stack.subrange(0, j);
    &&& 0 <= x.pc < ch.len()
    &&& lv_c(prog, p, ch[x.pc])
    &&& (stack[j] is Rec && !calls_c(prog, x)) ==> marks_above(p, rec_open(prog, p, 0)).len() == 0
}

/// Every choice point of `stack` says what [`lv_entry`] says.
#[verifier::opaque]
pub(crate) open spec fn lv_stack<U>(prog: Program<U>, ch: Seq<Seq<int>>, stack: Seq<ChoiceC>) -> bool {
    forall|j: int| 0 <= j < stack.len() ==> #[trigger] lv_entry(prog, ch, stack, j)
}

/// The run's invariant over calls' levels (VS-recurse-b): [`lv_stack`] of
/// the stack, and control stands at `pc` with its chain right over it.
pub(crate) open spec fn lv_run<U>(prog: Program<U>, ch: Seq<Seq<int>>, pc: int, stack: Seq<ChoiceC>) -> bool {
    &&& lv_stack(prog, ch, stack)
    &&& 0 <= pc < ch.len()
    &&& lv_c(prog, stack, ch[pc])
}

// ---- The chains' lemmas ----

/// [`opens`] of a chain with one more entry.
pub(crate) proof fn lemma_opens_push(c: Seq<int>, x: int)
    ensures
        opens(c.push(x)) == if x >= 0 {
            opens(c).push(x)
        } else {
            opens(c)
        },
{
    assert(c.push(x).drop_last() =~= c);
}

/// [`after_node`] of a chain with one more entry, and a chain with a
/// part after a node holds the node.
pub(crate) proof fn lemma_after_node(c: Seq<int>, g: int, x: int)
    ensures
        after_node(c.push(x), g) == if x == gnode(g) {
            Some(Seq::<int>::empty())
        } else {
            match after_node(c, g) {
                Some(t) => Some(t.push(x)),
                None => None,
            }
        },
        after_node(c, g) is Some ==> c.contains(gnode(g)),
    decreases c.len(),
{
    assert(c.push(x).drop_last() =~= c);
    assert(c.push(x).last() == x);
    if c.len() > 0 {
        lemma_after_node(c.drop_last(), g, c.last());
        if after_node(c, g) is Some {
            if c.last() == gnode(g) {
                assert(c[c.len() - 1] == gnode(g));
            } else {
                assert(c.drop_last().contains(gnode(g)));
                let i = choose|i: int| 0 <= i < c.drop_last().len() && c.drop_last()[i] == gnode(g);
                assert(c[i] == gnode(g));
            }
        }
    }
}

// ---- The marks' lemmas ----

/// [`marks_above`] of a stack with one more choice point above `r`.
pub(crate) proof fn lemma_marks_push(stack: Seq<ChoiceC>, r: int, e: ChoiceC)
    requires
        r < stack.len(),
    ensures
        marks_above(stack.push(e), r) == match e {
            ChoiceC::Mark(x, _) => marks_above(stack, r).push(x.pc),
            _ => marks_above(stack, r),
        },
{
    assert(stack.push(e).drop_last() =~= stack);
    assert(stack.push(e).last() == e);
}

/// [`marks_above`] reads nothing at or below `r`: it is empty when
/// nothing is above `r`, and it is the same over a prefix past which no
/// choice point is a mark.
pub(crate) proof fn lemma_marks_prefix(stack: Seq<ChoiceC>, r: int, n: int)
    requires
        -1 <= r < n,
        n <= stack.len(),
        forall|j: int| n <= j < stack.len() ==> !(#[trigger] stack[j] is Mark),
    ensures
        marks_above(stack, r) == marks_above(stack.subrange(0, n), r),
    decreases stack.len(),
{
    if stack.len() == n {
        assert(stack.subrange(0, n) =~= stack);
    } else {
        let d = stack.subrange(0, stack.len() - 1);
        assert(d =~= stack.drop_last());
        assert(stack.last() == stack[stack.len() - 1]);
        assert forall|j: int| n <= j < d.len() implies !(#[trigger] d[j] is Mark) by {
            assert(d[j] == stack[j]);
        }
        lemma_marks_prefix(d, r, n);
        assert(d.subrange(0, n) =~= stack.subrange(0, n));
    }
}

/// With no mark above `r`, no choice point above `r` is a mark.
pub(crate) proof fn lemma_marks_none(stack: Seq<ChoiceC>, r: int, m: int)
    requires
        marks_above(stack, r).len() == 0,
        -1 <= r < m,
        m < stack.len(),
    ensures
        !(stack[m] is Mark),
    decreases stack.len(),
{
    let d = stack.subrange(0, stack.len() - 1);
    assert(d =~= stack.drop_last());
    assert(stack.last() == stack[stack.len() - 1]);
    assert(stack.len() - 1 > r);
    if m == stack.len() - 1 {
        if let ChoiceC::Mark(x, _) = stack.last() {
            assert(marks_above(stack, r) == marks_above(d, r).push(x.pc));
        }
    } else {
        assert(marks_above(d, r).len() == 0) by {
            if let ChoiceC::Mark(x, _) = stack.last() {
                assert(marks_above(stack, r) == marks_above(d, r).push(x.pc));
            }
        }
        lemma_marks_none(d, r, m);
        assert(d[m] == stack[m]);
    }
}

/// With a mark above `r`, the topmost mark of the stack ([`top_mark`]
/// with nothing passed over) is above `r`, holds the last of them, and
/// no choice point above it is a mark.
pub(crate) proof fn lemma_marks_top(stack: Seq<ChoiceC>, r: int)
    requires
        -1 <= r,
        marks_above(stack, r).len() > 0,
        // VS-scs: no restore marker, which `top_mark` passes over.
        super::spec_scs::no_rs(stack),
    ensures
        r < top_mark(stack, false) < stack.len(),
        stack[top_mark(stack, false)] is Mark,
        snap(stack[top_mark(stack, false)]).pc == marks_above(stack, r).last(),
        forall|j: int| top_mark(stack, false) < j < stack.len() ==> !(#[trigger] stack[j] is Mark),
    decreases stack.len(),
{
    assert(stack.len() > 0);
    let n = stack.len() - 1;
    let d = stack.subrange(0, n);
    assert(d =~= stack.drop_last());
    assert(stack.last() == stack[n]);
    lemma_top_mark(stack, false);
    super::spec_scs::lemma_no_rs(stack);
    assert(!super::spec_scs::is_restore(stack[n]));
    match stack.last() {
        ChoiceC::Mark(x, _) => {
            assert(top_mark(stack, false) == n);
        },
        _ => {
            assert(marks_above(stack, r) == marks_above(d, r));
            lemma_marks_top(d, r);
            assert(top_mark(stack, false) == top_mark(d, false));
            let t = top_mark(d, false);
            assert(stack[t] == d[t]);
            assert forall|j: int| t < j < stack.len() implies !(#[trigger] stack[j] is Mark) by {
                if j < n {
                    assert(d[j] == stack[j]);
                }
            }
        },
    }
}

// ---- Balanced cuts ----

/// A cut that keeps the innermost call (VS-recurse-b): over a stack whose
/// innermost call is below `m`, where `m` is no recursion's mark and the
/// call each return above `m` pairs with is above `m`, the innermost call
/// of the stack cut to `m` is the same. So the segment above `m` is
/// balanced, and cutting it keeps the VM's recursion register right.
pub(crate) proof fn lemma_rec_open_bal<U>(prog: Program<U>, stack: Seq<ChoiceC>, m: int)
    requires
        0 <= m < stack.len(),
        rec_open(prog, stack, 0) < m,
        !(stack[m] is Rec),
        forall|j: int|
            m < j < stack.len() && (#[trigger] stack[j] matches ChoiceC::Rec(y) && !calls_c(prog, y)) ==> rec_open(
                prog,
                stack.subrange(0, j),
                0,
            ) > m,
    ensures
        rec_open(prog, stack.subrange(0, m), 0) == rec_open(prog, stack, 0),
    decreases stack.len(),
{
    let n = stack.len() - 1;
    let d = stack.drop_last();
    assert(stack.last() == stack[n]);
    assert(d =~= stack.subrange(0, n));
    if n == m {
        assert(d =~= stack.subrange(0, m));
    } else {
        match stack[n] {
            ChoiceC::Rec(y) => {
                if calls_c(prog, y) {
                    assert(rec_open(prog, stack, 0) == n);
                } else {
                    // A return: the scan matches it with the call it pairs
                    // with, above `m`, and goes on below that call.
                    let c = rec_open(prog, d, 0);
                    assert(c > m);
                    lemma_rec_open(prog, d, 0);
                    lemma_rec_open_ret(prog, d, 0);
                    assert(rec_open(prog, stack, 0) == rec_open(prog, d, 1));
                    let s2 = d.subrange(0, c);
                    assert(s2 =~= stack.subrange(0, c));
                    assert(s2[m] == stack[m]);
                    assert forall|j: int|
                        m < j < s2.len() && (#[trigger] s2[j] matches ChoiceC::Rec(z) && !calls_c(prog, z)) implies rec_open(
                        prog,
                        s2.subrange(0, j),
                        0,
                    ) > m by {
                        assert(s2[j] == stack[j]);
                        assert(s2.subrange(0, j) =~= stack.subrange(0, j));
                    }
                    lemma_rec_open_bal(prog, s2, m);
                    assert(s2.subrange(0, m) =~= stack.subrange(0, m));
                }
            },
            _ => {
                assert(rec_open(prog, stack, 0) == rec_open(prog, d, 0));
                assert(d[m] == stack[m]);
                assert forall|j: int|
                    m < j < d.len() && (#[trigger] d[j] matches ChoiceC::Rec(z) && !calls_c(prog, z)) implies rec_open(
                    prog,
                    d.subrange(0, j),
                    0,
                ) > m by {
                    assert(d[j] == stack[j]);
                    assert(d.subrange(0, j) =~= stack.subrange(0, j));
                }
                lemma_rec_open_bal(prog, d, m);
                assert(d.subrange(0, m) =~= stack.subrange(0, m));
            },
        }
    }
}

// ---- The level invariant's lemmas ----

/// [`lv_c`] reads only the innermost call, its mark and the marks above
/// it: two stacks that agree on those agree on it.
pub(crate) proof fn lemma_lv_same<U>(prog: Program<U>, a: Seq<ChoiceC>, b: Seq<ChoiceC>)
    requires
        rec_open(prog, a, 0) == rec_open(prog, b, 0),
        rec_open(prog, a, 0) >= 0 ==> rec_open(prog, a, 0) < a.len() && rec_open(prog, a, 0) < b.len() && a[rec_open(
            prog,
            a,
            0,
        )] == b[rec_open(prog, a, 0)],
        marks_above(a, rec_open(prog, a, 0)) == marks_above(b, rec_open(prog, a, 0)),
    ensures
        forall|c: Seq<int>| #[trigger] lv_c(prog, a, c) == lv_c(prog, b, c),
{
}

/// A push that is neither a mark nor a recursion's keeps [`lv_c`] for
/// every chain.
pub(crate) proof fn lemma_lv_plain<U>(prog: Program<U>, stack: Seq<ChoiceC>, e: ChoiceC)
    requires
        !(e is Mark),
        !(e is Rec),
    ensures
        rec_open(prog, stack.push(e), 0) == rec_open(prog, stack, 0),
        forall|c: Seq<int>| #[trigger] lv_c(prog, stack.push(e), c) == lv_c(prog, stack, c),
{
    let s = stack.push(e);
    assert(s.drop_last() =~= stack);
    assert(s.last() == e);
    assert(rec_open(prog, s, 0) == rec_open(prog, stack, 0));
    let r = rec_open(prog, stack, 0);
    lemma_rec_open(prog, stack, 0);
    lemma_marks_push(stack, r, e);
    if r >= 0 {
        assert(s[r] == stack[r]);
    }
    lemma_lv_same(prog, s, stack);
}

/// A move to a chain [`grow`] allows keeps [`lv_c`].
pub(crate) proof fn lemma_lv_grow<U>(prog: Program<U>, stack: Seq<ChoiceC>, c: Seq<int>, d: Seq<int>)
    requires
        lv_c(prog, stack, c),
        grow(c, d),
    ensures
        lv_c(prog, stack, d),
{
    if d != c {
        let x = d.last();
        assert(d =~= c.push(x));
        lemma_opens_push(c, x);
        let r = rec_open(prog, stack, 0);
        if r >= 0 {
            let g = call_group(prog, stack[r]);
            lemma_after_node(c, g, x);
            assert(x != gnode(g));
            let t = after_node(c, g)->Some_0;
            lemma_opens_push(t, x);
        }
    }
}

/// An opener's mark pushed where the chain is `c`, the opener `k` pushed
/// on the chain, keeps [`lv_c`].
pub(crate) proof fn lemma_lv_open<U>(prog: Program<U>, stack: Seq<ChoiceC>, c: Seq<int>, x: Config, kind: MarkKind)
    requires
        lv_c(prog, stack, c),
        x.pc >= 0,
    ensures
        lv_c(prog, stack.push(ChoiceC::Mark(x, kind)), c.push(x.pc)),
{
    let e = ChoiceC::Mark(x, kind);
    let s = stack.push(e);
    let k = x.pc;
    assert(s.drop_last() =~= stack);
    assert(s.last() == e);
    assert(rec_open(prog, s, 0) == rec_open(prog, stack, 0));
    let r = rec_open(prog, stack, 0);
    lemma_rec_open(prog, stack, 0);
    lemma_marks_push(stack, r, e);
    lemma_opens_push(c, k);
    if r >= 0 {
        assert(s[r] == stack[r]);
        let g = call_group(prog, stack[r]);
        lemma_after_node(c, g, k);
        let t = after_node(c, g)->Some_0;
        lemma_opens_push(t, k);
    }
}

// ---- The stack invariant's lemmas ----

/// [`lv_stack`] holds of an empty stack.
pub(crate) proof fn lemma_lv_stack_empty<U>(prog: Program<U>, ch: Seq<Seq<int>>)
    ensures
        lv_stack(prog, ch, Seq::<ChoiceC>::empty()),
{
    reveal(lv_stack);
}

/// What [`lv_stack`] says of the choice point at `j`.
pub(crate) proof fn lemma_lv_stack_at<U>(prog: Program<U>, ch: Seq<Seq<int>>, stack: Seq<ChoiceC>, j: int)
    requires
        lv_stack(prog, ch, stack),
        0 <= j < stack.len(),
    ensures
        lv_entry(prog, ch, stack, j),
{
    reveal(lv_stack);
}

/// [`lv_stack`] holds of a prefix of such a stack.
pub(crate) proof fn lemma_lv_stack_prefix<U>(prog: Program<U>, ch: Seq<Seq<int>>, stack: Seq<ChoiceC>, n: int)
    requires
        lv_stack(prog, ch, stack),
        0 <= n <= stack.len(),
    ensures
        lv_stack(prog, ch, stack.subrange(0, n)),
{
    reveal(lv_stack);
    let p = stack.subrange(0, n);
    assert forall|j: int| 0 <= j < p.len() implies #[trigger] lv_entry(prog, ch, p, j) by {
        assert(lv_entry(prog, ch, stack, j));
        assert(p.subrange(0, j) =~= stack.subrange(0, j));
        assert(p[j] == stack[j]);
    }
}

/// [`lv_stack`] is kept by a push of a choice point pushed where its
/// instruction's chain holds, a return's with no mark of its level.
pub(crate) proof fn lemma_lv_stack_push<U>(prog: Program<U>, ch: Seq<Seq<int>>, stack: Seq<ChoiceC>, e: ChoiceC)
    requires
        lv_stack(prog, ch, stack),
        0 <= snap(e).pc < ch.len(),
        lv_c(prog, stack, ch[snap(e).pc]),
        (e is Rec && !calls_c(prog, snap(e))) ==> marks_above(stack, rec_open(prog, stack, 0)).len() == 0,
    ensures
        lv_stack(prog, ch, stack.push(e)),
{
    reveal(lv_stack);
    let s = stack.push(e);
    assert forall|j: int| 0 <= j < s.len() implies #[trigger] lv_entry(prog, ch, s, j) by {
        if j < stack.len() {
            assert(lv_entry(prog, ch, stack, j));
            assert(s.subrange(0, j) =~= stack.subrange(0, j));
            assert(s[j] == stack[j]);
        } else {
            assert(s.subrange(0, j) =~= stack);
            assert(s[j] == e);
        }
    }
}

// ---- The run's steps (VS-recurse-b) ----

/// The attempt starts at instruction 0 with no choice point, where the
/// invariant holds.
pub(crate) proof fn lemma_lv_start<U>(prog: Program<U>, ch: Seq<Seq<int>>)
    requires
        chain_ok(prog, ch),
        prog.insts@.len() > 0,
    ensures
        lv_run(prog, ch, 0, Seq::<ChoiceC>::empty()),
{
    lemma_lv_stack_empty(prog, ch);
    let e = Seq::<ChoiceC>::empty();
    assert(rec_open(prog, e, 0) == -1);
    assert(opens(ch[0]) =~= marks_above(e, -1));
}

/// A move that keeps the stack, to an instruction whose chain [`grow`]
/// allows.
pub(crate) proof fn lemma_lv_go<U>(prog: Program<U>, ch: Seq<Seq<int>>, k: int, t: int, stack: Seq<ChoiceC>)
    requires
        lv_run(prog, ch, k, stack),
        0 <= t < ch.len(),
        grow(ch[k], ch[t]),
    ensures
        lv_run(prog, ch, t, stack),
{
    lemma_lv_grow(prog, stack, ch[k], ch[t]);
}

/// A move that pushes a choice point that is neither a mark nor a
/// recursion's (a `Split`'s, a `RepeatOne`'s, a counted group's test's or
/// a verb's), at its own instruction or one the move could go to.
pub(crate) proof fn lemma_lv_push<U>(prog: Program<U>, ch: Seq<Seq<int>>, k: int, t: int, stack: Seq<ChoiceC>, e: ChoiceC)
    requires
        lv_run(prog, ch, k, stack),
        !(e is Mark),
        !(e is Rec),
        0 <= snap(e).pc < ch.len(),
        grow(ch[k], ch[snap(e).pc]),
        0 <= t < ch.len(),
        grow(ch[k], ch[t]),
    ensures
        lv_run(prog, ch, t, stack.push(e)),
{
    lemma_lv_grow(prog, stack, ch[k], ch[snap(e).pc]);
    lemma_lv_grow(prog, stack, ch[k], ch[t]);
    lemma_lv_stack_push(prog, ch, stack, e);
    lemma_lv_plain(prog, stack, e);
}

/// An `AtomicStart`, or the `LookStart` of a [`look_g_at`] lookaround,
/// pushes its mark and goes into its body.
pub(crate) proof fn lemma_lv_open_step<U>(prog: Program<U>, ch: Seq<Seq<int>>, x: Config, kind: MarkKind, stack: Seq<ChoiceC>)
    requires
        chain_ok(prog, ch),
        0 <= x.pc < prog.insts@.len(),
        prog.insts@[x.pc] is AtomicStart || look_g_at(prog, x.pc),
        lv_run(prog, ch, x.pc, stack),
    ensures
        lv_run(prog, ch, x.pc + 1, stack.push(ChoiceC::Mark(x, kind))),
{
    let k = x.pc;
    lemma_chain_moves(prog, ch, k);
    reveal(chain_moves);
    let e = ChoiceC::Mark(x, kind);
    lemma_lv_stack_push(prog, ch, stack, e);
    lemma_lv_open(prog, stack, ch[k], x, kind);
    lemma_lv_grow(prog, stack.push(e), ch[k].push(k), ch[k + 1]);
}

/// A negative lookbehind with too little before it goes on past its
/// `LookEnd`, and so does backtracking onto a negative lookaround's mark:
/// at the instruction after the `LookEnd`, over the stack below the mark.
pub(crate) proof fn lemma_lv_past_look<U>(prog: Program<U>, ch: Seq<Seq<int>>, o: int, stack: Seq<ChoiceC>)
    requires
        chain_ok(prog, ch),
        look_g_at(prog, o),
        lv_run(prog, ch, o, stack),
    ensures
        lv_run(prog, ch, prog.insts@[o]->end + 1, stack),
{
    lemma_chain_moves(prog, ch, o);
    reveal(chain_moves);
    lemma_lv_grow(prog, stack, ch[o], ch[prog.insts@[o]->end + 1]);
}

/// A `RepeatOne` goes on after its item, and so does backtracking onto its
/// choice point.
pub(crate) proof fn lemma_lv_rep<U>(prog: Program<U>, ch: Seq<Seq<int>>, k: int, stack: Seq<ChoiceC>)
    requires
        chain_ok(prog, ch),
        0 <= k < prog.insts@.len(),
        prog.insts@[k] is RepeatOne,
        lv_run(prog, ch, k, stack),
    ensures
        lv_run(prog, ch, k + 2, stack),
        0 <= k + 2 < ch.len() && grow(ch[k], ch[k + 2]),
{
    lemma_chain_moves(prog, ch, k);
    reveal(chain_moves);
    lemma_lv_grow(prog, stack, ch[k], ch[k + 2]);
}

/// Backtracking onto the top choice point of a stack of [`lv_stack`]:
/// the stack below it keeps the invariant, and control may stand at the
/// choice point's instruction over it.
pub(crate) proof fn lemma_lv_pop<U>(prog: Program<U>, ch: Seq<Seq<int>>, stack: Seq<ChoiceC>)
    requires
        lv_stack(prog, ch, stack),
        stack.len() > 0,
    ensures
        lv_run(prog, ch, snap(stack.last()).pc, stack.drop_last()),
{
    let n = stack.len() - 1;
    lemma_lv_stack_at(prog, ch, stack, n);
    lemma_lv_stack_prefix(prog, ch, stack, n);
    assert(stack.subrange(0, n) =~= stack.drop_last());
    assert(stack.last() == stack[n]);
}

/// A group's end (VS-recurse-b): at an `AtomicEnd`, or at a `LookEnd`
/// whose topmost lookaround's mark is one it ends, the mark the state
/// model finds ([`top_mark`]) is the current level's last, a mark of the
/// right kind at the opener that is the chain's last entry. The cut to
/// it is balanced, so the innermost call is kept, and the run goes on
/// past the group over the stack below the mark with the invariant held.
pub(crate) proof fn lemma_lv_close<U>(prog: Program<U>, ch: Seq<Seq<int>>, k: int, stack: Seq<ChoiceC>, look: bool)
    requires
        chain_ok(prog, ch),
        0 <= k < prog.insts@.len(),
        lv_run(prog, ch, k, stack),
        marks_ok(prog, stack),
        super::spec_scs::no_rs(stack),
        !look ==> prog.insts@[k] is AtomicEnd,
        look ==> prog.insts@[k] is LookEnd && 0 <= top_mark(stack, true) < stack.len() && (stack[top_mark(
            stack,
            true,
        )] matches ChoiceC::Mark(y, _) && look_g_at(prog, y.pc) && prog.insts@[y.pc]->end as int == k),
    ensures
        ({
            let m = top_mark(stack, look);
            &&& 0 <= m < stack.len()
            &&& stack[m] matches ChoiceC::Mark(y, kind) && (look ==> look_g_at(prog, y.pc)) && (!look ==> kind
                is Atomic)
            &&& rec_open(prog, stack.subrange(0, m), 0) == rec_open(prog, stack, 0)
            &&& lv_stack(prog, ch, stack.subrange(0, m))
            &&& lv_run(prog, ch, k + 1, stack.subrange(0, m))
        }),
{
    let c = ch[k];
    let r = rec_open(prog, stack, 0);
    lemma_rec_open(prog, stack, 0);
    lemma_chain_moves(prog, ch, k);
    // The opener the group's end closes, last in its chain.
    let o: int = if look {
        snap(stack[top_mark(stack, true)]).pc
    } else {
        c.last()
    };
    if look {
        lemma_chain_moves(prog, ch, o);
        reveal(chain_moves);
        assert(c == ch[o].push(o));
        assert(c.last() == o);
    } else {
        reveal(chain_moves);
    }
    assert(c.len() > 0 && c.last() == o && o >= 0);
    // The current level's part of the chain ends with the opener, so the
    // level's marks end with its mark.
    let t: Seq<int> = level_part(prog, stack, c)->Some_0;
    assert(c =~= c.drop_last().push(o));
    if r >= 0 {
        lemma_after_node(c.drop_last(), call_group(prog, stack[r]), o);
    }
    assert(t =~= t.drop_last().push(o));
    lemma_opens_push(t.drop_last(), o);
    assert(marks_above(stack, r).len() > 0);
    lemma_marks_top(stack, r);
    let m = top_mark(stack, false);
    assert(snap(stack[m]).pc == o);
    lemma_marks_ok(prog, stack);
    assert(mark_ok(prog, stack[m]));
    lemma_top_mark(stack, true);
    if look {
        // The mark is a lookaround's, which a `LookEnd`'s search does not
        // pass over.
        lemma_top_mark_is(stack, true, m);
    } else {
        assert(stack[m] matches ChoiceC::Mark(_, kind) && kind is Atomic) by {
            if let ChoiceC::Mark(y, kind) = stack[m] {
                if kind is Look {
                    assert(look_g_at(prog, y.pc));
                }
            }
        }
    }
    assert(top_mark(stack, look) == m);
    // The cut is balanced: each return above the mark pairs with a call
    // above it, since none has a mark between it and its call.
    assert forall|j: int|
        m < j < stack.len() && (#[trigger] stack[j] matches ChoiceC::Rec(y) && !calls_c(prog, y)) implies rec_open(
        prog,
        stack.subrange(0, j),
        0,
    ) > m by {
        lemma_lv_stack_at(prog, ch, stack, j);
        let p = stack.subrange(0, j);
        let cj = rec_open(prog, p, 0);
        lemma_rec_open(prog, p, 0);
        if cj <= m {
            assert(p[m] == stack[m]);
            if cj == m {
                assert(p[m] is Rec);
            } else {
                lemma_marks_none(p, cj, m);
            }
        }
    }
    lemma_rec_open_bal(prog, stack, m);
    // The run goes on past the group in the opener's chain, over the stack
    // below its mark.
    lemma_lv_stack_at(prog, ch, stack, m);
    lemma_lv_stack_prefix(prog, ch, stack, m);
    let p = stack.subrange(0, m);
    if look {
        lemma_lv_grow(prog, p, ch[o], ch[k + 1]);
    } else {
        lemma_lv_grow(prog, p, ch[o], ch[k + 1]);
    }
}

/// A call (VS-recurse): its mark pushed, the run goes into the group at
/// its target, a new level with no mark.
pub(crate) proof fn lemma_lv_call<U>(prog: Program<U>, ch: Seq<Seq<int>>, x: Config, stack: Seq<ChoiceC>)
    requires
        chain_ok(prog, ch),
        0 <= x.pc < prog.insts@.len(),
        prog.insts@[x.pc] is Recurse,
        lv_run(prog, ch, x.pc, stack),
    ensures
        lv_run(prog, ch, prog.insts@[x.pc]->target as int, stack.push(ChoiceC::Rec(x))),
{
    let k = x.pc;
    let t = prog.insts@[k]->target as int;
    let g = prog.insts@[k]->Recurse_group as int;
    lemma_chain_moves(prog, ch, k);
    reveal(chain_moves);
    let e = ChoiceC::Rec(x);
    let s = stack.push(e);
    assert(calls_c(prog, x));
    lemma_lv_stack_push(prog, ch, stack, e);
    assert(s.drop_last() =~= stack);
    assert(s.last() == e);
    assert(rec_open(prog, s, 0) == stack.len());
    assert(s[stack.len() as int] == e);
    assert(call_group(prog, e) == g);
    // The new level's part of the target's chain, after the group's last
    // node, has no opener, as the new level has no mark.
    let d = ch[t];
    assert(call_in(d, g));
    let p = after_node(d, g)->Some_0;
    assert(opens(p) =~= Seq::<int>::empty());
    assert(level_part(prog, s, d) == Some(p));
    assert(marks_above(s, stack.len() as int) =~= Seq::<int>::empty());
}

/// A called group's end that returns (VS-recurse): the level it closes
/// has no mark, so the return's mark has none between it and its call;
/// with it pushed the run goes on after the call, in the caller's level.
pub(crate) proof fn lemma_lv_ret<U>(prog: Program<U>, ch: Seq<Seq<int>>, c: Config, stack: Seq<ChoiceC>, x: Config, list: Seq<u32>)
    requires
        chain_ok(prog, ch),
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] is GroupEnd,
        ret_step(prog, stack, prog.insts@[c.pc]->GroupEnd_group) == Some(Some((x, list))),
        lv_run(prog, ch, c.pc, stack),
    ensures
        lv_run(prog, ch, x.pc + 1, stack.push(ChoiceC::Rec(c))),
{
    let k = c.pc;
    let g = prog.insts@[k]->GroupEnd_group as int;
    let r = rec_open(prog, stack, 0);
    lemma_rec_open(prog, stack, 0);
    assert(0 <= r < stack.len() && stack[r] == ChoiceC::Rec(x));
    assert(call_group(prog, stack[r]) == g);
    lemma_chain_moves(prog, ch, k);
    reveal(chain_moves);
    // The level the return closes has no mark: the group's node is in
    // the chain (the level's part follows it), so it is last.
    let a = ch[k];
    lemma_after_node(a, g, 0);
    assert(a.contains(gnode(g)));
    assert(a =~= a.drop_last().push(gnode(g)));
    lemma_after_node(a.drop_last(), g, gnode(g));
    assert(marks_above(stack, r).len() == 0);
    let e = ChoiceC::Rec(c);
    let s = stack.push(e);
    assert(!calls_c(prog, c));
    lemma_lv_stack_push(prog, ch, stack, e);
    // The caller's level: below the call, with the marks it had.
    assert(s.drop_last() =~= stack);
    assert(s.last() == e);
    assert(rec_open(prog, s, 0) == rec_open(prog, stack, 1));
    lemma_rec_open_ret(prog, stack, 0);
    let q = stack.subrange(0, r);
    let r2 = rec_open(prog, q, 0);
    assert(rec_open(prog, s, 0) == r2);
    lemma_rec_open(prog, q, 0);
    assert forall|j: int| r <= j < s.len() implies !(#[trigger] s[j] is Mark) by {
        if j == r {
            assert(s[j] == stack[r]);
        } else if j < stack.len() {
            assert(s[j] == stack[j]);
            lemma_marks_none(stack, r, j);
        } else {
            assert(s[j] == e);
        }
    }
    lemma_marks_prefix(s, r2, r);
    assert(s.subrange(0, r) =~= q);
    if r2 >= 0 {
        assert(s[r2] == q[r2]);
    }
    lemma_lv_same(prog, s, q);
    // The call's mark was pushed where its chain held, and the run goes on
    // after it in a chain that grows from it.
    lemma_lv_stack_at(prog, ch, stack, r);
    assert(snap(stack[r]) == x);
    lemma_chain_moves(prog, ch, x.pc);
    lemma_lv_grow(prog, q, ch[x.pc], ch[x.pc + 1]);
}

/// A called group's end that does not return (VS-recurse): the innermost
/// call is not into its group, and the run goes on past it with the
/// group's node closed.
pub(crate) proof fn lemma_lv_pass<U>(prog: Program<U>, ch: Seq<Seq<int>>, k: int, stack: Seq<ChoiceC>)
    requires
        chain_ok(prog, ch),
        0 <= k < prog.insts@.len(),
        prog.insts@[k] is GroupEnd,
        ret_step(prog, stack, prog.insts@[k]->GroupEnd_group) == Some(None::<(Config, Seq<u32>)>),
        lv_run(prog, ch, k, stack),
    ensures
        lv_run(prog, ch, k + 1, stack),
{
    let g = prog.insts@[k]->GroupEnd_group as int;
    let r = rec_open(prog, stack, 0);
    lemma_rec_open(prog, stack, 0);
    lemma_chain_moves(prog, ch, k);
    reveal(chain_moves);
    let a = ch[k];
    if !a.contains(gnode(g)) {
        lemma_lv_grow(prog, stack, a, ch[k + 1]);
        return;
    }
    let b = a.drop_last();
    assert(a =~= b.push(gnode(g)));
    lemma_opens_push(b, gnode(g));
    if r >= 0 {
        let h = call_group(prog, stack[r]);
        assert(h != g);
        lemma_after_node(b, h, gnode(g));
        let t = after_node(b, h)->Some_0;
        lemma_opens_push(t, gnode(g));
    }
    assert(lv_c(prog, stack, b));
    lemma_lv_grow(prog, stack, b, ch[k + 1]);
}

// ---- The run's invariant over a program (VS-recurse-b, fourth slice) ----

/// Where a move from instruction `k` that keeps the stack's marks and
/// calls may go ([`chain_moves`]'s [`grow`] cases): a jump's target, a
/// branch's, a condition's or a counted group's either way, past a
/// `RepeatOne`'s item, past a one-step lookaround, past an unnamed verb,
/// and the next instruction after any other that is not a group's start
/// or end, a call, a called group's end, `Fail` or `Match`.
pub(crate) open spec fn plain_to<U>(prog: Program<U>, k: int, t: int) -> bool {
    match prog.insts@[k] {
        Inst::Jump(x) => t == x as int,
        Inst::Split { first, second } => t == first as int || t == second as int,
        Inst::Cond { no, .. } => t == k + 1 || t == no as int,
        Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => t == k + 1 || t == exit as int,
        Inst::RepeatOne { .. } => t == k + 2,
        Inst::Fail | Inst::Match | Inst::LookEnd | Inst::AtomicStart | Inst::AtomicEnd | Inst::Recurse { .. }
        | Inst::GroupEnd { .. } => false,
        Inst::LookStart { .. } => look1_at(prog, k) && t == k + 3,
        Inst::Verb { .. } => verb_kind(prog, k) is Some && t == k + 1,
        _ => t == k + 1,
    }
}

/// A [`plain_to`] move is one [`chain_ok`] allows.
pub(crate) proof fn lemma_plain_to<U>(prog: Program<U>, ch: Seq<Seq<int>>, k: int, t: int)
    requires
        chain_ok(prog, ch),
        0 <= k < prog.insts@.len(),
        plain_to(prog, k, t),
    ensures
        0 <= t < ch.len(),
        grow(ch[k], ch[t]),
{
    lemma_chain_moves(prog, ch, k);
    reveal(chain_moves);
}

/// The run's invariant at `pc` over the snapshots `sn` (VS-recurse-b):
/// nothing for a program with no recursion, [`lv_run`] over
/// [`rec_chain`] for any other.
#[verifier::opaque]
pub(crate) open spec fn lv_sn<U>(prog: Program<U>, pc: int, sn: Seq<ChoiceC>) -> bool {
    no_recurse(prog) || lv_run(prog, rec_chain(prog), pc, sn)
}

/// The backtracking invariant over the snapshots `sn` (VS-recurse-b):
/// nothing for a program with no recursion, [`lv_stack`] over
/// [`rec_chain`] for any other.
#[verifier::opaque]
pub(crate) open spec fn lv_st<U>(prog: Program<U>, sn: Seq<ChoiceC>) -> bool {
    no_recurse(prog) || lv_stack(prog, rec_chain(prog), sn)
}

/// The attempt starts at instruction 0 with no choice point, where
/// [`lv_sn`] holds. This and the `lemma_lvs_*` lemmas below take
/// `spec::specified_cm` (VS-mark-b, part 2e): only a program with
/// recursion reads its chain map, and that one is `specified_cv`
/// (`spec::lemma_specified_cm_rec`).
pub(crate) proof fn lemma_lvs_start<U>(prog: Program<U>)
    requires
        specified_cm(prog),
    ensures
        lv_sn(prog, 0, Seq::<ChoiceC>::empty()),
{
    reveal(lv_sn);
    if !no_recurse(prog) {
        lemma_specified_cm_rec(prog);
        lemma_rec_chain(prog);
        lemma_lv_start(prog, rec_chain(prog));
    }
}

/// [`lv_st`] holds with no choice point.
pub(crate) proof fn lemma_lvs_empty<U>(prog: Program<U>)
    ensures
        lv_st(prog, Seq::<ChoiceC>::empty()),
{
    reveal(lv_st);
    lemma_lv_stack_empty(prog, rec_chain(prog));
}

/// [`lv_sn`] at any instruction gives [`lv_st`] of the same snapshots.
pub(crate) proof fn lemma_lvs_stk<U>(prog: Program<U>, pc: int, sn: Seq<ChoiceC>)
    requires
        lv_sn(prog, pc, sn),
    ensures
        lv_st(prog, sn),
{
    reveal(lv_sn);
    reveal(lv_st);
}

/// A [`plain_to`] move keeps [`lv_sn`] over the same snapshots.
pub(crate) proof fn lemma_lvs_go<U>(prog: Program<U>, k: int, t: int, sn: Seq<ChoiceC>)
    requires
        specified_cm(prog),
        0 <= k < prog.insts@.len(),
        plain_to(prog, k, t),
        lv_sn(prog, k, sn),
    ensures
        lv_sn(prog, t, sn),
{
    reveal(lv_sn);
    if !no_recurse(prog) {
        lemma_specified_cm_rec(prog);
        lemma_rec_chain(prog);
        let ch = rec_chain(prog);
        lemma_plain_to(prog, ch, k, t);
        lemma_lv_go(prog, ch, k, t, sn);
    }
}

/// A [`plain_to`] move that pushes a choice point that is neither a mark
/// nor a recursion's, at its own instruction or one a plain move from it
/// goes to, keeps [`lv_sn`].
pub(crate) proof fn lemma_lvs_push<U>(prog: Program<U>, k: int, t: int, sn: Seq<ChoiceC>, e: ChoiceC)
    requires
        specified_cm(prog),
        0 <= k < prog.insts@.len(),
        plain_to(prog, k, t),
        !(e is Mark),
        !(e is Rec),
        snap(e).pc == k || plain_to(prog, k, snap(e).pc),
        lv_sn(prog, k, sn),
    ensures
        lv_sn(prog, t, sn.push(e)),
{
    reveal(lv_sn);
    if !no_recurse(prog) {
        lemma_specified_cm_rec(prog);
        lemma_rec_chain(prog);
        let ch = rec_chain(prog);
        lemma_plain_to(prog, ch, k, t);
        if snap(e).pc != k {
            lemma_plain_to(prog, ch, k, snap(e).pc);
        }
        lemma_lv_push(prog, ch, k, t, sn, e);
    }
}

/// An `AtomicStart`, or the `LookStart` of a [`look_g_at`] lookaround,
/// keeps [`lv_sn`] with its mark pushed, in its body.
pub(crate) proof fn lemma_lvs_open<U>(prog: Program<U>, x: Config, kind: MarkKind, sn: Seq<ChoiceC>)
    requires
        specified_cm(prog),
        0 <= x.pc < prog.insts@.len(),
        prog.insts@[x.pc] is AtomicStart || look_g_at(prog, x.pc),
        lv_sn(prog, x.pc, sn),
    ensures
        lv_sn(prog, x.pc + 1, sn.push(ChoiceC::Mark(x, kind))),
{
    reveal(lv_sn);
    if !no_recurse(prog) {
        lemma_specified_cm_rec(prog);
        lemma_rec_chain(prog);
        lemma_lv_open_step(prog, rec_chain(prog), x, kind, sn);
    }
}

/// Past a [`look_g_at`] lookaround at `o`, over the same snapshots.
pub(crate) proof fn lemma_lvs_past_look<U>(prog: Program<U>, o: int, sn: Seq<ChoiceC>)
    requires
        specified_cm(prog),
        look_g_at(prog, o),
        lv_sn(prog, o, sn),
    ensures
        lv_sn(prog, prog.insts@[o]->end + 1, sn),
{
    reveal(lv_sn);
    if !no_recurse(prog) {
        lemma_specified_cm_rec(prog);
        lemma_rec_chain(prog);
        lemma_lv_past_look(prog, rec_chain(prog), o, sn);
    }
}

/// Backtracking onto the top choice point under [`lv_st`]: [`lv_sn`] at
/// its instruction over the snapshots below it.
pub(crate) proof fn lemma_lvs_pop<U>(prog: Program<U>, sn: Seq<ChoiceC>)
    requires
        lv_st(prog, sn),
        sn.len() > 0,
    ensures
        lv_sn(prog, snap(sn.last()).pc, sn.drop_last()),
{
    reveal(lv_sn);
    reveal(lv_st);
    if !no_recurse(prog) {
        lemma_lv_pop(prog, rec_chain(prog), sn);
    }
}

/// [`lv_st`] holds of a prefix.
pub(crate) proof fn lemma_lvs_prefix<U>(prog: Program<U>, sn: Seq<ChoiceC>, n: int)
    requires
        lv_st(prog, sn),
        0 <= n <= sn.len(),
    ensures
        lv_st(prog, sn.subrange(0, n)),
{
    reveal(lv_st);
    if !no_recurse(prog) {
        lemma_lv_stack_prefix(prog, rec_chain(prog), sn, n);
    }
}

/// [`lv_st`] of the snapshots below the top one.
pub(crate) proof fn lemma_lvs_drop<U>(prog: Program<U>, sn: Seq<ChoiceC>)
    requires
        lv_st(prog, sn),
        sn.len() > 0,
    ensures
        lv_st(prog, sn.drop_last()),
{
    lemma_lvs_prefix(prog, sn, sn.len() - 1);
    assert(sn.subrange(0, sn.len() - 1) =~= sn.drop_last());
}

/// A group's end (VS-recurse-b, [`lemma_lv_close`]): the run goes on past
/// it over the snapshots below the mark [`top_mark`] finds, and in a
/// program with recursion the cut keeps the innermost call.
pub(crate) proof fn lemma_lvs_close<U>(prog: Program<U>, k: int, sn: Seq<ChoiceC>, look: bool)
    requires
        specified_cm(prog),
        0 <= k < prog.insts@.len(),
        lv_sn(prog, k, sn),
        marks_ok(prog, sn),
        !look ==> prog.insts@[k] is AtomicEnd,
        look ==> prog.insts@[k] is LookEnd && 0 <= top_mark(sn, true) < sn.len() && (sn[top_mark(
            sn,
            true,
        )] matches ChoiceC::Mark(y, _) && look_g_at(prog, y.pc) && prog.insts@[y.pc]->end as int == k),
        0 <= top_mark(sn, look) < sn.len(),
    ensures
        lv_sn(prog, k + 1, sn.subrange(0, top_mark(sn, look))),
        !no_recurse(prog) ==> rec_open(prog, sn.subrange(0, top_mark(sn, look)), 0) == rec_open(prog, sn, 0),
{
    reveal(lv_sn);
    if !no_recurse(prog) {
        lemma_specified_cm_rec(prog);
        lemma_rec_chain(prog);
        // VS-scs: a program with recursion is no scan_substring one, so its
        // marks are no restore markers.
        if super::spec_scs::scs_prog(prog) {
            super::spec_scs::lemma_scs_prog(prog);
        }
        super::spec_scs::lemma_marks_ok_no_rs(prog, sn);
        lemma_lv_close(prog, rec_chain(prog), k, sn, look);
    }
}

/// A call (VS-recurse): [`lv_sn`] at its target with its mark pushed.
pub(crate) proof fn lemma_lvs_call<U>(prog: Program<U>, x: Config, sn: Seq<ChoiceC>)
    requires
        specified_cm(prog),
        0 <= x.pc < prog.insts@.len(),
        prog.insts@[x.pc] is Recurse,
        lv_sn(prog, x.pc, sn),
    ensures
        lv_sn(prog, prog.insts@[x.pc]->target as int, sn.push(ChoiceC::Rec(x))),
{
    reveal(lv_sn);
    lemma_rec_no(prog, x.pc);
    lemma_specified_cm_rec(prog);
    lemma_rec_chain(prog);
    lemma_lv_call(prog, rec_chain(prog), x, sn);
}

/// A called group's end that returns (VS-recurse): [`lv_sn`] after the
/// call with the return's mark pushed.
pub(crate) proof fn lemma_lvs_ret<U>(prog: Program<U>, c: Config, sn: Seq<ChoiceC>, x: Config, list: Seq<u32>)
    requires
        specified_cm(prog),
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] is GroupEnd,
        ret_step(prog, sn, prog.insts@[c.pc]->GroupEnd_group) == Some(Some((x, list))),
        lv_sn(prog, c.pc, sn),
    ensures
        lv_sn(prog, x.pc + 1, sn.push(ChoiceC::Rec(c))),
{
    reveal(lv_sn);
    lemma_rec_no(prog, c.pc);
    lemma_specified_cm_rec(prog);
    lemma_rec_chain(prog);
    lemma_lv_ret(prog, rec_chain(prog), c, sn, x, list);
}

/// A called group's end that does not return (VS-recurse): [`lv_sn`]
/// past it over the same snapshots.
pub(crate) proof fn lemma_lvs_pass<U>(prog: Program<U>, k: int, sn: Seq<ChoiceC>)
    requires
        specified_cm(prog),
        0 <= k < prog.insts@.len(),
        prog.insts@[k] is GroupEnd,
        ret_step(prog, sn, prog.insts@[k]->GroupEnd_group) == Some(None::<(Config, Seq<u32>)>),
        lv_sn(prog, k, sn),
    ensures
        lv_sn(prog, k + 1, sn),
{
    reveal(lv_sn);
    lemma_rec_no(prog, k);
    lemma_specified_cm_rec(prog);
    lemma_rec_chain(prog);
    lemma_lv_pass(prog, rec_chain(prog), k, sn);
}

/// A program with a recursion's instruction at `k` is not
/// [`no_recurse`].
pub(crate) proof fn lemma_rec_no<U>(prog: Program<U>, k: int)
    requires
        0 <= k < prog.insts@.len(),
        prog.insts@[k] is Recurse || prog.insts@[k] is GroupEnd,
    ensures
        !no_recurse(prog),
{
    assert(super::spec::recurse_inst(prog.insts@[k]));
}

// ---- `(*ACCEPT)` beside recursion (VS-accept-c, #1769) ----

/// `(*ACCEPT)` inside an open recursion (VS-accept-c): with the stack cut
/// to just above the innermost call's mark `i`, the run goes on at the
/// called group's `GroupEnd` ([`accept_ret`]), in a level with no mark,
/// whose chain has the group's node last ([`acc_ret_ok`]).
pub(crate) proof fn lemma_lv_accept_ret<U>(prog: Program<U>, ch: Seq<Seq<int>>, k: int, stack: Seq<ChoiceC>, i: int)
    requires
        chain_ok(prog, ch),
        lv_run(prog, ch, k, stack),
        rec_open(prog, stack, 0) == i,
        0 <= i < stack.len(),
        accept_ret(prog, snap(stack[i]).pc) >= 0,
    ensures
        lv_run(prog, ch, accept_ret(prog, snap(stack[i]).pc), stack.subrange(0, i + 1)),
{
    lemma_rec_open(prog, stack, 0);
    let x = snap(stack[i]);
    let s = stack.subrange(0, i + 1);
    let g = call_group(prog, stack[i]);
    let e = accept_ret(prog, x.pc);
    lemma_lv_stack_prefix(prog, ch, stack, i + 1);
    assert(calls_c(prog, x));
    lemma_chain_moves(prog, ch, x.pc);
    reveal(chain_moves);
    assert(acc_ret_ok(prog, ch, x.pc, prog.insts@[x.pc]->Recurse_group));
    assert(0 <= e < ch.len() && ch[e].len() > 0 && ch[e].last() == gnode(g));
    // The cut stack's innermost call is the same call, at its top.
    assert(s.drop_last() =~= stack.subrange(0, i));
    assert(s.last() == stack[i]);
    assert(rec_open(prog, s, 0) == i);
    assert(s[i] == stack[i]);
    // Its level has no mark, and the chain's part after the node is empty.
    assert(marks_above(s, i) == Seq::<int>::empty());
    let d = ch[e];
    assert(d =~= d.drop_last().push(gnode(g)));
    lemma_after_node(d.drop_last(), g, gnode(g));
    assert(level_part(prog, s, d) == Some(Seq::<int>::empty()));
    assert(opens(Seq::<int>::empty()) =~= Seq::<int>::empty());
}

/// `(*ACCEPT)` inside a lookaround (VS-accept-c): the cut to the mark `t`
/// of a [`look_g_at`] lookaround above the innermost call is balanced,
/// as a group's end's is ([`lemma_lv_close`]), and the run may go on past
/// the lookaround's `LookEnd` over the stack below the mark, or backtrack
/// onto it.
pub(crate) proof fn lemma_lv_accept_look<U>(prog: Program<U>, ch: Seq<Seq<int>>, stack: Seq<ChoiceC>, t: int)
    requires
        chain_ok(prog, ch),
        lv_stack(prog, ch, stack),
        0 <= t < stack.len(),
        stack[t] matches ChoiceC::Mark(y, _) && look_g_at(prog, y.pc),
        rec_open(prog, stack, 0) < t,
    ensures
        rec_open(prog, stack.subrange(0, t), 0) == rec_open(prog, stack, 0),
        lv_stack(prog, ch, stack.subrange(0, t)),
        lv_run(prog, ch, prog.insts@[snap(stack[t]).pc]->end + 1, stack.subrange(0, t)),
{
    let o = snap(stack[t]).pc;
    // Each return above the mark pairs with a call above it, since none
    // has a mark between it and its call.
    assert forall|j: int|
        t < j < stack.len() && (#[trigger] stack[j] matches ChoiceC::Rec(y) && !calls_c(prog, y)) implies rec_open(
        prog,
        stack.subrange(0, j),
        0,
    ) > t by {
        lemma_lv_stack_at(prog, ch, stack, j);
        let p = stack.subrange(0, j);
        let cj = rec_open(prog, p, 0);
        lemma_rec_open(prog, p, 0);
        if cj <= t {
            assert(p[t] == stack[t]);
            if cj == t {
                assert(p[t] is Rec);
            } else {
                lemma_marks_none(p, cj, t);
            }
        }
    }
    lemma_rec_open_bal(prog, stack, t);
    lemma_lv_stack_at(prog, ch, stack, t);
    lemma_lv_stack_prefix(prog, ch, stack, t);
    lemma_lv_past_look(prog, ch, o, stack.subrange(0, t));
}

/// [`lemma_lv_accept_ret`] over [`lv_sn`].
pub(crate) proof fn lemma_lvs_accept_ret<U>(prog: Program<U>, k: int, sn: Seq<ChoiceC>, i: int)
    requires
        specified_cm(prog),
        lv_sn(prog, k, sn),
        rec_open(prog, sn, 0) == i,
        0 <= i < sn.len(),
        accept_ret(prog, snap(sn[i]).pc) >= 0,
    ensures
        lv_sn(prog, accept_ret(prog, snap(sn[i]).pc), sn.subrange(0, i + 1)),
{
    reveal(lv_sn);
    if !no_recurse(prog) {
        lemma_specified_cm_rec(prog);
        lemma_rec_chain(prog);
        lemma_lv_accept_ret(prog, rec_chain(prog), k, sn, i);
    }
}

/// [`lemma_lv_accept_look`] over [`lv_sn`] and [`lv_st`].
pub(crate) proof fn lemma_lvs_accept_look<U>(prog: Program<U>, k: int, sn: Seq<ChoiceC>, t: int)
    requires
        specified_cm(prog),
        lv_sn(prog, k, sn),
        0 <= t < sn.len(),
        sn[t] matches ChoiceC::Mark(y, _) && look_g_at(prog, y.pc),
        rec_open(prog, sn, 0) < t,
    ensures
        !no_recurse(prog) ==> rec_open(prog, sn.subrange(0, t), 0) == rec_open(prog, sn, 0),
        lv_st(prog, sn.subrange(0, t)),
        lv_sn(prog, prog.insts@[snap(sn[t]).pc]->end + 1, sn.subrange(0, t)),
{
    reveal(lv_sn);
    reveal(lv_st);
    if !no_recurse(prog) {
        lemma_specified_cm_rec(prog);
        lemma_rec_chain(prog);
        lemma_lv_accept_look(prog, rec_chain(prog), sn, t);
    }
}

} // verus!
