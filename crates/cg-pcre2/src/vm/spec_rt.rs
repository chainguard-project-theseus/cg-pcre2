//! A `(*THEN)` scoped by a `ThenBranch` marker beside recursion in the
//! state model (VS-recurse-then, #2420, verus/theorems/VS-recurse-then.md).
//!
//! Native code reads a `(*THEN)`'s boundary statically
//! (`spec::static_boundary`): the topmost choice point at its scope
//! (`spec::top_then`). The VM scans for it (`spec::verb_boundary`),
//! pairing the markers' choice points and stopping at an open call's
//! mark. The two agree over a stack whose open contexts are those the
//! context map gives the verb (`spec::stack_ctx`), which held only
//! without recursion. Here each call opens a level of its own: the
//! level's view of the stack ([`lvl`]) has no recursion's mark, and its
//! open contexts are those the map gives control's instruction
//! ([`stack_ctx_r`], [`run_ctx_r`]). In a program [`rt_ok`] admits (calls
//! made outside every context, into groups outside every context; only
//! instructions that push no mark; each `(*THEN)` scoped, or one
//! `spec::rv_verb` admits) the run keeps it ([`lemma_run_cs_rt`]), and at
//! a scoped `(*THEN)` the scan's boundary is the static one
//! ([`lemma_rt_then`]): the scope's choice point is on the verb's own
//! level, above the last recursion's mark.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::exec::CodeUnit;
#[cfg(verus_keep_ghost)]
use super::prog::{Inst, Program};
#[cfg(verus_keep_ghost)]
use super::spec::*;

verus! {

/// The instructions [`rt_ok`] admits at `k`: control's moves, the
/// assertions, the calls and the called groups' ends, the local and
/// state items, and the unnamed verbs. None pushes a mark.
pub(crate) open spec fn rt_inst<U>(prog: Program<U>, k: int) -> bool {
    match prog.insts@[k] {
        Inst::Jump(_) | Inst::Split { .. } | Inst::Fail | Inst::Match | Inst::Assert(_) | Inst::WordBoundary { .. }
        | Inst::UcpWordBoundary { .. } | Inst::Recurse { .. } | Inst::GroupEnd { .. } => true,
        Inst::Verb { .. } => verb_kind(prog, k) is Some,
        _ => local_item(prog.insts@[k]) || state_inst(prog.insts@[k]),
    }
}

/// A call at `k` is made outside every context, into a group that starts
/// outside every context (`at_ctx` of none at its target).
pub(crate) open spec fn rt_call<U>(prog: Program<U>, ctx: Seq<int>, k: int) -> bool {
    match prog.insts@[k] {
        Inst::Recurse { target, .. } => ctx[k] == -1 && at_ctx(prog, ctx, -1, target as int),
        _ => true,
    }
}

/// A verb at `k` is one `rv_verb` admits, a marker, or a `(*THEN)` with
/// a scope ([`then_scope`] of its context).
pub(crate) open spec fn rt_verb<U>(prog: Program<U>, ctx: Seq<int>, k: int) -> bool {
    verb_kind(prog, k) is Some ==> {
        ||| rv_verb(prog, k)
        ||| verb_kind(prog, k) == Some(VerbKind::Branch)
        ||| verb_kind(prog, k) == Some(VerbKind::GroupEnd)
        ||| verb_kind(prog, k) == Some(VerbKind::Then) && then_scope(prog, ctx, ctx[k]) >= 0
    }
}

/// [`rt_ok`] at `k`.
pub(crate) open spec fn rt_at<U>(prog: Program<U>, ctx: Seq<int>, k: int) -> bool {
    rt_inst(prog, k) && rt_call(prog, ctx, k) && rt_verb(prog, ctx, k)
}

/// A program with recursion whose scoped `(*THEN)`s native code takes
/// (VS-recurse-then): every instruction [`rt_at`].
pub(crate) open spec fn rt_ok<U>(prog: Program<U>, ctx: Seq<int>) -> bool {
    forall|k: int| 0 <= k < prog.insts@.len() ==> #[trigger] rt_at(prog, ctx, k)
}

/// The current call level's view of `stack`: its choice points since the
/// innermost open call, with each returned call's level taken out. A
/// call's mark starts an empty level; a return's mark puts back the
/// caller's level as it was at the call ([`rec_open`]).
pub(crate) open spec fn lvl<U>(prog: Program<U>, stack: Seq<ChoiceC>) -> Seq<ChoiceC>
    decreases stack.len(),
{
    if stack.len() == 0 {
        Seq::empty()
    } else {
        let d = stack.drop_last();
        match stack.last() {
            ChoiceC::Rec(x) => if calls_c(prog, x) {
                Seq::empty()
            } else {
                let i = rec_open(prog, d, 0);
                if 0 <= i < d.len() {
                    lvl(prog, d.subrange(0, i))
                } else {
                    Seq::empty()
                }
            },
            _ => lvl(prog, d).push(stack.last()),
        }
    }
}

/// A choice point an [`rt_ok`] program pushes: no mark, no repeat's.
pub(crate) open spec fn rt_ch(ch: ChoiceC) -> bool {
    !(ch is Mark) && !(ch is Rep)
}

/// [`stack_ctx`] per call level: every choice point was pushed where
/// control may stand over its level's view of the stack below it.
#[verifier::opaque]
pub(crate) open spec fn stack_ctx_r<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>) -> bool {
    &&& marks_ok(prog, stack)
    &&& forall|j: int| 0 <= j < stack.len() ==> rt_ch(#[trigger] stack[j])
    &&& forall|j: int|
        0 <= j < stack.len() ==> pt_ctx(prog, ctx, lvl(prog, stack.subrange(0, j)), snap(#[trigger] stack[j]).pc)
}

/// The run's invariant (VS-recurse-then): [`stack_ctx_r`], and control
/// may stand at `pc` over the level's view.
pub(crate) open spec fn run_ctx_r<U>(prog: Program<U>, ctx: Seq<int>, pc: int, stack: Seq<ChoiceC>) -> bool {
    stack_ctx_r(prog, ctx, stack) && pt_ctx(prog, ctx, lvl(prog, stack), pc)
}

/// A push of a choice point that is no recursion's mark adds it to the
/// level's view.
pub(crate) proof fn lemma_lvl_push<U>(prog: Program<U>, stack: Seq<ChoiceC>, ch: ChoiceC)
    requires
        !(ch is Rec),
    ensures
        lvl(prog, stack.push(ch)) == lvl(prog, stack).push(ch),
{
    assert(stack.push(ch).drop_last() =~= stack);
    assert(stack.push(ch).last() == ch);
}

/// What [`stack_ctx_r`] says of the choice point at `j`.
pub(crate) proof fn lemma_r_at<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>, j: int)
    requires
        stack_ctx_r(prog, ctx, stack),
    ensures
        marks_ok(prog, stack),
        0 <= j < stack.len() ==> rt_ch(stack[j]) && pt_ctx(
            prog,
            ctx,
            lvl(prog, stack.subrange(0, j)),
            snap(stack[j]).pc,
        ),
{
    reveal(stack_ctx_r);
}

/// [`stack_ctx_r`] of the empty stack.
pub(crate) proof fn lemma_r_empty<U>(prog: Program<U>, ctx: Seq<int>)
    ensures
        stack_ctx_r(prog, ctx, Seq::<ChoiceC>::empty()),
{
    reveal(stack_ctx_r);
    lemma_marks_ok(prog, Seq::<ChoiceC>::empty());
}

/// [`stack_ctx_r`] holds of a prefix.
pub(crate) proof fn lemma_r_prefix<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>, n: int)
    requires
        stack_ctx_r(prog, ctx, stack),
        0 <= n <= stack.len(),
    ensures
        stack_ctx_r(prog, ctx, stack.subrange(0, n)),
{
    reveal(stack_ctx_r);
    let p = stack.subrange(0, n);
    lemma_marks_ok(prog, stack);
    assert forall|j: int| 0 <= j < p.len() implies rt_ch(#[trigger] p[j]) by {
        assert(p[j] == stack[j]);
    }
    assert forall|j: int| 0 <= j < p.len() implies pt_ctx(
        prog,
        ctx,
        lvl(prog, p.subrange(0, j)),
        snap(#[trigger] p[j]).pc,
    ) by {
        assert(p.subrange(0, j) =~= stack.subrange(0, j));
        assert(p[j] == stack[j]);
    }
}

/// [`stack_ctx_r`] is kept by a push where control may stand.
pub(crate) proof fn lemma_r_push<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>, ch: ChoiceC)
    requires
        stack_ctx_r(prog, ctx, stack),
        pt_ctx(prog, ctx, lvl(prog, stack), snap(ch).pc),
        mark_ok(prog, ch),
        rt_ch(ch),
    ensures
        stack_ctx_r(prog, ctx, stack.push(ch)),
{
    reveal(stack_ctx_r);
    let s = stack.push(ch);
    lemma_marks_ok(prog, stack);
    assert forall|j: int| 0 <= j < s.len() implies rt_ch(#[trigger] s[j]) by {
        if j < stack.len() {
            assert(s[j] == stack[j]);
        }
    }
    assert forall|j: int| 0 <= j < s.len() implies pt_ctx(
        prog,
        ctx,
        lvl(prog, s.subrange(0, j)),
        snap(#[trigger] s[j]).pc,
    ) by {
        if j < stack.len() {
            assert(s.subrange(0, j) =~= stack.subrange(0, j));
            assert(s[j] == stack[j]);
        } else {
            assert(s.subrange(0, j) =~= stack);
        }
    }
}

/// [`stack_ctx`] of the empty stack.
proof fn lemma_ctx_empty<U>(prog: Program<U>, ctx: Seq<int>)
    ensures
        stack_ctx(prog, ctx, Seq::<ChoiceC>::empty()),
{
    reveal(stack_ctx);
    lemma_marks_ok(prog, Seq::<ChoiceC>::empty());
}

/// The level's view of a stack of [`stack_ctx_r`] is a stack of
/// [`stack_ctx`] with no recursion's mark, mark or repeat's choice point.
pub(crate) proof fn lemma_lvl_ctx<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>)
    requires
        stack_ctx_r(prog, ctx, stack),
    ensures
        stack_ctx(prog, ctx, lvl(prog, stack)),
        no_rec_stack(lvl(prog, stack)),
        forall|i: int| 0 <= i < lvl(prog, stack).len() ==> rt_ch(#[trigger] lvl(prog, stack)[i]),
    decreases stack.len(),
{
    let l = lvl(prog, stack);
    if stack.len() == 0 {
        lemma_ctx_empty(prog, ctx);
    } else {
        let n = stack.len() - 1;
        let d = stack.drop_last();
        assert(d =~= stack.subrange(0, n));
        assert(stack.last() == stack[n]);
        lemma_r_at(prog, ctx, stack, n);
        match stack.last() {
            ChoiceC::Rec(x) => {
                if calls_c(prog, x) {
                    lemma_ctx_empty(prog, ctx);
                } else {
                    let i = rec_open(prog, d, 0);
                    if 0 <= i < d.len() {
                        lemma_r_prefix(prog, ctx, stack, i);
                        assert(d.subrange(0, i) =~= stack.subrange(0, i));
                        lemma_lvl_ctx(prog, ctx, stack.subrange(0, i));
                    } else {
                        lemma_ctx_empty(prog, ctx);
                    }
                }
            },
            _ => {
                let ch = stack.last();
                lemma_r_prefix(prog, ctx, stack, n);
                lemma_lvl_ctx(prog, ctx, d);
                let ld = lvl(prog, d);
                assert(l == ld.push(ch));
                lemma_marks_ok(prog, stack);
                assert(super::spec_napl::mark_gc(prog, ch));
                lemma_stack_ctx_push(prog, ctx, ld, ch);
                assert forall|i: int| 0 <= i < l.len() implies !(#[trigger] l[i] is Rec) by {
                    if i < ld.len() {
                        assert(l[i] == ld[i]);
                    }
                }
                assert forall|i: int| 0 <= i < l.len() implies rt_ch(#[trigger] l[i]) by {
                    if i < ld.len() {
                        assert(l[i] == ld[i]);
                    }
                }
            },
        }
    }
}

/// The number of choice points above the topmost recursion's mark.
pub(crate) open spec fn top_free(stack: Seq<ChoiceC>) -> nat
    decreases stack.len(),
{
    if stack.len() == 0 {
        0
    } else if stack.last() is Rec {
        0
    } else {
        top_free(stack.drop_last()) + 1
    }
}

/// `a` and `b` share their top `q` choice points.
pub(crate) open spec fn same_top(a: Seq<ChoiceC>, b: Seq<ChoiceC>, q: int) -> bool {
    &&& 0 <= q <= a.len()
    &&& q <= b.len()
    &&& forall|j: int| a.len() - q <= j < a.len() ==> #[trigger] a[j] == b[j - a.len() + b.len()]
}

/// The level's view is the view below the topmost recursion's mark with
/// the choice points above it pushed.
pub(crate) proof fn lemma_split<U>(prog: Program<U>, stack: Seq<ChoiceC>)
    ensures
        ({
            let q = top_free(stack) as int;
            let m = stack.len() - q;
            let l = lvl(prog, stack);
            let p = lvl(prog, stack.subrange(0, m));
            &&& 0 <= q <= stack.len()
            &&& l.len() == p.len() + q
            &&& l.subrange(0, p.len() as int) == p
            &&& same_top(l, stack, q)
            &&& m > 0 ==> stack[m - 1] is Rec
        }),
    decreases stack.len(),
{
    let q = top_free(stack) as int;
    let m = stack.len() - q;
    let l = lvl(prog, stack);
    if stack.len() == 0 || stack.last() is Rec {
        assert(stack.subrange(0, m) =~= stack);
        assert(l.subrange(0, l.len() as int) =~= l);
        if stack.len() > 0 {
            assert(stack.last() == stack[m - 1]);
        }
    } else {
        let d = stack.drop_last();
        lemma_split(prog, d);
        assert(top_free(d) as int == q - 1);
        assert(d.subrange(0, m) =~= stack.subrange(0, m));
        let ld = lvl(prog, d);
        let p = lvl(prog, stack.subrange(0, m));
        assert(l == ld.push(stack.last()));
        assert(l.subrange(0, p.len() as int) =~= ld.subrange(0, p.len() as int));
        assert forall|j: int| l.len() - q <= j < l.len() implies #[trigger] l[j] == stack[j - l.len() + stack.len()] by {
            if j < l.len() - 1 {
                assert(l[j] == ld[j]);
                assert(ld[j] == d[j - ld.len() + d.len()]);
            } else {
                assert(stack.last() == stack[stack.len() - 1]);
            }
        }
        if m > 0 {
            assert(stack[m - 1] == d[m - 1]);
        }
    }
}

/// A choice point at `s` at `u` lies at or below the topmost one.
pub(crate) proof fn lemma_top_then_ge(stack: Seq<ChoiceC>, s: int, u: int)
    requires
        0 <= u < stack.len(),
        then_at(stack[u], s),
    ensures
        u <= top_then(stack, s) < stack.len(),
    decreases stack.len(),
{
    if !then_at(stack.last(), s) {
        if u == stack.len() - 1 {
            assert(stack.last() == stack[u]);
        }
        assert(stack.drop_last()[u] == stack[u]);
        lemma_top_then_ge(stack.drop_last(), s, u);
    }
}

/// [`top_then`] is -1 or an index of the stack.
pub(crate) proof fn lemma_top_then_range(stack: Seq<ChoiceC>, s: int)
    ensures
        -1 <= top_then(stack, s) < stack.len(),
    decreases stack.len(),
{
    if stack.len() > 0 {
        lemma_top_then_range(stack.drop_last(), s);
    }
}

/// [`top_then`] found among the top `q` choice points is found alike in
/// a stack that shares them.
pub(crate) proof fn lemma_tt_suffix(a: Seq<ChoiceC>, b: Seq<ChoiceC>, q: int, s: int)
    requires
        same_top(a, b, q),
        top_then(a, s) >= a.len() - q,
    ensures
        top_then(b, s) == top_then(a, s) - a.len() + b.len(),
    decreases q,
{
    lemma_top_then_range(a, s);
    if q > 0 {
        let da = a.drop_last();
        let db = b.drop_last();
        assert(a[a.len() - 1] == b[b.len() - 1]);
        assert(a.last() == a[a.len() - 1]);
        assert(b.last() == b[b.len() - 1]);
        if !then_at(a.last(), s) {
            assert forall|j: int| da.len() - (q - 1) <= j < da.len() implies #[trigger] da[j] == db[j - da.len()
                + db.len()] by {
                assert(da[j] == a[j]);
                assert(a[j] == b[j - a.len() + b.len()]);
            }
            lemma_tt_suffix(da, db, q - 1, s);
        }
    }
}

/// [`verb_boundary`] found among the top `q` choice points, none a
/// recursion's mark, is found alike in a stack that shares them.
pub(crate) proof fn lemma_vb_suffix<U>(
    prog: Program<U>,
    a: Seq<ChoiceC>,
    b: Seq<ChoiceC>,
    q: int,
    then: bool,
    pc: int,
    ends: nat,
)
    requires
        same_top(a, b, q),
        forall|j: int| a.len() - q <= j < a.len() ==> !(#[trigger] a[j] is Rec),
        verb_boundary(prog, a, then, pc, ends) >= a.len() - q,
    ensures
        verb_boundary(prog, b, then, pc, ends) == verb_boundary(prog, a, then, pc, ends) - a.len() + b.len(),
    decreases q,
{
    lemma_verb_boundary(prog, a, then, pc, ends);
    if q > 0 {
        let da = a.drop_last();
        let db = b.drop_last();
        assert(a[a.len() - 1] == b[b.len() - 1]);
        assert(a.last() == a[a.len() - 1]);
        assert(b.last() == b[b.len() - 1]);
        assert(!(a[a.len() - 1] is Rec));
        assert forall|j: int| da.len() - (q - 1) <= j < da.len() implies #[trigger] da[j] == db[j - da.len()
            + db.len()] by {
            assert(da[j] == a[j]);
            assert(a[j] == b[j - a.len() + b.len()]);
        }
        assert forall|j: int| da.len() - (q - 1) <= j < da.len() implies !(#[trigger] da[j] is Rec) by {
            assert(da[j] == a[j]);
        }
        match a.last() {
            ChoiceC::Mark(y, k) => {
                if !(k is Look && (then || mark_neg(prog, y, k) || mark_cond(prog, y, k)) && look_encl(prog, y.pc, pc)) {
                    lemma_vb_suffix(prog, da, db, q - 1, then, pc, ends);
                }
            },
            ChoiceC::Verb(y) => {
                if then {
                    if verb_kind(prog, y.pc) == Some(VerbKind::GroupEnd) {
                        lemma_vb_suffix(prog, da, db, q - 1, then, pc, ends + 1);
                    } else if verb_kind(prog, y.pc) == Some(VerbKind::Branch) {
                        if ends > 0 {
                            lemma_vb_suffix(prog, da, db, q - 1, then, pc, (ends - 1) as nat);
                        }
                    } else {
                        lemma_vb_suffix(prog, da, db, q - 1, then, pc, ends);
                    }
                } else {
                    lemma_vb_suffix(prog, da, db, q - 1, then, pc, ends);
                }
            },
            ChoiceC::Rec(_) => {},
            _ => {
                lemma_vb_suffix(prog, da, db, q - 1, then, pc, ends);
            },
        }
    }
}

/// Below the topmost recursion's mark the level has no open context: the
/// view is empty after a call's mark, and after a return's it is the
/// caller's at its call, made outside every context ([`rt_call`]).
pub(crate) proof fn lemma_base_empty<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>)
    requires
        ctx_ok(prog, ctx),
        rt_ok(prog, ctx),
        stack_ctx_r(prog, ctx, stack),
    ensures
        open_idx(prog, lvl(prog, stack.subrange(0, stack.len() - top_free(stack)))).len() == 0,
{
    lemma_split(prog, stack);
    let m = stack.len() - top_free(stack);
    let p = stack.subrange(0, m);
    if m > 0 {
        assert(p.last() == stack[m - 1]);
        if let ChoiceC::Rec(x) = p.last() {
            if !calls_c(prog, x) {
                let d = p.drop_last();
                let i = rec_open(prog, d, 0);
                if 0 <= i < d.len() {
                    lemma_rec_open(prog, d, 0);
                    assert(d[i] == stack[i]);
                    let y = snap(d[i]);
                    assert(calls_c(prog, y));
                    lemma_r_at(prog, ctx, stack, i);
                    assert(d.subrange(0, i) =~= stack.subrange(0, i));
                    let sub = stack.subrange(0, i);
                    let l = lvl(prog, sub);
                    assert(lvl(prog, p) == l);
                    assert(rt_at(prog, ctx, y.pc));
                    assert(ctx[y.pc] == -1);
                    reveal_with_fuel(at_ctx, 1);
                    assert(open_top(prog, l) == -1);
                    lemma_r_prefix(prog, ctx, stack, i);
                    lemma_lvl_ctx(prog, ctx, sub);
                    let r = open_idx(prog, l);
                    if r.len() > 0 {
                        lemma_open_basic(prog, l);
                        assert(r.last() == r[r.len() - 1]);
                        assert(open_entry(prog, l[r.last()]));
                        assert(rt_ch(l[r.last()]));
                        assert(false);
                    }
                }
            }
        }
    } else {
        assert(p =~= Seq::<ChoiceC>::empty());
    }
}

/// The boundary of a scoped `(*THEN)` ([`rt_verb`]) where control may
/// stand over a stack of [`stack_ctx_r`] is its static one: the scope's
/// choice point is open on the verb's level, so above the topmost
/// recursion's mark, where the scan and the level's view see the same
/// choice points ([`lemma_then_boundary_ctx`] over the view).
pub(crate) proof fn lemma_rt_then<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>, pc: int)
    requires
        ctx_ok(prog, ctx),
        rt_ok(prog, ctx),
        stack_ctx_r(prog, ctx, stack),
        pt_ctx(prog, ctx, lvl(prog, stack), pc),
        verb_kind(prog, pc) == Some(VerbKind::Then),
        then_scope(prog, ctx, ctx[pc]) >= 0,
    ensures
        verb_boundary(prog, stack, true, pc, 0) == top_then(stack, then_scope(prog, ctx, ctx[pc])),
        static_boundary(prog, ctx, stack, VerbKind::Then, pc) == verb_boundary(prog, stack, true, pc, 0),
{
    let l = lvl(prog, stack);
    let s = then_scope(prog, ctx, ctx[pc]);
    lemma_lvl_ctx(prog, ctx, stack);
    lemma_then_boundary_ctx(prog, ctx, l, pc);
    assert(verb_boundary(prog, l, true, pc, 0) == top_then(l, s));
    reveal_with_fuel(at_ctx, 1);
    let o = ctx[pc];
    assert(open_top(prog, l) == o);
    assert(0 <= o < prog.insts@.len());
    assert(rt_at(prog, ctx, o));
    assert(!(prog.insts@[o] is AtomicStart));
    assert(s == o);
    let r = open_idx(prog, l);
    assert(r.len() > 0);
    lemma_open_basic(prog, l);
    let u = r[r.len() - 1];
    assert(r.last() == u);
    assert(open_entry(prog, l[u]));
    assert(rt_ch(l[u]));
    assert(then_at(l[u], s));
    lemma_top_then_ge(l, s, u);
    lemma_split(prog, stack);
    lemma_base_empty(prog, ctx, stack);
    let q = top_free(stack) as int;
    let m = stack.len() - q;
    let p = lvl(prog, stack.subrange(0, m));
    if u < p.len() {
        lemma_open_prefix(prog, l, r.len() - 1, p.len() as int);
        assert(l.subrange(0, p.len() as int) == p);
        assert(false);
    }
    assert forall|j: int| l.len() - q <= j < l.len() implies !(#[trigger] l[j] is Rec) by {}
    lemma_vb_suffix(prog, l, stack, q, true, pc, 0);
    lemma_tt_suffix(l, stack, q, s);
}

/// From the attempt's start, the run with static boundaries is the run
/// with verbs ([`vm_run_cv`]) in a program [`rt_ok`] admits.
pub(crate) proof fn lemma_run_cs_rt_start<U: CodeUnit>(prog: Program<U>, ctx: Seq<int>, v: AttemptView<U>, c: Config, fuel: nat)
    requires
        ctx_ok(prog, ctx),
        rt_ok(prog, ctx),
        c.pc == 0,
    ensures
        vm_run_cs(prog, ctx, v, c, Seq::empty(), fuel) == vm_run_cv(prog, v, c, Seq::empty(), fuel),
{
    reveal_with_fuel(vm_run_cs, 1);
    reveal_with_fuel(vm_run_cv, 1);
    if prog.insts@.len() > 0 {
        let e = Seq::<ChoiceC>::empty();
        lemma_r_empty(prog, ctx);
        assert(lvl(prog, e) == e);
        assert(open_idx(prog, e).len() == 0);
        assert(pt_ctx(prog, ctx, e, 0));
        lemma_run_cs_rt(prog, ctx, v, c, e, fuel);
    }
}

/// [`vm_run_cs`] is [`vm_run_cv`] from a state of [`run_ctx_r`] in a
/// program [`rt_ok`] admits.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_cs_rt<U: CodeUnit>(prog: Program<U>, ctx: Seq<int>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        ctx_ok(prog, ctx),
        rt_ok(prog, ctx),
        run_ctx_r(prog, ctx, c.pc, stack),
    ensures
        vm_run_cs(prog, ctx, v, c, stack, fuel) == vm_run_cv(prog, v, c, stack, fuel),
    decreases fuel, 0nat, 1nat,
{
    reveal_with_fuel(vm_run_cs, 1);
    reveal_with_fuel(vm_run_cv, 1);
    if fuel > 0 && 0 <= c.pc < prog.insts@.len() {
        let f = (fuel - 1) as nat;
        let inst = prog.insts@[c.pc];
        let pos = c.pos;
        let l = lvl(prog, stack);
        assert(rt_at(prog, ctx, c.pc));
        lemma_ctx_moves(prog, ctx, c.pc);
        reveal(ctx_moves);
        match inst {
            Inst::Jump(t) => {
                lemma_ctx_go(prog, ctx, l, c.pc, t as int);
                lemma_run_cs_rt(prog, ctx, v, moved(c, t as int, pos), stack, f);
            },
            Inst::Split { first, second } => {
                let ch = ChoiceC::At(moved(c, second as int, pos));
                lemma_ctx_go(prog, ctx, l, c.pc, second as int);
                lemma_ctx_go(prog, ctx, l, c.pc, first as int);
                lemma_r_push(prog, ctx, stack, ch);
                lemma_lvl_push(prog, stack, ch);
                lemma_open_push_plain(prog, ctx, l, ch);
                lemma_run_cs_rt(prog, ctx, v, moved(c, first as int, pos), stack.push(ch), f);
            },
            Inst::Fail | Inst::Match => {
                lemma_back_cs_rt(prog, ctx, v, stack, f);
            },
            Inst::Assert(_) | Inst::WordBoundary { .. } | Inst::UcpWordBoundary { .. } => {
                lemma_ctx_go(prog, ctx, l, c.pc, c.pc + 1);
                lemma_run_cs_rt(prog, ctx, v, moved(c, c.pc + 1, pos), stack, f);
                lemma_back_cs_rt(prog, ctx, v, stack, f);
            },
            Inst::Recurse { group, target, .. } => {
                if fuel >= call_cost(c, group) {
                    let ch = ChoiceC::Rec(c);
                    let st = stack.push(ch);
                    lemma_r_push(prog, ctx, stack, ch);
                    assert(st.drop_last() =~= stack);
                    assert(st.last() == ch);
                    assert(lvl(prog, st) == Seq::<ChoiceC>::empty());
                    assert(open_idx(prog, Seq::<ChoiceC>::empty()).len() == 0);
                    lemma_run_cs_rt(prog, ctx, v, moved(c, target as int, pos), st, (fuel - call_cost(c, group)) as nat);
                }
            },
            Inst::GroupEnd { group } => {
                match ret_step(prog, stack, group) {
                    Some(Some((x, list))) => {
                        if fuel >= ret_cost(c, list) {
                            let ch = ChoiceC::Rec(c);
                            let st = stack.push(ch);
                            lemma_r_push(prog, ctx, stack, ch);
                            let i = rec_open(prog, stack, 0);
                            assert(st.drop_last() =~= stack);
                            assert(st.last() == ch);
                            assert(!calls_c(prog, c));
                            assert(lvl(prog, st) == lvl(prog, stack.subrange(0, i)));
                            lemma_r_at(prog, ctx, stack, i);
                            assert(snap(stack[i]) == x);
                            lemma_ctx_moves(prog, ctx, x.pc);
                            lemma_ctx_go(prog, ctx, lvl(prog, stack.subrange(0, i)), x.pc, x.pc + 1);
                            lemma_run_cs_rt(prog, ctx, v, ret_config(x, c, list), st, (fuel - ret_cost(c, list)) as nat);
                        }
                    },
                    Some(None) => {
                        lemma_ctx_go(prog, ctx, l, c.pc, c.pc + 1);
                        lemma_run_cs_rt(prog, ctx, v, moved(c, c.pc + 1, pos), stack, f);
                    },
                    None => {},
                }
            },
            _ => {
                if local_item(inst) {
                    lemma_ctx_go(prog, ctx, l, c.pc, c.pc + 1);
                    lemma_back_cs_rt(prog, ctx, v, stack, f);
                    if let Some(e) = local_item_spec(prog, v.s, pos, inst) {
                        lemma_run_cs_rt(prog, ctx, v, moved(c, c.pc + 1, e), stack, f);
                    }
                } else if state_inst(inst) {
                    if let Some(x) = state_step(inst, c) {
                        assert(x.pc == c.pc + 1);
                        lemma_ctx_go(prog, ctx, l, c.pc, c.pc + 1);
                        lemma_run_cs_rt(prog, ctx, v, x, stack, f);
                    }
                } else {
                    assert(inst is Verb);
                    assert(!look1_at(prog, c.pc));
                    lemma_run_rt_verb(prog, ctx, v, c, stack, fuel);
                }
            },
        }
    }
}

/// [`lemma_run_cs_rt`] at a verb: its choice point pushed, on past it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_rt_verb<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        ctx_ok(prog, ctx),
        rt_ok(prog, ctx),
        run_ctx_r(prog, ctx, c.pc, stack),
        fuel > 0,
        verb_kind(prog, c.pc) is Some,
    ensures
        vm_run_cs(prog, ctx, v, c, stack, fuel) == vm_run_cv(prog, v, c, stack, fuel),
    decreases fuel, 0nat, 0nat,
{
    reveal_with_fuel(vm_run_cs, 1);
    reveal_with_fuel(vm_run_cv, 1);
    let f = (fuel - 1) as nat;
    let ch = ChoiceC::Verb(c);
    let n = moved(c, c.pc + 1, c.pos);
    let st = stack.push(ch);
    let l = lvl(prog, stack);
    lemma_ctx_moves(prog, ctx, c.pc);
    reveal(ctx_moves);
    assert(prog.insts@[c.pc] is Verb);
    lemma_verb_kind_m(prog, c.pc);
    lemma_verb_ok_m(prog, c.pc);
    assert(mark_ok(prog, ch));
    lemma_r_push(prog, ctx, stack, ch);
    lemma_lvl_push(prog, stack, ch);
    if verb_kind(prog, c.pc) == Some(VerbKind::GroupEnd) {
        lemma_open_push_end(prog, ctx, l, c);
    } else if verb_kind(prog, c.pc) == Some(VerbKind::Branch) {
        lemma_open_push_opener(prog, ctx, l, ch);
    } else {
        lemma_ctx_go(prog, ctx, l, c.pc, c.pc + 1);
        lemma_open_push_plain(prog, ctx, l, ch);
    }
    lemma_run_cs_rt(prog, ctx, v, n, st, f);
}

/// [`lemma_run_cs_rt`] for backtracking, over a stack of
/// [`stack_ctx_r`].
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_back_cs_rt<U: CodeUnit>(prog: Program<U>, ctx: Seq<int>, v: AttemptView<U>, stack: Seq<ChoiceC>, fuel: nat)
    requires
        ctx_ok(prog, ctx),
        rt_ok(prog, ctx),
        stack_ctx_r(prog, ctx, stack),
    ensures
        vm_back_cs(prog, ctx, v, stack, fuel) == vm_back_cv(prog, v, stack, fuel),
    decreases fuel, 1nat, 0nat,
{
    reveal_with_fuel(vm_back_cs, 1);
    reveal_with_fuel(vm_back_cv, 1);
    if stack.len() > 0 {
        let n = stack.len() - 1;
        let d = stack.drop_last();
        assert(d =~= stack.subrange(0, n));
        assert(stack.last() == stack[n]);
        lemma_r_at(prog, ctx, stack, n);
        lemma_r_prefix(prog, ctx, stack, n);
        match stack.last() {
            ChoiceC::At(x) => {
                lemma_run_cs_rt(prog, ctx, v, x, d, fuel);
            },
            ChoiceC::Verb(x) => {
                if fuel > 0 && verb_kind(prog, x.pc) is Some {
                    let k = verb_kind(prog, x.pc)->0;
                    if k is Branch || k is GroupEnd {
                        lemma_back_cs_rt(prog, ctx, v, d, (fuel - 1) as nat);
                    } else {
                        assert(rt_at(prog, ctx, x.pc));
                        if rv_verb(prog, x.pc) {
                            lemma_rv_boundary(prog, ctx, d, k, x.pc);
                        } else {
                            lemma_rt_then(prog, ctx, d, x.pc);
                        }
                        lemma_verb_boundary(prog, d, k is Then, x.pc, 0);
                        let b = static_boundary(prog, ctx, d, k, x.pc);
                        if b >= 0 {
                            lemma_r_prefix(prog, ctx, stack, b + 1);
                            lemma_back_cs_rt(prog, ctx, v, stack.subrange(0, b + 1), (fuel - 1) as nat);
                        }
                    }
                }
            },
            ChoiceC::Rec(_) => {
                if fuel > 0 {
                    lemma_back_cs_rt(prog, ctx, v, d, (fuel - 1) as nat);
                }
            },
            _ => {},
        }
    }
}

} // verus!
