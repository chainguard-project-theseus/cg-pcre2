//! The verbs' boundaries for the native code (BT-verbs, #1396, docs/jit.md
//! section 3.5): the boundary a cutting verb's resume template scans for
//! is one instruction's site, fixed at build (VS-verbs-b's
//! `spec::static_boundary`).
//!
//! - `(*COMMIT)`, `(*PRUNE)` and `(*SKIP)`: the innermost negative
//!   lookaround around the verb that the state model runs as a group, or
//!   assertion condition of either sign around it (BT-look-cond-v)
//!   ([`verb_scope_x`], `spec::verb_scope`).
//! - `(*THEN)`: the innermost open context that is not an atomic group
//!   ([`then_scope_x`], `spec::then_scope`) over a context map. The map is
//!   built here ([`ctx_map`]), whose proof gives `spec::ctx_ok` of the map
//!   the layout keeps, so `spec::lemma_run_cs_start` applies to it. The
//!   verified checker [`ctx_check`] runs only in tests, as an oracle.

// Casts between `usize` and `i64` of instruction indices, below 0x1000;
// `match` over `Option::unwrap_or_default`, which vstd does not specify.
#![allow(
    clippy::cast_possible_wrap,
    clippy::cast_sign_loss,
    clippy::cast_possible_truncation,
    clippy::manual_unwrap_or_default
)]
use vstd::prelude::*;

use super::btenc::{look_g_x, look1_x};
use crate::vm::prog::{Inst, Program, Verb};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::mark_name;
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    VerbKind, at_ctx, ctx_at, ctx_bodies, ctx_moves, ctx_ok, ctx_opener, in_look_g,
    lemma_scope_from, look_encl, look_g_at, look_gc_at, look_stops_c, look1_at, scope_from,
    then_scope, verb_kind, verb_kind_m, verb_scope,
};
#[cfg(verus_keep_ghost)]
use crate::vm::spec_csm::ctx_marks;

verus! {


/// The most instructions a program with a verb may have for native code:
/// the check of its context map is quadratic.
pub(crate) const MAX_VERB_INSTS: usize = 1024;

/// A verb kind's code: 0 for none, then `(*COMMIT)`, `(*PRUNE)`,
/// `(*SKIP)`, `(*THEN)`, `ThenBranch` and `ThenGroupEnd`, and (VS-mark-b)
/// 7 for `(*MARK:NAME)`, which `spec::verb_kind` never gives, so native
/// code never sees it.
pub(crate) open spec fn vk_code(k: Option<VerbKind>) -> u8 {
    match k {
        None => 0,
        Some(VerbKind::Commit) => 1,
        Some(VerbKind::Prune) => 2,
        Some(VerbKind::Skip) => 3,
        Some(VerbKind::Then) => 4,
        Some(VerbKind::Branch) => 5,
        Some(VerbKind::GroupEnd) => 6,
        Some(VerbKind::Mark) => 7,
    }
}
/// [`vk_code`] of `spec::verb_kind` at `pc`.
pub(crate) fn verb_kind_x<U>(p: &Program<U>, pc: usize) -> (r: u8)
    ensures
        r == vk_code(verb_kind(*p, pc as int)),
        (r == 0) == (verb_kind(*p, pc as int) is None),
        (r == 4) == (verb_kind(*p, pc as int) == Some(VerbKind::Then)),
        (r == 5) == (verb_kind(*p, pc as int) == Some(VerbKind::Branch)),
        (r == 6) == (verb_kind(*p, pc as int) == Some(VerbKind::GroupEnd)),
        (r == 1 || r == 2 || r == 3) == (verb_kind(*p, pc as int) == Some(VerbKind::Commit) || verb_kind(*p, pc as int)
            == Some(VerbKind::Prune) || verb_kind(*p, pc as int) == Some(VerbKind::Skip)),
{
    proof {
        lemma_vk_code(verb_kind(*p, pc as int));
    }
    if pc >= p.insts.len() {
        return 0;
    }
    match p.insts[pc] {
        Inst::Verb { verb, name } => if name.is_some() {
            0
        } else {
            match verb {
                Verb::Commit => 1,
                Verb::Prune => 2,
                Verb::Skip => 3,
                Verb::Then => 4,
                Verb::ThenBranch => 5,
                Verb::ThenGroupEnd => 6,
                _ => 0,
            }
        },
        _ => 0,
    }
}

/// [`vk_code`] of `spec::verb_kind_m` at `pc` (BT-mark part 3): as
/// [`verb_kind_x`], but 7 for `(*MARK:NAME)` and the unnamed kind's code
/// for a named `(*COMMIT)`, `(*PRUNE)` or `(*THEN)`.
pub(crate) fn verb_kind_mx<U>(p: &Program<U>, pc: usize) -> (r: u8)
    ensures
        r == vk_code(verb_kind_m(*p, pc as int)),
        (r == 0) == (verb_kind_m(*p, pc as int) is None),
        (r == 4) == (verb_kind_m(*p, pc as int) == Some(VerbKind::Then)),
        (r == 5) == (verb_kind_m(*p, pc as int) == Some(VerbKind::Branch)),
        (r == 6) == (verb_kind_m(*p, pc as int) == Some(VerbKind::GroupEnd)),
        (r == 7) == (verb_kind_m(*p, pc as int) == Some(VerbKind::Mark)),
        (r == 1 || r == 2 || r == 3) == (verb_kind_m(*p, pc as int) == Some(VerbKind::Commit) || verb_kind_m(
            *p,
            pc as int,
        ) == Some(VerbKind::Prune) || verb_kind_m(*p, pc as int) == Some(VerbKind::Skip)),
{
    proof {
        lemma_vk_code(verb_kind_m(*p, pc as int));
    }
    if pc >= p.insts.len() {
        return 0;
    }
    match p.insts[pc] {
        Inst::Verb { verb, name } => if name.is_some() {
            match verb {
                Verb::Mark => 7,
                Verb::Commit => 1,
                Verb::Prune => 2,
                Verb::Then => 4,
                _ => 0,
            }
        } else {
            match verb {
                Verb::Commit => 1,
                Verb::Prune => 2,
                Verb::Skip => 3,
                Verb::Then => 4,
                Verb::ThenBranch => 5,
                Verb::ThenGroupEnd => 6,
                _ => 0,
            }
        },
        _ => 0,
    }
}

/// `spec::mark_name` at `pc` is some name (BT-mark): a mark-setting verb,
/// `(*MARK:NAME)` or a named `(*COMMIT)`, `(*PRUNE)` or `(*THEN)`.
pub(crate) fn mark_name_x<U>(p: &Program<U>, pc: usize) -> (r: bool)
    ensures
        r == (mark_name(*p, pc as int) is Some),
{
    if pc >= p.insts.len() {
        return false;
    }
    match p.insts[pc] {
        Inst::Verb { verb, name } => name.is_some() && matches!(verb, Verb::Mark | Verb::Commit | Verb::Prune | Verb::Then),
        _ => false,
    }
}

/// Each code names one kind.
pub(crate) proof fn lemma_vk_code(k: Option<VerbKind>)
    ensures
        (#[trigger] vk_code(k) == 0) == (k is None),
        (vk_code(k) == 1) == (k == Some(VerbKind::Commit)),
        (vk_code(k) == 2) == (k == Some(VerbKind::Prune)),
        (vk_code(k) == 3) == (k == Some(VerbKind::Skip)),
        (vk_code(k) == 4) == (k == Some(VerbKind::Then)),
        (vk_code(k) == 5) == (k == Some(VerbKind::Branch)),
        (vk_code(k) == 6) == (k == Some(VerbKind::GroupEnd)),
        (vk_code(k) == 7) == (k == Some(VerbKind::Mark)),
        k != Some(VerbKind::Mark) ==> vk_code(k) <= 6,
        vk_code(k) <= 7,
{
    match k {
        None => {},
        Some(v) => match v {
            VerbKind::Commit => {},
            VerbKind::Prune => {},
            VerbKind::Skip => {},
            VerbKind::Then => {},
            VerbKind::Branch => {},
            VerbKind::GroupEnd => {},
            VerbKind::Mark => {},
        },
    }
}

/// The map as the spec sees it.
pub(crate) open spec fn ctx_view(c: Seq<i64>) -> Seq<int> {
    c.map_values(|x: i64| x as int)
}

/// `spec::ctx_opener` at `o`.
fn opener_x<U>(p: &Program<U>, o: i64) -> (r: bool)
    requires
        p.insts@.len() < 0x1000,
    ensures
        r == ctx_opener(*p, o as int),
{
    if o < 0 || o >= p.insts.len() as i64 {
        return false;
    }
    let u = o as usize;
    look_gc_x(p, u) || matches!(p.insts[u], Inst::AtomicStart) || verb_kind_x(p, u) == 5
}

/// `spec::look_gc_at` at `k`: a lookaround the state model runs as a
/// group or an assertion condition (BT-look-cond-v).
fn look_gc_x<U>(p: &Program<U>, k: usize) -> (r: bool)
    ensures
        r == look_gc_at(*p, k as int),
{
    look_g_x(p, k) || super::btenc::look_c_x(p, k)
}

/// `spec::in_look_g` of `s` and `k`.
fn in_look_x<U>(p: &Program<U>, s: i64, k: i64) -> (r: bool)
    requires
        p.insts@.len() < 0x1000,
    ensures
        r == in_look_g(*p, s as int, k as int),
{
    reveal(in_look_g);
    if s < 0 || s >= p.insts.len() as i64 || !look_gc_x(p, s as usize) {
        return false;
    }
    match p.insts[s as usize] {
        Inst::LookStart { end, .. } => s < k && k <= end as i64,
        _ => false,
    }
}
/// `spec::at_ctx` holds when this answers true: past each group end, the
/// context outside its alternative's `ThenBranch`, then the map's.
pub(crate) fn at_ctx_x<U>(p: &Program<U>, ctx: &Vec<i64>, o0: i64, pc0: i64) -> (r: bool)
    requires
        ctx@.len() == p.insts@.len(),
        p.insts@.len() < 0x1000,
    ensures
        r ==> at_ctx(*p, ctx_view(ctx@), o0 as int, pc0 as int),
{
    let n = p.insts.len();
    let ghost cv = ctx_view(ctx@);
    let mut o = o0;
    let mut pc = pc0;
    while 0 <= pc && pc < n as i64 && verb_kind_x(p, pc as usize) == 6
        invariant
            ctx@.len() == n,
            n == p.insts@.len(),
            n < 0x1000,
            cv == ctx_view(ctx@),
            pc0 <= pc,
            at_ctx(*p, cv, o as int, pc as int) ==> at_ctx(*p, cv, o0 as int, pc0 as int),
        decreases n - pc,
    {
        if !(0 <= o && o < n as i64) || verb_kind_x(p, o as usize) != 5 {
            return false;
        }
        let c = ctx[o as usize];
        proof {
            assert(cv[o as int] == c as int);
            assert(verb_kind(*p, pc as int) == Some(VerbKind::GroupEnd));
            assert(verb_kind(*p, o as int) == Some(VerbKind::Branch));
            reveal_with_fuel(at_ctx, 2);
        }
        o = c;
        pc += 1;
    }
    let r = 0 <= pc && pc < n as i64 && o == ctx[pc as usize];
    proof {
        if r {
            assert(cv[pc as int] == ctx@[pc as int] as int);
            assert(verb_kind(*p, pc as int) != Some(VerbKind::GroupEnd));
            reveal_with_fuel(at_ctx, 2);
            assert(at_ctx(*p, cv, o as int, pc as int));
        }
    }
    r
}

/// `spec::ctx_bodies` at `k` holds when this answers true.
fn bodies_x<U>(p: &Program<U>, ctx: &Vec<i64>, k: usize) -> (r: bool)
    requires
        ctx@.len() == p.insts@.len(),
        p.insts@.len() < 0x1000,
        k < p.insts@.len(),
    ensures
        r ==> ctx_bodies(*p, ctx_view(ctx@), k as int),
{
    let n = p.insts.len();
    let o = ctx[k];
    let ghost cv = ctx_view(ctx@);
    proof {
        assert(cv[k as int] == o as int);
    }
    let mut s: usize = 0;
    while s < n
        invariant
            s <= n,
            n == p.insts@.len(),
            n < 0x1000,
            k < n,
            ctx@.len() == n,
            cv == ctx_view(ctx@),
            o as int == cv[k as int],
            forall|t: int|
                0 <= t < s ==> (#[trigger] in_look_g(*p, t, k as int) <==> (t == o as int && look_gc_at(*p, t) || o >= 0
                    && in_look_g(*p, t, o as int))),
        decreases n - s,
    {
        let lhs = in_look_x(p, s as i64, k as i64);
        let rhs = (s as i64 == o && look_gc_x(p, s)) || (o >= 0 && in_look_x(p, s as i64, o));
        if lhs != rhs {
            return false;
        }
        s += 1;
    }
    proof {
        reveal(ctx_bodies);
        reveal(in_look_g);
        assert forall|t: int| #[trigger] in_look_g(*p, t, k as int) <==> (t == cv[k as int] && look_gc_at(*p, t) || cv[k as int]
            >= 0 && in_look_g(*p, t, cv[k as int])) by {
            if !(0 <= t < n) {
                assert(!look_gc_at(*p, t));
            }
        }
    }
    true
}

/// `spec::ctx_moves` at `k` holds when this answers true.
#[cfg_attr(not(test), allow(dead_code))]
fn moves_x<U>(p: &Program<U>, ctx: &Vec<i64>, k: usize) -> (r: bool)
    requires
        ctx@.len() == p.insts@.len(),
        p.insts@.len() < 0x1000,
        k < p.insts@.len(),
    ensures
        r ==> ctx_moves(*p, ctx_view(ctx@), k as int),
        r && moves_on(*p, k as int) ==> at_ctx(*p, ctx_view(ctx@), ctx_view(ctx@)[k as int], k + 1),
{
    let n = p.insts.len();
    let o = ctx[k];
    let ki = k as i64;
    let ghost cv = ctx_view(ctx@);
    proof {
        reveal(ctx_moves);
        assert(cv[k as int] == o as int);
    }
    match p.insts[k] {
        Inst::Jump(t) => at_ctx_x(p, ctx, o, t as i64),
        Inst::Split { first, second } => at_ctx_x(p, ctx, o, first as i64) && at_ctx_x(p, ctx, o, second as i64),
        Inst::Cond { no, .. } => at_ctx_x(p, ctx, o, ki + 1) && at_ctx_x(p, ctx, o, no as i64),
        Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => at_ctx_x(p, ctx, o, ki + 1) && at_ctx_x(
            p,
            ctx,
            o,
            exit as i64,
        ),
        Inst::Fail | Inst::Match | Inst::LookEnd => true,
        Inst::RepeatOne { .. } => at_ctx_x(p, ctx, o, ki + 2),
        Inst::AtomicStart => at_ctx_x(p, ctx, ki, ki + 1),
        Inst::AtomicEnd => {
            if o < 0 || o >= n as i64 || !matches!(p.insts[o as usize], Inst::AtomicStart) {
                return false;
            }
            let r = at_ctx_x(p, ctx, ctx[o as usize], ki + 1);
            proof {
                assert(cv[o as int] == ctx@[o as int] as int);
            }
            r
        },
        Inst::LookStart { end, cond_no, .. } => if look_g_x(p, k) {
            proof {
                assert(cv[end as int] == ctx@[end as int] as int);
            }
            at_ctx_x(p, ctx, ki, ki + 1) && ctx[end as usize] == ki && at_ctx_x(p, ctx, o, end as i64 + 1)
        } else if look1_x(p, k) {
            at_ctx_x(p, ctx, o, ki + 3)
        } else if super::btenc::look_c_x(p, k) {
            // An assertion condition (BT-look-cond-v): it opens a context
            // for its assertion.
            proof {
                assert(cv[end as int] == ctx@[end as int] as int);
            }
            at_ctx_x(p, ctx, ki, ki + 1) && ctx[end as usize] == ki && at_ctx_x(p, ctx, o, end as i64 + 1) && match cond_no {
                Some(t) => at_ctx_x(p, ctx, o, t as i64),
                None => true,
            }
        } else {
            true
        },
        Inst::Verb { .. } => {
            let vk = verb_kind_x(p, k);
            if vk == 5 {
                at_ctx_x(p, ctx, ki, ki + 1)
            } else if vk == 0 && (mark_name_x(p, k) || super::btskipn::skip_named_x(p, k)) {
                // A mark-setting verb (BT-mark, `spec_csm::ctx_marks`), or
                // a `(*SKIP:NAME)` (BT-skipname, `spec_csm::ctx_skips`):
                // on past it in its context.
                at_ctx_x(p, ctx, o, ki + 1)
            } else if vk == 6 || vk == 0 {
                true
            } else {
                at_ctx_x(p, ctx, o, ki + 1)
            }
        },
        _ => at_ctx_x(p, ctx, o, ki + 1),
    }
}

/// `spec::ctx_ok` holds of the map when this answers true. The tests'
/// oracle over [`ctx_map`]'s maps (`bttests`); the builder proves the map
/// it returns. The shipped path runs it once per program with a
/// mark-setting verb (`vm::bt::Bt::new`, BT-mark part 3), whose plan does
/// not name the program its map was built for.
pub(crate) fn ctx_check<U>(p: &Program<U>, ctx: &Vec<i64>) -> (r: bool)
    requires
        p.insts@.len() < 0x1000,
    ensures
        r ==> ctx_ok(*p, ctx_view(ctx@)),
        r ==> ctx_marks(*p, ctx_view(ctx@)),
        r ==> crate::vm::spec_csm::ctx_skips(*p, ctx_view(ctx@)),
{
    let n = p.insts.len();
    if ctx.len() != n {
        return false;
    }
    if n > 0 && !at_ctx_x(p, ctx, -1, 0) {
        return false;
    }
    let ghost cv = ctx_view(ctx@);
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            n == p.insts@.len(),
            n < 0x1000,
            ctx@.len() == n,
            cv == ctx_view(ctx@),
            forall|j: int| 0 <= j < k ==> #[trigger] ctx_at(*p, cv, j),
            forall|j: int| 0 <= j < k && #[trigger] moves_on(*p, j) ==> at_ctx(*p, cv, cv[j], j + 1),
        decreases n - k,
    {
        let o = ctx[k];
        if !(-1 <= o && o < k as i64) || (o >= 0 && !opener_x(p, o)) {
            return false;
        }
        if !bodies_x(p, ctx, k) || !moves_x(p, ctx, k) {
            return false;
        }
        proof {
            assert(cv[k as int] == o as int);
            assert(ctx_at(*p, cv, k as int));
        }
        k += 1;
    }
    proof {
        lemma_moves_on(*p, cv);
    }
    true
}

/// The instruction at `k` moves on past it in its context as an unnamed
/// cutting verb does: a mark-setting verb (BT-mark,
/// `spec_csm::ctx_marks`) or a `(*SKIP:NAME)` (BT-skipname,
/// `spec_csm::ctx_skips`).
pub(crate) open spec fn moves_on<U>(p: Program<U>, k: int) -> bool {
    mark_name(p, k) is Some || crate::vm::spec::skip_named(p, k) is Some
}

/// The moves [`moves_on`] names give `ctx_marks` and `ctx_skips`.
pub(crate) proof fn lemma_moves_on<U>(p: Program<U>, cv: Seq<int>)
    requires
        forall|j: int| 0 <= j < p.insts@.len() && #[trigger] moves_on(p, j) ==> at_ctx(p, cv, cv[j], j + 1),
    ensures
        ctx_marks(p, cv),
        crate::vm::spec_csm::ctx_skips(p, cv),
{
    assert forall|j: int| 0 <= j < p.insts@.len() && #[trigger] mark_name(p, j) is Some implies at_ctx(p, cv, cv[j], j + 1) by {
        assert(moves_on(p, j));
    }
    assert forall|j: int| 0 <= j < p.insts@.len() && #[trigger] crate::vm::spec::skip_named(p, j) is Some implies at_ctx(
        p,
        cv,
        cv[j],
        j + 1,
    ) by {
        assert(moves_on(p, j));
    }
}

/// `spec::at_ctx` with every entry of the map it reads set (`set`): what
/// the builder ([`ctx_map`]) establishes of a move when it records it,
/// and keeps while it sets more entries ([`lemma_at_ctx_s_ext`]).
pub(crate) open spec fn at_ctx_s<U>(p: Program<U>, ctx: Seq<int>, set: Seq<bool>, o: int, pc: int) -> bool
    decreases p.insts@.len() - pc,
{
    if 0 <= pc < p.insts@.len() && verb_kind(p, pc) == Some(VerbKind::GroupEnd) {
        0 <= o < ctx.len() && o < set.len() && set[o] && verb_kind(p, o) == Some(VerbKind::Branch) && at_ctx_s(
            p,
            ctx,
            set,
            ctx[o],
            pc + 1,
        )
    } else {
        0 <= pc < ctx.len() && pc < set.len() && set[pc] && o == ctx[pc]
    }
}

/// The map `c2` with set entries `s2` keeps every entry `c` sets (`s`):
/// the builder only sets entries that were not.
pub(crate) open spec fn ext(c: Seq<int>, s: Seq<bool>, c2: Seq<int>, s2: Seq<bool>) -> bool {
    &&& c2.len() == c.len()
    &&& s2.len() == s.len()
    &&& forall|i: int| 0 <= i < s.len() && #[trigger] s[i] ==> s2[i] && c2[i] == c[i]
}

/// `spec::ctx_moves` at `k`, with the entries it reads set.
pub(crate) open spec fn moves_s<U>(p: Program<U>, ctx: Seq<int>, set: Seq<bool>, k: int) -> bool {
    let o = ctx[k];
    let n = p.insts@.len();
    match p.insts@[k] {
        Inst::Jump(t) => at_ctx_s(p, ctx, set, o, t as int),
        Inst::Split { first, second } => at_ctx_s(p, ctx, set, o, first as int) && at_ctx_s(p, ctx, set, o, second as int),
        Inst::Cond { no, .. } => at_ctx_s(p, ctx, set, o, k + 1) && at_ctx_s(p, ctx, set, o, no as int),
        Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => at_ctx_s(p, ctx, set, o, k + 1) && at_ctx_s(
            p,
            ctx,
            set,
            o,
            exit as int,
        ),
        Inst::Fail | Inst::Match | Inst::LookEnd => true,
        Inst::RepeatOne { .. } => at_ctx_s(p, ctx, set, o, k + 2),
        Inst::AtomicStart => at_ctx_s(p, ctx, set, k, k + 1),
        Inst::AtomicEnd => 0 <= o < n && set[o] && p.insts@[o] is AtomicStart && at_ctx_s(p, ctx, set, ctx[o], k + 1),
        Inst::LookStart { end, cond_no, .. } => if look_g_at(p, k) {
            at_ctx_s(p, ctx, set, k, k + 1) && end < n && set[end as int] && ctx[end as int] == k && at_ctx_s(
                p,
                ctx,
                set,
                o,
                end + 1,
            )
        } else if look1_at(p, k) {
            at_ctx_s(p, ctx, set, o, k + 3)
        } else if crate::vm::spec::look_c_at(p, k) {
            // An assertion condition (BT-look-cond-v): it opens a context
            // for its assertion.
            at_ctx_s(p, ctx, set, k, k + 1) && end < n && set[end as int] && ctx[end as int] == k && at_ctx_s(
                p,
                ctx,
                set,
                o,
                end + 1,
            ) && match cond_no {
                Some(t) => at_ctx_s(p, ctx, set, o, t as int),
                None => true,
            }
        } else {
            true
        },
        Inst::Verb { .. } => match verb_kind(p, k) {
            Some(VerbKind::Branch) => at_ctx_s(p, ctx, set, k, k + 1),
            Some(VerbKind::GroupEnd) => true,
            Some(_) => at_ctx_s(p, ctx, set, o, k + 1),
            // A mark-setting verb (BT-mark, `spec_csm::ctx_marks`): on
            // past it in its context.
            None => moves_on(p, k) ==> at_ctx_s(p, ctx, set, o, k + 1),
        },
        _ => at_ctx_s(p, ctx, set, o, k + 1),
    }
}

/// `spec::ctx_at` at `k`, with the entries it reads set: what the builder
/// establishes of an instruction once it has recorded its moves.
pub(crate) open spec fn ctx_at_s<U>(p: Program<U>, ctx: Seq<int>, set: Seq<bool>, k: int) -> bool {
    let o = ctx[k];
    &&& set[k]
    &&& -1 <= o < k
    &&& o >= 0 ==> ctx_opener(p, o)
    &&& ctx_bodies(p, ctx, k)
    &&& moves_s(p, ctx, set, k)
}

/// The builder's map is closed: a set entry is -1 or a set instruction.
pub(crate) open spec fn closed(ctx: Seq<int>, set: Seq<bool>) -> bool {
    forall|i: int| 0 <= i < set.len() && #[trigger] set[i] ==> ctx[i] == -1 || (0 <= ctx[i] < set.len() && set[ctx[i]])
}

/// The builder's work list holds set instructions.
pub(crate) open spec fn work_ok(work: Seq<usize>, set: Seq<bool>) -> bool {
    forall|j: int| 0 <= j < work.len() ==> (#[trigger] work[j] as int) < set.len() && set[work[j] as int]
}

/// The work list `w2` keeps `w` as its first items, and holds every
/// instruction `s2` sets that `s` did not.
pub(crate) open spec fn work_grows(w: Seq<usize>, s: Seq<bool>, w2: Seq<usize>, s2: Seq<bool>) -> bool {
    &&& w.len() <= w2.len()
    &&& forall|j: int| 0 <= j < w.len() ==> #[trigger] w2[j] == w[j]
    &&& forall|i: int| 0 <= i < s2.len() && #[trigger] s2[i] && !s[i] ==> w2.contains(i as usize)
}

/// [`at_ctx_s`] holds of a map that keeps the entries it read.
pub(crate) proof fn lemma_at_ctx_s_ext<U>(p: Program<U>, c: Seq<int>, s: Seq<bool>, c2: Seq<int>, s2: Seq<bool>, o: int, pc: int)
    requires
        at_ctx_s(p, c, s, o, pc),
        ext(c, s, c2, s2),
        s.len() == c.len(),
    ensures
        at_ctx_s(p, c2, s2, o, pc),
    decreases p.insts@.len() - pc,
{
    if 0 <= pc < p.insts@.len() && verb_kind(p, pc) == Some(VerbKind::GroupEnd) {
        assert(s[o]);
        lemma_at_ctx_s_ext(p, c, s, c2, s2, c[o], pc + 1);
    } else {
        assert(s[pc]);
    }
}

/// [`at_ctx_s`] is `spec::at_ctx`.
pub(crate) proof fn lemma_at_ctx_s<U>(p: Program<U>, c: Seq<int>, s: Seq<bool>, o: int, pc: int)
    requires
        at_ctx_s(p, c, s, o, pc),
    ensures
        at_ctx(p, c, o, pc),
    decreases p.insts@.len() - pc,
{
    if 0 <= pc < p.insts@.len() && verb_kind(p, pc) == Some(VerbKind::GroupEnd) {
        lemma_at_ctx_s(p, c, s, c[o], pc + 1);
    }
}

/// [`ctx_at_s`] holds of a map that keeps the entries it read.
pub(crate) proof fn lemma_ctx_at_s_ext<U>(p: Program<U>, c: Seq<int>, s: Seq<bool>, c2: Seq<int>, s2: Seq<bool>, k: int)
    requires
        0 <= k < p.insts@.len(),
        ctx_at_s(p, c, s, k),
        ext(c, s, c2, s2),
        s.len() == c.len(),
        c.len() == p.insts@.len(),
    ensures
        ctx_at_s(p, c2, s2, k),
{
    assert(s[k]);
    let o = c[k];
    assert(c2[k] == o);
    reveal(ctx_bodies);
    assert(ctx_bodies(p, c2, k));
    match p.insts@[k] {
        Inst::Jump(t) => {
            lemma_at_ctx_s_ext(p, c, s, c2, s2, o, t as int);
        },
        Inst::Split { first, second } => {
            lemma_at_ctx_s_ext(p, c, s, c2, s2, o, first as int);
            lemma_at_ctx_s_ext(p, c, s, c2, s2, o, second as int);
        },
        Inst::Cond { no, .. } => {
            lemma_at_ctx_s_ext(p, c, s, c2, s2, o, k + 1);
            lemma_at_ctx_s_ext(p, c, s, c2, s2, o, no as int);
        },
        Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => {
            lemma_at_ctx_s_ext(p, c, s, c2, s2, o, k + 1);
            lemma_at_ctx_s_ext(p, c, s, c2, s2, o, exit as int);
        },
        Inst::RepeatOne { .. } => {
            lemma_at_ctx_s_ext(p, c, s, c2, s2, o, k + 2);
        },
        Inst::AtomicStart => {
            lemma_at_ctx_s_ext(p, c, s, c2, s2, k, k + 1);
        },
        Inst::AtomicEnd => {
            assert(s[o]);
            lemma_at_ctx_s_ext(p, c, s, c2, s2, c[o], k + 1);
        },
        Inst::LookStart { end, cond_no, .. } => {
            if look_g_at(p, k) {
                assert(s[end as int]);
                lemma_at_ctx_s_ext(p, c, s, c2, s2, k, k + 1);
                lemma_at_ctx_s_ext(p, c, s, c2, s2, o, end + 1);
            } else if look1_at(p, k) {
                lemma_at_ctx_s_ext(p, c, s, c2, s2, o, k + 3);
            } else if crate::vm::spec::look_c_at(p, k) {
                assert(s[end as int]);
                lemma_at_ctx_s_ext(p, c, s, c2, s2, k, k + 1);
                lemma_at_ctx_s_ext(p, c, s, c2, s2, o, end + 1);
                if let Some(t) = cond_no {
                    lemma_at_ctx_s_ext(p, c, s, c2, s2, o, t as int);
                }
            }
        },
        Inst::Verb { .. } => {
            match verb_kind(p, k) {
                Some(VerbKind::Branch) => {
                    lemma_at_ctx_s_ext(p, c, s, c2, s2, k, k + 1);
                },
                Some(VerbKind::GroupEnd) => {},
                Some(_) => {
                    lemma_at_ctx_s_ext(p, c, s, c2, s2, o, k + 1);
                },
                None => {
                    if moves_on(p, k) {
                        lemma_at_ctx_s_ext(p, c, s, c2, s2, o, k + 1);
                    }
                },
            }
        },
        Inst::Fail | Inst::Match | Inst::LookEnd => {},
        _ => {
            lemma_at_ctx_s_ext(p, c, s, c2, s2, o, k + 1);
        },
    }
}

/// [`ctx_at_s`] is `spec::ctx_at`.
pub(crate) proof fn lemma_ctx_at_s<U>(p: Program<U>, c: Seq<int>, s: Seq<bool>, k: int)
    requires
        0 <= k < p.insts@.len(),
        ctx_at_s(p, c, s, k),
    ensures
        ctx_at(p, c, k),
        moves_on(p, k) ==> at_ctx(p, c, c[k], k + 1),
{
    let o = c[k];
    reveal(ctx_moves);
    match p.insts@[k] {
        Inst::Jump(t) => {
            lemma_at_ctx_s(p, c, s, o, t as int);
        },
        Inst::Split { first, second } => {
            lemma_at_ctx_s(p, c, s, o, first as int);
            lemma_at_ctx_s(p, c, s, o, second as int);
        },
        Inst::Cond { no, .. } => {
            lemma_at_ctx_s(p, c, s, o, k + 1);
            lemma_at_ctx_s(p, c, s, o, no as int);
        },
        Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => {
            lemma_at_ctx_s(p, c, s, o, k + 1);
            lemma_at_ctx_s(p, c, s, o, exit as int);
        },
        Inst::RepeatOne { .. } => {
            lemma_at_ctx_s(p, c, s, o, k + 2);
        },
        Inst::AtomicStart => {
            lemma_at_ctx_s(p, c, s, k, k + 1);
        },
        Inst::AtomicEnd => {
            lemma_at_ctx_s(p, c, s, c[o], k + 1);
        },
        Inst::LookStart { end, cond_no, .. } => {
            if look_g_at(p, k) {
                lemma_at_ctx_s(p, c, s, k, k + 1);
                lemma_at_ctx_s(p, c, s, o, end + 1);
            } else if look1_at(p, k) {
                lemma_at_ctx_s(p, c, s, o, k + 3);
            } else if crate::vm::spec::look_c_at(p, k) {
                lemma_at_ctx_s(p, c, s, k, k + 1);
                lemma_at_ctx_s(p, c, s, o, end + 1);
                if let Some(t) = cond_no {
                    lemma_at_ctx_s(p, c, s, o, t as int);
                }
            }
        },
        Inst::Verb { .. } => {
            match verb_kind(p, k) {
                Some(VerbKind::Branch) => {
                    lemma_at_ctx_s(p, c, s, k, k + 1);
                },
                Some(VerbKind::GroupEnd) => {},
                Some(_) => {
                    lemma_at_ctx_s(p, c, s, o, k + 1);
                },
                None => {
                    if moves_on(p, k) {
                        lemma_at_ctx_s(p, c, s, o, k + 1);
                    }
                },
            }
        },
        Inst::Fail | Inst::Match | Inst::LookEnd => {},
        _ => {
            lemma_at_ctx_s(p, c, s, o, k + 1);
        },
    }
    assert(ctx_moves(p, c, k));
}

/// Records that control reaches `pc` in context `o` (`spec::at_ctx`):
/// past a group end, in the context outside its alternative's
/// `ThenBranch`. False on a clash or a jump out of the program. A new
/// entry goes on the work list; the entries set before keep their values.
fn reach<U>(p: &Program<U>, ctx: &mut Vec<i64>, set: &mut Vec<bool>, work: &mut Vec<usize>, o0: i64, pc0: i64) -> (r: bool)
    requires
        old(ctx)@.len() == p.insts@.len(),
        old(set)@.len() == p.insts@.len(),
        p.insts@.len() < 0x1000,
        closed(ctx_view(old(ctx)@), old(set)@),
        work_ok(old(work)@, old(set)@),
        o0 == -1 || (0 <= o0 < p.insts@.len() && old(set)@[o0 as int]),
    ensures
        final(ctx)@.len() == p.insts@.len(),
        final(set)@.len() == p.insts@.len(),
        ext(ctx_view(old(ctx)@), old(set)@, ctx_view(final(ctx)@), final(set)@),
        closed(ctx_view(final(ctx)@), final(set)@),
        work_ok(final(work)@, final(set)@),
        work_grows(old(work)@, old(set)@, final(work)@, final(set)@),
        r ==> at_ctx_s(*p, ctx_view(final(ctx)@), final(set)@, o0 as int, pc0 as int),
{
    let n = p.insts.len();
    let ghost cv = ctx_view(ctx@);
    let ghost st = set@;
    let ghost w0 = work@;
    let mut o = o0;
    let mut pc = pc0;
    while 0 <= pc && pc < n as i64 && verb_kind_x(p, pc as usize) == 6
        invariant
            ctx@.len() == n,
            set@.len() == n,
            n == p.insts@.len(),
            n < 0x1000,
            cv == ctx_view(ctx@),
            st == set@,
            w0 == work@,
            work_ok(w0, st),
            closed(cv, st),
            o == -1 || (0 <= o < n && st[o as int]),
            forall|c2: Seq<int>, s2: Seq<bool>|
                #[trigger] ext(cv, st, c2, s2) && at_ctx_s(*p, c2, s2, o as int, pc as int) ==> at_ctx_s(
                    *p,
                    c2,
                    s2,
                    o0 as int,
                    pc0 as int,
                ),
        decreases n - pc,
    {
        if o < 0 || o >= n as i64 || verb_kind_x(p, o as usize) != 5 {
            return false;
        }
        let c = ctx[o as usize];
        proof {
            assert(cv[o as int] == c as int);
            assert forall|c2: Seq<int>, s2: Seq<bool>|
                #[trigger] ext(cv, st, c2, s2) && at_ctx_s(*p, c2, s2, c as int, pc + 1) implies at_ctx_s(
                    *p,
                    c2,
                    s2,
                    o0 as int,
                    pc0 as int,
                ) by {
                assert(st[o as int]);
                assert(c2[o as int] == c as int);
                assert(at_ctx_s(*p, c2, s2, o as int, pc as int));
            }
        }
        o = c;
        pc += 1;
    }
    proof {
        assert(ext(cv, st, cv, st));
    }
    if pc < 0 || pc >= n as i64 {
        return false;
    }
    let i = pc as usize;
    if set[i] {
        proof {
            assert(cv[i as int] == ctx@[i as int] as int);
            assert(ext(cv, st, cv, st));
        }
        return ctx[i] == o;
    }
    ctx.set(i, o);
    set.set(i, true);
    work.push(i);
    proof {
        let c2 = ctx_view(ctx@);
        let s2 = set@;
        assert(c2 =~= cv.update(i as int, o as int));
        assert(s2 =~= st.update(i as int, true));
        assert(ext(cv, st, c2, s2));
        assert(at_ctx_s(*p, c2, s2, o as int, pc as int));
        assert(work@.last() == i);
        assert(work@.contains(i));
        assert forall|k: int| 0 <= k < s2.len() && #[trigger] s2[k] && !st[k] implies work@.contains(k as usize) by {
            assert(k == i as int);
        }
        assert forall|k: int| 0 <= k < s2.len() && #[trigger] s2[k] implies c2[k] == -1 || (0 <= c2[k] < s2.len() && s2[c2[k]]) by {
            if k != i as int {
                assert(st[k]);
            }
        }
    }
    true
}

/// Records each move from `k` (`spec::ctx_moves`) with [`reach`]; when it
/// answers true, [`moves_s`] holds at `k`.
fn moves_from<U>(p: &Program<U>, ctx: &mut Vec<i64>, set: &mut Vec<bool>, work: &mut Vec<usize>, k: usize) -> (r: bool)
    requires
        old(ctx)@.len() == p.insts@.len(),
        old(set)@.len() == p.insts@.len(),
        p.insts@.len() < 0x1000,
        k < p.insts@.len(),
        old(set)@[k as int],
        closed(ctx_view(old(ctx)@), old(set)@),
        work_ok(old(work)@, old(set)@),
    ensures
        final(ctx)@.len() == p.insts@.len(),
        final(set)@.len() == p.insts@.len(),
        ext(ctx_view(old(ctx)@), old(set)@, ctx_view(final(ctx)@), final(set)@),
        closed(ctx_view(final(ctx)@), final(set)@),
        work_ok(final(work)@, final(set)@),
        work_grows(old(work)@, old(set)@, final(work)@, final(set)@),
        r ==> moves_s(*p, ctx_view(final(ctx)@), final(set)@, k as int),
{
    let n = p.insts.len();
    let ghost c0 = ctx_view(ctx@);
    let ghost s0 = set@;
    let ghost w0 = work@;
    let o = ctx[k];
    let ki = k as i64;
    proof {
        assert(c0[k as int] == o as int);
        assert(s0[k as int]);
        assert(o == -1 || (0 <= o < n && s0[o as int]));
    }
    match p.insts[k] {
        Inst::Jump(t) => reach(p, ctx, set, work, o, t as i64),
        Inst::Split { first, second } => {
            if !reach(p, ctx, set, work, o, first as i64) {
                return false;
            }
            let ghost c1 = ctx_view(ctx@);
            let ghost s1 = set@;
            let ghost w1 = work@;
            proof {
                assert(s1[k as int]);
                if o >= 0 {
                    assert(s1[o as int]);
                }
            }
            let r = reach(p, ctx, set, work, o, second as i64);
            proof {
                lemma_ext_trans(c0, s0, c1, s1, ctx_view(ctx@), set@);
                lemma_grows_trans(w0, s0, w1, s1, work@, set@);
                if r {
                    lemma_at_ctx_s_ext(*p, c1, s1, ctx_view(ctx@), set@, o as int, first as int);
                }
            }
            r
        },
        // A counted group's test or an empty-iteration check (BT-count):
        // the next instruction and the exit, in its context.
        Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => {
            if !reach(p, ctx, set, work, o, ki + 1) {
                return false;
            }
            let ghost c1 = ctx_view(ctx@);
            let ghost s1 = set@;
            let ghost w1 = work@;
            proof {
                assert(s1[k as int]);
                if o >= 0 {
                    assert(s1[o as int]);
                }
            }
            let r = reach(p, ctx, set, work, o, exit as i64);
            proof {
                lemma_ext_trans(c0, s0, c1, s1, ctx_view(ctx@), set@);
                lemma_grows_trans(w0, s0, w1, s1, work@, set@);
                if r {
                    lemma_at_ctx_s_ext(*p, c1, s1, ctx_view(ctx@), set@, o as int, k as int + 1);
                }
            }
            r
        },
        // A condition (BT-cond): both its branches, in its context.
        Inst::Cond { no, .. } => {
            if !reach(p, ctx, set, work, o, ki + 1) {
                return false;
            }
            let ghost c1 = ctx_view(ctx@);
            let ghost s1 = set@;
            let ghost w1 = work@;
            proof {
                assert(s1[k as int]);
                if o >= 0 {
                    assert(s1[o as int]);
                }
            }
            let r = reach(p, ctx, set, work, o, no as i64);
            proof {
                lemma_ext_trans(c0, s0, c1, s1, ctx_view(ctx@), set@);
                lemma_grows_trans(w0, s0, w1, s1, work@, set@);
                if r {
                    lemma_at_ctx_s_ext(*p, c1, s1, ctx_view(ctx@), set@, o as int, k as int + 1);
                }
            }
            r
        },
        Inst::Fail | Inst::Match | Inst::LookEnd => {
            proof {
                assert(ext(c0, s0, c0, s0));
            }
            true
        },
        Inst::RepeatOne { .. } => reach(p, ctx, set, work, o, ki + 2),
        Inst::AtomicStart => reach(p, ctx, set, work, ki, ki + 1),
        Inst::AtomicEnd => {
            if o < 0 || o >= n as i64 || !matches!(p.insts[o as usize], Inst::AtomicStart) {
                proof {
                    assert(ext(c0, s0, c0, s0));
                }
                return false;
            }
            let c = ctx[o as usize];
            proof {
                assert(c0[o as int] == c as int);
                assert(s0[o as int]);
            }
            reach(p, ctx, set, work, c, ki + 1)
        },
        Inst::LookStart { end, cond_no, .. } => if look_g_x(p, k) {
            if !reach(p, ctx, set, work, ki, ki + 1) {
                return false;
            }
            let ghost c1 = ctx_view(ctx@);
            let ghost s1 = set@;
            let ghost w1 = work@;
            proof {
                assert(s1[k as int]);
                if o >= 0 {
                    assert(s1[o as int]);
                }
            }
            if !reach(p, ctx, set, work, ki, end as i64) {
                proof {
                    lemma_ext_trans(c0, s0, c1, s1, ctx_view(ctx@), set@);
                    lemma_grows_trans(w0, s0, w1, s1, work@, set@);
                }
                return false;
            }
            let ghost c2 = ctx_view(ctx@);
            let ghost s2 = set@;
            let ghost w2 = work@;
            proof {
                lemma_ext_trans(c0, s0, c1, s1, c2, s2);
                lemma_grows_trans(w0, s0, w1, s1, w2, s2);
                lemma_at_ctx_s_ext(*p, c1, s1, c2, s2, k as int, k as int + 1);
                if o >= 0 {
                    assert(s2[o as int]);
                }
            }
            // The lookaround's `LookEnd` (not a group end) is in its
            // context: `reach` set it so.
            let ghost e = end as int;
            let r = reach(p, ctx, set, work, o, end as i64 + 1);
            proof {
                lemma_ext_trans(c0, s0, c2, s2, ctx_view(ctx@), set@);
                lemma_grows_trans(w0, s0, w2, s2, work@, set@);
                if r {
                    lemma_at_ctx_s_ext(*p, c2, s2, ctx_view(ctx@), set@, k as int, k as int + 1);
                    assert(s2[e as int]);
                }
            }
            r
        } else if look1_x(p, k) {
            reach(p, ctx, set, work, o, ki + 3)
        } else if super::btenc::look_c_x(p, k) {
            // An assertion condition (BT-look-cond-v): its assertion and
            // its `LookEnd` in its own context, as a lookaround's; past
            // its `LookEnd` and its "no" branch in the context outside.
            if !reach(p, ctx, set, work, ki, ki + 1) {
                return false;
            }
            let ghost c1 = ctx_view(ctx@);
            let ghost s1 = set@;
            let ghost w1 = work@;
            proof {
                assert(s1[k as int]);
                if o >= 0 {
                    assert(s1[o as int]);
                }
            }
            if !reach(p, ctx, set, work, ki, end as i64) {
                proof {
                    lemma_ext_trans(c0, s0, c1, s1, ctx_view(ctx@), set@);
                    lemma_grows_trans(w0, s0, w1, s1, work@, set@);
                }
                return false;
            }
            let ghost c2 = ctx_view(ctx@);
            let ghost s2 = set@;
            let ghost w2 = work@;
            proof {
                lemma_ext_trans(c0, s0, c1, s1, c2, s2);
                lemma_grows_trans(w0, s0, w1, s1, w2, s2);
                lemma_at_ctx_s_ext(*p, c1, s1, c2, s2, k as int, k as int + 1);
                if o >= 0 {
                    assert(s2[o as int]);
                }
            }
            let ghost e = end as int;
            if !reach(p, ctx, set, work, o, end as i64 + 1) {
                proof {
                    lemma_ext_trans(c0, s0, c2, s2, ctx_view(ctx@), set@);
                    lemma_grows_trans(w0, s0, w2, s2, work@, set@);
                }
                return false;
            }
            let ghost c3 = ctx_view(ctx@);
            let ghost s3 = set@;
            let ghost w3 = work@;
            proof {
                lemma_ext_trans(c0, s0, c2, s2, c3, s3);
                lemma_grows_trans(w0, s0, w2, s2, w3, s3);
                lemma_at_ctx_s_ext(*p, c2, s2, c3, s3, k as int, k as int + 1);
                assert(s2[e]);
                if o >= 0 {
                    assert(s3[o as int]);
                }
            }
            let t = match cond_no {
                Some(t) => t as i64,
                None => end as i64 + 1,
            };
            let r = reach(p, ctx, set, work, o, t);
            proof {
                lemma_ext_trans(c0, s0, c3, s3, ctx_view(ctx@), set@);
                lemma_grows_trans(w0, s0, w3, s3, work@, set@);
                if r {
                    lemma_at_ctx_s_ext(*p, c3, s3, ctx_view(ctx@), set@, k as int, k as int + 1);
                    lemma_at_ctx_s_ext(*p, c3, s3, ctx_view(ctx@), set@, o as int, end as int + 1);
                    assert(s3[e]);
                }
            }
            r
        } else {
            proof {
                assert(ext(c0, s0, c0, s0));
            }
            true
        },
        Inst::Verb { .. } => {
            let vk = verb_kind_x(p, k);
            if vk == 5 {
                reach(p, ctx, set, work, ki, ki + 1)
            } else if vk == 0 && (mark_name_x(p, k) || super::btskipn::skip_named_x(p, k)) {
                // A mark-setting verb (BT-mark, `spec_csm::ctx_marks`), or
                // a `(*SKIP:NAME)` (BT-skipname, `spec_csm::ctx_skips`):
                // on past it in its context.
                reach(p, ctx, set, work, o, ki + 1)
            } else if vk == 6 || vk == 0 {
                proof {
                    assert(ext(c0, s0, c0, s0));
                }
                true
            } else {
                reach(p, ctx, set, work, o, ki + 1)
            }
        },
        _ => reach(p, ctx, set, work, o, ki + 1),
    }
}

/// [`ext`] composes.
proof fn lemma_ext_trans(c0: Seq<int>, s0: Seq<bool>, c1: Seq<int>, s1: Seq<bool>, c2: Seq<int>, s2: Seq<bool>)
    requires
        ext(c0, s0, c1, s1),
        ext(c1, s1, c2, s2),
    ensures
        ext(c0, s0, c2, s2),
{
    assert forall|i: int| 0 <= i < s0.len() && #[trigger] s0[i] implies s2[i] && c2[i] == c0[i] by {
        assert(s1[i]);
    }
}

/// [`work_grows`] composes.
proof fn lemma_grows_trans(w0: Seq<usize>, s0: Seq<bool>, w1: Seq<usize>, s1: Seq<bool>, w2: Seq<usize>, s2: Seq<bool>)
    requires
        work_grows(w0, s0, w1, s1),
        work_grows(w1, s1, w2, s2),
        s0.len() == s1.len(),
        s1.len() == s2.len(),
        forall|i: int| 0 <= i < s0.len() && #[trigger] s0[i] ==> s1[i],
    ensures
        work_grows(w0, s0, w2, s2),
{
    assert forall|j: int| 0 <= j < w0.len() implies #[trigger] w2[j] == w0[j] by {
        assert(w1[j] == w0[j]);
    }
    assert forall|i: int| 0 <= i < s2.len() && #[trigger] s2[i] && !s0[i] implies w2.contains(i as usize) by {
        if s1[i] {
            assert(w1.contains(i as usize));
            let j = choose|j: int| 0 <= j < w1.len() && w1[j] == i as usize;
            assert(w2[j] == w1[j]);
        }
    }
}

/// The builder's state: the map `ctx` with the entries `set` set, the
/// work list `work` and the instructions `done` whose moves it recorded.
pub(crate) open spec fn build_ok<U>(p: Program<U>, ctx: Seq<int>, set: Seq<bool>, work: Seq<usize>, done: Set<int>) -> bool {
    let n = p.insts@.len();
    &&& ctx.len() == n
    &&& set.len() == n
    &&& closed(ctx, set)
    &&& work_ok(work, set)
    &&& forall|i: int| #[trigger] done.contains(i) ==> 0 <= i < n && ctx_at_s(p, ctx, set, i)
    &&& forall|i: int| 0 <= i < n && #[trigger] set[i] && !done.contains(i) ==> work.contains(i as usize)
    &&& n > 0 ==> at_ctx_s(p, ctx, set, -1, 0)
}

/// [`build_ok`] after the builder recorded a step: the map keeps what it
/// set, the work list grew, and `done` is as it was.
proof fn lemma_build_step<U>(
    p: Program<U>,
    c: Seq<int>,
    s: Seq<bool>,
    w: Seq<usize>,
    c2: Seq<int>,
    s2: Seq<bool>,
    w2: Seq<usize>,
    done: Set<int>,
)
    requires
        build_ok(p, c, s, w, done),
        ext(c, s, c2, s2),
        closed(c2, s2),
        work_ok(w2, s2),
        work_grows(w, s, w2, s2),
    ensures
        build_ok(p, c2, s2, w2, done),
{
    let n = p.insts@.len();
    assert forall|i: int| #[trigger] done.contains(i) implies 0 <= i < n && ctx_at_s(p, c2, s2, i) by {
        lemma_ctx_at_s_ext(p, c, s, c2, s2, i);
    }
    assert forall|i: int| 0 <= i < n && #[trigger] s2[i] && !done.contains(i) implies w2.contains(i as usize) by {
        if s[i] {
            assert(w.contains(i as usize));
            let j = choose|j: int| 0 <= j < w.len() && w[j] == i as usize;
            assert(w2[j] == w[j]);
        }
    }
    if n > 0 {
        lemma_at_ctx_s_ext(p, c, s, c2, s2, -1, 0);
    }
}

/// A context map for `p` (`spec::ctx_ok`), if following the moves from
/// instruction 0 builds one: each instruction no move reaches takes the
/// context before it (a group end the one after it). `None` when it does
/// not, or `p` is too long ([`MAX_VERB_INSTS`]). The builder proves the
/// map right as it goes ([`build_ok`]): each move it records holds of the
/// entries it set, which keep their values, and each instruction whose
/// moves it recorded has its context checked against the program's
/// openers and lookaround bodies, `None` where they disagree. Nothing
/// checks the map afterwards ([`ctx_check`] is the tests' oracle).
pub(crate) fn ctx_map<U>(p: &Program<U>) -> (r: Option<Vec<i64>>)
    ensures
        r matches Some(c) ==> ctx_ok(*p, ctx_view(c@)) && c@.len() == p.insts@.len() && p.insts@.len() <= MAX_VERB_INSTS,
        r matches Some(c) ==> ctx_marks(*p, ctx_view(c@)),
        r matches Some(c) ==> crate::vm::spec_csm::ctx_skips(*p, ctx_view(c@)),
{
    let n = p.insts.len();
    if n == 0 || n > MAX_VERB_INSTS {
        return None;
    }
    let mut ctx: Vec<i64> = Vec::new();
    let mut set: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            ctx@.len() == i,
            set@.len() == i,
            forall|j: int| 0 <= j < i ==> !#[trigger] set@[j],
        decreases n - i,
    {
        ctx.push(-1);
        set.push(false);
        i += 1;
    }
    let mut work: Vec<usize> = Vec::new();
    let ghost mut done: Set<int> = Set::empty();
    proof {
        assert(closed(ctx_view(ctx@), set@));
        assert(work_ok(work@, set@));
    }
    if !reach(p, &mut ctx, &mut set, &mut work, -1, 0) {
        return None;
    }
    proof {
        assert forall|i: int| 0 <= i < n && #[trigger] set@[i] && !done.contains(i) implies work@.contains(i as usize) by {
            assert(work_grows(Seq::empty(), Seq::new(n as nat, |j: int| false), work@, set@));
        }
        assert(build_ok(*p, ctx_view(ctx@), set@, work@, done));
    }
    // Every round sets one more instruction, or ends.
    let mut fuel: usize = n + 1;
    let mut complete = false;
    while fuel > 0 && !complete
        invariant
            n == p.insts@.len(),
            0 < n <= MAX_VERB_INSTS,
            ctx@.len() == n,
            set@.len() == n,
            build_ok(*p, ctx_view(ctx@), set@, work@, done),
            complete ==> work@.len() == 0 && forall|j: int| 0 <= j < n ==> #[trigger] set@[j],
        decreases fuel,
    {
        fuel -= 1;
        let mut steps: usize = 4 * n + 4;
        while work.len() > 0 && steps > 0
            invariant
                n == p.insts@.len(),
                0 < n <= MAX_VERB_INSTS,
                ctx@.len() == n,
                set@.len() == n,
                build_ok(*p, ctx_view(ctx@), set@, work@, done),
            decreases steps,
        {
            steps -= 1;
            let ghost w0 = work@;
            let k = match work.pop() {
                Some(k) => k,
                None => break,
            };
            let ghost c0 = ctx_view(ctx@);
            let ghost s0 = set@;
            let ghost wp = work@;
            proof {
                assert(wp =~= w0.drop_last());
                assert(w0[w0.len() - 1] == k);
                assert(k < n && s0[k as int]);
            }
            if k >= n || !moves_from(p, &mut ctx, &mut set, &mut work, k) {
                return None;
            }
            // The instruction's context: an opener before it, and the
            // lookarounds whose bodies hold it those that hold its context.
            let o = ctx[k];
            if !(-1 <= o && o < k as i64) || (o >= 0 && !opener_x(p, o)) || !bodies_x(p, &ctx, k) {
                return None;
            }
            proof {
                let c1 = ctx_view(ctx@);
                let s1 = set@;
                assert(c1[k as int] == o as int);
                assert(s1[k as int]);
                assert(ctx_at_s(*p, c1, s1, k as int));
                // The popped list less `k`: what was waiting still is.
                assert forall|i: int| 0 <= i < n && #[trigger] s0[i] && !done.contains(i) && i != k as int implies wp.contains(
                    i as usize,
                ) by {
                    assert(w0.contains(i as usize));
                    let j = choose|j: int| 0 <= j < w0.len() && w0[j] == i as usize;
                    assert(j != w0.len() - 1);
                    assert(wp[j] == w0[j]);
                }
                assert forall|i: int| #[trigger] done.contains(i) implies 0 <= i < n && ctx_at_s(*p, c1, s1, i) by {
                    lemma_ctx_at_s_ext(*p, c0, s0, c1, s1, i);
                }
                assert forall|i: int| 0 <= i < n && #[trigger] s1[i] && !done.insert(k as int).contains(i) implies work@.contains(
                    i as usize,
                ) by {
                    if s0[i] {
                        assert(wp.contains(i as usize));
                        let j = choose|j: int| 0 <= j < wp.len() && wp[j] == i as usize;
                        assert(work@[j] == wp[j]);
                    }
                }
                lemma_at_ctx_s_ext(*p, c0, s0, c1, s1, -1, 0);
                done = done.insert(k as int);
                assert(build_ok(*p, c1, s1, work@, done));
            }
        }
        if work.len() > 0 {
            return None;
        }
        // An instruction no move reaches.
        let mut k: usize = 0;
        while k < n && set[k]
            invariant
                k <= n,
                set@.len() == n,
                forall|j: int| 0 <= j < k ==> #[trigger] set@[j],
            decreases n - k,
        {
            k += 1;
        }
        if k == n {
            complete = true;
            continue;
        }
        let ghost c0 = ctx_view(ctx@);
        let ghost s0 = set@;
        let ghost w0 = work@;
        let o = if verb_kind_x(p, k) == 6 {
            if k + 1 < n && set[k + 1] {
                ctx[k + 1]
            } else {
                -1
            }
        } else if k > 0 {
            ctx[k - 1]
        } else {
            -1
        };
        proof {
            if k + 1 < n && s0[k as int + 1] {
                assert(c0[k as int + 1] == ctx@[k as int + 1] as int);
            }
            if k > 0 {
                assert(s0[k as int - 1]);
                assert(c0[k as int - 1] == ctx@[k as int - 1] as int);
            }
            assert(o == -1 || (0 <= o < n && s0[o as int]));
        }
        ctx.set(k, o);
        set.set(k, true);
        let ghost c1 = ctx_view(ctx@);
        let ghost s1 = set@;
        proof {
            assert(c1 =~= c0.update(k as int, o as int));
            assert(s1 =~= s0.update(k as int, true));
            assert(ext(c0, s0, c1, s1));
            assert forall|i: int| 0 <= i < s1.len() && #[trigger] s1[i] implies c1[i] == -1 || (0 <= c1[i] < s1.len() && s1[c1[i]]) by {
                if i != k as int {
                    assert(s0[i]);
                }
            }
        }
        if verb_kind_x(p, k) != 6 {
            work.push(k);
            proof {
                assert(work@.last() == k);
                assert forall|i: int| 0 <= i < s1.len() && #[trigger] s1[i] && !s0[i] implies work@.contains(i as usize) by {
                    assert(i == k as int);
                    assert(work@[work@.len() - 1] == k);
                }
                assert(work_grows(w0, s0, work@, s1));
                lemma_build_step(*p, c0, s0, w0, c1, s1, work@, done);
            }
        } else {
            // A group end has no move of its own to record: its context
            // is checked here.
            if !(-1 <= o && o < k as i64) || (o >= 0 && !opener_x(p, o)) || !bodies_x(p, &ctx, k) {
                return None;
            }
            proof {
                assert(c1[k as int] == o as int);
                assert(verb_kind(*p, k as int) == Some(VerbKind::GroupEnd));
                assert(p.insts@[k as int] is Verb);
                assert(moves_s(*p, c1, s1, k as int));
                assert(ctx_at_s(*p, c1, s1, k as int));
                assert forall|i: int| #[trigger] done.contains(i) implies 0 <= i < n && ctx_at_s(*p, c1, s1, i) by {
                    lemma_ctx_at_s_ext(*p, c0, s0, c1, s1, i);
                }
                assert forall|i: int| 0 <= i < n && #[trigger] s1[i] && !done.insert(k as int).contains(i) implies w0.contains(
                    i as usize,
                ) by {
                    assert(s0[i]);
                }
                lemma_at_ctx_s_ext(*p, c0, s0, c1, s1, -1, 0);
                done = done.insert(k as int);
                assert(build_ok(*p, c1, s1, w0, done));
            }
        }
    }
    if !complete {
        return None;
    }
    proof {
        let cv = ctx_view(ctx@);
        assert forall|k: int| 0 <= k < n implies #[trigger] ctx_at(*p, cv, k) by {
            assert(set@[k]);
            if !done.contains(k) {
                assert(work@.contains(k as usize));
            }
            lemma_ctx_at_s(*p, cv, set@, k);
        }
        assert forall|k: int| 0 <= k < n && #[trigger] moves_on(*p, k) implies at_ctx(*p, cv, cv[k], k + 1) by {
            assert(set@[k]);
            if !done.contains(k) {
                assert(work@.contains(k as usize));
            }
            lemma_ctx_at_s(*p, cv, set@, k);
        }
        lemma_moves_on(*p, cv);
        lemma_at_ctx_s(*p, cv, set@, -1, 0);
    }
    Some(ctx)
}

/// A context map the layout may take for `p`: one the length of the
/// program is a right one (`spec::ctx_ok`). The layout takes a program
/// with a verb only with such a map, and keeps none for a program
/// without.
pub(crate) open spec fn ctx_given<U>(p: Program<U>, c: Seq<i64>) -> bool {
    c.len() == p.insts@.len() ==> ctx_ok(p, ctx_view(c))
}

/// [`ctx_map`]'s map for a program with a verb, empty when it has none
/// or the program has no verb: the map the oracle `check_bt_program` and
/// the tests hand the layout. The shipped path builds it once, in
/// `vm::bt::bt_covered`.
pub(crate) fn ctx_of<U>(p: &Program<U>) -> (r: Vec<i64>)
    ensures
        ctx_given(*p, r@),
        r@.len() == p.insts@.len() ==> ctx_marks(*p, ctx_view(r@)),
        r@.len() == p.insts@.len() ==> crate::vm::spec_csm::ctx_skips(*p, ctx_view(r@)),
{
    let mut k: usize = 0;
    let mut verb = false;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
        decreases p.insts@.len() - k,
    {
        // A condition's program (BT-cond) is laid out as one with verbs.
        // So is a counted group's (BT-count).
        // And a program with recursion (BT-recurse), or a script run's
        // check (BT-sr).
        if verb_kind_x(p, k) != 0 || matches!(
            p.insts[k],
            Inst::Cond { .. } | Inst::Repeat { .. } | Inst::NullCheck { .. } | Inst::Recurse { .. } | Inst::GroupEnd { .. }
                | Inst::AnyNewline
                | Inst::ScriptRun { .. }
                | Inst::ExtGrapheme
                | Inst::Callout(_)
        ) || super::btenc::look_c_x(p, k) || super::btenc::accept_x(p, k) || mark_name_x(p, k)
            || super::btskipn::skip_named_x(p, k) || (k > 0 && matches!(
            p.insts[k],
            Inst::NlWide
        ) && matches!(p.insts[k - 1], Inst::RepeatOne { .. })) {
            // (And one with an assertion condition, BT-look-cond, an
            // `(*ACCEPT)`, BT-accept, or a mark-setting verb, BT-mark
            // part 3, as `vm::bt::bt_covered` maps it, or a repeat of the
            // view's `NlWide`, BT-R-rep-utf, or a `(*SKIP:NAME)`,
            // BT-skipname-nomark.)
            verb = true;
        }
        k += 1;
    }
    // And a non-atomic lookaround (BT-napl): `bt_covered` maps it too.
    let r = if verb || crate::vm::spec_napl::has_na_x(p) {
        match ctx_map(p) {
            Some(c) => c,
            None => Vec::new(),
        }
    } else {
        Vec::new()
    };
    proof {
        if r@.len() == p.insts@.len() && r@.len() == 0 {
            assert(ctx_view(r@).len() == 0);
        }
    }
    r
}

/// `spec::look_stops_c` with `then` false, and `spec::look_encl`, of `s`
/// and `pc`.
fn stops_x<U>(p: &Program<U>, s: usize, pc: usize) -> (r: bool)
    ensures
        r == (look_stops_c(*p, s as int, false) && look_encl(*p, s as int, pc as int)),
{
    proof {
        reveal(look_stops_c);
    }
    // BT-look-cond-v: an assertion condition stops the verb of either
    // sign.
    let c = super::btenc::look_c_x(p, s);
    if !c && !look_g_x(p, s) {
        return false;
    }
    match p.insts[s] {
        Inst::LookStart { look, end, .. } => (c || look.negated) && s < pc && pc < end as usize,
        _ => false,
    }
}

/// `spec::verb_scope` with `then` false: the innermost negative
/// lookaround run as a group or assertion condition around `pc`, or -1.
pub(crate) fn verb_scope_x<U>(p: &Program<U>, pc: usize) -> (r: i64)
    requires
        pc < p.insts@.len() < 0x1000,
    ensures
        r as int == verb_scope(*p, pc as int, false),
        -1 <= r < pc,
{
    let mut s: i64 = pc as i64 - 1;
    while s >= 0
        invariant
            -1 <= s < pc,
            pc < p.insts@.len() < 0x1000,
            scope_from(*p, pc as int, false, pc as int - 1) == scope_from(*p, pc as int, false, s as int),
        decreases s + 1,
    {
        if stops_x(p, s as usize, pc) {
            return s;
        }
        s -= 1;
    }
    s
}

/// `spec::then_scope` of `o` over the map: up the map past atomic
/// groups, -1 for none.
pub(crate) fn then_scope_x<U>(p: &Program<U>, ctx: &Vec<i64>, o0: i64) -> (r: i64)
    requires
        ctx@.len() == p.insts@.len(),
        p.insts@.len() < 0x1000,
    ensures
        r as int == then_scope(*p, ctx_view(ctx@), o0 as int),
        -1 <= r < p.insts@.len(),
{
    let n = p.insts.len();
    let ghost cv = ctx_view(ctx@);
    let mut o = o0;
    loop
        invariant
            ctx@.len() == n,
            n == p.insts@.len(),
            n < 0x1000,
            cv == ctx_view(ctx@),
            then_scope(*p, cv, o as int) == then_scope(*p, cv, o0 as int),
        decreases o + 1,
    {
        if o < 0 || o >= n as i64 {
            return -1;
        }
        let u = o as usize;
        let at = matches!(p.insts[u], Inst::AtomicStart);
        if !at {
            return o;
        }
        let c = ctx[u];
        proof {
            assert(cv[o as int] == c as int);
        }
        if !(-1 <= c && c < o) {
            return -1;
        }
        o = c;
    }
}

/// The scope a cutting verb's boundary is at (VS-verbs-b's
/// `spec::static_boundary`): for `(*THEN)` [`then_scope`] of its context,
/// for `(*COMMIT)`, `(*PRUNE)` and `(*SKIP)` [`verb_scope`], else -1.
pub(crate) open spec fn vscope<U>(p: Program<U>, ctx: Seq<int>, k: int) -> int {
    match verb_kind(p, k) {
        Some(VerbKind::Then) => then_scope(p, ctx, ctx[k]),
        Some(VerbKind::Commit) | Some(VerbKind::Prune) | Some(VerbKind::Skip) => verb_scope(p, k, false),
        _ => -1,
    }
}

/// [`vscope`] over `spec::verb_kind_m` (BT-mark part 3): a named
/// `(*COMMIT)` or `(*PRUNE)` has [`verb_scope`]'s boundary and a named
/// `(*THEN)` [`then_scope`]'s, as `spec::static_boundary` gives them the
/// kind `verb_kind_m` names; `(*MARK:NAME)` has none.
pub(crate) open spec fn vscope_m<U>(p: Program<U>, ctx: Seq<int>, k: int) -> int {
    match verb_kind_m(p, k) {
        Some(VerbKind::Then) => then_scope(p, ctx, ctx[k]),
        Some(VerbKind::Commit) | Some(VerbKind::Prune) | Some(VerbKind::Skip) => verb_scope(p, k, false),
        _ => -1,
    }
}

/// [`vscope_m`] at `k`.
pub(crate) fn vscope_mx<U>(p: &Program<U>, ctx: &Vec<i64>, k: usize) -> (r: i64)
    requires
        ctx@.len() == p.insts@.len(),
        p.insts@.len() < 0x1000,
        k < p.insts@.len(),
    ensures
        r as int == vscope_m(*p, ctx_view(ctx@), k as int),
        -1 <= r < p.insts@.len(),
{
    let vk = verb_kind_mx(p, k);
    if vk == 4 {
        proof {
            assert(ctx_view(ctx@)[k as int] == ctx@[k as int] as int);
        }
        then_scope_x(p, ctx, ctx[k])
    } else if vk == 1 || vk == 2 || vk == 3 {
        verb_scope_x(p, k)
    } else {
        -1
    }
}

/// Where no mark is set (`spec::mark_name` is `None`), the run with
/// marks' kind and scope are the run without marks' (BT-mark part 3).
pub(crate) proof fn lemma_vscope_m<U>(p: Program<U>, ctx: Seq<int>, k: int)
    ensures
        mark_name(p, k) is None ==> verb_kind_m(p, k) == verb_kind(p, k) && vscope_m(p, ctx, k) == vscope(p, ctx, k),
{
}

/// A witness for `spec_csm::lemma_run_csm_start`'s premises on a program
/// with a mark-setting verb (BT-mark part 2, VS-csm.md "Not yet"): the
/// compiler's programs for `(*MARK:A)x|y` and `(*PRUNE:A)x|y`
/// (`spec::mark_example_insts`, `spec::tests::
/// the_compiler_s_mark_example_programs`) with the map of every
/// instruction in no context, which [`ctx_map`] builds for them
/// (`bttests::the_mark_example_s_context_map`), have `ctx_ok` and
/// `ctx_marks` and the rest, and are not `no_mark`; so from the attempt's
/// start `vm_run_csm` is `vm_run_cm` on them.
pub(crate) proof fn lemma_mark_example_csm<U: cg_pcre2_syntax::units::CodeUnit>(
    prog: Program<U>,
    verb: Verb,
    v: crate::vm::spec::AttemptView<U>,
    last: int,
    c: crate::vm::spec::Config,
    fuel: nat,
)
    requires
        verb == Verb::Mark || verb == Verb::Prune,
        prog.insts@ == crate::vm::spec::mark_example_insts(verb),
        c.pc == 0,
    ensures
        ({
            let ctx = Seq::new(6, |i: int| -1int);
            &&& ctx_ok(prog, ctx)
            &&& ctx_marks(prog, ctx)
            &&& crate::vm::spec::no_recurse(prog)
            &&& crate::vm::spec_vlb::no_vlb(prog)
            &&& crate::vm::spec::no_skip_name(prog)
            &&& crate::vm::spec_csm::csm_ok(prog)
            &&& !crate::vm::spec::no_mark(prog)
            &&& crate::vm::spec_csm::vm_run_csm(prog, ctx, v, last, c, Seq::empty(), fuel)
                == crate::vm::spec::vm_run_cm(prog, v, last, c, Seq::empty(), fuel)
        }),
{
    let ctx = Seq::new(6, |i: int| -1int);
    let is = prog.insts@;
    assert(is.len() == 6);
    assert(mark_name(prog, 1) is Some);
    assert(!crate::vm::spec::no_mark(prog));
    assert forall|k: int| 0 <= k < 6 implies !(#[trigger] is[k] is LookStart) && !(is[k] is Recurse) && !(
    is[k] is GroupEnd) && verb_kind(prog, k) is None by {
        if k == 1 {
            assert(is[1] == Inst::Verb { verb, name: Some(0) });
        }
    }
    assert forall|k: int| 0 <= k < 6 implies #[trigger] ctx_at(prog, ctx, k) by {
        reveal(ctx_moves);
        reveal(ctx_bodies);
        assert(ctx[k] == -1);
        assert(at_ctx(prog, ctx, -1, k + 1) || k == 5);
        assert forall|s: int| !#[trigger] in_look_g(prog, s, k) by {
            if 0 <= s < 6 {
                assert(!(prog.insts@[s] is LookStart));
            }
            assert(!look_g_at(prog, s));
            assert(!crate::vm::spec::look_c_at(prog, s));
            assert(!look_gc_at(prog, s));
            reveal(in_look_g);
        }
        if k == 0 {
            assert(at_ctx(prog, ctx, -1, 4));
        }
    }
    assert(ctx_ok(prog, ctx));
    assert(ctx_marks(prog, ctx)) by {
        assert forall|k: int| 0 <= k < 6 && #[trigger] mark_name(prog, k) is Some implies at_ctx(
            prog,
            ctx,
            ctx[k],
            k + 1,
        ) by {
            assert(k == 1);
        }
    }
    assert(crate::vm::spec::no_recurse(prog));
    assert(crate::vm::spec_vlb::no_vlb(prog));
    assert(crate::vm::spec::no_skip_name(prog));
    assert(crate::vm::spec::no_xg(prog));
    assert(crate::vm::spec::no_co(prog));
    assert(crate::vm::spec_napl::no_napl(prog));
    assert(crate::vm::spec_scs::no_scs(prog));
    assert(crate::vm::spec_csm::csm_ok(prog));
    crate::vm::spec_csm::lemma_run_csm_start(prog, ctx, v, last, c, fuel);
}

} // verus!
