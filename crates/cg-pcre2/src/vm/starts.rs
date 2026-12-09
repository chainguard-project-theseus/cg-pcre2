//! The start-of-match facts the gate uses (`driver::Gate`), checked over
//! the program's own automaton (verus/theorems/SO1.md, stage 2).
//!
//! Each checker takes a candidate fact, from the study pass or the IR,
//! and confirms it against the moves of `A(prog)` ([`super::witness`]):
//!
//! - [`min_dist`] computes a lower bound on the units any path to
//!   "matched" consumes (a shortest-path pass), then checks every move
//!   against it;
//! - [`starts_check`]: every path to "matched" consumes a unit, and the
//!   first one it consumes is in the bitmap;
//! - [`lead_check`]: the first units of every path to "matched" are the
//!   lead's, one pair per position;
//! - [`req_check`]: every path to "matched" consumes the required unit or
//!   its other case (the linear engine's, `Linear::prove_required`).
//!
//! The passes that compute the distances and the sets of instructions
//! are not trusted: what is proved is the check that follows them, a
//! local test of every move ([`min_at`], [`start_at`], [`lead_at`],
//! [`req_at`]), and that a fact closed under the moves holds of every
//! match ([`super::witness::lemma_reach_closed`]). A check that fails
//! drops the fact, which only costs the gate a rejection it could have
//! made (the required unit's: the linear engine's scan for the unit).

use super::prog::{Class, Inst, LookKind, Program, Verb};
#[cfg(verus_keep_ghost)]
use super::witness::{
    bodies_closed, body_end, excluded, in_body, is_accept, plain_look, returns_after, succ,
};
#[cfg(verus_keep_ghost)]
use super::witness::{
    closed_under, edge, item_move, lemma_reach_closed, matched, matched_pc, run_move, unit, width,
    wt_prog,
};
use cg_pcre2_syntax::Width;
use cg_pcre2_syntax::units::CodeUnit;
use vstd::prelude::*;

verus! {

/// "Not reached" in [`min_dist`]'s distances.
pub(crate) const INF: usize = usize::MAX;

/// The largest distance [`min_dist`] keeps: a longer one is kept as this,
/// which is still a lower bound.
const CAP: usize = 0xffff_ffff;

/// The passes the fixpoints take at most before a checker gives up.
const PASSES: usize = 64;

// ---- the facts ----

/// Every match of an attempt at `at` over `s` ends at least `m` units
/// after it.
pub(crate) open spec fn min_holds<U: CodeUnit>(p: &Program<U>, m: int) -> bool {
    forall|s: Seq<U>, at: int, e: int|
        0 <= at <= s.len() && #[trigger] matched(p, s, at, e) ==> at + m <= e <= s.len()
}

/// Bit `c` of a 256-bit map (`driver::in_bitmap`).
pub(crate) open spec fn bit_has(bits: [u8; 32], c: u8) -> bool {
    bits[(c / 8) as int] & (1u8 << (c & 7)) != 0
}

/// A unit of any width in a 256-bit map: one above 255 tests bit 255
/// (`driver::in_bitmap_wide`).
pub(crate) open spec fn wide_has(bits: [u8; 32], v: u32) -> bool {
    bit_has(
        bits,
        if v < 256 {
            v as u8
        } else {
            255u8
        },
    )
}

/// Every match of an attempt at `at` consumes a unit, the first in
/// `bits`.
pub(crate) open spec fn starts_hold<U: CodeUnit>(p: &Program<U>, bits: [u8; 32]) -> bool {
    forall|s: Seq<U>, at: int, e: int|
        0 <= at <= s.len() && #[trigger] matched(p, s, at, e) ==> at < s.len() && wide_has(bits, unit(s, at))
}

/// Unit `v` is one of the pair.
pub(crate) open spec fn pair_has(pair: (u8, u8), v: u32) -> bool {
    v == pair.0 as u32 || v == pair.1 as u32
}

/// Every match of an attempt at `at` starts with the lead's units: the
/// unit `i` places on is one of `lead[i]`.
pub(crate) open spec fn lead_holds<U: CodeUnit>(p: &Program<U>, lead: Seq<(u8, u8)>) -> bool {
    &&& forall|s: Seq<U>, at: int, e: int|
        0 <= at <= s.len() && #[trigger] matched(p, s, at, e) ==> at + lead.len() <= s.len()
    &&& forall|s: Seq<U>, at: int, e: int, i: int|
        0 <= at <= s.len() && #[trigger] matched(p, s, at, e) && 0 <= i < lead.len() ==> pair_has(
            lead[i],
            #[trigger] unit(s, at + i),
        )
}

// ---- helpers ----

/// A move goes forward, and never past the subject.
pub(crate) proof fn lemma_edge_forward<U: CodeUnit>(p: &Program<U>, s: Seq<U>, pc: int, pos: int, pc2: int, pos2: int)
    requires
        edge(p, s, pc, pos, pc2, pos2),
    ensures
        pos <= pos2 <= s.len(),
{
    reveal(edge);
}

/// The program is one the witness invariant covers ([`wt_prog`]): no
/// recursion, and every lookaround (a positive `(*scan_substring:)`
/// included) has a body that keeps control inside it, with each lookaround
/// in it ending before it does.
pub(crate) fn wt_check<U>(p: &Program<U>) -> (r: bool)
    ensures
        r ==> wt_prog(p),
{
    reveal(wt_prog);
    let mut k: usize = 0;
    let mut looks = false;
    while k < p.insts.len()
        invariant
            forall|j: int| 0 <= j < k ==> !excluded(#[trigger] p.insts@[j]),
            !looks ==> forall|j: int| 0 <= j < k ==> !plain_look(#[trigger] p.insts@[j]),
        decreases p.insts@.len() - k,
    {
        if is_excluded(&p.insts[k]) {
            proof {
                reveal(wt_prog);
                assert(excluded(p.insts@[k as int]));
            }
            return false;
        }
        looks = looks || is_plain_look(&p.insts[k]);
        k += 1;
    }
    // Without a lookaround there is no body to walk.
    !looks || bodies_check(p)
}

/// [`excluded`], decided.
fn is_excluded(i: &Inst) -> (r: bool)
    ensures
        r == excluded(*i),
{
    (matches!(i, Inst::LookStart { .. }) && !is_plain_look(i)) || matches!(i, Inst::Recurse { .. } | Inst::GroupEnd { .. })
}

/// [`plain_look`], decided.
fn is_plain_look(i: &Inst) -> (r: bool)
    ensures
        r == plain_look(*i),
{
    match *i {
        Inst::LookStart { look, .. } => !(matches!(look.kind, LookKind::ScanSubstring { .. }) && look.negated),
        _ => false,
    }
}

/// Where a lookaround goes on after its `LookEnd`.
pub(crate) open spec fn look_next(i: Inst) -> int {
    body_end(i) + 1
}

/// Where a lookaround goes on otherwise: its condition's "no"
/// branch, or after its `LookEnd` again.
pub(crate) open spec fn look_alt(i: Inst) -> int {
    match i {
        Inst::LookStart { end, cond_no, .. } => match cond_no {
            Some(no) => no as int,
            None => end + 1,
        },
        _ => 0,
    }
}

/// [`look_next`] and [`look_alt`] of a lookaround [`plain_look`] covers; `None` for any
/// other instruction, or past `usize::MAX`.
fn look_exits(i: &Inst) -> (r: Option<(usize, usize)>)
    ensures
        r matches Some((a, b)) ==> plain_look(*i) && a == look_next(*i) && b == look_alt(*i),
        r is None ==> !plain_look(*i) || look_next(*i) > usize::MAX,
{
    if !is_plain_look(i) {
        return None;
    }
    match *i {
        Inst::LookStart { end, cond_no, .. } => {
            let next = ix(end).checked_add(1)?;
            let alt = match cond_no {
                Some(no) => ix(no),
                None => next,
            };
            Some((next, alt))
        },
        _ => None,
    }
}

/// `(*ACCEPT)`, decided.
fn is_accept_inst(i: &Inst) -> (r: bool)
    ensures
        r == is_accept(*i),
{
    matches!(i, Inst::Verb { verb: Verb::Accept, .. })
}

/// Two instructions (or "matched") that every target of `A`'s moves from
/// `k` is one of ([`succ`]); `k` itself when there is none. `None` past
/// `usize::MAX`.
fn succs<U>(p: &Program<U>, k: usize) -> (r: Option<(usize, usize)>)
    requires
        k < p.insts@.len(),
        p.insts@.len() < usize::MAX - 2,
    ensures
        r matches Some((a, b)) ==> forall|t: int| #[trigger] succ(p, k as int, t) ==> t == a || t == b,
{
    let n = p.insts.len();
    let i = &p.insts[k];
    if i.is_repeatable_possessive() {
        return Some((k + 1, k + 1));
    }
    match *i {
        Inst::Split { first, second } => Some((ix(first), ix(second))),
        Inst::Jump(t) => Some((ix(t), ix(t))),
        Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => Some((k + 1, ix(exit))),
        Inst::Cond { no, .. } => Some((k + 1, ix(no))),
        Inst::Match | Inst::Verb { verb: Verb::Accept, .. } => Some((n, n)),
        Inst::Fail | Inst::LookEnd => Some((k, k)),
        Inst::Recurse { target, .. } => Some((ix(target), ix(target))),
        // A return goes to every return site of its group.
        Inst::GroupEnd { .. } => None,
        Inst::RepeatOne { .. } => Some((k + 2, k + 2)),
        Inst::LookStart { .. } => match look_exits(i) {
            Some(e) => Some(e),
            None => if is_plain_look(i) {
                None
            } else {
                Some((k, k))
            },
        },
        _ => Some((k + 1, k + 1)),
    }
}

/// The lookarounds whose bodies hold instruction `k`, outermost first, as
/// `(LookStart, LookEnd)` pairs: each a lookaround [`plain_look`] covers,
/// each body inside the one before.
pub(crate) open spec fn open_at<U>(p: &Program<U>, open: Seq<(usize, usize)>, k: int) -> bool {
    &&& forall|i: int|
        0 <= i < open.len() ==> {
            &&& (#[trigger] open[i]).1 < p.insts@.len()
            &&& plain_look(p.insts@[open[i].0 as int])
            &&& open[i].1 as int == body_end(p.insts@[open[i].0 as int])
            &&& open[i].0 < k <= open[i].1
        }
    &&& forall|i: int, j: int|
        0 <= i < j < open.len() ==> (#[trigger] open[i]).0 < (#[trigger] open[j]).0 && open[j].1 < open[i].1
}

/// The lookaround at `s` is one of `open`'s.
pub(crate) open spec fn on(open: Seq<(usize, usize)>, s: int) -> bool {
    exists|i: int| 0 <= i < open.len() && #[trigger] open[i].0 == s
}

/// The innermost lookaround open at `k` lies inside every one on `open`.
proof fn lemma_innermost<U>(p: &Program<U>, open: Seq<(usize, usize)>, k: int, s: int)
    requires
        open_at(p, open, k),
        on(open, s),
    ensures
        open.len() > 0,
        s <= open.last().0,
        open.last().1 as int <= body_end(p.insts@[s]),
{
    let i = choose|i: int| 0 <= i < open.len() && #[trigger] open[i].0 == s;
    let m = open.len() - 1;
    if i < m {
        assert(open[i].0 < open[m].0 && open[m].1 < open[i].1);
    }
    assert(open[i].1 as int == body_end(p.insts@[open[i].0 as int]));
}

/// [`bodies_closed`], decided in one pass over the program. The
/// lookarounds open at each instruction are kept on a stack; the
/// instruction's targets are checked against the innermost body alone,
/// which lies inside every other that holds it, and a lookaround that
/// starts there against the innermost's end. Each instruction is visited
/// once and each lookaround pushed and popped once, so the walk is linear
/// in the program's length whatever the nesting (a caller may raise the
/// parens nest limit).
#[verifier::spinoff_prover]
fn bodies_check<U>(p: &Program<U>) -> (r: bool)
    ensures
        r ==> bodies_closed(p),
{
    let n = p.insts.len();
    if n >= usize::MAX - 2 {
        return false;
    }
    let mut open: Vec<(usize, usize)> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant
            n == p.insts@.len(),
            n < usize::MAX - 2,
            k <= n,
            open_at(p, open@, k as int),
            holds_open(p, open@, k as int),
            forall|s: int|
                0 <= s < k && plain_look(#[trigger] p.insts@[s]) ==> s < body_end(p.insts@[s]) < n
                    && p.insts@[body_end(p.insts@[s])] is LookEnd,
            forall|s: int, j: int, t: int|
                0 <= s < n && plain_look(p.insts@[s]) && #[trigger] in_body(p, s, j) && j < k && !is_accept(p.insts@[j])
                    && #[trigger] succ(p, j, t) ==> in_body(p, s, t),
            forall|s: int, j: int|
                0 <= s < n && plain_look(p.insts@[s]) && #[trigger] in_body(p, s, j) && j < k && plain_look(p.insts@[j])
                    ==> body_end(p.insts@[j]) < body_end(p.insts@[s]),
        decreases n - k,
    {
        count_step();
        let depth = open.len();
        let ghost before = open@;
        // The targets stay in the innermost body that holds `k`.
        if depth > 0 && !is_accept_inst(&p.insts[k]) {
            let (s, e) = open[depth - 1];
            match succs(p, k) {
                Some((a, b)) => {
                    if !(s < a && a <= e && s < b && b <= e) {
                        return false;
                    }
                },
                None => return false,
            }
        }
        proof {
            assert forall|s: int, t: int|
                0 <= s < n && plain_look(p.insts@[s]) && #[trigger] in_body(p, s, k as int) && !is_accept(
                    p.insts@[k as int],
                ) && #[trigger] succ(p, k as int, t) implies in_body(p, s, t) by {
                lemma_innermost(p, before, k as int, s);
            }
        }
        // A lookaround that starts here ends before the innermost body does.
        if is_plain_look(&p.insts[k]) {
            let e = match p.insts[k] {
                Inst::LookStart { end, .. } => ix(end),
                _ => return false,
            };
            if !(k < e && e < n && matches!(p.insts[e], Inst::LookEnd)) {
                return false;
            }
            if depth > 0 && e >= open[depth - 1].1 {
                return false;
            }
            proof {
                assert forall|s: int|
                    0 <= s < n && plain_look(p.insts@[s]) && #[trigger] in_body(p, s, k as int) implies body_end(
                        p.insts@[k as int],
                    ) < body_end(p.insts@[s]) by {
                    lemma_innermost(p, before, k as int, s);
                }
            }
            // The stack is as deep as the pattern nests, so it grows only
            // within what the allocator grants (design 6, rule 7); refused,
            // the check fails, which costs the pattern its gate and nothing
            // else.
            if !open_room(&mut open) {
                return false;
            }
            crate::budget::push_within(&mut open, (k, e));
            proof {
                assert(open@[open@.len() - 1].0 == k);
            }
        }
        proof {
            assert forall|s: int|
                0 <= s <= k && plain_look(#[trigger] p.insts@[s]) && k + 1 <= body_end(p.insts@[s]) implies on(
                open@,
                s,
            ) by {
                if s < k {
                    let i = choose|i: int| 0 <= i < before.len() && #[trigger] before[i].0 == s;
                    assert(open@[i] == before[i]);
                } else {
                    assert(open@[open@.len() - 1].0 == k);
                }
            }
        }
        // The bodies that end at `k` close.
        close_bodies::<U>(Ghost(p), &mut open, k);
        k += 1;
    }
    true
}

/// `open` as [`open_at`] has it at `k`, but with the lookaround at `k` itself
/// on top and the bodies that end at `k` not yet closed.
pub(crate) open spec fn open_through<U>(p: &Program<U>, open: Seq<(usize, usize)>, k: int) -> bool {
    &&& forall|i: int|
        0 <= i < open.len() ==> {
            &&& (#[trigger] open[i]).1 < p.insts@.len()
            &&& plain_look(p.insts@[open[i].0 as int])
            &&& open[i].1 as int == body_end(p.insts@[open[i].0 as int])
            &&& open[i].0 <= k <= open[i].1
        }
    &&& forall|i: int, j: int|
        0 <= i < j < open.len() ==> (#[trigger] open[i]).0 < (#[trigger] open[j]).0 && open[j].1 < open[i].1
}

/// Every lookaround before `k` whose body holds `k` is on `open`.
pub(crate) open spec fn holds_open<U>(p: &Program<U>, open: Seq<(usize, usize)>, k: int) -> bool {
    forall|s: int| 0 <= s < k && plain_look(#[trigger] p.insts@[s]) && k <= body_end(p.insts@[s]) ==> on(open, s)
}

/// Pops the bodies on `open` that end at `k`, leaving the lookarounds open
/// at `k + 1`.
fn close_bodies<U>(Ghost(p): Ghost<&Program<U>>, open: &mut Vec<(usize, usize)>, k: usize)
    requires
        k < p.insts@.len(),
        open_through(p, old(open)@, k as int),
        holds_open(p, old(open)@, k + 1),
    ensures
        open_at(p, final(open)@, k + 1),
        holds_open(p, final(open)@, k + 1),
{
    while !open.is_empty() && open[open.len() - 1].1 <= k
        invariant
            k < p.insts@.len(),
            open_through(p, open@, k as int),
            holds_open(p, open@, k + 1),
        decreases open@.len(),
    {
        count_step();
        let ghost was = open@;
        open.pop();
        proof {
            assert forall|s: int|
                0 <= s < k + 1 && plain_look(#[trigger] p.insts@[s]) && k + 1 <= body_end(p.insts@[s]) implies on(
                open@,
                s,
            ) by {
                let i = choose|i: int| 0 <= i < was.len() && #[trigger] was[i].0 == s;
                assert(i != was.len() - 1);
                assert(open@[i] == was[i]);
            }
        }
    }
    proof {
        if open@.len() > 0 {
            let m = open@.len() - 1;
            assert forall|i: int| 0 <= i < open@.len() implies k < (#[trigger] open@[i]).1 by {
                if i < m {
                    assert(open@[m].1 < open@[i].1);
                }
            }
        }
    }
}

/// One step of [`bodies_check`]'s walk, which the tests count.
#[cfg(not(test))]
#[inline(always)]
fn count_step() {
}

/// Room in `v` for one more entry, or `false` when the allocator refuses
/// it (or the tests do, [`stack_refused`]).
fn open_room<T>(v: &mut Vec<T>) -> (r: bool)
    ensures
        final(v)@ == old(v)@,
        r ==> final(v)@.len() < crate::budget::spec_capacity(final(v)),
{
    !stack_refused() && crate::budget::reserve_one(v).is_ok()
}

/// Room in `v` for `n` more entries, or `false` when the allocator refuses
/// it. A checker's table is as long as the program, so it is reserved
/// with `try_reserve` (design 6, rule 7), and a checker that cannot get
/// one drops its fact, which is always sound.
fn table_room<T>(v: &mut Vec<T>, n: usize) -> (r: bool)
    ensures
        final(v)@ == old(v)@,
        r ==> crate::budget::spec_capacity(final(v)) >= old(v)@.len() + n,
{
    if table_refused() {
        return false;
    }
    crate::budget::try_reserve_exact(v, n).is_ok()
}

/// Whether the tests refuse the checkers' tables ([`table_room`]).
#[cfg(not(test))]
#[inline(always)]
fn table_refused() -> bool {
    false
}

/// Whether the tests refuse the body walk's stack ([`open_room`]).
#[cfg(not(test))]
#[inline(always)]
fn stack_refused() -> bool {
    false
}

/// A `u32` operand as an index.
fn ix(v: u32) -> (r: usize)
    ensures
        r == v,
{
    v as usize
}

/// [`super::witness::width`], computed: a literal's length, or one.
fn item_width<U>(p: &Program<U>, i: &Inst) -> (r: usize)
    ensures
        r == width(p, *i),
{
    match *i {
        Inst::Literal(l) => {
            let l = ix(l);
            if l < p.literals.len() {
                p.literals[l].len()
            } else {
                1
            }
        },
        _ => 1,
    }
}

// ---- the minimum length ----

/// `d[t]` is reached, and at most `x + w`.
pub(crate) open spec fn le_at(d: Seq<usize>, t: int, x: int, w: int) -> bool {
    0 <= t < d.len() && d[t] < INF && d[t] as int <= x + w
}

/// The weight a `RepeatOne` with minimum `min` and item `i` moves by at
/// least: nothing in UTF mode, where [`run_move`] states no width.
pub(crate) open spec fn run_weight<U>(p: &Program<U>, min: u32, i: Inst) -> int {
    if p.utf {
        0
    } else {
        min * width(p, i)
    }
}

/// Every move from `pc` keeps `d` a lower bound: the distance of where
/// it goes is at most `pc`'s plus what the move consumes at least.
pub(crate) open spec fn min_at<U>(p: &Program<U>, d: Seq<usize>, pc: int) -> bool {
    let n = p.insts@.len() as int;
    let x = d[pc] as int;
    d[pc] < INF ==> {
        let i = p.insts@[pc];
        if i.repeatable_possessive() {
            le_at(d, pc + 1, x, width(p, i))
        } else {
            match i {
                Inst::Split { first, second } => le_at(d, first as int, x, 0) && le_at(d, second as int, x, 0),
                Inst::Jump(t) => le_at(d, t as int, x, 0),
                Inst::Repeat { exit, .. } => le_at(d, pc + 1, x, 0) && le_at(d, exit as int, x, 0),
                Inst::NullCheck { exit, .. } => le_at(d, pc + 1, x, 0) && le_at(d, exit as int, x, 0),
                Inst::Cond { no, .. } => le_at(d, pc + 1, x, 0) && le_at(d, no as int, x, 0),
                Inst::Match => le_at(d, n, x, 0),
                Inst::Verb { verb: Verb::Accept, .. } => le_at(d, n, x, 0),
                Inst::Fail => true,
                Inst::RepeatOne { min, .. } => pc + 1 < n && le_at(d, pc + 2, x, run_weight(p, min, p.insts@[pc + 1])),
                Inst::LookStart { .. } => !plain_look(i) || (le_at(d, look_next(i), x, 0) && le_at(d, look_alt(i), x, 0)),
                Inst::Recurse { target, .. } => le_at(d, target as int, x, 0),
                Inst::GroupEnd { group } => le_at(d, pc + 1, x, 0) && forall|t: int|
                    #[trigger] returns_after(p, t, group) ==> le_at(d, t, x, 0),
                Inst::LookEnd => true,
                _ => le_at(d, pc + 1, x, 0),
            }
        }
    }
}

/// `d[t] <= x + w`, decided (a sum past `usize::MAX` bounds every `d[t]`).
fn le_ok(d: &[usize], t: usize, x: usize, w: usize) -> (r: bool)
    ensures
        r ==> le_at(d@, t as int, x as int, w as int),
{
    if t >= d.len() || d[t] == INF {
        return false;
    }
    match x.checked_add(w) {
        Some(v) => d[t] <= v,
        None => true,
    }
}

/// `min * width`, or `usize::MAX` past it (which bounds every distance).
fn run_w<U>(p: &Program<U>, min: u32, i: &Inst) -> (r: usize)
    ensures
        r as int <= run_weight(p, min, *i),
{
    if p.utf {
        return 0;
    }
    let w = item_width(p, i);
    match ix(min).checked_mul(w) {
        Some(v) => v,
        None => {
            proof {
                assert((min as int) * (w as int) > usize::MAX);
            }
            usize::MAX
        },
    }
}

/// [`min_at`], decided.
fn check_min<U>(p: &Program<U>, d: &[usize], pc: usize) -> (r: bool)
    requires
        pc < p.insts@.len(),
        d@.len() == p.insts@.len() + 1,
    ensures
        r ==> min_at(p, d@, pc as int),
{
    let n = p.insts.len();
    let x = d[pc];
    if x == INF {
        return true;
    }
    let i = &p.insts[pc];
    if i.is_repeatable_possessive() {
        return le_ok(d, pc + 1, x, item_width(p, i));
    }
    match *i {
        Inst::Split { first, second } => le_ok(d, ix(first), x, 0) && le_ok(d, ix(second), x, 0),
        Inst::Jump(t) => le_ok(d, ix(t), x, 0),
        Inst::Repeat { exit, .. } => le_ok(d, pc + 1, x, 0) && le_ok(d, ix(exit), x, 0),
        Inst::NullCheck { exit, .. } => le_ok(d, pc + 1, x, 0) && le_ok(d, ix(exit), x, 0),
        Inst::Cond { no, .. } => le_ok(d, pc + 1, x, 0) && le_ok(d, ix(no), x, 0),
        Inst::Match => le_ok(d, n, x, 0),
        Inst::Verb { verb: Verb::Accept, .. } => le_ok(d, n, x, 0),
        Inst::Fail => true,
        Inst::RepeatOne { min, .. } => {
            if pc + 1 >= n {
                return false;
            }
            let w = run_w(p, min, &p.insts[pc + 1]);
            le_ok(d, pc + 2, x, w)
        },
        Inst::LookStart { .. } => match look_exits(i) {
            Some((a, b)) => le_ok(d, a, x, 0) && le_ok(d, b, x, 0),
            None => !is_plain_look(i),
        },
        Inst::Recurse { target, .. } => le_ok(d, ix(target), x, 0),
        Inst::GroupEnd { group } => le_ok(d, pc + 1, x, 0) && min_returns(p, d, x, group),
        Inst::LookEnd => true,
        _ => le_ok(d, pc + 1, x, 0),
    }
}

/// Lowers `d[t]` to `v` if that is lower; whether it changed.
fn lower(d: &mut Vec<usize>, t: usize, v: usize) -> (r: bool)
    ensures
        final(d)@.len() == old(d)@.len(),
        final(d)@ == if t < old(d)@.len() && v < old(d)@[t as int] {
            old(d)@.update(t as int, v)
        } else {
            old(d)@
        },
{
    if t < d.len() && v < d[t] {
        d.set(t, v);
        return true;
    }
    false
}

/// `x + w`, kept at most [`CAP`].
fn plus(x: usize, w: usize) -> usize {
    match x.checked_add(w) {
        Some(v) => if v < CAP {
            v
        } else {
            CAP
        },
        None => CAP,
    }
}

/// One pass of the shortest-path relaxation over every instruction;
/// whether any distance fell.
fn relax_pass<U>(p: &Program<U>, d: &mut Vec<usize>) -> (r: bool)
    requires
        old(d)@.len() == p.insts@.len() + 1,
    ensures
        final(d)@.len() == old(d)@.len(),
{
    let n = p.insts.len();
    let mut changed = false;
    let mut pc: usize = 0;
    while pc < n
        invariant
            d@.len() == n + 1,
            n == p.insts@.len(),
        decreases n - pc,
    {
        let x = d[pc];
        if x != INF {
            let i = &p.insts[pc];
            if i.is_repeatable_possessive() {
                changed = lower(d, pc + 1, plus(x, item_width(p, i))) || changed;
            } else {
                match *i {
                    Inst::Split { first, second } => {
                        changed = lower(d, ix(first), x) || changed;
                        changed = lower(d, ix(second), x) || changed;
                    },
                    Inst::Jump(t) => {
                        changed = lower(d, ix(t), x) || changed;
                    },
                    Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => {
                        changed = lower(d, pc + 1, x) || changed;
                        changed = lower(d, ix(exit), x) || changed;
                    },
                    Inst::Cond { no, .. } => {
                        changed = lower(d, pc + 1, x) || changed;
                        changed = lower(d, ix(no), x) || changed;
                    },
                    Inst::Match | Inst::Verb { verb: Verb::Accept, .. } => {
                        changed = lower(d, n, x) || changed;
                    },
                    Inst::LookStart { .. } => {
                        if let Some((a, b)) = look_exits(i) {
                            changed = lower(d, a, x) || changed;
                            changed = lower(d, b, x) || changed;
                        }
                    },
                    Inst::Recurse { target, .. } => {
                        changed = lower(d, ix(target), x) || changed;
                    },
                    Inst::GroupEnd { group } => {
                        changed = lower(d, pc + 1, x) || changed;
                        changed = lower_returns(p, d, x, group) || changed;
                    },
                    Inst::Fail | Inst::LookEnd => {},
                    Inst::RepeatOne { min, .. } => {
                        if pc + 1 < n {
                            let w = run_w(p, min, &p.insts[pc + 1]);
                            changed = lower(d, pc.saturating_add(2), plus(x, w)) || changed;
                        }
                    },
                    _ => {
                        changed = lower(d, pc + 1, x) || changed;
                    },
                }
            }
        }
        pc += 1;
    }
    changed
}

/// The fewest units a match of `p` consumes, at least: a shortest-path
/// pass over `A(p)`, checked move by move. `None` when the passes do not
/// settle or the check fails.
pub(crate) fn min_dist<U: CodeUnit>(p: &Program<U>) -> (r: Option<usize>)
    ensures
        r matches Some(m) ==> min_holds(p, m as int),
{
    let n = p.insts.len();
    if n >= usize::MAX - 2 {
        return None;
    }
    let mut d: Vec<usize> = Vec::new();
    if !table_room(&mut d, n + 1) {
        return None;
    }
    let mut k: usize = 0;
    while k <= n
        invariant
            d@.len() == k,
            crate::budget::spec_capacity(&d) >= n + 1,
            k <= n + 1,
            n < usize::MAX - 2,
        decreases n + 1 - k,
    {
        crate::budget::push_within(&mut d, INF);
        k += 1;
    }
    d.set(0, 0);
    // A pass in program order settles a program whose moves run forward,
    // so the check follows each pass: a check that holds is the proof, and
    // only one that fails after a pass that lowered a distance calls for
    // another pass.
    let mut pass: usize = 0;
    while pass < PASSES
        invariant
            d@.len() == n + 1,
            n == p.insts@.len(),
        decreases PASSES - pass,
    {
        let changed = relax_pass(p, &mut d);
        if d[0] == 0 && min_checks(p, d.as_slice()) {
            let m = if d[n] == INF {
                CAP
            } else {
                d[n]
            };
            proof {
                lemma_min_holds(p, d@, m as int);
            }
            return Some(m);
        }
        if !changed {
            return None;
        }
        pass += 1;
    }
    None
}

/// [`min_at`] at every instruction, decided.
fn min_checks<U>(p: &Program<U>, d: &[usize]) -> (r: bool)
    requires
        d@.len() == p.insts@.len() + 1,
    ensures
        r ==> forall|q: int| 0 <= q < p.insts@.len() ==> min_at(p, d@, q),
{
    let n = p.insts.len();
    let mut pc: usize = 0;
    while pc < n
        invariant
            d@.len() == n + 1,
            n == p.insts@.len(),
            forall|q: int| 0 <= q < pc ==> min_at(p, d@, q),
        decreases n - pc,
    {
        if !check_min(p, d, pc) {
            return false;
        }
        pc += 1;
    }
    true
}

/// Distances that every move keeps a lower bound bound every match.
proof fn lemma_min_holds<U: CodeUnit>(p: &Program<U>, d: Seq<usize>, m: int)
    requires
        d.len() == p.insts@.len() + 1,
        d[0] == 0,
        forall|q: int| 0 <= q < p.insts@.len() ==> min_at(p, d, q),
        d[p.insts@.len() as int] < INF ==> m <= d[p.insts@.len() as int],
    ensures
        min_holds(p, m),
{
    reveal(edge);
    let n = p.insts@.len() as int;
    assert forall|s: Seq<U>, at: int, e: int| 0 <= at <= s.len() && #[trigger] matched(p, s, at, e) implies at + m <= e
        <= s.len() by {
        let f = |pc: int, pos: int| 0 <= pc <= n && d[pc] < INF && at + d[pc] <= pos <= s.len();
        assert forall|pc: int, pos: int, pc2: int, pos2: int| #[trigger] edge(p, s, pc, pos, pc2, pos2) && f(pc, pos) implies f(
            pc2,
            pos2,
        ) by {
            assert(min_at(p, d, pc));
            lemma_edge_weight(p, d, s, pc, pos, pc2, pos2);
        }
        assert(closed_under(p, s, at, f));
        lemma_reach_closed(p, s, at, f, matched_pc(p), e);
    }
}

/// A move from `pc` consumes at least what [`min_at`] charges it, to an
/// instruction whose distance it bounds.
proof fn lemma_edge_weight<U: CodeUnit>(
    p: &Program<U>,
    d: Seq<usize>,
    s: Seq<U>,
    pc: int,
    pos: int,
    pc2: int,
    pos2: int,
)
    requires
        edge(p, s, pc, pos, pc2, pos2),
        min_at(p, d, pc),
        d.len() == p.insts@.len() + 1,
        d[pc] < INF,
    ensures
        0 <= pc2 < d.len(),
        d[pc2] < INF,
        d[pc2] as int <= d[pc] as int + (pos2 - pos),
        pos <= pos2 <= s.len(),
{
    reveal(edge);
    let i = p.insts@[pc];
    if i.repeatable_possessive() {
        assert(pos2 - pos >= width(p, i));
    } else if let Inst::RepeatOne { min, .. } = i {
        assert(run_move(p, s, p.insts@[pc + 1], min, pos, pos2));
        assert(pos2 - pos >= run_weight(p, min, p.insts@[pc + 1]));
    }
}

// ---- the first unit ----

/// The unit item `i` consumes first is in `bits`, whatever it is (outside
/// UTF mode): a `Char` or `CharCaseless`'s, a `Literal`'s first, a
/// `Class`'s members.
pub(crate) open spec fn first_in<U: CodeUnit>(p: &Program<U>, i: Inst, bits: [u8; 32]) -> bool {
    match i {
        Inst::Char(c) => wide_has(bits, c),
        Inst::CharCaseless(a, b) => wide_has(bits, a) && wide_has(bits, b),
        Inst::Literal(l) => (l as int) < p.literals@.len() && p.literals@[l as int]@.len() > 0 && wide_has(
            bits,
            p.literals@[l as int]@[0].spec_value(),
        ),
        Inst::Class(k) => (k as int) < p.classes@.len() && class_in(p.classes@[k as int], bits),
        Inst::CaselessSet(k) => (k as int) < p.sets@.len() && forall|v: u32| #[trigger] p.sets@[k as int]@.contains(v) ==> wide_has(bits, v),
        Inst::AnyNewline => forall|v: u32| #[trigger] super::witness::newline_first(p, v) && v <= U::MAX ==> wide_has(bits, v),
        _ => false,
    }
}

/// Every member of the class is in `bits` (a unit above 255 by bit 255).
pub(crate) open spec fn class_in(c: Class, bits: [u8; 32]) -> bool {
    forall|v: u32| #[trigger] super::verify::class_member(c, v) ==> wide_has(bits, v)
}

/// Every move from `pc`, where nothing has been consumed yet (`f[pc]`),
/// either consumes nothing and goes to an instruction in `f`, or
/// consumes first a unit in `bits`. "Matched" is never in `f`.
pub(crate) open spec fn start_at<U: CodeUnit>(p: &Program<U>, f: Seq<bool>, bits: [u8; 32], pc: int) -> bool {
    let n = p.insts@.len() as int;
    f[pc] ==> {
        let i = p.insts@[pc];
        if i.repeatable_possessive() {
            first_in(p, i, bits)
        } else {
            match i {
                Inst::Split { first, second } => in_set(f, first as int) && in_set(f, second as int),
                Inst::Jump(t) => in_set(f, t as int),
                Inst::Repeat { exit, .. } => in_set(f, pc + 1) && in_set(f, exit as int),
                Inst::NullCheck { exit, .. } => in_set(f, pc + 1) && in_set(f, exit as int),
                Inst::Cond { no, .. } => in_set(f, pc + 1) && in_set(f, no as int),
                Inst::Match => false,
                Inst::Verb { verb: Verb::Accept, .. } => false,
                Inst::Fail => true,
                // VS-propw: the view's `\p` consumes, with no first unit known.
                Inst::PropWide { .. } => false,
                Inst::RepeatOne { min, .. } => pc + 1 < n && !super::witness::first_item(p.insts@[pc + 1]) && first_in(p, p.insts@[pc + 1], bits) && (min == 0
                    ==> in_set(f, pc + 2)),
                Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefCaseless { .. }
                | Inst::BackrefListCaseless { .. } => false,
                Inst::LookStart { .. } => !plain_look(i) || (in_set(f, look_next(i)) && in_set(f, look_alt(i))),
                Inst::Recurse { target, .. } => in_set(f, target as int),
                Inst::GroupEnd { group } => in_set(f, pc + 1) && forall|t: int|
                    #[trigger] returns_after(p, t, group) ==> in_set(f, t),
                Inst::LookEnd => true,
                _ => in_set(f, pc + 1),
            }
        }
    }
}

/// `t` is an instruction (not "matched") in `f`.
pub(crate) open spec fn in_set(f: Seq<bool>, t: int) -> bool {
    0 <= t < f.len() - 1 && f[t]
}

/// [`in_set`], decided.
fn set_ok(f: &[bool], t: usize) -> (r: bool)
    requires
        f@.len() >= 1,
    ensures
        r == in_set(f@, t as int),
{
    t < f.len() - 1 && f[t]
}

/// [`wide_has`], decided.
pub(crate) fn wide_bit(bits: &[u8; 32], v: u32) -> (r: bool)
    ensures
        r == wide_has(*bits, v),
{
    let c: u8 = u8::try_from(v).unwrap_or(u8::MAX);
    proof {
        assert(c / 8 < 32) by (bit_vector);
        assert(c & 7 < 8) by (bit_vector);
    }
    bits[(c / 8) as usize] & (1u8 << (c & 7)) != 0
}

/// Whether `v` is in `c` ([`class_member`](super::verify::class_member)),
/// as the VM decides it; `None` when a property has no answer.
fn member_at(c: &Class, v: u32) -> (r: Option<bool>)
    ensures
        r matches Some(b) ==> b == super::verify::class_member(*c, v),
{
    let mut hit = c.bit(v);
    let mut i: usize = 0;
    while i < c.ranges.len() && !hit
        invariant
            i <= c.ranges@.len(),
            hit ==> c.has_bit(v) || super::verify::in_ranges(c.ranges@, v),
            !hit ==> !c.has_bit(v) && forall|k: int| 0 <= k < i ==> !(#[trigger] c.ranges@[k].0 <= v && v <= c.ranges@[k].1),
        decreases c.ranges.len() - i,
    {
        let (lo, hi) = c.ranges[i];
        hit = lo <= v && v <= hi;
        i += 1;
    }
    let mut j: usize = 0;
    while j < c.props.len() && !hit
        invariant
            j <= c.props@.len(),
            hit ==> c.has_bit(v) || super::verify::in_ranges(c.ranges@, v) || super::verify::in_props(c.props@, v),
            !hit ==> !c.has_bit(v) && !super::verify::in_ranges(c.ranges@, v) && forall|k: int|
                0 <= k < j ==> !#[trigger] super::verify::prop_spec(c.props@[k], v),
        decreases c.props.len() - j,
    {
        match super::unicode::prop_holds(&c.props[j], v) {
            Ok(b) => hit = b,
            Err(_) => return None,
        }
        proof {
            if hit {
                assert(super::verify::prop_spec(c.props@[j as int], v));
            }
        }
        j += 1;
    }
    Some(hit != c.negated)
}

/// [`class_in`], decided: every member below 256 is in `bits`, and bit
/// 255, which stands for the units above 255, is set when the class can
/// have one (it is negated, or has ranges or properties).
fn class_bits_in(c: &Class, bits: &[u8; 32]) -> (r: bool)
    ensures
        r ==> class_in(*c, *bits),
{
    let wide = c.negated || !c.ranges.is_empty() || !c.props.is_empty();
    if wide && !wide_bit(bits, 255) {
        return false;
    }
    let mut v: u32 = 0;
    while v < 256
        invariant
            wide == (c.negated || c.ranges@.len() > 0 || c.props@.len() > 0),
            wide ==> wide_has(*bits, 255),
            forall|u: u32| u < v && #[trigger] super::verify::class_member(*c, u) ==> wide_has(*bits, u),
        decreases 256 - v,
    {
        match member_at(c, v) {
            Some(m) => {
                if m && !wide_bit(bits, v) {
                    return false;
                }
            },
            None => return false,
        }
        v += 1;
    }
    proof {
        assert forall|u: u32| #[trigger] super::verify::class_member(*c, u) implies wide_has(*bits, u) by {
            if u >= 256 && !wide {
                assert(!c.has_bit(u));
                assert(!super::verify::in_ranges(c.ranges@, u));
                assert(!super::verify::in_props(c.props@, u));
            }
        }
    }
    true
}

/// Every member of `set` is in `bits`.
fn set_bits_in(set: &[u32], bits: &[u8; 32]) -> (r: bool)
    ensures
        r ==> forall|v: u32| #[trigger] set@.contains(v) ==> wide_has(*bits, v),
{
    let mut i: usize = 0;
    while i < set.len()
        invariant
            forall|j: int| 0 <= j < i ==> wide_has(*bits, #[trigger] set@[j]),
        decreases set.len() - i,
    {
        if !wide_bit(bits, set[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Every unit a `\R` starts with is in `bits`
/// ([`newline_first`](super::witness::newline_first)).
fn newline_bits_in<U: CodeUnit>(p: &Program<U>, bits: &[u8; 32]) -> (r: bool)
    ensures
        r ==> forall|v: u32| #[trigger] super::witness::newline_first(p, v) && v <= U::MAX ==> wide_has(*bits, v),
{
    proof {
        U::lemma_max();
    }
    // A byte is never LS or PS.
    let wide = !matches!(U::WIDTH, Width::W8);
    wide_bit(bits, 0x0a) && wide_bit(bits, 0x0d) && (!matches!(p.bsr, super::prog::Bsr::Unicode) || (wide_bit(bits, 0x0b)
        && wide_bit(bits, 0x0c) && wide_bit(bits, 0x85) && (!wide || (wide_bit(bits, 0x2028) && wide_bit(bits, 0x2029)))))
}

/// [`first_in`], decided.
fn first_bits<U: CodeUnit>(p: &Program<U>, i: &Inst, bits: &[u8; 32]) -> (r: bool)
    ensures
        r ==> first_in(p, *i, *bits),
{
    match *i {
        Inst::Char(c) => wide_bit(bits, c),
        Inst::CharCaseless(a, b) => wide_bit(bits, a) && wide_bit(bits, b),
        Inst::Literal(l) => {
            let l = ix(l);
            if l < p.literals.len() && !p.literals[l].is_empty() {
                wide_bit(bits, p.literals[l][0].value())
            } else {
                false
            }
        },
        Inst::Class(k) => {
            let k = ix(k);
            if k < p.classes.len() {
                class_bits_in(&p.classes[k], bits)
            } else {
                false
            }
        },
        Inst::CaselessSet(k) => {
            let k = ix(k);
            k < p.sets.len() && set_bits_in(p.sets[k].as_slice(), bits)
        },
        Inst::AnyNewline => newline_bits_in(p, bits),
        _ => false,
    }
}

/// [`start_at`], decided.
fn check_start<U: CodeUnit>(p: &Program<U>, f: &[bool], bits: &[u8; 32], pc: usize) -> (r: bool)
    requires
        pc < p.insts@.len(),
        f@.len() == p.insts@.len() + 1,
    ensures
        r ==> start_at(p, f@, *bits, pc as int),
{
    let n = p.insts.len();
    if !f[pc] {
        return true;
    }
    let i = &p.insts[pc];
    if i.is_repeatable_possessive() {
        return first_bits(p, i, bits);
    }
    match *i {
        Inst::Split { first, second } => set_ok(f, ix(first)) && set_ok(f, ix(second)),
        Inst::Jump(t) => set_ok(f, ix(t)),
        Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => set_ok(f, pc + 1) && set_ok(f, ix(exit)),
        Inst::Cond { no, .. } => set_ok(f, pc + 1) && set_ok(f, ix(no)),
        // VS-propw: as `start_at`, the view's `\p` is refused.
        Inst::Match | Inst::Verb { verb: Verb::Accept, .. } | Inst::PropWide { .. } => false,
        Inst::Fail => true,
        Inst::RepeatOne { min, .. } => {
            pc + 1 < n && !matches!(p.insts[pc + 1], Inst::CaselessSet(_) | Inst::AnyNewline) && first_bits(p, &p.insts[pc + 1], bits)
                && (min != 0 || set_ok(f, pc + 2))
        },
        Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefCaseless { .. }
        | Inst::BackrefListCaseless { .. } => false,
        Inst::LookStart { .. } => match look_exits(i) {
            Some((a, b)) => set_ok(f, a) && set_ok(f, b),
            None => !is_plain_look(i),
        },
        Inst::Recurse { target, .. } => set_ok(f, ix(target)),
        Inst::GroupEnd { group } => set_ok(f, pc + 1) && start_returns(p, f, group),
        Inst::LookEnd => true,
        _ => set_ok(f, pc + 1),
    }
}

/// Puts `t` in `f` if it is an instruction; whether it was not there.
fn mark(f: &mut Vec<bool>, t: usize) -> (r: bool)
    ensures
        final(f)@.len() == old(f)@.len(),
        final(f)@ == if t + 1 < old(f)@.len() {
            old(f)@.update(t as int, true)
        } else {
            old(f)@
        },
{
    if !f.is_empty() && t < f.len() - 1 && !f[t] {
        f.set(t, true);
        return true;
    }
    proof {
        if t + 1 < f@.len() {
            assert(f@ =~= f@.update(t as int, true));
        }
    }
    false
}

/// One pass of the closure of `f` under the moves that consume nothing;
/// whether it grew.
fn close_pass<U>(p: &Program<U>, f: &mut Vec<bool>) -> (r: bool)
    requires
        old(f)@.len() == p.insts@.len() + 1,
    ensures
        final(f)@.len() == old(f)@.len(),
{
    let n = p.insts.len();
    let mut grew = false;
    let mut pc: usize = 0;
    while pc < n
        invariant
            f@.len() == n + 1,
            n == p.insts@.len(),
        decreases n - pc,
    {
        if f[pc] {
            match p.insts[pc] {
                Inst::Split { first, second } => {
                    grew = mark(f, ix(first)) || grew;
                    grew = mark(f, ix(second)) || grew;
                },
                Inst::Jump(t) => {
                    grew = mark(f, ix(t)) || grew;
                },
                Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => {
                    grew = mark(f, pc + 1) || grew;
                    grew = mark(f, ix(exit)) || grew;
                },
                Inst::Cond { no, .. } => {
                    grew = mark(f, pc + 1) || grew;
                    grew = mark(f, ix(no)) || grew;
                },
                Inst::RepeatOne { min, .. } => {
                    if min == 0 {
                        grew = mark(f, pc.saturating_add(2)) || grew;
                    }
                },
                Inst::LookStart { .. } => {
                    if let Some((a, b)) = look_exits(&p.insts[pc]) {
                        grew = mark(f, a) || grew;
                        grew = mark(f, b) || grew;
                    }
                },
                Inst::Recurse { target, .. } => {
                    grew = mark(f, ix(target)) || grew;
                },
                Inst::GroupEnd { group } => {
                    grew = mark(f, pc + 1) || grew;
                    grew = mark_returns(p, f, group) || grew;
                },
                Inst::Match | Inst::Fail | Inst::Verb { verb: Verb::Accept, .. } | Inst::LookEnd => {},
                _ => {
                    if !p.insts[pc].is_repeatable_possessive() {
                        grew = mark(f, pc + 1) || grew;
                    }
                },
            }
        }
        pc += 1;
    }
    grew
}

/// The first instruction alone, the set [`close_pass`] closes into the
/// instructions an attempt reaches before it consumes a unit.
fn unconsumed_init<U>(p: &Program<U>) -> (r: Option<Vec<bool>>)
    ensures
        r matches Some(f) ==> f@.len() == p.insts@.len() + 1 && f@[0] && p.insts@.len() < usize::MAX - 2,
{
    let n = p.insts.len();
    if n == 0 || n >= usize::MAX - 2 {
        return None;
    }
    let mut f: Vec<bool> = Vec::new();
    if !table_room(&mut f, n + 1) {
        return None;
    }
    let mut k: usize = 0;
    while k <= n
        invariant
            f@.len() == k,
            crate::budget::spec_capacity(&f) >= n + 1,
            k <= n + 1,
            n < usize::MAX - 2,
            k > 0 ==> f@[0],
        decreases n + 1 - k,
    {
        crate::budget::push_within(&mut f, k == 0);
        k += 1;
    }
    Some(f)
}

/// Whether every match of `p` consumes a unit, the first one in `bits`:
/// [`starts_hold`]. Outside UTF mode only.
pub(crate) fn starts_check<U: CodeUnit>(p: &Program<U>, bits: &[u8; 32]) -> (r: bool)
    ensures
        r ==> starts_hold(p, *bits),
{
    if p.utf {
        return false;
    }
    let mut f = match unconsumed_init(p) {
        Some(f) => f,
        None => return false,
    };
    let n = p.insts.len();
    // As in `min_dist`, the check follows each closure pass.
    let mut pass: usize = 0;
    while pass < PASSES
        invariant
            f@.len() == n + 1,
            n == p.insts@.len(),
            n < usize::MAX - 2,
            !p.utf,
        decreases PASSES - pass,
    {
        let grew = close_pass(p, &mut f);
        if f[0] && !f[n] && start_checks(p, f.as_slice(), bits) {
            proof {
                lemma_starts_hold(p, f@, *bits);
            }
            return true;
        }
        if !grew {
            return false;
        }
        pass += 1;
    }
    false
}

/// [`start_at`] at every instruction, decided.
fn start_checks<U: CodeUnit>(p: &Program<U>, f: &[bool], bits: &[u8; 32]) -> (r: bool)
    requires
        f@.len() == p.insts@.len() + 1,
    ensures
        r ==> forall|q: int| 0 <= q < p.insts@.len() ==> start_at(p, f@, *bits, q),
{
    let n = p.insts.len();
    let mut pc: usize = 0;
    while pc < n
        invariant
            f@.len() == n + 1,
            n == p.insts@.len(),
            forall|q: int| 0 <= q < pc ==> start_at(p, f@, *bits, q),
        decreases n - pc,
    {
        if !check_start(p, f, bits, pc) {
            return false;
        }
        pc += 1;
    }
    true
}

/// The start bitmap of `p`, made from the program rather than checked
/// against a candidate (SO1 route B'): the instructions an attempt
/// reaches before it consumes a unit ([`close_pass`] to its fixpoint),
/// and the units each item reached there can consume first. The bitmap is
/// then checked move by move as [`starts_check`] checks a candidate, so
/// what is proved is [`starts_hold`], not that the union is the least
/// such bitmap. `None` where [`starts_check`] accepts no bitmap: in UTF
/// mode, and where a reached move matches without consuming, consumes
/// first a unit [`first_in`] does not bound (`.`, a negated character, a
/// property, a backreference), or repeats a `CaselessSet` or `\R`.
pub(crate) fn start_bits<U: CodeUnit>(p: &Program<U>) -> (r: Option<[u8; 32]>)
    ensures
        r matches Some(bits) ==> starts_hold(p, bits),
{
    if p.utf {
        return None;
    }
    let mut f = unconsumed_init(p)?;
    let n = p.insts.len();
    let mut pass: usize = 0;
    while pass < PASSES
        invariant
            f@.len() == n + 1,
            n == p.insts@.len(),
        decreases PASSES - pass,
    {
        if !close_pass(p, &mut f) {
            break;
        }
        pass += 1;
    }
    let bits = firsts(p, f.as_slice())?;
    if f[0] && !f[n] && start_checks(p, f.as_slice(), &bits) {
        proof {
            lemma_starts_hold(p, f@, bits);
        }
        return Some(bits);
    }
    None
}

/// The units the items reached in `f` can consume first, as
/// [`start_at`] asks of each: `None` where it asks what no bitmap gives.
fn firsts<U: CodeUnit>(p: &Program<U>, f: &[bool]) -> (r: Option<[u8; 32]>)
    requires
        f@.len() == p.insts@.len() + 1,
{
    let n = p.insts.len();
    let mut bits = [0u8; 32];
    let mut pc: usize = 0;
    while pc < n
        invariant
            f@.len() == n + 1,
            n == p.insts@.len(),
        decreases n - pc,
    {
        if f[pc] {
            let i = &p.insts[pc];
            if i.is_repeatable_possessive() {
                if !add_first(p, i, &mut bits) {
                    return None;
                }
            } else {
                match *i {
                    Inst::RepeatOne { .. } => {
                        if pc + 1 >= n || matches!(p.insts[pc + 1], Inst::CaselessSet(_) | Inst::AnyNewline)
                            || !add_first(p, &p.insts[pc + 1], &mut bits) {
                            return None;
                        }
                    },
                    Inst::Match | Inst::Verb { verb: Verb::Accept, .. } | Inst::Backref { .. } | Inst::BackrefList { .. }
                    | Inst::BackrefCaseless { .. } | Inst::BackrefListCaseless { .. } => return None,
                    _ => {},
                }
            }
        }
        pc += 1;
    }
    Some(bits)
}

/// Sets unit `v`'s bit (bit 255 for a unit above 255, as [`wide_has`]
/// reads it).
fn set_wide(bits: &mut [u8; 32], v: u32) {
    let c: u8 = u8::try_from(v).unwrap_or(u8::MAX);
    proof {
        assert(c / 8 < 32) by (bit_vector);
        assert(c & 7 < 8) by (bit_vector);
    }
    bits[(c / 8) as usize] |= 1u8 << (c & 7);
}

/// Adds the units item `i` can consume first to `bits`, as [`first_bits`]
/// reads them; `false` for an item it bounds no unit of.
fn add_first<U: CodeUnit>(p: &Program<U>, i: &Inst, bits: &mut [u8; 32]) -> (r: bool) {
    match *i {
        Inst::Char(c) => {
            set_wide(bits, c);
            true
        },
        Inst::CharCaseless(a, b) => {
            set_wide(bits, a);
            set_wide(bits, b);
            true
        },
        Inst::Literal(l) => {
            let l = ix(l);
            if l < p.literals.len() && !p.literals[l].is_empty() {
                set_wide(bits, p.literals[l][0].value());
                true
            } else {
                false
            }
        },
        Inst::Class(k) => {
            let k = ix(k);
            k < p.classes.len() && add_class(&p.classes[k], bits)
        },
        Inst::CaselessSet(k) => {
            let k = ix(k);
            if k >= p.sets.len() {
                return false;
            }
            let set = p.sets[k].as_slice();
            let mut j: usize = 0;
            while j < set.len()
                decreases set.len() - j,
            {
                set_wide(bits, set[j]);
                j += 1;
            }
            true
        },
        Inst::AnyNewline => {
            set_wide(bits, 0x0a);
            set_wide(bits, 0x0d);
            if matches!(p.bsr, super::prog::Bsr::Unicode) {
                set_wide(bits, 0x0b);
                set_wide(bits, 0x0c);
                set_wide(bits, 0x85);
                // A byte is never LS or PS.
                if !matches!(U::WIDTH, Width::W8) {
                    set_wide(bits, 0x2028);
                }
            }
            true
        },
        _ => false,
    }
}

/// Adds the class's members below 256 to `bits`, and bit 255 when it can
/// have one above 255, as [`class_bits_in`] reads them; `false` when a
/// property has no answer.
fn add_class(c: &Class, bits: &mut [u8; 32]) -> (r: bool) {
    if c.negated || !c.ranges.is_empty() || !c.props.is_empty() {
        set_wide(bits, 255);
    }
    let mut v: u32 = 0;
    while v < 256
        decreases 256 - v,
    {
        match member_at(c, v) {
            Some(true) => set_wide(bits, v),
            Some(false) => {},
            None => return false,
        }
        v += 1;
    }
    true
}

/// Every match of an attempt at `at` consumes a unit, one of the pair's:
/// the search's first code unit and its other case
/// (`driver::StartOpt::first`).
pub(crate) open spec fn first_holds<U: CodeUnit>(p: &Program<U>, pair: (u8, u8)) -> bool {
    forall|s: Seq<U>, at: int, e: int|
        0 <= at <= s.len() && #[trigger] matched(p, s, at, e) ==> at < s.len() && pair_has(pair, unit(s, at))
}

/// Every unit `U` can hold that `bits` has is one of the pair's.
pub(crate) open spec fn bits_in_pair<U: CodeUnit>(bits: [u8; 32], pair: (u8, u8)) -> bool {
    forall|v: u32| v <= U::MAX && #[trigger] wide_has(bits, v) ==> pair_has(pair, v)
}

/// The units of `bits` as a pair, when it has one or two: the first code
/// unit a start bitmap names. `None` for an empty bitmap, one of three
/// units or more, and, for a unit wider than a byte, one with bit 255,
/// which every unit above 255 tests too.
// The bitmap's units are below 256, so they fit a `u8`.
#[allow(clippy::cast_possible_truncation)]
pub(crate) fn bits_pair<U: CodeUnit>(bits: &[u8; 32]) -> (r: Option<(u8, u8)>)
    ensures
        r matches Some(pair) ==> bits_in_pair::<U>(*bits, pair),
{
    let mut a: Option<u8> = None;
    let mut b: Option<u8> = None;
    let mut v: u32 = 0;
    while v < 256
        invariant
            v <= 256,
            b is Some ==> a is Some,
            forall|u: u32|
                u < v && #[trigger] wide_has(*bits, u) ==> (a == Some(u as u8) || b == Some(u as u8)),
        decreases 256 - v,
    {
        if wide_bit(bits, v) {
            let c = v as u8;
            if a.is_none() {
                a = Some(c);
            } else if b.is_none() {
                b = Some(c);
            } else {
                return None;
            }
        }
        v += 1;
    }
    let a = a?;
    let b = match b {
        Some(b) => b,
        None => a,
    };
    if U::MAX > 255 && wide_bit(bits, 255) {
        return None;
    }
    proof {
        assert forall|u: u32| u <= U::MAX && #[trigger] wide_has(*bits, u) implies pair_has((a, b), u) by {
            if u >= 256 {
                assert(wide_has(*bits, 255));
            } else {
                assert(u < 256);
            }
        }
    }
    Some((a, b))
}

/// A start bitmap whose units are the pair's names the first code unit of
/// every match.
pub(crate) proof fn lemma_first_holds<U: CodeUnit>(p: &Program<U>, bits: [u8; 32], pair: (u8, u8))
    requires
        starts_hold(p, bits),
        bits_in_pair::<U>(bits, pair),
    ensures
        first_holds(p, pair),
{
    assert forall|s: Seq<U>, at: int, e: int| 0 <= at <= s.len() && #[trigger] matched(p, s, at, e) implies at < s.len()
        && pair_has(pair, unit(s, at)) by {
        U::lemma_value(s[at]);
    }
}

/// A set closed as [`start_at`] says bounds every match's first unit.
proof fn lemma_starts_hold<U: CodeUnit>(p: &Program<U>, f: Seq<bool>, bits: [u8; 32])
    requires
        !p.utf,
        f.len() == p.insts@.len() + 1,
        f[0],
        !f[p.insts@.len() as int],
        forall|q: int| 0 <= q < p.insts@.len() ==> start_at(p, f, bits, q),
    ensures
        starts_hold(p, bits),
{
    reveal(edge);
    let n = p.insts@.len() as int;
    assert forall|s: Seq<U>, at: int, e: int| 0 <= at <= s.len() && #[trigger] matched(p, s, at, e) implies at < s.len()
        && wide_has(bits, unit(s, at)) by {
        let g = |pc: int, pos: int|
            at <= pos <= s.len() && (pos == at ==> 0 <= pc <= n && f[pc]) && (pos > at ==> at < s.len() && wide_has(
                bits,
                unit(s, at),
            ));
        assert forall|pc: int, pos: int, pc2: int, pos2: int| #[trigger] edge(p, s, pc, pos, pc2, pos2) && g(pc, pos) implies g(
            pc2,
            pos2,
        ) by {
            lemma_edge_forward(p, s, pc, pos, pc2, pos2);
            if pos == at {
                assert(start_at(p, f, bits, pc));
                lemma_edge_first(p, f, bits, s, pc, pos, pc2, pos2);
            }
        }
        assert(closed_under(p, s, at, g));
        lemma_reach_closed(p, s, at, g, matched_pc(p), e);
    }
}

/// A move from an instruction of `f` before anything was consumed stays
/// in `f` or consumes first a unit in `bits`.
proof fn lemma_edge_first<U: CodeUnit>(
    p: &Program<U>,
    f: Seq<bool>,
    bits: [u8; 32],
    s: Seq<U>,
    pc: int,
    pos: int,
    pc2: int,
    pos2: int,
)
    requires
        !p.utf,
        edge(p, s, pc, pos, pc2, pos2),
        f.len() == p.insts@.len() + 1,
        f[pc],
        start_at(p, f, bits, pc),
    ensures
        pos2 == pos ==> 0 <= pc2 < f.len() - 1 && f[pc2],
        pos2 > pos ==> pos < s.len() && wide_has(bits, unit(s, pos)),
{
    reveal(edge);
    let i = p.insts@[pc];
    if i.repeatable_possessive() {
        lemma_item_first(p, s, i, bits, pos, pos2);
    } else if let Inst::RepeatOne { min, .. } = i {
        let item = p.insts@[pc + 1];
        assert(run_move(p, s, item, min, pos, pos2));
        if min >= 1 && first_in(p, item, bits) {
            assert(width(p, item) >= 1);
            assert(min * width(p, item) >= 1) by (nonlinear_arith)
                requires
                    min >= 1,
                    width(p, item) >= 1,
            ;
        }
        if pos2 > pos {
            lemma_run_first(p, s, item, bits, pos);
        }
    }
}

/// An item whose first unit [`first_in`] bounds consumes it first.
proof fn lemma_item_first<U: CodeUnit>(p: &Program<U>, s: Seq<U>, i: Inst, bits: [u8; 32], pos: int, q: int)
    requires
        !p.utf,
        item_move(p, s, i, pos, q),
        first_in(p, i, bits),
    ensures
        pos < s.len() && wide_has(bits, unit(s, pos)),
{
    U::lemma_value(s[pos]);
    reveal(super::witness::first_unit_ok);
    reveal(super::witness::unit_read);
    if let Inst::Literal(l) = i {
        assert(s.subrange(pos, q)[0] == s[pos]);
    }
}

/// A run's first unit, as [`super::witness::first_ok`] states it, is in
/// `bits` when [`first_in`] bounds the item.
proof fn lemma_run_first<U: CodeUnit>(p: &Program<U>, s: Seq<U>, i: Inst, bits: [u8; 32], pos: int)
    requires
        super::witness::first_ok(p, s, i, pos),
        first_in(p, i, bits),
        !super::witness::first_item(i),
    ensures
        pos < s.len() && wide_has(bits, unit(s, pos)),
{
}

// ---- the lead ----

/// The most lead positions [`lead_check`] takes (`driver::LEAD_MAX`).
pub(crate) const LEVELS: usize = 32;

/// Bit `d` of `m`: level `d` of an instruction's mask (bit `d` set for
/// each lead position `d` it is reached at).
pub(crate) open spec fn has_level(m: u32, d: int) -> bool {
    0 <= d < LEVELS && (m >> (d as u32)) & 1u32 == 1u32
}

/// Instruction `t` (not "matched") is in level `d`: the first `d` units
/// consumed fit the lead.
pub(crate) open spec fn level(g: Seq<u32>, d: int, t: int) -> bool {
    0 <= d < LEVELS && 0 <= t < g.len() - 1 && has_level(g[t], d)
}

/// Every move from `pc` in level `d` (`d < lead.len()`) consumes units
/// that fit the lead and goes on to an instruction of the level it
/// reaches, or past the lead. Nothing but literals and, outside UTF mode
/// (where `A` reads no character's units), characters consumes there,
/// and "matched" is in no level.
pub(crate) open spec fn lead_at<U: CodeUnit>(
    p: &Program<U>,
    g: Seq<u32>,
    lead: Seq<(u8, u8)>,
    d: int,
    pc: int,
) -> bool {
    let k = lead.len() as int;
    has_level(g[pc], d) ==> match p.insts@[pc] {
        Inst::Char(c) => !p.utf && pair_has(lead[d], c) && (d + 1 < k ==> level(g, d + 1, pc + 1)),
        Inst::CharCaseless(a, b) => !p.utf && pair_has(lead[d], a) && pair_has(lead[d], b) && (d + 1 < k ==> level(
            g,
            d + 1,
            pc + 1,
        )),
        Inst::Literal(l) => (l as int) < p.literals@.len() && {
            let lit = p.literals@[l as int]@;
            &&& lit.len() > 0
            &&& forall|j: int| 0 <= j < lit.len() && d + j < k ==> pair_has(lead[d + j], #[trigger] lit[j].spec_value())
            &&& d + lit.len() < k ==> level(g, d + lit.len(), pc + 1)
        },
        Inst::Split { first, second } => level(g, d, first as int) && level(g, d, second as int),
        Inst::Jump(t) => level(g, d, t as int),
        Inst::Repeat { exit, .. } => level(g, d, pc + 1) && level(g, d, exit as int),
        Inst::NullCheck { exit, .. } => level(g, d, pc + 1) && level(g, d, exit as int),
        Inst::Cond { no, .. } => level(g, d, pc + 1) && level(g, d, no as int),
        Inst::Fail => true,
        Inst::LookStart { .. } => !plain_look(p.insts@[pc]) || (level(g, d, look_next(p.insts@[pc])) && level(
            g,
            d,
            look_alt(p.insts@[pc]),
        )),
        Inst::Recurse { target, .. } => level(g, d, target as int),
        Inst::GroupEnd { group } => level(g, d, pc + 1) && forall|t: int|
            #[trigger] returns_after(p, t, group) ==> level(g, d, t),
        Inst::LookEnd => true,
        Inst::Match | Inst::Verb { verb: Verb::Accept, .. } | Inst::RepeatOne { .. } | Inst::Backref { .. }
        | Inst::BackrefList { .. } | Inst::BackrefCaseless { .. } | Inst::BackrefListCaseless { .. }
        | Inst::PropWide { .. } => false,
        i => !i.repeatable_possessive() && level(g, d, pc + 1),
    }
}

/// [`level`], decided.
// Level indices and shifts are below `LEVELS` (32), so they fit a `u32`.
#[allow(clippy::cast_possible_truncation)]
fn level_ok(g: &[u32], d: usize, t: usize) -> (r: bool)
    requires
        g@.len() >= 1,
    ensures
        r == level(g@, d as int, t as int),
{
    d < LEVELS && t < g.len() - 1 && (g[t] >> (d as u32)) & 1u32 == 1u32
}

/// [`pair_has`], decided.
fn pair_ok(pair: (u8, u8), v: u32) -> (r: bool)
    ensures
        r == pair_has(pair, v),
{
    v == pair.0 as u32 || v == pair.1 as u32
}

/// The units of `lit` that fall on the lead from position `d` fit it.
fn lit_fits<U: CodeUnit>(lit: &[U], lead: &[(u8, u8)], d: usize) -> (r: bool)
    requires
        d < lead@.len(),
    ensures
        r ==> forall|j: int|
            0 <= j < lit@.len() && d + j < lead@.len() ==> pair_has(lead@[d + j], #[trigger] lit@[j].spec_value()),
{
    let mut j: usize = 0;
    while j < lit.len() && j < lead.len() - d
        invariant
            d < lead@.len(),
            forall|x: int|
                0 <= x < j && d + x < lead@.len() ==> pair_has(lead@[d + x], #[trigger] lit@[x].spec_value()),
        decreases lit@.len() - j,
    {
        if !pair_ok(lead[d + j], lit[j].value()) {
            return false;
        }
        j += 1;
    }
    proof {
        assert forall|x: int| 0 <= x < lit@.len() && d + x < lead@.len() implies pair_has(
            lead@[d + x],
            #[trigger] lit@[x].spec_value(),
        ) by {
            assert(x < j);
        }
    }
    true
}

/// [`lead_at`], decided.
// Level indices and shifts are below `LEVELS` (32), so they fit a `u32`.
#[allow(clippy::cast_possible_truncation)]
fn check_lead<U: CodeUnit>(p: &Program<U>, g: &[u32], lead: &[(u8, u8)], d: usize, pc: usize) -> (r: bool)
    requires
        p.insts@.len() < usize::MAX - 2,
        pc < p.insts@.len(),
        d < lead@.len(),
        lead@.len() <= LEVELS,
        g@.len() == p.insts@.len() + 1,
    ensures
        r ==> lead_at(p, g@, lead@, d as int, pc as int),
{
    let k = lead.len();
    if (g[pc] >> (d as u32)) & 1u32 != 1u32 {
        return true;
    }
    let next = pc + 1;
    match p.insts[pc] {
        Inst::Char(c) => !p.utf && pair_ok(lead[d], c) && (d + 1 >= k || level_ok(g, d + 1, next)),
        Inst::CharCaseless(a, b) => !p.utf && pair_ok(lead[d], a) && pair_ok(lead[d], b) && (d + 1 >= k || level_ok(
            g,
            d + 1,
            next,
        )),
        Inst::Literal(li) => {
            let l = ix(li);
            if l >= p.literals.len() {
                return false;
            }
            let lit = p.literals[l].as_slice();
            !lit.is_empty() && lit_fits(lit, lead, d) && (lit.len() >= k - d || level_ok(g, d + lit.len(), next))
        },
        Inst::Split { first, second } => level_ok(g, d, ix(first)) && level_ok(g, d, ix(second)),
        Inst::Jump(t) => level_ok(g, d, ix(t)),
        Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => level_ok(g, d, next) && level_ok(g, d, ix(exit)),
        Inst::Cond { no, .. } => level_ok(g, d, next) && level_ok(g, d, ix(no)),
        Inst::Fail => true,
        Inst::LookStart { .. } => match look_exits(&p.insts[pc]) {
            Some((a, b)) => level_ok(g, d, a) && level_ok(g, d, b),
            None => !is_plain_look(&p.insts[pc]),
        },
        Inst::Recurse { target, .. } => level_ok(g, d, ix(target)),
        Inst::GroupEnd { group } => level_ok(g, d, next) && lead_returns(p, g, d, group),
        Inst::LookEnd => true,
        Inst::Match | Inst::Verb { verb: Verb::Accept, .. } | Inst::RepeatOne { .. } | Inst::Backref { .. }
        | Inst::BackrefList { .. } | Inst::BackrefCaseless { .. } | Inst::BackrefListCaseless { .. }
        | Inst::PropWide { .. } => false,
        i => !i.is_repeatable_possessive() && level_ok(g, d, next),
    }
}

/// Puts `t` in the levels `bits` has if it is an instruction; whether
/// that added any.
fn mark_levels(g: &mut Vec<u32>, t: usize, bits: u32) -> (r: bool)
    ensures
        final(g)@.len() == old(g)@.len(),
        final(g)@ == if t + 1 < old(g)@.len() {
            old(g)@.update(t as int, old(g)@[t as int] | bits)
        } else {
            old(g)@
        },
{
    if t < g.len() && t + 1 < g.len() {
        let old = g[t];
        let new = old | bits;
        if new != old {
            g.set(t, new);
            return true;
        }
        proof {
            assert(g@ =~= g@.update(t as int, new));
        }
    }
    false
}

/// One pass over the instructions and, at each, the levels below `k`:
/// closes every level under the moves that consume nothing, and seeds
/// the levels a character or literal reaches. Whether any level grew.
// Level indices and shifts are below `LEVELS` (32), so they fit a `u32`.
#[allow(clippy::cast_possible_truncation)]
fn lead_pass<U>(p: &Program<U>, g: &mut Vec<u32>, k: usize) -> (r: bool)
    requires
        old(g)@.len() == p.insts@.len() + 1,
        0 < k <= LEVELS,
    ensures
        final(g)@.len() == old(g)@.len(),
{
    let n = p.insts.len();
    // The levels below `k`.
    let below: u32 = 0xffff_ffffu32 >> ((LEVELS - k) as u32);
    let mut grew = false;
    let mut pc: usize = 0;
    while pc < n
        invariant
            g@.len() == n + 1,
            n == p.insts@.len(),
        decreases n - pc,
    {
        let m = g[pc];
        if m != 0 {
            let next = pc + 1;
            match p.insts[pc] {
                Inst::Char(_) | Inst::CharCaseless(..) => {
                    grew = mark_levels(g, next, (m << 1u32) & below) || grew;
                },
                Inst::Literal(l) => {
                    let l = ix(l);
                    if l < p.literals.len() {
                        let len = p.literals[l].len();
                        if len < LEVELS {
                            grew = mark_levels(g, next, (m << (len as u32)) & below) || grew;
                        }
                    }
                },
                Inst::Split { first, second } => {
                    grew = mark_levels(g, ix(first), m) || grew;
                    grew = mark_levels(g, ix(second), m) || grew;
                },
                Inst::Jump(t) => {
                    grew = mark_levels(g, ix(t), m) || grew;
                },
                Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => {
                    grew = mark_levels(g, next, m) || grew;
                    grew = mark_levels(g, ix(exit), m) || grew;
                },
                Inst::Cond { no, .. } => {
                    grew = mark_levels(g, next, m) || grew;
                    grew = mark_levels(g, ix(no), m) || grew;
                },
                Inst::LookStart { .. } => {
                    if let Some((a, b)) = look_exits(&p.insts[pc]) {
                        grew = mark_levels(g, a, m) || grew;
                        grew = mark_levels(g, b, m) || grew;
                    }
                },
                Inst::Match | Inst::Fail | Inst::Verb { verb: Verb::Accept, .. } | Inst::RepeatOne { .. }
                | Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefCaseless { .. }
                | Inst::BackrefListCaseless { .. } | Inst::LookEnd => {},
                Inst::Recurse { target, .. } => {
                    grew = mark_levels(g, ix(target), m) || grew;
                },
                Inst::GroupEnd { group } => {
                    grew = mark_levels(g, next, m) || grew;
                    grew = mark_levels_returns(p, g, m, group) || grew;
                },
                _ => {
                    if !p.insts[pc].is_repeatable_possessive() {
                        grew = mark_levels(g, next, m) || grew;
                    }
                },
            }
        }
        pc += 1;
    }
    grew
}

/// Whether every match of `p` starts with the lead's units: [`lead_holds`].
/// Outside UTF mode, for a lead of at most [`LEVELS`] positions.
pub(crate) fn lead_check<U: CodeUnit>(p: &Program<U>, lead: &[(u8, u8)]) -> (r: bool)
    ensures
        r ==> lead_holds(p, lead@),
{
    let n = p.insts.len();
    let k = lead.len();
    if k == 0 || k > LEVELS || n == 0 || n >= usize::MAX - 2 {
        return k == 0;
    }
    let mut g: Vec<u32> = Vec::new();
    if !table_room(&mut g, n + 1) {
        return false;
    }
    let mut i: usize = 0;
    while i <= n
        invariant
            g@.len() == i,
            crate::budget::spec_capacity(&g) >= n + 1,
            i <= n + 1,
            n < usize::MAX - 2,
        decreases n + 1 - i,
    {
        crate::budget::push_within(&mut g, 0);
        i += 1;
    }
    mark_levels(&mut g, 0, 1);
    // One pass in program order marks every level of a program whose moves
    // run forward (a level only seeds higher ones), so, as in `min_dist`,
    // the check follows each pass.
    let mut pass: usize = 0;
    while pass < PASSES
        invariant
            g@.len() == n + 1,
            n == p.insts@.len(),
            n < usize::MAX - 2,
            k == lead@.len(),
            0 < k <= LEVELS,
        decreases PASSES - pass,
    {
        let grew = lead_pass(p, &mut g, k);
        if g[0] & 1u32 == 1u32 && lead_checks(p, g.as_slice(), lead) {
            proof {
                let g0 = g@[0];
                assert((g0 >> 0u32) & 1u32 == g0 & 1u32) by (bit_vector);
                lemma_lead_holds(p, g@, lead@);
            }
            return true;
        }
        if !grew {
            return false;
        }
        pass += 1;
    }
    false
}

/// [`lead_at`] at every instruction and level, and "matched" in no level,
/// decided.
// Level indices and shifts are below `LEVELS` (32), so they fit a `u32`.
#[allow(clippy::cast_possible_truncation)]
fn lead_checks<U: CodeUnit>(p: &Program<U>, g: &[u32], lead: &[(u8, u8)]) -> (r: bool)
    requires
        g@.len() == p.insts@.len() + 1,
        p.insts@.len() < usize::MAX - 2,
        0 < lead@.len() <= LEVELS,
    ensures
        r ==> forall|e: int| 0 <= e < lead@.len() ==> !has_level(#[trigger] g@[p.insts@.len() as int], e),
        r ==> forall|e: int, q: int| 0 <= e < lead@.len() && 0 <= q < p.insts@.len() ==> #[trigger] lead_at(p, g@, lead@, e, q),
{
    let n = p.insts.len();
    let k = lead.len();
    // "Matched" is in no level below `k`.
    let below: u32 = 0xffff_ffffu32 >> ((LEVELS - k) as u32);
    if g[n] & below != 0 {
        return false;
    }
    proof {
        let m = g@[n as int];
        let kk = k as u32;
        let sh = (LEVELS - k) as u32;
        assert forall|e: int| 0 <= e < k implies !has_level(m, e) by {
            let ee = e as u32;
            assert((m >> ee) & 1u32 != 1u32) by (bit_vector)
                requires
                    m & (0xffff_ffffu32 >> sh) == 0u32,
                    ee < kk,
                    kk <= 32u32,
                    sh + kk == 32u32,
            ;
        }
    }
    let mut pc: usize = 0;
    while pc < n
        invariant
            g@.len() == n + 1,
            n == p.insts@.len(),
            k == lead@.len(),
            0 < k <= LEVELS,
            n < usize::MAX - 2,
            forall|e: int, q: int| 0 <= e < k && 0 <= q < pc ==> #[trigger] lead_at(p, g@, lead@, e, q),
        decreases n - pc,
    {
        // An instruction in no level holds trivially.
        if g[pc] != 0 {
            let mut d: usize = 0;
            while d < k
                invariant
                    g@.len() == n + 1,
                    n == p.insts@.len(),
                    k == lead@.len(),
                    0 < k <= LEVELS,
                    n < usize::MAX - 2,
                    pc < n,
                    forall|e: int, q: int| 0 <= e < k && 0 <= q < pc ==> #[trigger] lead_at(p, g@, lead@, e, q),
                    forall|e: int| 0 <= e < d ==> #[trigger] lead_at(p, g@, lead@, e, pc as int),
                decreases k - d,
            {
                if !check_lead(p, g, lead, d, pc) {
                    return false;
                }
                d += 1;
            }
        } else {
            proof {
                assert forall|e: int| 0 <= e < k implies #[trigger] lead_at(p, g@, lead@, e, pc as int) by {
                    let ee = e as u32;
                    assert((0u32 >> ee) & 1u32 != 1u32) by (bit_vector);
                }
            }
        }
        proof {
            assert forall|e: int, q: int| 0 <= e < k && 0 <= q < pc + 1 implies #[trigger] lead_at(p, g@, lead@, e, q) by {
                if q == pc as int {
                } else {
                }
            }
        }
        pc += 1;
    }
    true
}

/// Levels closed as [`lead_at`] says bound every match's first units.
proof fn lemma_lead_holds<U: CodeUnit>(p: &Program<U>, g: Seq<u32>, lead: Seq<(u8, u8)>)
    requires
        g.len() == p.insts@.len() + 1,
        0 < lead.len() <= LEVELS,
        has_level(g[0], 0),
        forall|e: int| 0 <= e < lead.len() ==> !has_level(#[trigger] g[p.insts@.len() as int], e),
        forall|e: int, q: int| 0 <= e < lead.len() && 0 <= q < p.insts@.len() ==> #[trigger] lead_at(p, g, lead, e, q),
    ensures
        lead_holds(p, lead),
{
    let n = p.insts@.len() as int;
    let k = lead.len() as int;
    assert forall|s: Seq<U>, at: int, e: int|
        0 <= at <= s.len() && #[trigger] matched(p, s, at, e) implies at + lead.len() <= s.len() && forall|i: int|
            0 <= i < lead.len() ==> pair_has(lead[i], #[trigger] unit(s, at + i)) by {
        let f = |pc: int, pos: int|
            at <= pos <= s.len() && (forall|j: int| 0 <= j < k && j < pos - at ==> pair_has(lead[j], #[trigger] unit(s, at + j)))
                && (pos - at < k ==> 0 <= pc <= n && has_level(g[pc], pos - at));
        assert forall|pc: int, pos: int, pc2: int, pos2: int| #[trigger] edge(p, s, pc, pos, pc2, pos2) && f(pc, pos) implies f(
            pc2,
            pos2,
        ) by {
            lemma_edge_forward(p, s, pc, pos, pc2, pos2);
            if pos - at < k {
                assert(lead_at(p, g, lead, pos - at, pc));
                lemma_edge_lead(p, g, lead, s, at, pc, pos, pc2, pos2);
            }
        }
        assert(closed_under(p, s, at, f));
        lemma_reach_closed(p, s, at, f, matched_pc(p), e);
        if e - at < k {
            assert(has_level(g[n], e - at));
            assert(!has_level(g[n], e - at));
        }
        assert(f(matched_pc(p), e));
        assert(e <= s.len());
        assert(e - at >= k);
        assert forall|i: int| 0 <= i < lead.len() implies pair_has(lead[i], #[trigger] unit(s, at + i)) by {
            assert(i < e - at);
        }
    }
}

/// A move from level `pos - at` keeps the units it consumes on the lead
/// and lands in the level it reaches.
proof fn lemma_edge_lead<U: CodeUnit>(
    p: &Program<U>,
    g: Seq<u32>,
    lead: Seq<(u8, u8)>,
    s: Seq<U>,
    at: int,
    pc: int,
    pos: int,
    pc2: int,
    pos2: int,
)
    requires
        edge(p, s, pc, pos, pc2, pos2),
        g.len() == p.insts@.len() + 1,
        lead.len() <= LEVELS,
        at <= pos,
        pos - at < lead.len(),
        has_level(g[pc], pos - at),
        lead_at(p, g, lead, pos - at, pc),
        forall|i: int| 0 <= i < lead.len() && i < pos - at ==> pair_has(lead[i], #[trigger] unit(s, at + i)),
    ensures
        forall|i: int| 0 <= i < lead.len() && i < pos2 - at ==> pair_has(lead[i], #[trigger] unit(s, at + i)),
        pos2 - at < lead.len() ==> 0 <= pc2 < g.len() && has_level(g[pc2], pos2 - at),
{
    reveal(edge);
    reveal(super::witness::unit_read);
    let d = pos - at;
    let k = lead.len() as int;
    match p.insts@[pc] {
        Inst::Literal(l) => {
            let lit = p.literals@[l as int]@;
            assert forall|i: int| 0 <= i < k && i < pos2 - at implies pair_has(lead[i], #[trigger] unit(s, at + i)) by {
                if i >= d {
                    assert(s.subrange(pos, pos2)[i - d] == s[at + i]);
                    assert(lit[i - d] == s[at + i]);
                }
            }
        },
        _ => {},
    }
}

// ---- the required unit ----

/// One of the pair's units is in `s` from `from` to before `to`.
pub(crate) open spec fn req_between<U: CodeUnit>(pair: (u8, u8), s: Seq<U>, from: int, to: int) -> bool {
    exists|k: int| from <= k < to && pair_has(pair, #[trigger] unit(s, k))
}

/// Every match of an attempt at `at` consumes one of the pair's units
/// (the required code unit and its other case, `driver::StartOpt::req`),
/// inside the subject.
pub(crate) open spec fn req_holds<U: CodeUnit>(p: &Program<U>, pair: (u8, u8)) -> bool {
    forall|s: Seq<U>, at: int, e: int|
        0 <= at <= s.len() && #[trigger] matched(p, s, at, e) ==> e <= s.len() && req_between(pair, s, at, e)
}

/// Item `i` consumes one of the pair's units wherever it matches: a
/// `Char` of one or a `CharCaseless` of them (in UTF mode below 128), a
/// `Class` of no other members outside UTF mode, or a `Literal` with one
/// among its units.
pub(crate) open spec fn item_req<U: CodeUnit>(p: &Program<U>, i: Inst, pair: (u8, u8)) -> bool {
    match i {
        Inst::Char(c) => (!p.utf || c < 0x80) && pair_has(pair, c),
        Inst::CharCaseless(a, b) => (!p.utf || (a < 0x80 && b < 0x80)) && pair_has(pair, a) && pair_has(pair, b),
        Inst::Class(k) => !p.utf && (k as int) < p.classes@.len() && class_pair(p.classes@[k as int], pair),
        Inst::Literal(l) => (l as int) < p.literals@.len() && exists|j: int|
            0 <= j < p.literals@[l as int]@.len() && pair_has(pair, #[trigger] p.literals@[l as int]@[j].spec_value()),
        _ => false,
    }
}

/// A run of item `i` that consumes anything starts with one of the pair's
/// units (outside UTF mode): a `Char` or `CharCaseless` of them, a `Class`
/// of no other members, or a `Literal` that starts with one.
pub(crate) open spec fn run_req<U: CodeUnit>(p: &Program<U>, i: Inst, pair: (u8, u8)) -> bool {
    !p.utf && match i {
        Inst::Char(c) => pair_has(pair, c),
        Inst::CharCaseless(a, b) => pair_has(pair, a) && pair_has(pair, b),
        Inst::Class(k) => (k as int) < p.classes@.len() && class_pair(p.classes@[k as int], pair),
        Inst::Literal(l) => (l as int) < p.literals@.len() && p.literals@[l as int]@.len() > 0 && pair_has(
            pair,
            p.literals@[l as int]@[0].spec_value(),
        ),
        _ => false,
    }
}

/// Every move from `pc`, reached before one of the pair's units was
/// consumed (`f[pc]`), either consumes one of them or goes to an
/// instruction in `f`. "Matched" is never in `f`.
pub(crate) open spec fn req_at<U: CodeUnit>(p: &Program<U>, f: Seq<bool>, pair: (u8, u8), pc: int) -> bool {
    let n = p.insts@.len() as int;
    f[pc] ==> {
        let i = p.insts@[pc];
        if i.repeatable_possessive() {
            item_req(p, i, pair) || in_set(f, pc + 1)
        } else {
            match i {
                Inst::Split { first, second } => in_set(f, first as int) && in_set(f, second as int),
                Inst::Jump(t) => in_set(f, t as int),
                Inst::Repeat { exit, .. } => in_set(f, pc + 1) && in_set(f, exit as int),
                Inst::NullCheck { exit, .. } => in_set(f, pc + 1) && in_set(f, exit as int),
                Inst::Cond { no, .. } => in_set(f, pc + 1) && in_set(f, no as int),
                Inst::Match => false,
                Inst::Verb { verb: Verb::Accept, .. } => false,
                Inst::Fail => true,
                Inst::RepeatOne { min, .. } => pc + 1 >= n || (min >= 1 && run_req(p, p.insts@[pc + 1], pair)) || in_set(
                    f,
                    pc + 2,
                ),
                Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefCaseless { .. }
                | Inst::BackrefListCaseless { .. } => in_set(f, pc + 1),
                Inst::LookStart { .. } => !plain_look(i) || (in_set(f, look_next(i)) && in_set(f, look_alt(i))),
                Inst::Recurse { target, .. } => in_set(f, target as int),
                Inst::GroupEnd { group } => in_set(f, pc + 1) && forall|t: int|
                    #[trigger] returns_after(p, t, group) ==> in_set(f, t),
                Inst::LookEnd => true,
                _ => in_set(f, pc + 1),
            }
        }
    }
}

/// One of the pair's units is `v`, decided.
fn req_unit(pair: (u8, u8), v: u32) -> (r: bool)
    ensures
        r == pair_has(pair, v),
{
    v == pair.0 as u32 || v == pair.1 as u32
}

/// Every member of the class is one of the pair's units.
pub(crate) open spec fn class_pair(c: Class, pair: (u8, u8)) -> bool {
    forall|v: u32| #[trigger] super::verify::class_member(c, v) ==> pair_has(pair, v)
}

/// [`class_pair`], decided: the class has no member above 255 (it is not
/// negated, and has no ranges or properties), and every member below 256
/// is one of the pair's units.
fn class_pair_in(c: &Class, pair: (u8, u8)) -> (r: bool)
    ensures
        r ==> class_pair(*c, pair),
{
    if c.negated || !c.ranges.is_empty() || !c.props.is_empty() {
        return false;
    }
    let mut v: u32 = 0;
    while v < 256
        invariant
            !c.negated && c.ranges@.len() == 0 && c.props@.len() == 0,
            forall|u: u32| u < v && #[trigger] super::verify::class_member(*c, u) ==> pair_has(pair, u),
        decreases 256 - v,
    {
        match member_at(c, v) {
            Some(m) => {
                if m && !req_unit(pair, v) {
                    return false;
                }
            },
            None => return false,
        }
        v += 1;
    }
    proof {
        assert forall|u: u32| #[trigger] super::verify::class_member(*c, u) implies pair_has(pair, u) by {
            if u >= 256 {
                assert(!c.has_bit(u));
                assert(!super::verify::in_ranges(c.ranges@, u));
                assert(!super::verify::in_props(c.props@, u));
            }
        }
    }
    true
}

/// [`item_req`], decided.
fn item_req_ok<U: CodeUnit>(p: &Program<U>, i: &Inst, pair: (u8, u8)) -> (r: bool)
    ensures
        r ==> item_req(p, *i, pair),
{
    match *i {
        Inst::Char(c) => (!p.utf || c < 0x80) && req_unit(pair, c),
        Inst::CharCaseless(a, b) => (!p.utf || (a < 0x80 && b < 0x80)) && req_unit(pair, a) && req_unit(pair, b),
        Inst::Class(k) => {
            let k = ix(k);
            !p.utf && k < p.classes.len() && class_pair_in(&p.classes[k], pair)
        },
        Inst::Literal(li) => {
            let l = ix(li);
            if l >= p.literals.len() {
                return false;
            }
            let lit = p.literals[l].as_slice();
            let mut j: usize = 0;
            while j < lit.len()
                invariant
                    (l as int) < p.literals@.len(),
                    l == li,
                    *i == Inst::Literal(li),
                    lit@ == p.literals@[l as int]@,
                decreases lit@.len() - j,
            {
                if req_unit(pair, lit[j].value()) {
                    assert(pair_has(pair, p.literals@[li as int]@[j as int].spec_value()));
                    return true;
                }
                j += 1;
            }
            false
        },
        _ => false,
    }
}

/// [`run_req`], decided.
fn run_req_ok<U: CodeUnit>(p: &Program<U>, i: &Inst, pair: (u8, u8)) -> (r: bool)
    ensures
        r ==> run_req(p, *i, pair),
{
    if p.utf {
        return false;
    }
    match *i {
        Inst::Char(c) => req_unit(pair, c),
        Inst::CharCaseless(a, b) => req_unit(pair, a) && req_unit(pair, b),
        Inst::Class(k) => {
            let k = ix(k);
            k < p.classes.len() && class_pair_in(&p.classes[k], pair)
        },
        Inst::Literal(l) => {
            let l = ix(l);
            l < p.literals.len() && !p.literals[l].is_empty() && req_unit(pair, p.literals[l][0].value())
        },
        _ => false,
    }
}

/// [`req_at`], decided.
fn check_req<U: CodeUnit>(p: &Program<U>, f: &[bool], pair: (u8, u8), pc: usize) -> (r: bool)
    requires
        pc < p.insts@.len(),
        f@.len() == p.insts@.len() + 1,
    ensures
        r ==> req_at(p, f@, pair, pc as int),
{
    let n = p.insts.len();
    if !f[pc] {
        return true;
    }
    let i = &p.insts[pc];
    if i.is_repeatable_possessive() {
        return item_req_ok(p, i, pair) || set_ok(f, pc + 1);
    }
    match *i {
        Inst::Split { first, second } => set_ok(f, ix(first)) && set_ok(f, ix(second)),
        Inst::Jump(t) => set_ok(f, ix(t)),
        Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => set_ok(f, pc + 1) && set_ok(f, ix(exit)),
        Inst::Cond { no, .. } => set_ok(f, pc + 1) && set_ok(f, ix(no)),
        Inst::Match | Inst::Verb { verb: Verb::Accept, .. } => false,
        Inst::Fail => true,
        Inst::RepeatOne { min, .. } => pc + 1 >= n || (min >= 1 && run_req_ok(p, &p.insts[pc + 1], pair)) || set_ok(f, pc + 2),
        Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefCaseless { .. }
        | Inst::BackrefListCaseless { .. } => set_ok(f, pc + 1),
        Inst::LookStart { .. } => match look_exits(i) {
            Some((a, b)) => set_ok(f, a) && set_ok(f, b),
            None => !is_plain_look(i),
        },
        Inst::Recurse { target, .. } => set_ok(f, ix(target)),
        Inst::GroupEnd { group } => set_ok(f, pc + 1) && start_returns(p, f, group),
        Inst::LookEnd => true,
        _ => set_ok(f, pc + 1),
    }
}

/// One pass of the closure of `f` under the moves that need not consume
/// one of the pair's units; whether it grew.
fn req_pass<U: CodeUnit>(p: &Program<U>, f: &mut Vec<bool>, pair: (u8, u8)) -> (r: bool)
    requires
        old(f)@.len() == p.insts@.len() + 1,
    ensures
        final(f)@.len() == old(f)@.len(),
{
    let n = p.insts.len();
    let mut grew = false;
    let mut pc: usize = 0;
    while pc < n
        invariant
            f@.len() == n + 1,
            n == p.insts@.len(),
        decreases n - pc,
    {
        if f[pc] {
            let i = &p.insts[pc];
            if i.is_repeatable_possessive() {
                if !item_req_ok(p, i, pair) {
                    grew = mark(f, pc + 1) || grew;
                }
            } else {
                match *i {
                    Inst::Split { first, second } => {
                        grew = mark(f, ix(first)) || grew;
                        grew = mark(f, ix(second)) || grew;
                    },
                    Inst::Jump(t) => {
                        grew = mark(f, ix(t)) || grew;
                    },
                    Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => {
                        grew = mark(f, pc + 1) || grew;
                        grew = mark(f, ix(exit)) || grew;
                    },
                    Inst::Cond { no, .. } => {
                        grew = mark(f, pc + 1) || grew;
                        grew = mark(f, ix(no)) || grew;
                    },
                    Inst::RepeatOne { min, .. } => {
                        if pc + 1 < n && !(min >= 1 && run_req_ok(p, &p.insts[pc + 1], pair)) {
                            grew = mark(f, pc + 2) || grew;
                        }
                    },
                    Inst::LookStart { .. } => {
                        if let Some((a, b)) = look_exits(i) {
                            grew = mark(f, a) || grew;
                            grew = mark(f, b) || grew;
                        }
                    },
                    Inst::Recurse { target, .. } => {
                        grew = mark(f, ix(target)) || grew;
                    },
                    Inst::GroupEnd { group } => {
                        grew = mark(f, pc + 1) || grew;
                        grew = mark_returns(p, f, group) || grew;
                    },
                    Inst::Match | Inst::Fail | Inst::Verb { verb: Verb::Accept, .. } | Inst::LookEnd => {},
                    _ => {
                        grew = mark(f, pc + 1) || grew;
                    },
                }
            }
        }
        pc += 1;
    }
    grew
}

/// Whether every match of `p` consumes one of the pair's units:
/// [`req_holds`].
pub(crate) fn req_check<U: CodeUnit>(p: &Program<U>, pair: (u8, u8)) -> (r: bool)
    ensures
        r ==> req_holds(p, pair),
{
    let mut f = match unconsumed_init(p) {
        Some(f) => f,
        None => return false,
    };
    let n = p.insts.len();
    // As in `min_dist`, the check follows each closure pass.
    let mut pass: usize = 0;
    while pass < PASSES
        invariant
            f@.len() == n + 1,
            n == p.insts@.len(),
        decreases PASSES - pass,
    {
        let grew = req_pass(p, &mut f, pair);
        if f[0] && !f[n] && req_checks(p, f.as_slice(), pair) {
            proof {
                lemma_req_holds(p, f@, pair);
            }
            return true;
        }
        if !grew {
            return false;
        }
        pass += 1;
    }
    false
}

/// [`req_at`] at every instruction, decided.
fn req_checks<U: CodeUnit>(p: &Program<U>, f: &[bool], pair: (u8, u8)) -> (r: bool)
    requires
        f@.len() == p.insts@.len() + 1,
    ensures
        r ==> forall|q: int| 0 <= q < p.insts@.len() ==> req_at(p, f@, pair, q),
{
    let n = p.insts.len();
    let mut pc: usize = 0;
    while pc < n
        invariant
            f@.len() == n + 1,
            n == p.insts@.len(),
            forall|q: int| 0 <= q < pc ==> req_at(p, f@, pair, q),
        decreases n - pc,
    {
        if !check_req(p, f, pair, pc) {
            return false;
        }
        pc += 1;
    }
    true
}

/// A set closed as [`req_at`] says puts one of the pair's units in every
/// match.
proof fn lemma_req_holds<U: CodeUnit>(p: &Program<U>, f: Seq<bool>, pair: (u8, u8))
    requires
        f.len() == p.insts@.len() + 1,
        f[0],
        !f[p.insts@.len() as int],
        forall|q: int| 0 <= q < p.insts@.len() ==> req_at(p, f, pair, q),
    ensures
        req_holds(p, pair),
{
    let n = p.insts@.len() as int;
    assert forall|s: Seq<U>, at: int, e: int| 0 <= at <= s.len() && #[trigger] matched(p, s, at, e) implies e <= s.len()
        && req_between(pair, s, at, e) by {
        let g = |pc: int, pos: int| at <= pos <= s.len() && ((0 <= pc <= n && f[pc]) || req_between(pair, s, at, pos));
        assert forall|pc: int, pos: int, pc2: int, pos2: int| #[trigger] edge(p, s, pc, pos, pc2, pos2) && g(pc, pos) implies g(
            pc2,
            pos2,
        ) by {
            lemma_edge_forward(p, s, pc, pos, pc2, pos2);
            if req_between(pair, s, at, pos) {
                let k = choose|k: int| at <= k < pos && pair_has(pair, #[trigger] unit(s, k));
                assert(at <= k < pos2 && pair_has(pair, unit(s, k)));
            } else {
                reveal(edge);
                assert(req_at(p, f, pair, pc));
                lemma_edge_req(p, f, pair, s, pc, pos, pc2, pos2);
                if req_between(pair, s, pos, pos2) {
                    let k = choose|k: int| pos <= k < pos2 && pair_has(pair, #[trigger] unit(s, k));
                    assert(at <= k < pos2 && pair_has(pair, unit(s, k)));
                }
            }
        }
        assert(closed_under(p, s, at, g));
        lemma_reach_closed(p, s, at, g, matched_pc(p), e);
    }
}

/// A move from an instruction of `f` goes to one in `f` or consumes one
/// of the pair's units.
proof fn lemma_edge_req<U: CodeUnit>(
    p: &Program<U>,
    f: Seq<bool>,
    pair: (u8, u8),
    s: Seq<U>,
    pc: int,
    pos: int,
    pc2: int,
    pos2: int,
)
    requires
        edge(p, s, pc, pos, pc2, pos2),
        f.len() == p.insts@.len() + 1,
        f[pc],
        req_at(p, f, pair, pc),
    ensures
        (0 <= pc2 < f.len() - 1 && f[pc2]) || req_between(pair, s, pos, pos2),
{
    reveal(edge);
    let i = p.insts@[pc];
    if i.repeatable_possessive() {
        if item_req(p, i, pair) {
            lemma_item_req(p, s, i, pair, pos, pos2);
        }
    } else if let Inst::RepeatOne { min, .. } = i {
        let item = p.insts@[pc + 1];
        if min >= 1 && run_req(p, item, pair) {
            assert(run_move(p, s, item, min, pos, pos2));
            assert(width(p, item) >= 1);
            assert(min * width(p, item) >= 1) by (nonlinear_arith)
                requires
                    min >= 1,
                    width(p, item) >= 1,
            ;
            assert(pair_has(pair, unit(s, pos)));
        }
    }
}

/// An item [`item_req`] holds of consumes one of the pair's units.
proof fn lemma_item_req<U: CodeUnit>(p: &Program<U>, s: Seq<U>, i: Inst, pair: (u8, u8), pos: int, q: int)
    requires
        item_move(p, s, i, pos, q),
        item_req(p, i, pair),
    ensures
        req_between(pair, s, pos, q),
{
    reveal(super::witness::unit_read);
    if let Inst::Literal(l) = i {
        let lit = p.literals@[l as int]@;
        let j = choose|j: int| 0 <= j < lit.len() && pair_has(pair, #[trigger] lit[j].spec_value());
        assert(s.subrange(pos, q)[j] == s[pos + j]);
        assert(pair_has(pair, unit(s, pos + j)));
    } else {
        assert(pair_has(pair, unit(s, pos)));
    }
}

// ---- return sites ----

/// The instruction at `k` is a `Recurse` into `group`, decided.
fn calls_into<U>(p: &Program<U>, k: usize, group: u32) -> (r: bool)
    requires
        k < p.insts@.len(),
    ensures
        r == (p.insts@[k as int] matches Inst::Recurse { group: g, .. } && g == group),
{
    match p.insts[k] {
        Inst::Recurse { group: g, .. } => g == group,
        _ => false,
    }
}

/// Every return site of `group` ([`returns_after`]) has a distance at most
/// `x`, decided.
fn min_returns<U>(p: &Program<U>, d: &[usize], x: usize, group: u32) -> (r: bool)
    requires
        d@.len() == p.insts@.len() + 1,
    ensures
        r ==> forall|t: int| #[trigger] returns_after(p, t, group) ==> le_at(d@, t, x as int, 0),
{
    let mut k: usize = 0;
    while k < p.insts.len()
        invariant
            d@.len() == p.insts@.len() + 1,
            forall|t: int| 1 <= t <= k && #[trigger] returns_after(p, t, group) ==> le_at(d@, t, x as int, 0),
        decreases p.insts@.len() - k,
    {
        if calls_into(p, k, group) && !le_ok(d, k + 1, x, 0) {
            return false;
        }
        k += 1;
    }
    true
}

/// Every return site of `group` is in `f`, decided.
fn start_returns<U>(p: &Program<U>, f: &[bool], group: u32) -> (r: bool)
    requires
        f@.len() == p.insts@.len() + 1,
    ensures
        r ==> forall|t: int| #[trigger] returns_after(p, t, group) ==> in_set(f@, t),
{
    let mut k: usize = 0;
    while k < p.insts.len()
        invariant
            f@.len() == p.insts@.len() + 1,
            forall|t: int| 1 <= t <= k && #[trigger] returns_after(p, t, group) ==> in_set(f@, t),
        decreases p.insts@.len() - k,
    {
        if calls_into(p, k, group) && !set_ok(f, k + 1) {
            return false;
        }
        k += 1;
    }
    true
}

/// Every return site of `group` is in level `d`, decided.
fn lead_returns<U>(p: &Program<U>, g: &[u32], d: usize, group: u32) -> (r: bool)
    requires
        g@.len() == p.insts@.len() + 1,
    ensures
        r ==> forall|t: int| #[trigger] returns_after(p, t, group) ==> level(g@, d as int, t),
{
    let mut k: usize = 0;
    while k < p.insts.len()
        invariant
            g@.len() == p.insts@.len() + 1,
            forall|t: int| 1 <= t <= k && #[trigger] returns_after(p, t, group) ==> level(g@, d as int, t),
        decreases p.insts@.len() - k,
    {
        if calls_into(p, k, group) && !level_ok(g, d, k + 1) {
            return false;
        }
        k += 1;
    }
    true
}

/// Lowers the distance of every return site of `group` to `x`; whether
/// any fell.
fn lower_returns<U>(p: &Program<U>, d: &mut Vec<usize>, x: usize, group: u32) -> (r: bool)
    requires
        old(d)@.len() == p.insts@.len() + 1,
    ensures
        final(d)@.len() == old(d)@.len(),
        forall|t: int| #[trigger] returns_after(p, t, group) ==> final(d)@[t] <= x,
{
    let mut changed = false;
    let mut k: usize = 0;
    while k < p.insts.len()
        invariant
            d@.len() == p.insts@.len() + 1,
            forall|t: int| 1 <= t <= k && #[trigger] returns_after(p, t, group) ==> d@[t] <= x,
        decreases p.insts@.len() - k,
    {
        if calls_into(p, k, group) {
            changed = lower(d, k + 1, x) || changed;
        }
        k += 1;
    }
    changed
}

/// Puts every return site of `group` in `f`; whether `f` grew.
fn mark_returns<U>(p: &Program<U>, f: &mut Vec<bool>, group: u32) -> (r: bool)
    requires
        old(f)@.len() == p.insts@.len() + 1,
    ensures
        final(f)@.len() == old(f)@.len(),
        forall|t: int| #[trigger] returns_after(p, t, group) && t < p.insts@.len() ==> final(f)@[t],
{
    let mut grew = false;
    let mut k: usize = 0;
    while k < p.insts.len()
        invariant
            f@.len() == p.insts@.len() + 1,
            forall|t: int| 1 <= t <= k && #[trigger] returns_after(p, t, group) && t < p.insts@.len() ==> f@[t],
        decreases p.insts@.len() - k,
    {
        if calls_into(p, k, group) {
            grew = mark(f, k + 1) || grew;
        }
        k += 1;
    }
    grew
}

/// Puts every return site of `group` in the levels `bits` has; whether
/// that added any.
fn mark_levels_returns<U>(p: &Program<U>, g: &mut Vec<u32>, bits: u32, group: u32) -> (r: bool)
    requires
        old(g)@.len() == p.insts@.len() + 1,
    ensures
        final(g)@.len() == old(g)@.len(),
        forall|t: int| #[trigger] returns_after(p, t, group) && t < p.insts@.len() ==> final(g)@[t] & bits == bits,
{
    let mut grew = false;
    let mut k: usize = 0;
    while k < p.insts.len()
        invariant
            g@.len() == p.insts@.len() + 1,
            forall|t: int| 1 <= t <= k && #[trigger] returns_after(p, t, group) && t < p.insts@.len() ==> g@[t] & bits == bits,
        decreases p.insts@.len() - k,
    {
        if calls_into(p, k, group) {
            let ghost m = g@[k + 1];
            grew = mark_levels(g, k + 1, bits) || grew;
            proof {
                assert((m | bits) & bits == bits) by (bit_vector);
            }
        }
        k += 1;
    }
    grew
}

} // verus!

verus! {

/// A lower minimum length holds where a higher one does.
pub(crate) proof fn lemma_min_weaker<U: CodeUnit>(p: &Program<U>, m: int, k: int)
    requires
        min_holds(p, m),
        k <= m,
    ensures
        min_holds(p, k),
{
}

} // verus!

verus! {

/// Every match ends at or after its start, inside the subject.
pub(crate) proof fn lemma_min_zero<U: CodeUnit>(p: &Program<U>)
    ensures
        min_holds(p, 0),
{
    assert forall|s: Seq<U>, at: int, e: int| 0 <= at <= s.len() && #[trigger] matched(p, s, at, e) implies at <= e
        <= s.len() by {
        let f = |pc: int, pos: int| at <= pos <= s.len();
        assert forall|pc: int, pos: int, pc2: int, pos2: int| #[trigger] edge(p, s, pc, pos, pc2, pos2) && f(pc, pos) implies f(
            pc2,
            pos2,
        ) by {
            lemma_edge_forward(p, s, pc, pos, pc2, pos2);
        }
        assert(closed_under(p, s, at, f));
        lemma_reach_closed(p, s, at, f, matched_pc(p), e);
    }
}

} // verus!

#[cfg(test)]
std::thread_local! {
    static REFUSE_TABLES: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Whether this thread's tests refuse the checkers' tables
/// ([`refuse_tables`]).
#[cfg(test)]
fn table_refused() -> bool {
    REFUSE_TABLES.with(std::cell::Cell::get)
}

/// Makes [`table_room`] refuse (or grant again) on this thread, as an
/// allocator out of memory would.
#[cfg(test)]
pub(crate) fn refuse_tables(on: bool) {
    REFUSE_TABLES.with(|r| r.set(on));
}

#[cfg(test)]
std::thread_local! {
    static STEPS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Counts one step of the body walk on this thread ([`body_steps`]).
#[cfg(test)]
fn count_step() {
    STEPS.with(|s| s.set(s.get() + 1));
}

/// The body walk's steps on this thread since the last call.
#[cfg(test)]
pub(crate) fn body_steps() -> usize {
    STEPS.with(|s| s.replace(0))
}

#[cfg(test)]
std::thread_local! {
    static REFUSE_STACK: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Whether this thread's tests refuse the body walk's stack
/// ([`refuse_stack`]).
#[cfg(test)]
fn stack_refused() -> bool {
    REFUSE_STACK.with(std::cell::Cell::get)
}

/// Makes [`open_room`] refuse (or grant again) on this thread, as an
/// allocator out of memory would.
#[cfg(test)]
pub(crate) fn refuse_stack(on: bool) {
    REFUSE_STACK.with(|r| r.set(on));
}
