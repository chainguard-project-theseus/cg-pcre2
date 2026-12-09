//! The witness invariant (verus/theorems/SO1.md, WT1): a program read as
//! an automaton over code units, `A(prog)`, and reachability in it.
//!
//! A configuration is an instruction index and a subject position; the
//! index `insts.len()` stands for "matched". [`edge`] is one move of `A`,
//! built from the instructions the VM runs rather than from the IR they
//! were compiled from:
//!
//! - an item (what a `RepeatOne` repeats) consumes: a `Literal` exactly
//!   its units; outside UTF mode `Char`, `CharCaseless` and `Class` one
//!   unit the VM's test accepts; every other item, and every item in UTF
//!   mode, any forward move of at least one unit;
//! - a `RepeatOne` moves to the instruction after its item, over at least
//!   `min` items' width, its first unit one the item accepts (outside UTF
//!   mode; any forward move in it);
//! - `Split`, `Jump`, a counted `Repeat`, `NullCheck` and `Cond` are
//!   moves without consuming to either of their targets, and anchors, word
//!   boundaries, register, capture and match-start writes, atomic groups,
//!   verbs other than `(*ACCEPT)`, callouts and script runs to the next
//!   instruction: their conditions only remove moves;
//! - a backreference is any forward move;
//! - `Match` and `(*ACCEPT)` go to "matched";
//! - a lookaround ([`plain_look`]: lookahead or lookbehind, positive or
//!   negative, atomic or not, or an assertion condition) is a move
//!   without consuming past it, to where it goes on ([`look_exit`]):
//!   whatever its body matched, the subject position is put back. Its
//!   body's moves are not moves of `A`;
//! - a `Recurse` is a move without consuming to its target, and a
//!   `GroupEnd` to the next instruction or to any return site of its
//!   group ([`returns_after`]): what a return can go to, without the call
//!   it returns from;
//! - [`wt_prog`] leaves out the programs with recursion (the VM's side of
//!   the invariant does not cover it yet) and negative
//!   `(*scan_substring:)`, for which the invariant states nothing.
//!
//! [`reach`] is reachability from `(0, at)`, the attempt's start, stated
//! as membership in every set that holds `(0, at)` and is closed under
//! the moves. A fact shown closed under the moves ([`closed_under`]) then
//! holds of every configuration the VM reaches ([`lemma_reach_closed`]),
//! which is how the start-of-match checkers use it.
//!
//! The VM also runs the lookaround bodies, so what it walks is the
//! pushdown automaton `A'(prog)` ([`edge2`]): a configuration carries the
//! lookarounds open in it, and a lookaround's body runs from its
//! `LookStart` to its `LookEnd` (or an `(*ACCEPT)` in it), which goes on
//! where the lookaround started. [`reach2`] is reachability in `A'`; with
//! no lookaround open it is reachability in `A` ([`lemma_reach2_flat`]),
//! and "matched" is only reached with none open ([`lemma_matched2`],
//! since a covered program's bodies keep control inside them,
//! [`bodies_closed`]). A non-atomic lookaround's body keeps its frames when it
//! closes; the closed frame hides them from the open lookarounds
//! ([`alpha`]) until backtracking reopens the body, and the trail keeps
//! `MatchState::open_look` in step ([`looks_log`]).

#[cfg(verus_keep_ghost)]
use super::prog::{Bsr, Inst, LookKind, Program, RepeatMode, Verb};
#[cfg(verus_keep_ghost)]
use super::spec::cond_next_c;
#[cfg(verus_keep_ghost)]
use super::spec::count_next_c;
#[cfg(verus_keep_ghost)]
use super::spec::lemma_back_cv_rec;
#[cfg(verus_keep_ghost)]
use super::spec::snap;
#[cfg(verus_keep_ghost)]
use super::spec::{
    AttemptView, ChoiceC, Config, RepNext, across_char_spec, back_char_spec, char_at_spec,
    lemma_char_len, lemma_item_moves, lemma_ref_next_c, lemma_rep_local_is, lemma_run_c_look1,
    lemma_specified_c_at, lemma_specified_cl_at, lemma_state_step_shape, lemma_take_bounds,
    lemma_take_prefix, lift, literal_spec, local_item, local_item_spec, look1_at, look1_holds,
    match_ok, moved, moves, push_lift, ref_next_c, rep_back, rep_local, rep_start, rep_want,
    specified_c, specified_cl, state_inst, state_step, state_view, take_run, vm_back_c, vm_rep_c,
    vm_run_c,
};
#[cfg(verus_keep_ghost)]
use super::spec::{
    Ended, lemma_back_cv_at, lemma_back_cv_empty, lemma_back_cv_mark, lemma_back_cv_rep,
    lemma_back_cv_verb, lemma_rep_cv_next, lemma_run_cv_look1, lemma_run_cv_verb,
    lemma_specified_cv_at, lemma_verb_boundary, specified_cv, verb_boundary, verb_kind, vm_back_cv,
    vm_rep_cv, vm_run_cv,
};
#[cfg(verus_keep_ghost)]
use super::spec::{
    GroupNext, MarkKind, group_inst, group_step, lemma_specified_cg_at, lemma_top_mark, look_g_at,
    mark_neg, passed, specified_cg, top_mark,
};
#[cfg(verus_keep_ghost)]
use super::spec::{cond_step, cond_target, look_c_at, look_gc_at, mark_cond};
#[cfg(verus_keep_ghost)]
use super::spec_napl::{
    closed_mark, closes_c, is_closed, look_n_at, napl_cost, napl_prog, napl_step, top_open,
};
#[cfg(verus_keep_ghost)]
use super::stack::{Frame, GroupKind, Undo};
#[cfg(verus_keep_ghost)]
use super::verify::class_member;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::Width;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::units::CodeUnit;
use vstd::prelude::*;

verus! {

/// A lookaround `A` moves past ([`look_exit`]): any but a negative
/// `(*scan_substring:)`, which the compiler never makes.
pub(crate) open spec fn plain_look(i: Inst) -> bool {
    i matches Inst::LookStart { look, .. } && !(look.kind is ScanSubstring && look.negated)
}

/// A lookaround that keeps its body's choices when it matches
/// (`(*napla:...)` and friends): not atomic, not negative, not a
/// condition.
pub(crate) open spec fn nonatomic_look(i: Inst) -> bool {
    i matches Inst::LookStart { look, cond_no, .. } && !(look.atomic || look.negated || cond_no is Some)
}

/// The instructions whose moves `A` does not model: a program with one
/// is outside [`wt_prog`].
pub(crate) open spec fn excluded(i: Inst) -> bool {
    (i is LookStart && !plain_look(i)) || i is Recurse || i is GroupEnd
}

/// The programs the witness invariant covers: no recursion, and every
/// lookaround, a positive `(*scan_substring:)` and a condition's included,
/// with a body that keeps control inside it ([`bodies_closed`]). A negative
/// `(*scan_substring:)`, which the compiler never makes, is left out.
///
/// Opaque, so that the machine's contexts, where it guards the witness
/// facts, do not instantiate it at every instruction they read;
/// [`lemma_inst_wt`] unfolds it.
#[verifier::opaque]
pub(crate) open spec fn wt_prog<U>(p: &Program<U>) -> bool {
    &&& forall|k: int| 0 <= k < p.insts@.len() ==> !excluded(#[trigger] p.insts@[k])
    &&& bodies_closed(p)
}

/// The configuration that stands for "matched".
pub(crate) open spec fn matched_pc<U>(p: &Program<U>) -> int {
    p.insts@.len() as int
}

/// Unit `i` of `s`, as a value.
pub(crate) open spec fn unit<U: CodeUnit>(s: Seq<U>, i: int) -> u32 {
    s[i].spec_value()
}

/// The first units an item accepts outside UTF mode: what `Char`,
/// `CharCaseless`, `Class` and `CaselessSet` test, and the units a `\R`
/// starts with; any unit for the items `A` does not read the unit of.
pub(crate) open spec fn unit_ok<U>(p: &Program<U>, i: Inst, v: u32) -> bool {
    match i {
        Inst::Char(c) => v == c,
        Inst::CharCaseless(a, b) => v == a || v == b,
        Inst::Class(k) => (k as int) < p.classes@.len() && class_member(p.classes@[k as int], v),
        Inst::CaselessSet(k) => (k as int) < p.sets@.len() && p.sets@[k as int]@.contains(v),
        Inst::AnyNewline => newline_first(p, v),
        _ => true,
    }
}

/// A unit a `\R` can start with: CR, LF, and under `PCRE2_BSR_UNICODE`
/// also VT, FF, NEL, LS and PS.
pub(crate) open spec fn newline_first<U>(p: &Program<U>, v: u32) -> bool {
    v == 0x0a || v == 0x0d || (p.bsr == Bsr::Unicode && (v == 0x0b || v == 0x0c || v == 0x85 || v == 0x2028 || v == 0x2029))
}

/// An item `A` reads the first unit of but not its length: a
/// `CaselessSet` (one unit outside UTF mode) and a `\R` (CRLF is two).
pub(crate) open spec fn first_item(i: Inst) -> bool {
    i is CaselessSet || i is AnyNewline
}

/// The unit at `pos` is one a [`first_item`] accepts first. Opaque, so
/// the loops that carry item moves do not unfold it; its producers and
/// the start checker reveal it.
#[verifier::opaque]
pub(crate) open spec fn first_unit_ok<U: CodeUnit>(p: &Program<U>, s: Seq<U>, i: Inst, pos: int) -> bool {
    0 <= pos < s.len() && unit_ok(p, i, unit(s, pos))
}

/// An item whose unit `A` reads outside UTF mode.
pub(crate) open spec fn reads_unit(i: Inst) -> bool {
    i is Char || i is CharCaseless || i is Class
}

/// The fewest units one match of item `i` takes: a literal's length, one
/// otherwise.
pub(crate) open spec fn width<U>(p: &Program<U>, i: Inst) -> int {
    match i {
        Inst::Literal(l) => if (l as int) < p.literals@.len() {
            p.literals@[l as int]@.len() as int
        } else {
            1
        },
        _ => 1,
    }
}

/// The unit at `pos` is one item `i` can start with (outside UTF mode).
pub(crate) open spec fn first_ok<U: CodeUnit>(p: &Program<U>, s: Seq<U>, i: Inst, pos: int) -> bool {
    match i {
        Inst::Literal(l) => (l as int) < p.literals@.len() && p.literals@[l as int]@.len() > 0 && 0 <= pos
            < s.len() && s[pos] == p.literals@[l as int]@[0],
        _ => reads_unit(i) ==> 0 <= pos < s.len() && unit_ok(p, i, unit(s, pos)),
    }
}

/// An item `A` reads the one unit of: outside UTF mode a [`reads_unit`]
/// item, and in UTF mode a `Char` or `CharCaseless` below 128, which
/// matches only its own unit (`spec::lemma_ascii_read`). Opaque, so the contexts that carry
/// item moves without reading their units do not unfold it.
#[verifier::opaque]
pub(crate) open spec fn unit_read<U>(p: &Program<U>, i: Inst) -> bool {
    if p.utf {
        (i matches Inst::Char(c) && c < 0x80) || (i matches Inst::CharCaseless(a, b) && a < 0x80 && b < 0x80)
    } else {
        reads_unit(i)
    }
}

/// One match of item `i` from `pos` to `q`.
pub(crate) open spec fn item_move<U: CodeUnit>(p: &Program<U>, s: Seq<U>, i: Inst, pos: int, q: int) -> bool {
    &&& 0 <= pos <= q <= s.len()
    &&& match i {
        Inst::Literal(l) => (l as int) < p.literals@.len() && q == pos + p.literals@[l as int]@.len()
            && s.subrange(pos, q) == p.literals@[l as int]@,
        _ => pos < q && (unit_read(p, i) ==> q == pos + 1 && unit_ok(p, i, unit(s, pos))) && ((first_item(i) && !p.utf)
            ==> first_unit_ok(p, s, i, pos)),
    }
}

/// A run of item `i`, repeated at least `min` times, from `pos` to `q`.
pub(crate) open spec fn run_move<U: CodeUnit>(p: &Program<U>, s: Seq<U>, i: Inst, min: u32, pos: int, q: int) -> bool {
    &&& 0 <= pos <= q <= s.len()
    &&& !p.utf ==> q - pos >= min * width(p, i) && (q > pos ==> first_ok(p, s, i, pos))
}

/// `t` is a return address into `group`: the instruction before it is a
/// `Recurse` into the group.
pub(crate) open spec fn returns_after<U>(p: &Program<U>, t: int, group: u32) -> bool {
    &&& 1 <= t <= p.insts@.len()
    &&& p.insts@[t - 1] matches Inst::Recurse { group: g, .. } && g == group
}

/// One move of `A(p)` over `s`: from `(pc, pos)` to `(pc2, pos2)`.
/// Opaque, so the machine's step does not unfold every instruction's
/// move; the `lemma_edge_*` lemmas state the moves it takes.
#[verifier::opaque]
pub(crate) open spec fn edge<U: CodeUnit>(p: &Program<U>, s: Seq<U>, pc: int, pos: int, pc2: int, pos2: int) -> bool {
    &&& 0 <= pc < p.insts@.len()
    &&& 0 <= pos <= s.len()
    &&& {
        let i = p.insts@[pc];
        if i.repeatable_possessive() {
            pc2 == pc + 1 && item_move(p, s, i, pos, pos2)
        } else {
            match i {
                Inst::Split { first, second } => pos2 == pos && (pc2 == first || pc2 == second),
                Inst::Jump(t) => pos2 == pos && pc2 == t,
                Inst::Repeat { exit, .. } => pos2 == pos && (pc2 == pc + 1 || pc2 == exit),
                Inst::NullCheck { exit, .. } => pos2 == pos && (pc2 == pc + 1 || pc2 == exit),
                Inst::Cond { no, .. } => pos2 == pos && (pc2 == pc + 1 || pc2 == no),
                Inst::Match => pos2 == pos && pc2 == matched_pc(p),
                Inst::Verb { verb: Verb::Accept, .. } => pos2 == pos && pc2 == matched_pc(p),
                Inst::Fail => false,
                Inst::RepeatOne { min, .. } => pc + 1 < p.insts@.len() && pc2 == pc + 2 && run_move(
                    p,
                    s,
                    p.insts@[pc + 1],
                    min,
                    pos,
                    pos2,
                ),
                Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefCaseless { .. }
                | Inst::BackrefListCaseless { .. } => pc2 == pc + 1 && pos <= pos2 <= s.len(),
                Inst::LookStart { .. } => plain_look(i) && pos2 == pos && look_exit(p, pc, pc2),
                Inst::Recurse { target, .. } => pos2 == pos && pc2 == target,
                Inst::GroupEnd { group } => pos2 == pos && (pc2 == pc + 1 || returns_after(p, pc2, group)),
                Inst::LookEnd => false,
                // VS-propw: the view's `\p`, a local item but not a
                // repeatable one, moves as an item.
                Inst::PropWide { .. } => pc2 == pc + 1 && item_move(p, s, i, pos, pos2),
                _ => pos2 == pos && pc2 == pc + 1,
            }
        }
    }
}

/// The instructions whose move `A` takes without consuming, to the next
/// instruction or to a target: what `ctl_move` says of them.
pub(crate) open spec fn ctl_move(i: Inst, pc: int, pc2: int) -> bool {
    !i.repeatable_possessive() && match i {
        Inst::Split { first, second } => pc2 == first || pc2 == second,
        Inst::Jump(t) => pc2 == t,
        Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => pc2 == pc + 1 || pc2 == exit,
        Inst::Cond { no, .. } => pc2 == pc + 1 || pc2 == no,
        Inst::Match | Inst::Verb { verb: Verb::Accept, .. } | Inst::Fail | Inst::RepeatOne { .. } | Inst::Backref { .. }
        | Inst::BackrefList { .. } | Inst::BackrefCaseless { .. } | Inst::BackrefListCaseless { .. }
        | Inst::LookStart { .. } | Inst::LookEnd | Inst::Recurse { .. } | Inst::GroupEnd { .. }
        | Inst::PropWide { .. } => false,
        _ => pc2 == pc + 1,
    }
}

/// A [`ctl_move`] is a move of `A`.
pub(crate) proof fn lemma_edge_ctl<U: CodeUnit>(p: &Program<U>, s: Seq<U>, pc: int, pos: int, pc2: int)
    requires
        0 <= pc < p.insts@.len(),
        0 <= pos <= s.len(),
        ctl_move(p.insts@[pc], pc, pc2),
    ensures
        edge(p, s, pc, pos, pc2, pos),
{
    reveal(edge);
}

/// An item's move is a move of `A`.
pub(crate) proof fn lemma_edge_item<U: CodeUnit>(p: &Program<U>, s: Seq<U>, pc: int, pos: int, q: int)
    requires
        0 <= pc < p.insts@.len(),
        p.insts@[pc].repeatable_possessive() || p.insts@[pc] is PropWide,
        item_move(p, s, p.insts@[pc], pos, q),
    ensures
        edge(p, s, pc, pos, pc + 1, q),
{
    reveal(edge);
}

/// `Match` and `(*ACCEPT)` move to "matched".
pub(crate) proof fn lemma_edge_match<U: CodeUnit>(p: &Program<U>, s: Seq<U>, pc: int, pos: int)
    requires
        0 <= pc < p.insts@.len(),
        0 <= pos <= s.len(),
        p.insts@[pc] is Match || p.insts@[pc] matches Inst::Verb { verb: Verb::Accept, .. },
    ensures
        edge(p, s, pc, pos, matched_pc(p), pos),
{
    reveal(edge);
}

/// A backreference moves forward, inside the subject.
pub(crate) proof fn lemma_edge_backref<U: CodeUnit>(p: &Program<U>, s: Seq<U>, pc: int, pos: int, q: int)
    requires
        0 <= pc < p.insts@.len(),
        0 <= pos <= q <= s.len(),
        p.insts@[pc] is Backref || p.insts@[pc] is BackrefList || p.insts@[pc] is BackrefCaseless
            || p.insts@[pc] is BackrefListCaseless,
    ensures
        edge(p, s, pc, pos, pc + 1, q),
{
    reveal(edge);
}

/// A `RepeatOne`'s run moves past its item.
pub(crate) proof fn lemma_edge_repeat<U: CodeUnit>(p: &Program<U>, s: Seq<U>, pc: int, pos: int, q: int)
    requires
        0 <= pc,
        pc + 1 < p.insts@.len(),
        0 <= pos <= s.len(),
        p.insts@[pc] matches Inst::RepeatOne { min, .. } && run_move(p, s, p.insts@[pc + 1], min, pos, q),
    ensures
        edge(p, s, pc, pos, pc + 2, q),
{
    reveal(edge);
}

/// `f` holds at the attempt's start `(0, at)` and is closed under the
/// moves of `A(p)` over `s`.
pub(crate) open spec fn closed_under<U: CodeUnit>(
    p: &Program<U>,
    s: Seq<U>,
    at: int,
    f: spec_fn(int, int) -> bool,
) -> bool {
    &&& f(0, at)
    &&& forall|pc: int, pos: int, pc2: int, pos2: int|
        #[trigger] edge(p, s, pc, pos, pc2, pos2) && f(pc, pos) ==> f(pc2, pos2)
}

/// `(pc, pos)` is reachable in `A(p)` over `s` from the attempt's start
/// `(0, at)`: it is in every set closed under the moves that holds the
/// start.
pub(crate) closed spec fn reach<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, pc: int, pos: int) -> bool {
    forall|f: spec_fn(int, int) -> bool| #[trigger] closed_under(p, s, at, f) ==> f(pc, pos)
}

/// An attempt at `at` can report a match ending at `end`: "matched" is
/// reachable there.
pub(crate) open spec fn matched<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, end: int) -> bool {
    reach(p, s, at, matched_pc(p), end)
}

/// The attempt's start is reachable.
pub(crate) proof fn lemma_reach_start<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int)
    ensures
        reach(p, s, at, 0, at),
{
    reveal(reach);
}

/// A move from a reachable configuration reaches its end.
pub(crate) proof fn lemma_reach_edge<U: CodeUnit>(
    p: &Program<U>,
    s: Seq<U>,
    at: int,
    pc: int,
    pos: int,
    pc2: int,
    pos2: int,
)
    requires
        reach(p, s, at, pc, pos),
        edge(p, s, pc, pos, pc2, pos2),
    ensures
        reach(p, s, at, pc2, pos2),
{
    reveal(edge);
    reveal(reach);
    assert forall|f: spec_fn(int, int) -> bool| #[trigger] closed_under(p, s, at, f) implies f(pc2, pos2) by {
        assert(f(pc, pos));
    }
}

/// A fact closed under the moves holds at every reachable configuration.
pub(crate) proof fn lemma_reach_closed<U: CodeUnit>(
    p: &Program<U>,
    s: Seq<U>,
    at: int,
    f: spec_fn(int, int) -> bool,
    pc: int,
    pos: int,
)
    requires
        reach(p, s, at, pc, pos),
        closed_under(p, s, at, f),
    ensures
        f(pc, pos),
{
    reveal(reach);
}

/// A run extended by one more item is a run.
pub(crate) proof fn lemma_run_item<U: CodeUnit>(p: &Program<U>, s: Seq<U>, i: Inst, min: u32, p0: int, end: int, e: int)
    requires
        run_move(p, s, i, min, p0, end),
        item_move(p, s, i, end, e),
    ensures
        run_move(p, s, i, min, p0, e),
        e - end >= width(p, i),
{
    reveal(unit_read);
    if !p.utf {
        if end == p0 && e > end {
            if let Inst::Literal(l) = i {
                assert(s.subrange(end, e)[0] == s[end]);
            }
        }
    }
}

/// A run's end moved back between two run ends is a run end.
pub(crate) proof fn lemma_run_between<U: CodeUnit>(
    p: &Program<U>,
    s: Seq<U>,
    i: Inst,
    min: u32,
    p0: int,
    lo: int,
    hi: int,
    q: int,
)
    requires
        run_move(p, s, i, min, p0, lo),
        run_move(p, s, i, min, p0, hi),
        lo <= q <= hi,
    ensures
        run_move(p, s, i, min, p0, q),
{
}

// ---- lookarounds: the pushdown automaton the VM's attempts walk ----

/// The open lookarounds of a configuration, innermost last: each one's
/// `LookStart` and the position it started at.
#[cfg(verus_keep_ghost)]
pub(crate) type Openers = Seq<(int, int)>;

/// `(*ACCEPT)`.
pub(crate) open spec fn is_accept(i: Inst) -> bool {
    i matches Inst::Verb { verb: Verb::Accept, .. }
}

/// Where the lookaround at `s` goes on after it: past its `LookEnd`, or a
/// condition's "no" branch.
pub(crate) open spec fn look_exit<U>(p: &Program<U>, s: int, t: int) -> bool {
    &&& 0 <= s < p.insts@.len()
    &&& match p.insts@[s] {
        Inst::LookStart { end, cond_no, .. } => t == end + 1 || (cond_no matches Some(no) && t == no),
        _ => false,
    }
}

/// One move of the pushdown automaton `A'(p)` over `s`, with the open
/// lookarounds `sg` before and `sg2` after:
/// - a move of `A` that keeps the lookarounds (but `(*ACCEPT)` inside
///   one, which ends it);
/// - a covered `LookStart` opens its lookaround: on to its body, at any
///   position (a lookbehind's body starts before it);
/// - a `LookEnd` or `(*ACCEPT)` closes the innermost lookaround: on where
///   it goes on, at the position it started at.
pub(crate) open spec fn edge2<U: CodeUnit>(
    p: &Program<U>,
    s: Seq<U>,
    pc: int,
    pos: int,
    sg: Openers,
    pc2: int,
    pos2: int,
    sg2: Openers,
) -> bool {
    ||| sg2 == sg && edge(p, s, pc, pos, pc2, pos2) && !(sg.len() > 0 && is_accept(p.insts@[pc]))
    ||| {
        &&& 0 <= pc < p.insts@.len()
        &&& plain_look(p.insts@[pc])
        &&& 0 <= pos <= s.len()
        &&& pc2 == pc + 1
        &&& 0 <= pos2 <= s.len()
        &&& sg2 == sg.push((pc, pos))
    }
    ||| {
        &&& 0 <= pc < p.insts@.len()
        &&& sg.len() > 0
        &&& (p.insts@[pc] is LookEnd || is_accept(p.insts@[pc]))
        &&& look_exit(p, sg.last().0, pc2)
        &&& pos2 == sg.last().1
        &&& sg2 == sg.drop_last()
    }
}

/// `f` holds at the attempt's start `(0, at, [])` and is closed under the
/// moves of `A'(p)` over `s`.
pub(crate) open spec fn closed_under2<U: CodeUnit>(
    p: &Program<U>,
    s: Seq<U>,
    at: int,
    f: spec_fn(int, int, Openers) -> bool,
) -> bool {
    &&& f(0, at, Seq::empty())
    &&& forall|pc: int, pos: int, sg: Openers, pc2: int, pos2: int, sg2: Openers|
        #[trigger] edge2(p, s, pc, pos, sg, pc2, pos2, sg2) && f(pc, pos, sg) ==> f(pc2, pos2, sg2)
}

/// `(pc, pos)` with the open lookarounds `sg` is reachable in `A'(p)` over
/// `s` from the attempt's start.
pub(crate) closed spec fn reach2<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, pc: int, pos: int, sg: Openers) -> bool {
    forall|f: spec_fn(int, int, Openers) -> bool| #[trigger] closed_under2(p, s, at, f) ==> f(pc, pos, sg)
}

/// The attempt's start is reachable, with no lookaround open.
pub(crate) proof fn lemma_reach2_start<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int)
    ensures
        reach2(p, s, at, 0, at, Seq::empty()),
{
    reveal(reach2);
}

/// A move of `A'` from a reachable configuration reaches its end.
pub(crate) proof fn lemma_reach2_step<U: CodeUnit>(
    p: &Program<U>,
    s: Seq<U>,
    at: int,
    pc: int,
    pos: int,
    sg: Openers,
    pc2: int,
    pos2: int,
    sg2: Openers,
)
    requires
        reach2(p, s, at, pc, pos, sg),
        edge2(p, s, pc, pos, sg, pc2, pos2, sg2),
    ensures
        reach2(p, s, at, pc2, pos2, sg2),
{
    reveal(reach2);
    assert forall|f: spec_fn(int, int, Openers) -> bool| #[trigger] closed_under2(p, s, at, f) implies f(pc2, pos2, sg2) by {
        assert(f(pc, pos, sg));
    }
}

/// A move of `A` that keeps the open lookarounds, from a reachable
/// configuration.
pub(crate) proof fn lemma_reach2_edge<U: CodeUnit>(
    p: &Program<U>,
    s: Seq<U>,
    at: int,
    pc: int,
    pos: int,
    pc2: int,
    pos2: int,
    sg: Openers,
)
    requires
        reach2(p, s, at, pc, pos, sg),
        edge(p, s, pc, pos, pc2, pos2),
        !(sg.len() > 0 && is_accept(p.insts@[pc])),
    ensures
        reach2(p, s, at, pc2, pos2, sg),
{
    lemma_reach2_step(p, s, at, pc, pos, sg, pc2, pos2, sg);
}

/// A fact closed under the moves of `A'` holds at every reachable
/// configuration.
pub(crate) proof fn lemma_reach2_closed<U: CodeUnit>(
    p: &Program<U>,
    s: Seq<U>,
    at: int,
    f: spec_fn(int, int, Openers) -> bool,
    pc: int,
    pos: int,
    sg: Openers,
)
    requires
        reach2(p, s, at, pc, pos, sg),
        closed_under2(p, s, at, f),
    ensures
        f(pc, pos, sg),
{
    reveal(reach2);
}

/// A configuration of `A'` with no lookaround open is reachable in `A`:
/// each lookaround the path walked into is `A`'s move past it.
pub(crate) proof fn lemma_reach2_flat<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, pc: int, pos: int)
    requires
        reach2(p, s, at, pc, pos, Seq::empty()),
    ensures
        reach(p, s, at, pc, pos),
{
    reveal(edge);
    let f = |pc: int, pos: int, sg: Openers|
        if sg.len() == 0 {
            reach(p, s, at, pc, pos)
        } else {
            &&& 0 <= sg[0].0 < p.insts@.len()
            &&& plain_look(p.insts@[sg[0].0])
            &&& 0 <= sg[0].1 <= s.len()
            &&& reach(p, s, at, sg[0].0, sg[0].1)
        };
    lemma_reach_start(p, s, at);
    assert forall|pc: int, pos: int, sg: Openers, pc2: int, pos2: int, sg2: Openers|
        #[trigger] edge2(p, s, pc, pos, sg, pc2, pos2, sg2) && f(pc, pos, sg) implies f(pc2, pos2, sg2) by {
        if sg2 == sg && edge(p, s, pc, pos, pc2, pos2) && !(sg.len() > 0 && is_accept(p.insts@[pc])) {
            if sg.len() == 0 {
                lemma_reach_edge(p, s, at, pc, pos, pc2, pos2);
            }
        } else if 0 <= pc < p.insts@.len() && plain_look(p.insts@[pc]) && sg2 == sg.push((pc, pos)) && 0
            <= pos <= s.len() {
            if sg.len() > 0 {
                assert(sg2[0] == sg[0]);
            } else {
                assert(sg2[0] == (pc, pos));
            }
        } else {
            assert(sg.len() > 0 && look_exit(p, sg.last().0, pc2) && pos2 == sg.last().1 && sg2 == sg.drop_last());
            if sg.len() == 1 {
                assert(sg.last() == sg[0]);
                lemma_reach_edge(p, s, at, sg[0].0, sg[0].1, pc2, pos2);
            } else {
                assert(sg2[0] == sg[0]);
            }
        }
    }
    assert(closed_under2(p, s, at, f));
    lemma_reach2_closed(p, s, at, f, pc, pos, Seq::empty());
}

/// Instruction `k` is in the body of the lookaround at `s`, its
/// `LookEnd` included.
pub(crate) open spec fn in_body<U>(p: &Program<U>, s: int, k: int) -> bool {
    &&& 0 <= s < p.insts@.len()
    &&& p.insts@[s] is LookStart
    &&& s < k <= body_end(p.insts@[s])
}

/// A `LookStart`'s `LookEnd`.
pub(crate) open spec fn body_end(i: Inst) -> int {
    match i {
        Inst::LookStart { end, .. } => end as int,
        _ => -1,
    }
}

/// `t` is a target of `A`'s moves from `k`, read off the instruction.
pub(crate) open spec fn succ<U>(p: &Program<U>, k: int, t: int) -> bool {
    &&& 0 <= k < p.insts@.len()
    &&& {
        let i = p.insts@[k];
        if i.repeatable_possessive() {
            t == k + 1
        } else {
            match i {
                Inst::Split { first, second } => t == first || t == second,
                Inst::Jump(x) => t == x,
                Inst::Repeat { exit, .. } => t == k + 1 || t == exit,
                Inst::NullCheck { exit, .. } => t == k + 1 || t == exit,
                Inst::Cond { no, .. } => t == k + 1 || t == no,
                Inst::Match => t == matched_pc(p),
                Inst::Verb { verb: Verb::Accept, .. } => t == matched_pc(p),
                Inst::Fail => false,
                Inst::RepeatOne { .. } => t == k + 2,
                Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefCaseless { .. }
                | Inst::BackrefListCaseless { .. } => t == k + 1,
                Inst::LookStart { .. } => plain_look(i) && look_exit(p, k, t),
                Inst::Recurse { target, .. } => t == target,
                Inst::GroupEnd { group } => t == k + 1 || returns_after(p, t, group),
                Inst::LookEnd => false,
                _ => t == k + 1,
            }
        }
    }
}

/// A move of `A` goes to a target of its instruction.
pub(crate) proof fn lemma_edge_succ<U: CodeUnit>(p: &Program<U>, s: Seq<U>, pc: int, pos: int, pc2: int, pos2: int)
    requires
        edge(p, s, pc, pos, pc2, pos2),
    ensures
        succ(p, pc, pc2),
{
    reveal(edge);
}

/// Every covered lookaround's body keeps control inside it: every target
/// of an instruction in it (but `(*ACCEPT)`, which ends the lookaround,
/// and its `LookEnd`, which has none) is in it. So "matched" is not
/// reached inside a body. A body ends at a `LookEnd`, before the program does. A
/// lookaround in a body ends before the body does.
pub(crate) open spec fn bodies_closed<U>(p: &Program<U>) -> bool {
    &&& forall|s: int|
        0 <= s < p.insts@.len() && plain_look(#[trigger] p.insts@[s]) ==> s < body_end(p.insts@[s]) < p.insts@.len()
            && p.insts@[body_end(p.insts@[s])] is LookEnd
    &&& forall|s: int, k: int, t: int|
        0 <= s < p.insts@.len() && plain_look(p.insts@[s]) && #[trigger] in_body(p, s, k) && k < p.insts@.len()
            && !is_accept(p.insts@[k]) && #[trigger] succ(p, k, t) ==> in_body(p, s, t)
    &&& forall|s: int, k: int|
        0 <= s < p.insts@.len() && plain_look(p.insts@[s]) && #[trigger] in_body(p, s, k) && k < p.insts@.len()
            && plain_look(p.insts@[k]) ==> body_end(p.insts@[k]) < body_end(p.insts@[s])
}

/// The open lookarounds of a reachable configuration are covered, each
/// inside the body of the one before, and the configuration is inside the
/// innermost's body.
pub(crate) open spec fn nested<U>(p: &Program<U>, pc: int, sg: Openers) -> bool {
    &&& forall|i: int| 0 <= i < sg.len() ==> plain_look(p.insts@[#[trigger] sg[i].0]) && 0 <= sg[i].0 < p.insts@.len()
    &&& forall|i: int| 1 <= i < sg.len() ==> in_body(p, sg[i - 1].0, (#[trigger] sg[i]).0)
    &&& sg.len() > 0 ==> in_body(p, sg.last().0, pc)
}

/// Reachable configurations of a program whose bodies are closed nest.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reach2_nested<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, pc: int, pos: int, sg: Openers)
    requires
        reach2(p, s, at, pc, pos, sg),
        bodies_closed(p),
    ensures
        nested(p, pc, sg),
{
    let f = |pc: int, pos: int, sg: Openers| nested(p, pc, sg);
    assert forall|pc: int, pos: int, sg: Openers, pc2: int, pos2: int, sg2: Openers|
        #[trigger] edge2(p, s, pc, pos, sg, pc2, pos2, sg2) && f(pc, pos, sg) implies f(pc2, pos2, sg2) by {
        if sg2 == sg && edge(p, s, pc, pos, pc2, pos2) && !(sg.len() > 0 && is_accept(p.insts@[pc])) {
            if sg.len() > 0 {
                lemma_edge_succ(p, s, pc, pos, pc2, pos2);
                assert(in_body(p, sg.last().0, pc));
                assert(succ(p, pc, pc2));
            }
        } else if 0 <= pc < p.insts@.len() && plain_look(p.insts@[pc]) && sg2 == sg.push((pc, pos)) && pc2 == pc
            + 1 {
            assert forall|i: int| 0 <= i < sg2.len() implies plain_look(p.insts@[#[trigger] sg2[i].0]) && 0 <= sg2[i].0
                < p.insts@.len() by {
                if i < sg.len() {
                    assert(sg2[i] == sg[i]);
                }
            }
            assert forall|i: int| 1 <= i < sg2.len() implies in_body(p, sg2[i - 1].0, (#[trigger] sg2[i]).0) by {
                if i < sg.len() {
                    assert(sg2[i - 1] == sg[i - 1]);
                    assert(sg2[i] == sg[i]);
                } else {
                    assert(sg2[i - 1] == sg.last());
                }
            }
        } else {
            assert(sg.len() > 0 && look_exit(p, sg.last().0, pc2) && sg2 == sg.drop_last());
            assert forall|i: int| 0 <= i < sg2.len() implies plain_look(p.insts@[#[trigger] sg2[i].0]) && 0 <= sg2[i].0
                < p.insts@.len() by {
                assert(sg2[i] == sg[i]);
            }
            assert forall|i: int| 1 <= i < sg2.len() implies in_body(p, sg2[i - 1].0, (#[trigger] sg2[i]).0) by {
                assert(sg2[i - 1] == sg[i - 1]);
                assert(sg2[i] == sg[i]);
            }
            if sg2.len() > 0 {
                let o = sg.last().0;
                let n = sg.len() as int;
                assert(sg[n - 1] == sg.last());
                assert(in_body(p, sg[n - 2].0, sg[n - 1].0));
                assert(sg2.last() == sg[n - 2]);
                assert(plain_look(p.insts@[sg[n - 1].0]));
                assert(succ(p, o, pc2));
                assert(in_body(p, sg2.last().0, o));
            }
        }
    }
    assert(closed_under2(p, s, at, f));
    lemma_reach2_closed(p, s, at, f, pc, pos, sg);
}

/// "Matched" is reached with no lookaround open, so in `A`.
pub(crate) proof fn lemma_matched2<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, e: int, sg: Openers)
    requires
        reach2(p, s, at, matched_pc(p), e, sg),
        bodies_closed(p),
    ensures
        matched(p, s, at, e),
{
    lemma_reach2_nested(p, s, at, matched_pc(p), e, sg);
    if sg.len() > 0 {
        let o = sg.last().0;
        assert(in_body(p, o, matched_pc(p)));
    }
    assert(sg =~= Seq::<(int, int)>::empty());
    lemma_reach2_flat(p, s, at, matched_pc(p), e);
}

/// The lookarounds open from `j` on are all inside the body of the one at
/// `j` (`nested`, and a lookaround in a body ends before it).
#[verifier::spinoff_prover]
proof fn lemma_nested_inside<U>(p: &Program<U>, pc: int, sg: Openers, j: int, m: int)
    requires
        nested(p, pc, sg),
        bodies_closed(p),
        0 <= j < m < sg.len(),
    ensures
        in_body(p, sg[j].0, sg[m].0),
    decreases m - j,
{
    if m > j + 1 {
        lemma_nested_inside(p, pc, sg, j, m - 1);
        assert(in_body(p, sg[m - 1].0, sg[m].0));
        assert(plain_look(p.insts@[sg[j].0]));
        assert(plain_look(p.insts@[sg[m - 1].0]));
        assert(body_end(p.insts@[sg[m - 1].0]) < body_end(p.insts@[sg[j].0]));
    } else {
        assert(in_body(p, sg[m - 1].0, (sg[m]).0));
    }
}

/// At the `LookEnd` of an open lookaround, that lookaround is the
/// innermost one open.
pub(crate) proof fn lemma_innermost_end<U>(p: &Program<U>, pc: int, sg: Openers, j: int)
    requires
        nested(p, pc, sg),
        bodies_closed(p),
        0 <= j < sg.len(),
        pc == body_end(p.insts@[sg[j].0]),
    ensures
        j == sg.len() - 1,
{
    let n = sg.len() - 1;
    if j < n {
        lemma_nested_inside(p, pc, sg, j, n);
        assert(sg.last() == sg[n]);
        assert(plain_look(p.insts@[sg[j].0]));
        assert(plain_look(p.insts@[sg[n].0]));
        assert(body_end(p.insts@[sg[n].0]) < body_end(p.insts@[sg[j].0]));
    }
}

// ---- frames ----

/// An open lookaround's frame (`assert`'s `OPEN`).
pub(crate) open spec fn open_look(f: Frame) -> bool {
    f matches Frame::Group { kind: GroupKind::Look, aux, .. } && aux == 0
}

/// The open lookaround an open frame records: its `LookStart` and where
/// it started.
pub(crate) open spec fn opener(f: Frame) -> (int, int) {
    match f {
        Frame::Group { pc, pos, .. } => (pc as int, pos as int),
        _ => (0, 0),
    }
}

/// A non-atomic lookaround's closed frame (`assert`'s `CLOSED`).
pub(crate) open spec fn closed_look(f: Frame) -> bool {
    f matches Frame::Group { kind: GroupKind::Look, aux, .. } && aux == 1
}

/// The index of a closed frame's open frame (its `pos`).
pub(crate) open spec fn closed_to(f: Frame) -> int {
    match f {
        Frame::Group { pos, .. } => pos as int,
        _ => 0,
    }
}

/// The top frame closes a lookaround: the frames from its open frame up
/// are the closed body's, which backtracking reopens.
pub(crate) open spec fn closes(st: Seq<Frame>) -> bool {
    &&& st.len() > 0
    &&& closed_look(st.last())
    &&& 0 <= closed_to(st.last()) < st.len() - 1
}

/// The open lookarounds a stack holds, innermost last: its open frames,
/// but those of closed lookarounds.
pub(crate) open spec fn alpha(st: Seq<Frame>) -> Openers
    decreases st.len(),
{
    if st.len() == 0 {
        Seq::empty()
    } else if open_look(st.last()) {
        alpha(st.drop_last()).push(opener(st.last()))
    } else if closes(st) {
        alpha(st.subrange(0, closed_to(st.last())))
    } else {
        alpha(st.drop_last())
    }
}

/// The index of the innermost open non-atomic lookaround's frame
/// ([`MatchState::open_look`](super::stack::MatchState)).
pub(crate) open spec fn inl<U>(p: &Program<U>, st: Seq<Frame>) -> Option<usize>
    decreases st.len(),
{
    if st.len() == 0 {
        None
    } else if open_look(st.last()) {
        if 0 <= opener(st.last()).0 < p.insts@.len() && nonatomic_look(p.insts@[opener(st.last()).0]) {
            Some((st.len() - 1) as usize)
        } else {
            inl(p, st.drop_last())
        }
    } else if closes(st) {
        inl(p, st.subrange(0, closed_to(st.last())))
    } else {
        inl(p, st.drop_last())
    }
}

/// What a pushed frame does to the open lookarounds.
pub(crate) proof fn lemma_alpha_push<U>(p: &Program<U>, st: Seq<Frame>, f: Frame)
    ensures
        alpha(st.push(f)) == if open_look(f) {
            alpha(st).push(opener(f))
        } else if closed_look(f) && 0 <= closed_to(f) < st.len() {
            alpha(st.subrange(0, closed_to(f)))
        } else {
            alpha(st)
        },
        inl(p, st.push(f)) == if open_look(f) && 0 <= opener(f).0 < p.insts@.len() && nonatomic_look(
            p.insts@[opener(f).0],
        ) {
            Some(st.len() as usize)
        } else if open_look(f) {
            inl(p, st)
        } else if closed_look(f) && 0 <= closed_to(f) < st.len() {
            inl(p, st.subrange(0, closed_to(f)))
        } else {
            inl(p, st)
        },
{
    assert(st.push(f).drop_last() =~= st);
    assert(st.push(f).last() == f);
    if closed_look(f) && 0 <= closed_to(f) < st.len() {
        assert(st.push(f).subrange(0, closed_to(f)) =~= st.subrange(0, closed_to(f)));
    }
}

/// A top frame that neither opens nor closes a lookaround adds none.
pub(crate) proof fn lemma_alpha_plain<U>(p: &Program<U>, st: Seq<Frame>)
    requires
        st.len() > 0,
        !open_look(st.last()),
        !closed_look(st.last()),
    ensures
        alpha(st) == alpha(st.drop_last()),
        inl(p, st) == inl(p, st.drop_last()),
{
}

/// Stacks whose frames agree on what they open and close have the same
/// open lookarounds, prefix by prefix.
pub(crate) proof fn lemma_alpha_alike<U>(p: &Program<U>, s: Seq<Frame>, t: Seq<Frame>, n: int)
    requires
        s.len() == t.len(),
        0 <= n <= s.len(),
        forall|j: int| 0 <= j < s.len() ==> #[trigger] alike(s[j], t[j]),
    ensures
        alpha(s.subrange(0, n)) == alpha(t.subrange(0, n)),
        inl(p, s.subrange(0, n)) == inl(p, t.subrange(0, n)),
    decreases n,
{
    if n > 0 {
        let a = s.subrange(0, n);
        let b = t.subrange(0, n);
        assert(a.last() == s[n - 1]);
        assert(b.last() == t[n - 1]);
        assert(alike(s[n - 1], t[n - 1]));
        assert(a.drop_last() =~= s.subrange(0, n - 1));
        assert(b.drop_last() =~= t.subrange(0, n - 1));
        lemma_alpha_alike(p, s, t, n - 1);
        if closes(a) {
            let q = closed_to(a.last());
            assert(a.subrange(0, q) =~= s.subrange(0, q));
            assert(b.subrange(0, q) =~= t.subrange(0, q));
            lemma_alpha_alike(p, s, t, q);
        }
    }
}

/// Two frames agree on what they open and close, and on their trail
/// marks.
pub(crate) open spec fn alike(f: Frame, g: Frame) -> bool {
    &&& open_look(f) == open_look(g)
    &&& open_look(f) ==> opener(f) == opener(g)
    &&& closed_look(f) == closed_look(g)
    &&& closed_look(f) ==> closed_to(f) == closed_to(g)
    &&& mark(f) == mark(g)
}

/// An open lookaround on a stack is recorded by one of its open frames.
pub(crate) proof fn lemma_alpha_frame(st: Seq<Frame>) -> (j: int)
    requires
        alpha(st).len() > 0,
    ensures
        0 <= j < st.len(),
        open_look(st[j]),
        opener(st[j]) == alpha(st).last(),
    decreases st.len(),
{
    if open_look(st.last()) {
        st.len() - 1
    } else if closes(st) {
        let q = closed_to(st.last());
        let j = lemma_alpha_frame(st.subrange(0, q));
        assert(st[j] == st.subrange(0, q)[j]);
        j
    } else {
        let j = lemma_alpha_frame(st.drop_last());
        assert(st[j] == st.drop_last()[j]);
        j
    }
}

/// The innermost open non-atomic lookaround's frame records one of the
/// open lookarounds, and the ones open below it are its prefix's.
pub(crate) proof fn lemma_inl_alpha<U>(p: &Program<U>, st: Seq<Frame>, i: int)
    requires
        inl(p, st) == Some(i as usize),
        0 <= i <= usize::MAX,
        st.len() <= usize::MAX,
    ensures
        i < st.len(),
        open_look(st[i]),
        alpha(st.subrange(0, i)).len() < alpha(st).len(),
        alpha(st).subrange(0, alpha(st.subrange(0, i)).len() as int + 1) == alpha(st.subrange(0, i)).push(opener(st[i])),
    decreases st.len(),
{
    let n = st.len() as int;
    if open_look(st.last()) && 0 <= opener(st.last()).0 < p.insts@.len() && nonatomic_look(
        p.insts@[opener(st.last()).0],
    ) {
        assert(i == n - 1);
        assert(st.drop_last() =~= st.subrange(0, i));
        assert(st.last() == st[i]);
        let a = alpha(st);
        assert(a.subrange(0, alpha(st.subrange(0, i)).len() as int + 1) =~= a);
    } else if open_look(st.last()) {
        lemma_inl_alpha(p, st.drop_last(), i);
        assert(st.drop_last()[i] == st[i]);
        assert(st.drop_last().subrange(0, i) =~= st.subrange(0, i));
        let k = alpha(st.subrange(0, i)).len() as int + 1;
        assert(alpha(st).subrange(0, k) =~= alpha(st.drop_last()).subrange(0, k));
    } else if closes(st) {
        let q = closed_to(st.last());
        lemma_inl_alpha(p, st.subrange(0, q), i);
        assert(st.subrange(0, q)[i] == st[i]);
        assert(st.subrange(0, q).subrange(0, i) =~= st.subrange(0, i));
    } else {
        lemma_inl_alpha(p, st.drop_last(), i);
        assert(st.drop_last()[i] == st[i]);
        assert(st.drop_last().subrange(0, i) =~= st.subrange(0, i));
    }
}

// ---- the trail and the innermost open non-atomic lookaround ----

/// The trail length a frame recorded when it was pushed.
pub(crate) open spec fn mark(f: Frame) -> int {
    match f {
        Frame::Choice { trail, .. } => trail as int,
        Frame::Group { trail, .. } => trail as int,
        Frame::Repeat { trail, .. } => trail as int,
        Frame::Memo { trail, .. } => trail as int,
    }
}

/// What [`MatchState::open_look`](super::stack::MatchState) is once the
/// trail is undone to length `m`, from `cur` now: the value the first
/// `OpenLook` entry at or after `m` saved, else `cur`.
pub(crate) open spec fn rewind(cur: Option<usize>, tr: Seq<Undo>, m: int) -> Option<usize>
    decreases tr.len() - m,
{
    if m < 0 || m >= tr.len() {
        cur
    } else {
        match tr[m] {
            Undo::OpenLook { old } => old,
            _ => rewind(cur, tr, m + 1),
        }
    }
}

/// The trail keeps `open_look` for backtracking (WT1): the stack's marks
/// rise and stay within the trail, and undoing the trail to a frame's
/// mark gives the innermost open non-atomic lookaround below the frame.
pub(crate) closed spec fn looks_log<U>(p: &Program<U>, st: Seq<Frame>, tr: Seq<Undo>, cur: Option<usize>) -> bool {
    &&& forall|i: int, j: int| 0 <= i < j < st.len() ==> mark(#[trigger] st[i]) <= mark(#[trigger] st[j])
    &&& forall|k: int| 0 <= k < st.len() ==> mark(#[trigger] st[k]) <= tr.len()
    &&& forall|k: int| 0 <= k < st.len() ==> rewind(cur, tr, mark(#[trigger] st[k])) == inl(p, st.subrange(0, k))
}

/// An entry other than `OpenLook` changes nothing undoing reaches.
pub(crate) proof fn lemma_rewind_push(cur: Option<usize>, tr: Seq<Undo>, e: Undo, m: int)
    requires
        0 <= m <= tr.len(),
        !(e is OpenLook),
    ensures
        rewind(cur, tr.push(e), m) == rewind(cur, tr, m),
    decreases tr.len() - m,
{
    if m < tr.len() {
        assert(tr.push(e)[m] == tr[m]);
        lemma_rewind_push(cur, tr, e, m + 1);
    } else {
        assert(tr.push(e)[m] == e);
        assert(rewind(cur, tr.push(e), m + 1) == cur);
    }
}

/// An `OpenLook` entry saving `cur` keeps what undoing reaches, whatever
/// the new value.
pub(crate) proof fn lemma_rewind_set(cur: Option<usize>, tr: Seq<Undo>, v: Option<usize>, m: int)
    requires
        0 <= m <= tr.len(),
    ensures
        rewind(v, tr.push(Undo::OpenLook { old: cur }), m) == rewind(cur, tr, m),
    decreases tr.len() - m,
{
    if m < tr.len() {
        assert(tr.push(Undo::OpenLook { old: cur })[m] == tr[m]);
        lemma_rewind_set(cur, tr, v, m + 1);
    } else {
        assert(tr.push(Undo::OpenLook { old: cur })[m] == Undo::OpenLook { old: cur });
    }
}

/// Undoing the trail's last entry keeps what undoing further reaches.
pub(crate) proof fn lemma_rewind_pop(cur: Option<usize>, tr: Seq<Undo>, m: int)
    requires
        0 <= m < tr.len(),
    ensures
        rewind(
            match tr.last() {
                Undo::OpenLook { old } => old,
                _ => cur,
            },
            tr.drop_last(),
            m,
        ) == rewind(cur, tr, m),
    decreases tr.len() - m,
{
    if m < tr.len() - 1 {
        assert(tr.drop_last()[m] == tr[m]);
        lemma_rewind_pop(cur, tr, m + 1);
    } else {
        assert(tr.last() == tr[m]);
        assert(rewind(cur, tr, m + 1) == cur);
    }
}

/// What `open` wrote after an open frame, read back: undoing to its mark
/// gives the value its `OpenLook` entry saved.
pub(crate) proof fn lemma_rewind_read(cur: Option<usize>, tr: Seq<Undo>, m: int, old: Option<usize>)
    requires
        0 <= m,
        m + 2 < tr.len(),
        tr[m] is Start,
        tr[m + 1] is Mark,
        tr[m + 2] == (Undo::OpenLook { old }),
    ensures
        rewind(cur, tr, m) == old,
{
    assert(rewind(cur, tr, m + 1) == rewind(cur, tr, m + 2));
}

/// Pushing a frame marked at the trail's end keeps the log, when
/// `open_look` is the stack's innermost open non-atomic lookaround.
pub(crate) proof fn lemma_log_push<U>(p: &Program<U>, st: Seq<Frame>, tr: Seq<Undo>, cur: Option<usize>, f: Frame)
    requires
        looks_log(p, st, tr, cur),
        cur == inl(p, st),
        mark(f) == tr.len(),
    ensures
        looks_log(p, st.push(f), tr, cur),
{
    reveal(looks_log);
    let s2 = st.push(f);
    assert forall|k: int| 0 <= k < s2.len() implies rewind(cur, tr, mark(#[trigger] s2[k])) == inl(
        p,
        s2.subrange(0, k),
    ) by {
        if k < st.len() {
            assert(s2[k] == st[k]);
            assert(s2.subrange(0, k) =~= st.subrange(0, k));
        } else {
            assert(s2.subrange(0, k) =~= st);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < s2.len() implies mark(#[trigger] s2[i]) <= mark(#[trigger] s2[j]) by {
        assert(s2[i] == st[i]);
        if j < st.len() {
            assert(s2[j] == st[j]);
        }
    }
    assert forall|k: int| 0 <= k < s2.len() implies mark(#[trigger] s2[k]) <= tr.len() by {
        if k < st.len() {
            assert(s2[k] == st[k]);
        }
    }
}

/// A trail entry other than `OpenLook` keeps the log.
pub(crate) proof fn lemma_log_record<U>(p: &Program<U>, st: Seq<Frame>, tr: Seq<Undo>, cur: Option<usize>, e: Undo)
    requires
        looks_log(p, st, tr, cur),
        !(e is OpenLook),
    ensures
        looks_log(p, st, tr.push(e), cur),
{
    reveal(looks_log);
    assert forall|k: int| 0 <= k < st.len() implies rewind(cur, tr.push(e), mark(#[trigger] st[k])) == inl(
        p,
        st.subrange(0, k),
    ) by {
        lemma_rewind_push(cur, tr, e, mark(st[k]));
    }
}

/// Saving `open_look` on the trail and setting it keeps the log.
pub(crate) proof fn lemma_log_set<U>(p: &Program<U>, st: Seq<Frame>, tr: Seq<Undo>, cur: Option<usize>, v: Option<usize>)
    requires
        looks_log(p, st, tr, cur),
    ensures
        looks_log(p, st, tr.push(Undo::OpenLook { old: cur }), v),
{
    reveal(looks_log);
    assert forall|k: int| 0 <= k < st.len() implies rewind(v, tr.push(Undo::OpenLook { old: cur }), mark(
        #[trigger] st[k],
    )) == inl(p, st.subrange(0, k)) by {
        lemma_rewind_set(cur, tr, v, mark(st[k]));
    }
}

/// Undoing the trail's last entry, above every frame's mark, keeps the
/// log.
pub(crate) proof fn lemma_log_pop<U>(p: &Program<U>, st: Seq<Frame>, tr: Seq<Undo>, cur: Option<usize>)
    requires
        looks_log(p, st, tr, cur),
        tr.len() > 0,
        forall|k: int| 0 <= k < st.len() ==> mark(#[trigger] st[k]) < tr.len(),
    ensures
        looks_log(
            p,
            st,
            tr.drop_last(),
            match tr.last() {
                Undo::OpenLook { old } => old,
                _ => cur,
            },
        ),
{
    reveal(looks_log);
    let c2 = match tr.last() {
        Undo::OpenLook { old } => old,
        _ => cur,
    };
    assert forall|k: int| 0 <= k < st.len() implies rewind(c2, tr.drop_last(), mark(#[trigger] st[k])) == inl(
        p,
        st.subrange(0, k),
    ) by {
        lemma_rewind_pop(cur, tr, mark(st[k]));
    }
}

/// A prefix of the stack keeps the log.
// VS-scs: in a prover of its own (the module run with VS-scs over main
// exceeded its rlimit, which it meets alone).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_log_prefix<U>(p: &Program<U>, st: Seq<Frame>, tr: Seq<Undo>, cur: Option<usize>, n: int)
    requires
        looks_log(p, st, tr, cur),
        0 <= n <= st.len(),
    ensures
        looks_log(p, st.subrange(0, n), tr, cur),
{
    reveal(looks_log);
    let s2 = st.subrange(0, n);
    assert forall|k: int| 0 <= k < s2.len() implies rewind(cur, tr, mark(#[trigger] s2[k])) == inl(
        p,
        s2.subrange(0, k),
    ) by {
        assert(s2[k] == st[k]);
        assert(s2.subrange(0, k) =~= st.subrange(0, k));
    }
    assert forall|i: int, j: int| 0 <= i < j < s2.len() implies mark(#[trigger] s2[i]) <= mark(#[trigger] s2[j]) by {
        assert(s2[i] == st[i]);
        assert(s2[j] == st[j]);
    }
    assert forall|k: int| 0 <= k < s2.len() implies mark(#[trigger] s2[k]) <= tr.len() by {
        assert(s2[k] == st[k]);
    }
}

/// Frames replaced by alike ones keep the log.
pub(crate) proof fn lemma_log_alike<U>(p: &Program<U>, st: Seq<Frame>, st2: Seq<Frame>, tr: Seq<Undo>, cur: Option<usize>)
    requires
        looks_log(p, st, tr, cur),
        st2.len() == st.len(),
        forall|j: int| 0 <= j < st.len() ==> #[trigger] alike(st[j], st2[j]),
    ensures
        looks_log(p, st2, tr, cur),
{
    reveal(looks_log);
    assert forall|k: int| 0 <= k < st2.len() implies rewind(cur, tr, mark(#[trigger] st2[k])) == inl(
        p,
        st2.subrange(0, k),
    ) by {
        assert(alike(st[k], st2[k]));
        lemma_alpha_alike(p, st, st2, k);
    }
    assert forall|i: int, j: int| 0 <= i < j < st2.len() implies mark(#[trigger] st2[i]) <= mark(#[trigger] st2[j]) by {
        assert(alike(st[i], st2[i]));
        assert(alike(st[j], st2[j]));
        assert(mark(st[i]) <= mark(st[j]));
    }
    assert forall|k: int| 0 <= k < st2.len() implies mark(#[trigger] st2[k]) <= tr.len() by {
        assert(alike(st[k], st2[k]));
    }
}

/// What justifies frame `f`, with the open lookarounds `sg` below it, of
/// an attempt at `at` (WT1): every configuration backtracking resumes from
/// it is reachable in `A'`.
/// - a choice's and a memoized split's `(pc, pos)`;
/// - a repeat frame records a run of its `RepeatOne` from a reachable
///   start;
/// - an open lookaround's frame records the `LookStart`'s configuration,
///   and a lookbehind's retry frame resumes in the body of the innermost
///   open lookaround (the frame below it), from a reachable opening;
/// - atomic and verb frames resume nothing, nor does a non-atomic
///   lookaround's closed frame (backtracking goes on into the body it
///   closed, whose frames are justified below it);
/// - a scan-substring restore frame resumes nothing either (popping it
///   puts back the subject the body ran over);
/// - recursion frames are never justified: covered programs push none.
///
/// Opaque, so the code that pops and pushes frames carries one term per
/// frame; [`lemma_frame_wt`] unfolds it.
#[verifier::opaque]
pub(crate) open spec fn frame_wt<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, f: Frame, sg: Openers) -> bool {
    frame_wt_of(p, s, at, f, sg)
}

/// [`frame_wt`], unfolded.
pub(crate) open spec fn frame_wt_of<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, f: Frame, sg: Openers) -> bool {
    match f {
        Frame::Choice { pc, pos, .. } => reach2(p, s, at, pc as int, pos as int, sg),
        Frame::Memo { pc, pos, .. } => (pc as int) < p.insts@.len() && p.insts@[pc as int] is Split && reach2(
            p,
            s,
            at,
            pc as int,
            pos as int,
            sg,
        ),
        Frame::Repeat { pc, pos, aux, .. } => repeat_wt(p, s, at, pc as int, pos as int, aux as int, sg),
        Frame::Group { kind, pc, pos, aux, .. } => {
            ||| kind == GroupKind::Atomic
            ||| kind == GroupKind::Verb
            ||| kind == GroupKind::Look && aux == 1 && 0 <= pc < p.insts@.len() && plain_look(p.insts@[pc as int])
                && nonatomic_look(p.insts@[pc as int])
            ||| kind == GroupKind::Look && 2 <= aux < 6
            ||| kind == GroupKind::Look && aux == 0 && 0 <= pc < p.insts@.len() && plain_look(p.insts@[pc as int])
                && pos <= s.len() && reach2(p, s, at, pc as int, pos as int, sg)
            ||| kind == GroupKind::Look && aux >= 6 && sg.len() > 0 && sg.last().0 == pc && 0 <= pc < p.insts@.len()
                && plain_look(p.insts@[pc as int]) && 0 <= sg.last().1 <= s.len() && reach2(
                p,
                s,
                at,
                sg.last().0,
                sg.last().1,
                sg.drop_last(),
            )
        },
    }
}

/// [`frame_wt`] is [`frame_wt_of`].
pub(crate) proof fn lemma_frame_wt<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, f: Frame, sg: Openers)
    ensures
        frame_wt(p, s, at, f, sg) == frame_wt_of(p, s, at, f, sg),
{
    reveal(frame_wt);
}

/// A repeat frame's run, from a reachable start `p0` (`frame_wt`).
/// Opaque, so the loops that carry it do not unfold the run; the
/// `lemma_repeat_*` lemmas move it.
#[verifier::opaque]
pub(crate) open spec fn repeat_from<U: CodeUnit>(
    p: &Program<U>,
    s: Seq<U>,
    at: int,
    pc: int,
    pos: int,
    aux: int,
    p0: int,
    sg: Openers,
) -> bool {
    &&& 0 <= pc && pc + 1 < p.insts@.len()
    &&& reach2(p, s, at, pc, p0, sg)
    &&& p.insts@[pc] matches Inst::RepeatOne { min, mode, .. } && {
        &&& run_move(p, s, p.insts@[pc + 1], min, p0, pos)
        &&& mode is Greedy ==> aux <= pos && run_move(p, s, p.insts@[pc + 1], min, p0, aux)
    }
}

/// [`repeat_from`] for some start. Opaque, so a repeat frame's
/// justification is one term where frames are pushed and popped;
/// [`lemma_repeat_wt_intro`] makes it, and the code that needs the start
/// reveals it.
#[verifier::opaque]
pub(crate) open spec fn repeat_wt<U: CodeUnit>(
    p: &Program<U>,
    s: Seq<U>,
    at: int,
    pc: int,
    pos: int,
    aux: int,
    sg: Openers,
) -> bool {
    exists|p0: int| repeat_from(p, s, at, pc, pos, aux, p0, sg)
}

/// The start of the run a stack's top repeat frame justifies.
pub(crate) proof fn lemma_repeat_top<U: CodeUnit>(
    p: &Program<U>,
    s: Seq<U>,
    at: int,
    st: Seq<Frame>,
    pc: u32,
    pos: usize,
    aux: usize,
) -> (p0: int)
    requires
        stack_wt(p, s, at, st),
        wt_prog(p),
        st.len() > 0,
        st.last() matches Frame::Repeat { pc: fpc, pos: fpos, aux: faux, .. } && fpc == pc && fpos == pos && faux == aux,
    ensures
        repeat_from(p, s, at, pc as int, pos as int, aux as int, p0, alpha(st.drop_last())),
{
    lemma_pop_wt(p, s, at, st);
    lemma_frame_wt(p, s, at, st.last(), alpha(st.drop_last()));
    lemma_repeat_pick(p, s, at, pc as int, pos as int, aux as int, alpha(st.drop_last()))
}

/// A stack whose top repeat frame moves to `f`, a later run end from the
/// same start, stays justified.
pub(crate) proof fn lemma_repeat_update<U: CodeUnit>(
    p: &Program<U>,
    s: Seq<U>,
    at: int,
    st: Seq<Frame>,
    i: int,
    f: Frame,
    p0: int,
)
    requires
        stack_wt(p, s, at, st),
        i == st.len() - 1,
        0 <= i,
        wt_prog(p) ==> (f matches Frame::Repeat { pc, pos, aux, .. } && repeat_from(
            p,
            s,
            at,
            pc as int,
            pos as int,
            aux as int,
            p0,
            alpha(st.subrange(0, i)),
        )),
    ensures
        stack_wt(p, s, at, st.update(i, f)),
{
    if wt_prog(p) {
        if let Frame::Repeat { pc, pos, aux, .. } = f {
            lemma_repeat_wt_intro(p, s, at, pc as int, pos as int, aux as int, p0, alpha(st.subrange(0, i)));
        }
        lemma_frame_wt(p, s, at, f, alpha(st.subrange(0, i)));
    }
    lemma_update_wt(p, s, at, st, i, f);
}

/// A start a repeat frame's justification names.
pub(crate) proof fn lemma_repeat_pick<U: CodeUnit>(
    p: &Program<U>,
    s: Seq<U>,
    at: int,
    pc: int,
    pos: int,
    aux: int,
    sg: Openers,
) -> (p0: int)
    requires
        repeat_wt(p, s, at, pc, pos, aux, sg),
    ensures
        repeat_from(p, s, at, pc, pos, aux, p0, sg),
{
    reveal(repeat_wt);
    choose|p0: int| repeat_from(p, s, at, pc, pos, aux, p0, sg)
}

/// A run from `p0` justifies a repeat frame.
pub(crate) proof fn lemma_repeat_wt_intro<U: CodeUnit>(
    p: &Program<U>,
    s: Seq<U>,
    at: int,
    pc: int,
    pos: int,
    aux: int,
    p0: int,
    sg: Openers,
)
    requires
        repeat_from(p, s, at, pc, pos, aux, p0, sg),
    ensures
        repeat_wt(p, s, at, pc, pos, aux, sg),
{
    reveal(repeat_wt);
}

/// [`repeat_from`], from its parts.
pub(crate) proof fn lemma_repeat_intro<U: CodeUnit>(
    p: &Program<U>,
    s: Seq<U>,
    at: int,
    pc: int,
    pos: int,
    aux: int,
    p0: int,
    sg: Openers,
)
    requires
        0 <= pc && pc + 1 < p.insts@.len(),
        reach2(p, s, at, pc, p0, sg),
        p.insts@[pc] matches Inst::RepeatOne { min, mode, .. } && {
            &&& run_move(p, s, p.insts@[pc + 1], min, p0, pos)
            &&& mode is Greedy ==> aux <= pos && run_move(p, s, p.insts@[pc + 1], min, p0, aux)
        },
    ensures
        repeat_from(p, s, at, pc, pos, aux, p0, sg),
{
    reveal(repeat_from);
}

/// A greedy run given back to `back`, at or above its floor `aux`, is
/// still a run from `p0`.
pub(crate) proof fn lemma_repeat_give<U: CodeUnit>(
    p: &Program<U>,
    s: Seq<U>,
    at: int,
    pc: int,
    pos: int,
    aux: int,
    p0: int,
    back: int,
    sg: Openers,
)
    requires
        repeat_from(p, s, at, pc, pos, aux, p0, sg),
        p.insts@[pc] matches Inst::RepeatOne { mode, .. } && mode is Greedy,
        aux <= back <= pos,
    ensures
        repeat_from(p, s, at, pc, back, aux, p0, sg),
{
    reveal(repeat_from);
    if let Inst::RepeatOne { min, .. } = p.insts@[pc] {
        lemma_run_between(p, s, p.insts@[pc + 1], min, p0, aux, pos, back);
    }
}

/// A lazy run taking one more item to `end` is still a run from `p0`.
pub(crate) proof fn lemma_repeat_lazy<U: CodeUnit>(
    p: &Program<U>,
    s: Seq<U>,
    at: int,
    pc: int,
    pos: int,
    aux: int,
    p0: int,
    end: int,
    more: int,
    sg: Openers,
)
    requires
        repeat_from(p, s, at, pc, pos, aux, p0, sg),
        p.insts@[pc] matches Inst::RepeatOne { mode, .. } && !(mode is Greedy),
        item_move(p, s, p.insts@[pc + 1], pos, end),
    ensures
        repeat_from(p, s, at, pc, end, more, p0, sg),
{
    reveal(repeat_from);
    if let Inst::RepeatOne { min, .. } = p.insts@[pc] {
        lemma_run_item(p, s, p.insts@[pc + 1], min, p0, pos, end);
    }
}

/// The end of a run from a reachable start is reachable after the
/// `RepeatOne`'s item, with the same lookarounds open.
pub(crate) proof fn lemma_repeat_reach<U: CodeUnit>(
    p: &Program<U>,
    s: Seq<U>,
    at: int,
    pc: int,
    pos: int,
    aux: int,
    p0: int,
    sg: Openers,
)
    requires
        repeat_from(p, s, at, pc, pos, aux, p0, sg),
    ensures
        reach2(p, s, at, pc + 2, pos, sg),
{
    reveal(repeat_from);
    lemma_edge_repeat(p, s, pc, p0, pos);
    lemma_reach2_edge(p, s, at, pc, p0, pc + 2, pos, sg);
}

/// A `RepeatOne`'s run of `count` items from a reachable `p0` to `end`, its
/// minimum ending at `floor`: the run is a move of `A`, and a frame for the
/// counts not tried, with floor or count left `aux`, is justified.
pub(crate) proof fn lemma_tail_wt<U: CodeUnit>(
    p: &Program<U>,
    s: Seq<U>,
    at: int,
    pc: int,
    p0: int,
    count: int,
    min: u32,
    end: int,
    floor: int,
    aux: int,
    sg: Openers,
)
    requires
        0 <= pc && pc + 1 < p.insts@.len(),
        p.insts@[pc] matches Inst::RepeatOne { min: m, mode, .. } && m == min && (mode is Greedy ==> aux == floor),
        reach2(p, s, at, pc, p0, sg),
        run_prefix(p, s, p.insts@[pc + 1], count, p0, end),
        count >= min,
        run_prefix(p, s, p.insts@[pc + 1], min as int, p0, floor),
        floor <= end,
    ensures
        edge(p, s, pc, p0, pc + 2, end),
        repeat_wt(p, s, at, pc, end, aux, sg),
{
    let i = p.insts@[pc + 1];
    lemma_prefix_run(p, s, i, count, min, p0, end);
    lemma_prefix_run(p, s, i, min as int, min, p0, floor);
    lemma_repeat_intro(p, s, at, pc, end, aux, p0, sg);
    lemma_repeat_wt_intro(p, s, at, pc, end, aux, p0, sg);
    lemma_edge_repeat(p, s, pc, p0, end);
}

/// [`frame_wt`] of every frame of a [`wt_prog`] program's stack, each
/// with the open lookarounds below it. Opaque, so the machine's window
/// does not unfold it in every proof that carries it; the lemmas below
/// reveal it.
#[verifier::opaque]
pub(crate) open spec fn stack_wt<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, st: Seq<Frame>) -> bool {
    // VS-napl-acc: and the closed spans nest (`spec_napl::spans_ok`).
    wt_prog(p) ==> super::spec_napl::spans_ok(st) && forall|i: int| 0 <= i < st.len() ==> frame_wt(p, s, at, #[trigger] st[i], alpha(st.subrange(0, i)))
}

/// What [`stack_wt`] says of the closed spans (VS-napl-acc).
pub(crate) proof fn lemma_stack_spans<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, st: Seq<Frame>)
    requires
        stack_wt(p, s, at, st),
        wt_prog(p),
    ensures
        super::spec_napl::spans_ok(st),
{
    reveal(stack_wt);
}

/// Frame `i` of a justified stack is justified, with the lookarounds
/// open below it.
pub(crate) proof fn lemma_stack_at<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, st: Seq<Frame>, i: int)
    requires
        stack_wt(p, s, at, st),
        0 <= i < st.len(),
    ensures
        wt_prog(p) ==> frame_wt(p, s, at, st[i], alpha(st.subrange(0, i))),
{
    reveal(stack_wt);
}

/// Pushing a frame justified over the stack keeps the stack justified.
pub(crate) proof fn lemma_push_wt<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, st: Seq<Frame>, f: Frame)
    requires
        stack_wt(p, s, at, st),
        wt_prog(p) ==> frame_wt(p, s, at, f, alpha(st)),
        // VS-napl-acc: a closed frame's span nests.
        wt_prog(p) ==> super::spec_napl::spans_push(st, f),
    ensures
        stack_wt(p, s, at, st.push(f)),
{
    reveal(frame_wt);
    reveal(stack_wt);
    if wt_prog(p) {
        super::spec_napl::lemma_spans_push(st, f);
        assert forall|i: int| 0 <= i < st.push(f).len() implies frame_wt(
            p,
            s,
            at,
            #[trigger] st.push(f)[i],
            alpha(st.push(f).subrange(0, i)),
        ) by {
            if i < st.len() {
                assert(st.push(f)[i] == st[i]);
                assert(st.push(f).subrange(0, i) =~= st.subrange(0, i));
            } else {
                assert(st.push(f).subrange(0, i) =~= st);
            }
        }
    }
}

/// The top frame of a justified stack is justified over the rest, and so
/// is the rest.
pub(crate) proof fn lemma_pop_wt<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, st: Seq<Frame>)
    requires
        stack_wt(p, s, at, st),
        st.len() > 0,
    ensures
        wt_prog(p) ==> frame_wt(p, s, at, st.last(), alpha(st.drop_last())),
        stack_wt(p, s, at, st.drop_last()),
        // VS-napl-acc: and pushing it back keeps the spans nesting.
        wt_prog(p) ==> super::spec_napl::spans_push(st.drop_last(), st.last()),
{
    reveal(frame_wt);
    reveal(stack_wt);
    if wt_prog(p) {
        assert(st.last() == st[st.len() - 1]);
        assert(st.subrange(0, st.len() - 1) =~= st.drop_last());
        super::spec_napl::lemma_spans_prefix(st, st.len() - 1);
        super::spec_napl::lemma_spans_pop(st);
        assert forall|i: int| 0 <= i < st.drop_last().len() implies frame_wt(
            p,
            s,
            at,
            #[trigger] st.drop_last()[i],
            alpha(st.drop_last().subrange(0, i)),
        ) by {
            assert(st.drop_last()[i] == st[i]);
            assert(st.drop_last().subrange(0, i) =~= st.subrange(0, i));
        }
    }
}

/// Replacing the top frame by one justified over the rest keeps the stack
/// justified.
pub(crate) proof fn lemma_update_wt<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, st: Seq<Frame>, i: int, f: Frame)
    requires
        stack_wt(p, s, at, st),
        i == st.len() - 1,
        0 <= i,
        wt_prog(p) ==> frame_wt(p, s, at, f, alpha(st.subrange(0, i))),
        // VS-napl-acc: no closed frame put on top.
        wt_prog(p) ==> !closed_look(f),
    ensures
        stack_wt(p, s, at, st.update(i, f)),
{
    reveal(frame_wt);
    reveal(stack_wt);
    if wt_prog(p) {
        super::spec_napl::lemma_spans_update(st, i, f);
        assert forall|j: int| 0 <= j < st.update(i, f).len() implies frame_wt(
            p,
            s,
            at,
            #[trigger] st.update(i, f)[j],
            alpha(st.update(i, f).subrange(0, j)),
        ) by {
            assert(st.update(i, f).subrange(0, j) =~= st.subrange(0, j));
            if j != i {
                assert(st.update(i, f)[j] == st[j]);
            }
        }
    }
}

/// A prefix of a justified stack is justified.
pub(crate) proof fn lemma_prefix_wt<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, st: Seq<Frame>, n: int)
    requires
        stack_wt(p, s, at, st),
        0 <= n <= st.len(),
    ensures
        stack_wt(p, s, at, st.subrange(0, n)),
{
    reveal(stack_wt);
    if wt_prog(p) {
        super::spec_napl::lemma_spans_prefix(st, n);
        assert forall|i: int| 0 <= i < n implies frame_wt(
            p,
            s,
            at,
            #[trigger] st.subrange(0, n)[i],
            alpha(st.subrange(0, n).subrange(0, i)),
        ) by {
            assert(st.subrange(0, n)[i] == st[i]);
            assert(st.subrange(0, n).subrange(0, i) =~= st.subrange(0, i));
        }
    }
}

/// A justified stack holding a recursion frame is a program's outside
/// [`wt_prog`].
pub(crate) proof fn lemma_group_outside<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, st: Seq<Frame>, i: int)
    requires
        stack_wt(p, s, at, st),
        0 <= i < st.len(),
        st[i] matches Frame::Group { kind: GroupKind::Recurse, .. },
    ensures
        !wt_prog(p),
{
    reveal(stack_wt);
    if wt_prog(p) {
        assert(frame_wt(p, s, at, st[i], alpha(st.subrange(0, i))));
        lemma_frame_wt(p, s, at, st[i], alpha(st.subrange(0, i)));
    }
}

/// A covered program's lookaround bodies keep control inside them.
pub(crate) proof fn lemma_wt_closed<U>(p: &Program<U>)
    requires
        wt_prog(p),
    ensures
        bodies_closed(p),
{
    reveal(wt_prog);
}

/// An instruction of a [`wt_prog`] program is not excluded.
pub(crate) proof fn lemma_inst_wt<U>(p: &Program<U>, k: int)
    requires
        wt_prog(p),
        0 <= k < p.insts@.len(),
    ensures
        !excluded(p.insts@[k]),
{
    reveal(wt_prog);
}

/// The start of a run of item `i`: `count` matches of it from `pos` end
/// at `q` (outside UTF mode, at least `count` widths on, the first unit
/// one the item accepts).
pub(crate) open spec fn run_prefix<U: CodeUnit>(p: &Program<U>, s: Seq<U>, i: Inst, count: int, pos: int, q: int) -> bool {
    &&& 0 <= pos <= q <= s.len()
    &&& !p.utf ==> q - pos >= count * width(p, i) && (q > pos ==> first_ok(p, s, i, pos))
}

/// One more match of the item extends the run's start.
pub(crate) proof fn lemma_prefix_item<U: CodeUnit>(
    p: &Program<U>,
    s: Seq<U>,
    i: Inst,
    count: int,
    p0: int,
    end: int,
    e: int,
)
    requires
        run_prefix(p, s, i, count, p0, end),
        item_move(p, s, i, end, e),
    ensures
        run_prefix(p, s, i, count + 1, p0, e),
{
    reveal(unit_read);
    if !p.utf {
        assert((count + 1) * width(p, i) == count * width(p, i) + width(p, i)) by (nonlinear_arith);
        if end == p0 && e > end {
            if let Inst::Literal(l) = i {
                assert(s.subrange(end, e)[0] == s[end]);
            }
        }
    }
}

/// A run's start of at least `min` matches is a run.
pub(crate) proof fn lemma_prefix_run<U: CodeUnit>(
    p: &Program<U>,
    s: Seq<U>,
    i: Inst,
    count: int,
    min: u32,
    p0: int,
    q: int,
)
    requires
        run_prefix(p, s, i, count, p0, q),
        count >= min,
        width(p, i) >= 0,
    ensures
        run_move(p, s, i, min, p0, q),
{
    if !p.utf {
        assert(count * width(p, i) >= min * width(p, i)) by (nonlinear_arith)
            requires
                count >= min,
                width(p, i) >= 0,
        ;
    }
}

/// A justified stack of a covered program holds no recursion frame.
pub(crate) proof fn lemma_frames_covered<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, st: Seq<Frame>)
    requires
        stack_wt(p, s, at, st),
        wt_prog(p),
    ensures
        forall|j: int|
            0 <= j < st.len() ==> !(#[trigger] st[j] matches Frame::Group { kind: GroupKind::Recurse, .. }),
{
    assert forall|j: int| 0 <= j < st.len() implies !(#[trigger] st[j] matches Frame::Group {
        kind: GroupKind::Recurse,
        ..
    }) by {
        if st[j] matches Frame::Group { kind: GroupKind::Recurse, .. } {
            lemma_group_outside(p, s, at, st, j);
        }
    }
}

/// Replacing verb frames by verb frames with the same marks keeps a
/// stack justified.
pub(crate) proof fn lemma_verbs_wt<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, st: Seq<Frame>, st2: Seq<Frame>)
    requires
        stack_wt(p, s, at, st),
        st2.len() == st.len(),
        forall|j: int|
            0 <= j < st2.len() ==> (#[trigger] st2[j] == st[j] || (st2[j] matches Frame::Group {
                kind: GroupKind::Verb,
                ..
            } && st[j] matches Frame::Group { kind: GroupKind::Verb, .. } && mark(st2[j]) == mark(st[j]))),
    ensures
        stack_wt(p, s, at, st2),
        forall|j: int| 0 <= j < st.len() ==> #[trigger] alike(st[j], st2[j]),
{
    reveal(stack_wt);
    assert forall|j: int| 0 <= j < st.len() implies #[trigger] alike(st[j], st2[j]) by {
        assert(st2[j] == st[j] || st2[j] matches Frame::Group { kind: GroupKind::Verb, .. });
    }
    if wt_prog(p) {
        // VS-napl-acc: the look frames are the same, so the spans nest.
        assert forall|j: int| 0 <= j < st2.len() implies (#[trigger] closed_look(st2[j]) == closed_look(st[j])) && open_look(st2[j])
            == open_look(st[j]) && (closed_look(st[j]) ==> closed_to(st2[j]) == closed_to(st[j])) by {
            assert(st2[j] == st[j] || st2[j] matches Frame::Group { kind: GroupKind::Verb, .. });
        }
        assert(super::spec_napl::spans_ok(st2)) by {
            assert forall|j: int| 0 <= j < st2.len() && #[trigger] closed_look(st2[j]) implies {
                &&& 0 <= closed_to(st2[j]) < j
                &&& open_look(st2[closed_to(st2[j])])
                &&& forall|k: int| closed_to(st2[j]) < k < j && #[trigger] closed_look(st2[k]) ==> closed_to(st2[j]) < closed_to(st2[k])
            } by {
                assert(closed_look(st[j]));
                assert(open_look(st2[closed_to(st[j])]) == open_look(st[closed_to(st[j])]));
                assert forall|k: int| closed_to(st2[j]) < k < j && #[trigger] closed_look(st2[k]) implies closed_to(st2[j]) < closed_to(st2[k]) by {
                    assert(closed_look(st[k]));
                }
            }
        }
        assert forall|j: int| 0 <= j < st2.len() implies frame_wt(p, s, at, #[trigger] st2[j], alpha(st2.subrange(0, j))) by {
            assert(st2[j] == st[j] || st2[j] matches Frame::Group { kind: GroupKind::Verb, .. });
            lemma_alpha_alike(p, st, st2, j);
            assert(frame_wt(p, s, at, st[j], alpha(st.subrange(0, j))));
            lemma_frame_wt(p, s, at, st2[j], alpha(st2.subrange(0, j)));
        }
    }
}

/// Popping the top frame keeps the log, every frame left is marked at or
/// below the popped one, and undoing the trail to the popped frame's mark
/// gives the innermost open non-atomic lookaround of what is left.
pub(crate) proof fn lemma_log_pop_frame<U>(p: &Program<U>, st: Seq<Frame>, tr: Seq<Undo>, cur: Option<usize>)
    requires
        looks_log(p, st, tr, cur),
        st.len() > 0,
    ensures
        looks_log(p, st.drop_last(), tr, cur),
        forall|k: int| 0 <= k < st.len() - 1 ==> mark(#[trigger] st.drop_last()[k]) <= mark(st.last()),
        rewind(cur, tr, mark(st.last())) == inl(p, st.drop_last()),
{
    reveal(looks_log);
    lemma_log_prefix(p, st, tr, cur, st.len() - 1);
    assert(st.subrange(0, st.len() - 1) =~= st.drop_last());
    assert(st.last() == st[st.len() - 1]);
    assert forall|k: int| 0 <= k < st.len() - 1 implies mark(#[trigger] st.drop_last()[k]) <= mark(st.last()) by {
        assert(st.drop_last()[k] == st[k]);
        assert(mark(st[k]) <= mark(st[st.len() - 1]));
    }
}

/// An empty stack keeps any log.
pub(crate) proof fn lemma_log_empty<U>(p: &Program<U>, st: Seq<Frame>, tr: Seq<Undo>, cur: Option<usize>)
    requires
        st.len() == 0,
    ensures
        looks_log(p, st, tr, cur),
{
    reveal(looks_log);
}

/// The top frame of a logged stack is marked at or above every other,
/// and undoing the trail to its mark gives the innermost open non-atomic
/// lookaround below it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_log_top<U>(p: &Program<U>, st: Seq<Frame>, tr: Seq<Undo>, cur: Option<usize>)
    requires
        looks_log(p, st, tr, cur),
        st.len() > 0,
    ensures
        forall|k: int| 0 <= k < st.len() ==> mark(#[trigger] st[k]) <= mark(st.last()),
        rewind(cur, tr, mark(st.last())) == inl(p, st.drop_last()),
        mark(st.last()) <= tr.len(),
{
    reveal(looks_log);
    assert(st.last() == st[st.len() - 1]);
    assert(st.subrange(0, st.len() - 1) =~= st.drop_last());
    assert(rewind(cur, tr, mark(st[st.len() - 1])) == inl(p, st.subrange(0, st.len() - 1)));
    assert forall|k: int| 0 <= k < st.len() implies mark(#[trigger] st[k]) <= mark(st.last()) by {
        if k < st.len() - 1 {
            assert(mark(st[k]) <= mark(st[st.len() - 1]));
        }
    }
}

/// What the log says of frame `k`: undoing the trail to its mark gives
/// the innermost open non-atomic lookaround below it.
pub(crate) proof fn lemma_log_at<U>(p: &Program<U>, st: Seq<Frame>, tr: Seq<Undo>, cur: Option<usize>, k: int)
    requires
        looks_log(p, st, tr, cur),
        0 <= k < st.len(),
    ensures
        rewind(cur, tr, mark(st[k])) == inl(p, st.subrange(0, k)),
        forall|j: int| 0 <= j < k ==> mark(#[trigger] st[j]) <= mark(st[k]),
{
    reveal(looks_log);
}

/// Undoing to a length at or past the trail's end undoes nothing.
pub(crate) proof fn lemma_rewind_end(cur: Option<usize>, tr: Seq<Undo>, m: int)
    requires
        m >= tr.len(),
    ensures
        rewind(cur, tr, m) == cur,
{
}

/// Replacing the top frame by one alike that neither opens nor closes a
/// lookaround keeps the open lookarounds and the log.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_top_alike<U>(p: &Program<U>, st: Seq<Frame>, f: Frame, tr: Seq<Undo>, cur: Option<usize>)
    requires
        st.len() > 0,
        alike(st.last(), f),
        !open_look(f),
        !closed_look(f),
    ensures
        alpha(st.update(st.len() - 1, f)) == alpha(st),
        inl(p, st.update(st.len() - 1, f)) == inl(p, st),
        looks_log(p, st, tr, cur) ==> looks_log(p, st.update(st.len() - 1, f), tr, cur),
{
    let s2 = st.update(st.len() - 1, f);
    assert(s2.drop_last() =~= st.drop_last());
    assert(s2.last() == f);
    lemma_alpha_plain(p, st);
    lemma_alpha_plain(p, s2);
    assert forall|j: int| 0 <= j < st.len() implies #[trigger] alike(st[j], s2[j]) by {
        if j < st.len() - 1 {
            assert(s2[j] == st[j]);
        } else {
            assert(st[j] == st.last());
        }
    }
    if looks_log(p, st, tr, cur) {
        lemma_log_alike(p, st, s2, tr, cur);
    }
}

// ---- the state model's runs are paths of `A` (VS8.md, the witness bridge) ----

/// A greedy or lazy `RepeatOne`'s choice point in the state model, at
/// instruction `pc` with its run ending at `pos` and `aux` its floor or
/// counts left, is justified from the start `p0`: the repeat is reachable
/// at `p0`, and its run from there to `pos` (and, when greedy, to the
/// floor) is a run of `A`. [`repeat_from`] without the open lookarounds.
pub(crate) open spec fn rep_from_c<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, pc: int, pos: int, aux: int, p0: int) -> bool {
    &&& 0 <= pc && pc + 1 < p.insts@.len()
    &&& reach(p, s, at, pc, p0)
    &&& p.insts@[pc] matches Inst::RepeatOne { min, mode, .. } && {
        &&& run_move(p, s, p.insts@[pc + 1], min, p0, pos)
        &&& mode is Greedy ==> aux <= pos && run_move(p, s, p.insts@[pc + 1], min, p0, aux)
    }
}

/// [`rep_from_c`] from some start.
pub(crate) open spec fn rep_reach_c<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, pc: int, pos: int, aux: int) -> bool {
    exists|p0: int| #[trigger] rep_from_c(p, s, at, pc, pos, aux, p0)
}

/// A configuration of the state model is reachable in `A(p)` over `s`
/// from the attempt's start `at`, inside the window of length `n`.
pub(crate) open spec fn cfg_reach<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, n: int, c: Config) -> bool {
    0 <= c.pos <= n && reach(p, s, at, c.pc, c.pos)
}

/// A choice point of the state model is justified: a choice point's
/// place is reachable, and a repeat's is [`rep_from_c`] from some start.
pub(crate) open spec fn choice_reach<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, n: int, ch: ChoiceC) -> bool {
    match ch {
        ChoiceC::At(x) => cfg_reach(p, s, at, n, x),
        ChoiceC::Rep(x, aux) => 0 <= x.pos <= n && rep_reach_c(p, s, at, x.pc, x.pos, aux),
        // A `specified_cl` program pushes no group's mark (VS-group).
        ChoiceC::Mark(..) => false,
        ChoiceC::Verb(..) | ChoiceC::Rec(..) => false,
    }
}

/// Every choice point of `st` is justified.
pub(crate) open spec fn stack_reach<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, n: int, st: Seq<ChoiceC>) -> bool {
    forall|i: int| 0 <= i < st.len() ==> choice_reach(p, s, at, n, #[trigger] st[i])
}

/// The window `w` is the subject `s` cut at its length.
pub(crate) open spec fn window_of<U>(w: Seq<U>, s: Seq<U>) -> bool {
    w.len() <= s.len() && w == s.subrange(0, w.len() as int)
}

/// `across_char_spec` stays inside the window.
pub(crate) proof fn lemma_across_le<U: CodeUnit>(w: Seq<U>, q: int)
    requires
        q <= w.len(),
    ensures
        across_char_spec(w, q) <= w.len(),
    decreases w.len() - q,
{
    if 0 <= q < w.len() && w[q].spec_continuation() && U::WIDTH == Width::W8 {
        lemma_across_le(w, q + 1);
    }
}

/// `back_char_spec` never moves forward.
pub(crate) proof fn lemma_back_char_le<U: CodeUnit>(w: Seq<U>, pos: int, floor: int)
    ensures
        back_char_spec(w, pos, floor) <= pos,
    decreases pos - floor,
{
    if pos > floor && 0 <= pos < w.len() && w[pos].spec_continuation() && U::WIDTH == Width::W8 {
        lemma_back_char_le(w, pos - 1, floor);
    }
}

/// A local item that moves and matches at `pos` of the window `w` of the
/// subject `s` is a move of `A`: an item move from `pos` to where it ends,
/// inside the window; outside UTF mode it is one item's width and its
/// first unit is one the item accepts.
pub(crate) proof fn lemma_local_move<U: CodeUnit>(prog: Program<U>, w: Seq<U>, s: Seq<U>, pos: int, item: Inst)
    requires
        local_item(item),
        window_of(w, s),
        local_item_spec(prog, w, pos, item) is Some,
    ensures
        ({
            let e = local_item_spec(prog, w, pos, item)->0;
            &&& item_move(&prog, s, item, pos, e)
            &&& e <= w.len()
            &&& !prog.utf ==> e >= pos + width(&prog, item) && (moves(prog, item) ==> first_ok(&prog, s, item, pos))
            // VS-propw: the view's `\p` reads a UTF character in either mode.
            &&& !prog.utf && !(item is PropWide) ==> e == pos + width(&prog, item)
        }),
{
    let e = local_item_spec(prog, w, pos, item)->0;
    if moves(prog, item) {
        lemma_item_moves(prog, w, pos, item);
    }
    reveal(first_unit_ok);
    reveal(unit_read);
    match item {
        Inst::AnyUnit => {},
        Inst::Any | Inst::AnyNotNewline => {
            if prog.utf {
                lemma_across_le(w, pos + 1);
            }
        },
        Inst::Literal(i) => {
            let lit = prog.literals@[i as int]@;
            reveal(literal_spec);
            assert(s.subrange(pos, e) =~= w.subrange(pos, e));
            if e > pos {
                assert(s.subrange(pos, e)[0] == s[pos]);
            }
        },
        _ => {
            if prog.utf && unit_read(&prog, item) {
                let (v, n) = char_at_spec(w, prog.utf, pos)->Some_0;
                super::spec::lemma_ascii_read(w, prog.utf, pos, v, n);
            }
            // VS-cset: a caseless set's member test is `unit_ok`'s.
            if item is CaselessSet {
                reveal(super::spec_cset::cset_char);
            }
            reveal(char_at_spec);
            lemma_char_len(w, prog.utf, pos);
            // VS-propw: a `PropWide` reads as in UTF mode.
            lemma_char_len(w, true, pos);
            assert(w[pos] == s[pos]);
        },
    }
}

/// The run `take_run` takes of a local item that moves, from `pos` inside
/// the window `w` of `s`, stays in the window, and outside UTF mode spans
/// its count of items' widths and starts with a unit the item accepts.
pub(crate) proof fn lemma_take_move<U: CodeUnit>(prog: Program<U>, w: Seq<U>, s: Seq<U>, item: Inst, pos: int, want: nat)
    requires
        moves(prog, item),
        window_of(w, s),
        // VS-scs: or past it, where nothing is taken.
        0 <= pos,
    ensures
        ({
            let r = take_run(prog, w, item, pos, want);
            &&& pos <= r.1
            &&& pos <= w.len() ==> r.1 <= w.len()
            &&& pos > w.len() ==> r.0 == 0 && r.1 == pos
            &&& !prog.utf ==> r.1 - pos >= r.0 * width(&prog, item) && (r.1 > pos ==> first_ok(&prog, s, item, pos))
            // VS-propw: the view's `\p` reads a UTF character in either mode.
            &&& !prog.utf && !(item is PropWide) ==> r.1 - pos == r.0 * width(&prog, item)
        }),
    decreases want,
{
    reveal_with_fuel(take_run, 2);
    let t = take_run(prog, w, item, pos, want);
    if want == 0 || local_item_spec(prog, w, pos, item) is None {
        assert(t == (0nat, pos));
        assert(0 * width(&prog, item) == 0);
    } else {
        let e = local_item_spec(prog, w, pos, item)->0;
        lemma_local_move(prog, w, s, pos, item);
        lemma_item_moves(prog, w, pos, item);
        lemma_take_move(prog, w, s, item, e, (want - 1) as nat);
        let r = take_run(prog, w, item, e, (want - 1) as nat);
        assert(t == ((r.0 + 1) as nat, r.1));
        assert(pos < e <= r.1 <= w.len());
        if !prog.utf {
            let k = width(&prog, item);
            assert(e - pos >= k);
            assert(r.1 - e >= r.0 * k);
            assert((r.0 + 1) * k == r.0 * k + k) by (nonlinear_arith);
            assert(t.1 - pos >= t.0 * k);
            if !(item is PropWide) {
                assert(e - pos == k);
                assert(r.1 - e == r.0 * k);
                assert(t.1 - pos == t.0 * k);
            }
            assert(first_ok(&prog, s, item, pos));
        }
    }
}

/// A run of `count` items' widths, `count` at least `min`, is a run of
/// `A` for `min`.
proof fn lemma_run_count<U: CodeUnit>(p: &Program<U>, s: Seq<U>, item: Inst, min: u32, pos: int, q: int, count: nat)
    requires
        0 <= pos <= q <= s.len(),
        min <= count,
        !p.utf ==> q - pos >= count * width(p, item) && (q > pos ==> first_ok(p, s, item, pos)),
        width(p, item) >= 0,
    ensures
        run_move(p, s, item, min, pos, q),
{
    if !p.utf {
        assert(min * width(p, item) <= count * width(p, item)) by (nonlinear_arith)
            requires
                min <= count,
                width(p, item) >= 0,
        ;
    }
}

/// A repeat's choice point at `pc` with its run ending at `e`, justified
/// from `p0`, is justified, whatever state it snapshots.
proof fn lemma_rep_choice_reach<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, n: int, c: Config, pc: int, e: int, aux: int, p0: int)
    requires
        rep_from_c(p, s, at, pc, e, aux, p0),
        0 <= e <= n,
    ensures
        choice_reach(p, s, at, n, ChoiceC::Rep(moved(c, pc, e), aux)),
{
    assert(rep_reach_c(p, s, at, pc, e, aux));
    let y = moved(c, pc, e);
    assert(y.pc == pc && y.pos == e);
}

/// A `RepeatOne`'s step from a reachable configuration goes on, if it
/// does, at a reachable configuration past the repeat, and the choice
/// point it pushes is justified from where it started.
proof fn lemma_rep_start_reach<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, s: Seq<U>, at: int, c: Config)
    requires
        window_of(v.s, s),
        cfg_reach(&prog, s, at, v.s.len() as int, c),
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] is RepeatOne,
        rep_local(prog, c.pc),
    ensures
        prog.insts@[c.pc] matches Inst::RepeatOne { min, max, mode } && (rep_start(prog, v.s, c.pc, c.pos, min, max, mode) matches RepNext::Go(e, ch)
            ==> cfg_reach(&prog, s, at, v.s.len() as int, moved(c, c.pc + 2, e)) && (ch matches Some(x) ==> choice_reach(
            &prog,
            s,
            at,
            v.s.len() as int,
            lift(x, c),
        ))),
{
    lemma_rep_local_is(prog, c.pc);
    if let Inst::RepeatOne { min, max, mode } = prog.insts@[c.pc] {
        let item = prog.insts@[c.pc + 1];
        let want = rep_want(min, max, mode);
        if let RepNext::Go(e, ch) = rep_start(prog, v.s, c.pc, c.pos, min, max, mode) {
            let r = take_run(prog, v.s, item, c.pos, want);
            let fl = take_run(prog, v.s, item, c.pos, min as nat);
            assert(r.0 >= min && e == r.1);
            lemma_take_move(prog, v.s, s, item, c.pos, want);
            lemma_take_move(prog, v.s, s, item, c.pos, min as nat);
            lemma_take_bounds(prog, v.s, item, c.pos, want);
            lemma_take_prefix(prog, v.s, item, c.pos, min as nat, want);
            assert(fl.0 == min && fl.1 <= e);
            assert(width(&prog, item) >= 0);
            lemma_run_count(&prog, s, item, min, c.pos, e, r.0);
            lemma_run_count(&prog, s, item, min, c.pos, fl.1, fl.0);
            lemma_edge_repeat(&prog, s, c.pc, c.pos, e);
            lemma_reach_edge(&prog, s, at, c.pc, c.pos, c.pc + 2, e);
            assert(cfg_reach(&prog, s, at, v.s.len() as int, moved(c, c.pc + 2, e)));
            if let Some(x) = ch {
                lemma_rep_choice_reach(&prog, s, at, v.s.len() as int, c, c.pc, e, x->Rep_2, c.pos);
                assert(lift(x, c) == ChoiceC::Rep(moved(c, c.pc, e), x->Rep_2));
                assert(choice_reach(&prog, s, at, v.s.len() as int, lift(x, c)));
            }
        }
    }
}

/// Backtracking onto a justified repeat's choice point goes on, if it
/// does, at a reachable configuration past the repeat, and the choice
/// point it keeps is justified from the same start.
proof fn lemma_rep_back_reach<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, s: Seq<U>, at: int, x: Config, aux: int)
    requires
        window_of(v.s, s),
        choice_reach(&prog, s, at, v.s.len() as int, ChoiceC::Rep(x, aux)),
        specified_cl(prog),
    ensures
        rep_back(prog, v.s, x.pc, x.pos, aux) matches RepNext::Go(e, ch) ==> cfg_reach(
            &prog,
            s,
            at,
            v.s.len() as int,
            moved(x, x.pc + 2, e),
        ) && (ch matches Some(y) ==> choice_reach(&prog, s, at, v.s.len() as int, lift(y, x))),
{
    assert(rep_reach_c(&prog, s, at, x.pc, x.pos, aux));
    let p0 = choose|p0: int| #[trigger] rep_from_c(&prog, s, at, x.pc, x.pos, aux, p0);
    lemma_specified_cl_at(prog, x.pc);
    lemma_rep_local_is(prog, x.pc);
    let item = prog.insts@[x.pc + 1];
    if let Inst::RepeatOne { min, mode, .. } = prog.insts@[x.pc] {
        if let RepNext::Go(e, ch) = rep_back(prog, v.s, x.pc, x.pos, aux) {
            match mode {
                RepeatMode::Greedy => {
                    if (!(item is AnyUnit || item is Literal) && prog.utf) || item is PropWide {
                        lemma_back_char_le(v.s, x.pos - 1, aux);
                    }
                    assert(aux <= e <= x.pos);
                    lemma_run_between(&prog, s, item, min, p0, aux, x.pos, e);
                    lemma_edge_repeat(&prog, s, x.pc, p0, e);
                    lemma_reach_edge(&prog, s, at, x.pc, p0, x.pc + 2, e);
                    assert(cfg_reach(&prog, s, at, v.s.len() as int, moved(x, x.pc + 2, e)));
                    if let Some(y) = ch {
                        lemma_rep_choice_reach(&prog, s, at, v.s.len() as int, x, x.pc, e, aux, p0);
                        assert(lift(y, x) == ChoiceC::Rep(moved(x, x.pc, e), aux));
                        assert(choice_reach(&prog, s, at, v.s.len() as int, lift(y, x)));
                    }
                },
                RepeatMode::Lazy => {
                    lemma_local_move(prog, v.s, s, x.pos, item);
                    lemma_run_item(&prog, s, item, min, p0, x.pos, e);
                    lemma_edge_repeat(&prog, s, x.pc, p0, e);
                    lemma_reach_edge(&prog, s, at, x.pc, p0, x.pc + 2, e);
                    assert(cfg_reach(&prog, s, at, v.s.len() as int, moved(x, x.pc + 2, e)));
                    if let Some(y) = ch {
                        lemma_rep_choice_reach(&prog, s, at, v.s.len() as int, x, x.pc, e, y->Rep_2, p0);
                        assert(lift(y, x) == ChoiceC::Rep(moved(x, x.pc, e), y->Rep_2));
                        assert(choice_reach(&prog, s, at, v.s.len() as int, lift(y, x)));
                    }
                },
                RepeatMode::Possessive => {},
            }
        }
    }
}

/// The witness bridge (VS8.md): a match the state model's run reports
/// from a reachable configuration, over justified choice points, ends
/// where "matched" is reachable. Every step `vm_run_c` takes is a move of
/// `A(p)` over the subject, for a program with state items,
/// case-sensitive backreferences (a backreference moves forward inside the
/// window) and one-step lookarounds (a lookaround's move is to its exit,
/// at the same position, whether or not it holds).
pub(crate) proof fn lemma_run_c_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    c: Config,
    st: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        specified_cl(prog),
        window_of(v.s, s),
        cfg_reach(&prog, s, at, v.s.len() as int, c),
        stack_reach(&prog, s, at, v.s.len() as int, st),
    ensures
        vm_run_c(prog, v, c, st, fuel) matches Some(Some(x)) ==> matched(&prog, s, at, x.1),
    decreases fuel, 0nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    let n = v.s.len() as int;
    if fuel == 0 || !(0 <= c.pc < prog.insts@.len()) {
        return;
    }
    let f = (fuel - 1) as nat;
    let inst = prog.insts@[c.pc];
    let pos = c.pos;
    lemma_specified_cl_at(prog, c.pc);
    if look1_at(prog, c.pc) {
        lemma_run_c_look1(prog, v, c, st, f);
        assert(edge(&prog, s, c.pc, pos, c.pc + 3, pos)) by {
            reveal(edge);
        }
        lemma_reach_edge(&prog, s, at, c.pc, pos, c.pc + 3, pos);
        if look1_holds(prog, v, c.pc, pos) {
            lemma_run_c_matched(prog, v, s, at, moved(c, c.pc + 3, pos), st, f);
        } else {
            lemma_back_c_matched(prog, v, s, at, st, f);
        }
        return;
    }
    match inst {
        Inst::Jump(t) => {
            lemma_edge_ctl(&prog, s, c.pc, pos, t as int);
            lemma_reach_edge(&prog, s, at, c.pc, pos, t as int, pos);
            lemma_run_c_matched(prog, v, s, at, moved(c, t as int, pos), st, f);
        },
        Inst::Split { first, second } => {
            lemma_edge_ctl(&prog, s, c.pc, pos, first as int);
            lemma_reach_edge(&prog, s, at, c.pc, pos, first as int, pos);
            lemma_edge_ctl(&prog, s, c.pc, pos, second as int);
            lemma_reach_edge(&prog, s, at, c.pc, pos, second as int, pos);
            let st2 = st.push(ChoiceC::At(moved(c, second as int, pos)));
            assert(stack_reach(&prog, s, at, n, st2)) by {
                assert forall|i: int| 0 <= i < st2.len() implies choice_reach(&prog, s, at, n, #[trigger] st2[i]) by {
                    if i < st.len() {
                        assert(st2[i] == st[i]);
                    }
                }
            }
            lemma_run_c_matched(prog, v, s, at, moved(c, first as int, pos), st2, f);
        },
        Inst::Fail => {
            lemma_back_c_matched(prog, v, s, at, st, f);
        },
        Inst::Match => {
            if match_ok(state_view(v, c), pos) {
                lemma_edge_match(&prog, s, c.pc, pos);
                lemma_reach_edge(&prog, s, at, c.pc, pos, matched_pc(&prog), pos);
            } else {
                lemma_back_c_matched(prog, v, s, at, st, f);
            }
        },
        Inst::Assert(_) | Inst::WordBoundary { .. } | Inst::UcpWordBoundary { .. } => {
            lemma_edge_ctl(&prog, s, c.pc, pos, c.pc + 1);
            lemma_reach_edge(&prog, s, at, c.pc, pos, c.pc + 1, pos);
            lemma_run_c_matched(prog, v, s, at, moved(c, c.pc + 1, pos), st, f);
            lemma_back_c_matched(prog, v, s, at, st, f);
        },
        Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefCaseless { .. } => {
            lemma_ref_next_c(prog, v, c, inst);
            match ref_next_c(prog, v, c, inst) {
                Some(Some(e)) => {
                    lemma_edge_backref(&prog, s, c.pc, pos, e);
                    lemma_reach_edge(&prog, s, at, c.pc, pos, c.pc + 1, e);
                    lemma_run_c_matched(prog, v, s, at, moved(c, c.pc + 1, e), st, f);
                },
                Some(None) => {
                    lemma_back_c_matched(prog, v, s, at, st, f);
                },
                None => {},
            }
        },
        Inst::RepeatOne { min, max, mode } => {
            lemma_rep_start_reach(prog, v, s, at, c);
            lemma_rep_c_matched(prog, v, s, at, c, rep_start(prog, v.s, c.pc, pos, min, max, mode), st, f);
        },
        _ => {
            if local_item(inst) {
                lemma_back_c_matched(prog, v, s, at, st, f);
                if local_item_spec(prog, v.s, pos, inst) is Some {
                    let e = local_item_spec(prog, v.s, pos, inst)->0;
                    lemma_local_move(prog, v.s, s, pos, inst);
                    lemma_edge_item(&prog, s, c.pc, pos, e);
                    lemma_reach_edge(&prog, s, at, c.pc, pos, c.pc + 1, e);
                    lemma_run_c_matched(prog, v, s, at, moved(c, c.pc + 1, e), st, f);
                }
            } else if state_inst(inst) {
                if state_step(inst, c) is Some {
                    let d = state_step(inst, c)->0;
                    lemma_state_step_shape(inst, c);
                    lemma_edge_ctl(&prog, s, c.pc, pos, c.pc + 1);
                    lemma_reach_edge(&prog, s, at, c.pc, pos, c.pc + 1, pos);
                    lemma_run_c_matched(prog, v, s, at, d, st, f);
                }
            }
        },
    }
}

/// [`lemma_run_c_matched`] for backtracking onto justified choice points.
pub(crate) proof fn lemma_back_c_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    st: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        specified_cl(prog),
        window_of(v.s, s),
        stack_reach(&prog, s, at, v.s.len() as int, st),
    ensures
        vm_back_c(prog, v, st, fuel) matches Some(Some(x)) ==> matched(&prog, s, at, x.1),
    decreases fuel, 1nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    let n = v.s.len() as int;
    if st.len() > 0 {
        let rest = st.drop_last();
        assert(stack_reach(&prog, s, at, n, rest)) by {
            assert forall|i: int| 0 <= i < rest.len() implies choice_reach(&prog, s, at, n, #[trigger] rest[i]) by {
                assert(rest[i] == st[i]);
            }
        }
        assert(choice_reach(&prog, s, at, n, st[st.len() - 1]));
        match st.last() {
            ChoiceC::At(x) => {
                lemma_run_c_matched(prog, v, s, at, x, rest, fuel);
            },
            ChoiceC::Rep(x, aux) => {
                if fuel > 0 {
                    lemma_rep_back_reach(prog, v, s, at, x, aux);
                    lemma_rep_c_matched(prog, v, s, at, x, rep_back(prog, v.s, x.pc, x.pos, aux), rest, (fuel - 1) as nat);
                }
            },
            ChoiceC::Mark(..) => {},
            ChoiceC::Verb(..) | ChoiceC::Rec(..) => {},
        }
    }
}

/// [`lemma_run_c_matched`] after a `RepeatOne` at `c.pc` answered `r`,
/// when going on is reachable and the choice point it pushes justified.
pub(crate) proof fn lemma_rep_c_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    c: Config,
    r: RepNext,
    st: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        specified_cl(prog),
        window_of(v.s, s),
        stack_reach(&prog, s, at, v.s.len() as int, st),
        r matches RepNext::Go(e, ch) ==> cfg_reach(&prog, s, at, v.s.len() as int, moved(c, c.pc + 2, e)) && (ch matches Some(
            x,
        ) ==> choice_reach(&prog, s, at, v.s.len() as int, lift(x, c))),
    ensures
        vm_rep_c(prog, v, c, r, st, fuel) matches Some(Some(x)) ==> matched(&prog, s, at, x.1),
    decreases fuel, 2nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    let n = v.s.len() as int;
    match r {
        RepNext::Go(e, ch) => {
            let st2 = push_lift(st, ch, c);
            assert(stack_reach(&prog, s, at, n, st2)) by {
                assert forall|i: int| 0 <= i < st2.len() implies choice_reach(&prog, s, at, n, #[trigger] st2[i]) by {
                    if i < st.len() {
                        assert(st2[i] == st[i]);
                    }
                }
            }
            lemma_run_c_matched(prog, v, s, at, moved(c, c.pc + 2, e), st2, fuel);
        },
        RepNext::Fail => {
            lemma_back_c_matched(prog, v, s, at, st, fuel);
        },
        RepNext::Stuck => {},
    }
}

/// A program with state items is one the witness invariant covers: it
/// has no lookaround, recursion or group end.
pub(crate) proof fn lemma_specified_c_wt<U>(prog: Program<U>)
    requires
        specified_c(prog),
    ensures
        wt_prog(&prog),
{
    reveal(wt_prog);
    assert forall|k: int| 0 <= k < prog.insts@.len() implies !excluded(#[trigger] prog.insts@[k]) by {
        lemma_specified_c_at(prog, k);
    }
    assert forall|j: int| 0 <= j < prog.insts@.len() implies !plain_look(#[trigger] prog.insts@[j]) by {
        lemma_specified_c_at(prog, j);
    }
}

// ---- The witness bridge with groups (BT-group, #1361) ----

/// The lookarounds the state model's stack `st` holds open: the place of
/// each lookaround's mark, bottom first, as `A'(p)`'s openers. A closed
/// marker (VS-napl, `spec_napl::closes_c`) closes its lookaround, so the
/// lookarounds open below it are those below the lookaround's mark, as
/// [`alpha`] reads a closed frame; any other closed marker opens none.
pub(crate) open spec fn opens(st: Seq<ChoiceC>) -> Openers
    decreases st.len(),
{
    if st.len() == 0 {
        Seq::empty()
    } else if closes_c(st) {
        opens(st.subrange(0, snap(st.last()).pos))
    } else {
        let o = opens(st.drop_last());
        match st.last() {
            // VS-scs: a restore marker opens nothing.
            ChoiceC::Mark(m, k) => if k is Look && !is_closed(st.last()) && !super::spec_scs::restore_pc(m.pc) {
                o.push((m.pc, m.pos))
            } else {
                o
            },
            _ => o,
        }
    }
}

/// [`cfg_reach`] in `A'(p)`, with the open lookarounds `sg`.
pub(crate) open spec fn cfg_reach_g<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, n: int, c: Config, sg: Openers) -> bool {
    0 <= c.pos <= n && reach2(p, s, at, c.pc, c.pos, sg)
}

/// [`rep_from_c`] in `A'(p)`, with the open lookarounds `sg`.
pub(crate) open spec fn rep_from_g<U: CodeUnit>(
    p: &Program<U>,
    s: Seq<U>,
    at: int,
    pc: int,
    pos: int,
    aux: int,
    p0: int,
    sg: Openers,
) -> bool {
    &&& 0 <= pc && pc + 1 < p.insts@.len()
    &&& reach2(p, s, at, pc, p0, sg)
    &&& p.insts@[pc] matches Inst::RepeatOne { min, mode, .. } && {
        &&& run_move(p, s, p.insts@[pc + 1], min, p0, pos)
        &&& mode is Greedy ==> aux <= pos && run_move(p, s, p.insts@[pc + 1], min, p0, aux)
    }
}

/// [`rep_from_g`] from some start.
pub(crate) open spec fn rep_reach_g<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, pc: int, pos: int, aux: int, sg: Openers) -> bool {
    exists|p0: int| #[trigger] rep_from_g(p, s, at, pc, pos, aux, p0, sg)
}

/// [`choice_reach`] in `A'(p)`, with the lookarounds `sg` open below the
/// choice point: a lookaround's mark is the reachable place of a
/// lookaround the state model runs as a group; an atomic group's mark
/// needs nothing, as backtracking onto it only goes on backtracking.
pub(crate) open spec fn choice_reach_g<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, n: int, ch: ChoiceC, sg: Openers) -> bool {
    match ch {
        ChoiceC::At(x) => cfg_reach_g(p, s, at, n, x, sg),
        // VS-vlb part 2: or a variable-length lookbehind's retry ([`choice_vlb`]).
        ChoiceC::Rep(x, aux) => 0 <= x.pos <= n && rep_reach_g(p, s, at, x.pc, x.pos, aux, sg) || (super::spec_vlb::vlb_prog(*p)
            && super::spec_vlb::retry_x(*p, x) && choice_vlb(p, s, at, n, ch, sg)),
        // VS-napl: or of a non-atomic one (`spec_napl::look_n_at`); a
        // closed marker needs nothing, as backtracking onto it only goes
        // on backtracking. Either is in a program `spec_napl::napl_prog`
        // admits them in.
        ChoiceC::Mark(m, k) => k is Look ==> cfg_reach_g(p, s, at, n, m, sg) && look_gc_at(*p, m.pc) || (napl_prog(*p)
            && choice_napl(p, s, at, n, ch, sg)) || (super::spec_scs::scs_prog(*p) && choice_scs(p, s, at, n, ch, sg))
            || (super::spec_vlb::vlb_prog(*p) && choice_vlb(p, s, at, n, ch, sg)),
        // A verb's choice point (VS-verbs, BT-verbs) never resumes its
        // snapshot: backtracking onto it goes on below it, cuts the stack
        // to a prefix or ends the attempt with no match.
        ChoiceC::Verb(..) => true,
        // No recursion's mark: the bridge's programs have no recursion's
        // instruction (WT1), so no run pushes one, and `(*ACCEPT)`'s scan
        // (`spec::accept_to`) meets none (BT-accept).
        ChoiceC::Rec(..) => false,
    }
}

/// [`choice_reach_g`] of a non-atomic lookaround's mark or a closed
/// marker (VS-napl): the mark is the reachable place of a
/// `spec_napl::look_n_at` lookaround, and a closed marker needs nothing,
/// as backtracking onto it only goes on backtracking. Opaque, so that the
/// bridge's other cases do not unfold it.
#[verifier::opaque]
pub(crate) open spec fn choice_napl<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, n: int, ch: ChoiceC, sg: Openers) -> bool {
    match ch {
        ChoiceC::Mark(m, _) => is_closed(ch) || cfg_reach_g(p, s, at, n, m, sg) && look_n_at(*p, m.pc),
        _ => false,
    }
}

/// [`choice_reach_g`] of a scan_substring's mark, a restore marker or a
/// closed marker (VS-scs): the mark is the reachable place of a
/// `spec_scs::scs_at` lookaround; a restore marker puts back a view that
/// is a window of `s` (its subject's length is at most `s`'s) and goes on
/// backtracking; a closed marker needs nothing. Each in a program
/// `spec_scs::scs_prog` admits them in. Opaque, as [`choice_napl`] is.
#[verifier::opaque]
pub(crate) open spec fn choice_scs<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, n: int, ch: ChoiceC, sg: Openers) -> bool {
    match ch {
        ChoiceC::Mark(m, _) => is_closed(ch) || (super::spec_scs::is_restore(ch) && 0 <= m.pos <= s.len()) || cfg_reach_g(
            p,
            s,
            at,
            n,
            m,
            sg,
        ) && super::spec_scs::scs_at(*p, m.pc),
        _ => false,
    }
}

/// [`choice_reach_g`] of a variable-length lookbehind's mark or retry
/// choice point (VS-vlb part 2): the mark is the reachable place of a
/// `spec_vlb::look_v_at` lookbehind; a retry is one of the lookbehind
/// whose opener is the innermost of `sg`, entered at a reachable place,
/// so that each later try is a move of `A'` from there (a covered
/// `LookStart` opens its body at any position). Each in a program
/// `spec_vlb::vlb_prog` admits them in. Opaque, as [`choice_napl`] is.
#[verifier::opaque]
pub(crate) open spec fn choice_vlb<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, n: int, ch: ChoiceC, sg: Openers) -> bool {
    match ch {
        ChoiceC::Mark(m, _) => cfg_reach_g(p, s, at, n, m, sg) && super::spec_vlb::look_v_at(*p, m.pc),
        ChoiceC::Rep(x, _) => 0 <= x.pos <= n && sg.len() > 0 && sg.last().0 == -2 - x.pc && 0 <= sg.last().1 <= n && reach2(
            p,
            s,
            at,
            sg.last().0,
            sg.last().1,
            sg.drop_last(),
        ),
        _ => false,
    }
}

/// Every choice point of `st` is justified with the lookarounds open
/// below it.
pub(crate) open spec fn stack_reach_g<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, n: int, st: Seq<ChoiceC>) -> bool {
    forall|i: int| 0 <= i < st.len() ==> choice_reach_g(p, s, at, n, #[trigger] st[i], opens(st.subrange(0, i)))
}

/// Pushing a choice point justified over the stack's open lookarounds
/// keeps the stack justified.
pub(crate) proof fn lemma_stack_g_push<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, n: int, st: Seq<ChoiceC>, ch: ChoiceC)
    requires
        stack_reach_g(p, s, at, n, st),
        choice_reach_g(p, s, at, n, ch, opens(st)),
    ensures
        stack_reach_g(p, s, at, n, st.push(ch)),
{
    let st2 = st.push(ch);
    assert forall|i: int| 0 <= i < st2.len() implies choice_reach_g(p, s, at, n, #[trigger] st2[i], opens(st2.subrange(0, i))) by {
        if i < st.len() {
            assert(st2[i] == st[i]);
            assert(st2.subrange(0, i) =~= st.subrange(0, i));
        } else {
            assert(st2.subrange(0, i) =~= st);
        }
    }
}

/// A justified stack's prefixes are justified, and its choice point `i`
/// over the prefix below it.
pub(crate) proof fn lemma_stack_g_prefix<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, n: int, st: Seq<ChoiceC>, i: int)
    requires
        stack_reach_g(p, s, at, n, st),
        0 <= i <= st.len(),
    ensures
        stack_reach_g(p, s, at, n, st.subrange(0, i)),
        i < st.len() ==> choice_reach_g(p, s, at, n, st[i], opens(st.subrange(0, i))),
{
    let t = st.subrange(0, i);
    assert forall|j: int| 0 <= j < t.len() implies choice_reach_g(p, s, at, n, #[trigger] t[j], opens(t.subrange(0, j))) by {
        assert(t[j] == st[j]);
        assert(t.subrange(0, j) =~= st.subrange(0, j));
    }
}

/// The open lookarounds after a push.
pub(crate) proof fn lemma_opens_push(st: Seq<ChoiceC>, ch: ChoiceC)
    ensures
        !is_closed(ch) && !super::spec_scs::is_restore(ch) ==> opens(st.push(ch)) == match ch {
            ChoiceC::Mark(m, k) => if k is Look {
                opens(st).push((m.pc, m.pos))
            } else {
                opens(st)
            },
            _ => opens(st),
        },
{
    assert(st.push(ch).drop_last() =~= st);
    assert(st.push(ch).last() == ch);
}

/// The open lookarounds after a closed marker over the mark at `i` is
/// pushed (VS-napl): those below that mark.
pub(crate) proof fn lemma_opens_closed(st: Seq<ChoiceC>, c: Config, i: int)
    requires
        0 <= i < st.len(),
    ensures
        opens(st.push(closed_mark(c, i))) == opens(st.subrange(0, i)),
{
    let s2 = st.push(closed_mark(c, i));
    assert(s2.last() == closed_mark(c, i));
    assert(closes_c(s2));
    assert(s2.subrange(0, i) =~= st.subrange(0, i));
}

/// The open lookarounds of a stack are those of its prefix up to and
/// including [`top_open`]'s mark (VS-napl): every choice point above it
/// is passed over or inside a closed lookaround's body.
pub(crate) proof fn lemma_opens_top_open(st: Seq<ChoiceC>, look: bool)
    requires
        top_open(st, look) >= 0,
    ensures
        opens(st) == opens(st.subrange(0, top_open(st, look) + 1)),
    decreases st.len(),
{
    let t = top_open(st, look);
    let n = st.len() - 1;
    if closes_c(st) {
        let q = snap(st.last()).pos;
        let s = st.subrange(0, q);
        lemma_opens_top_open(s, look);
        super::spec_napl::lemma_top_open(s, look);
        assert(s.subrange(0, t + 1) =~= st.subrange(0, t + 1));
    } else if passed(st.last(), look) || is_closed(st.last()) {
        let d = st.drop_last();
        lemma_opens_top_open(d, look);
        super::spec_napl::lemma_top_open(d, look);
        assert(d.subrange(0, t + 1) =~= st.subrange(0, t + 1));
        if let ChoiceC::Mark(m, k) = st.last() {
            if !is_closed(st.last()) {
                // VS-scs: or a restore marker, which opens nothing.
                assert(!(k is Look) || super::spec_scs::restore_pc(m.pc));
            }
        }
    } else {
        assert(t == n);
        assert(st.subrange(0, t + 1) =~= st);
    }
}

/// Choice points that [`top_mark`](super::spec::top_mark) passes over
/// with `look` set open no lookaround: the stack's open lookarounds are
/// those below them.
pub(crate) proof fn lemma_opens_top(st: Seq<ChoiceC>, i: int)
    requires
        0 <= i <= st.len(),
        forall|j: int| i <= j < st.len() ==> passed(#[trigger] st[j], true),
    ensures
        opens(st) == opens(st.subrange(0, i)),
    decreases st.len(),
{
    if st.len() == i {
        assert(st.subrange(0, i) =~= st);
    } else {
        let d = st.drop_last();
        assert(passed(st[st.len() - 1], true));
        assert(st.last() == st[st.len() - 1]);
        assert forall|j: int| i <= j < d.len() implies passed(#[trigger] d[j], true) by {
            assert(d[j] == st[j]);
        }
        lemma_opens_top(d, i);
        assert(d.subrange(0, i) =~= st.subrange(0, i));
    }
}

/// The open lookarounds of a stack cut to below its choice point `i`,
/// with `i` added when it is a lookaround's mark.
pub(crate) proof fn lemma_opens_at(st: Seq<ChoiceC>, i: int)
    requires
        0 <= i < st.len(),
    ensures
        !is_closed(st[i]) && !super::spec_scs::is_restore(st[i]) ==> opens(st.subrange(0, i + 1)) == match st[i] {
            ChoiceC::Mark(m, k) => if k is Look {
                opens(st.subrange(0, i)).push((m.pc, m.pos))
            } else {
                opens(st.subrange(0, i))
            },
            _ => opens(st.subrange(0, i)),
        },
{
    assert(st.subrange(0, i + 1) =~= st.subrange(0, i).push(st[i]));
    lemma_opens_push(st.subrange(0, i), st[i]);
}

/// `A` moves past a lookaround the state model runs as a group, at the
/// same position.
pub(crate) proof fn lemma_edge_look_exit<U: CodeUnit>(p: &Program<U>, s: Seq<U>, pc: int, pos: int)
    requires
        look_gc_at(*p, pc),
        0 <= pos <= s.len(),
    ensures
        edge(p, s, pc, pos, p.insts@[pc]->end as int + 1, pos),
        // VS-look-cond: and a condition's to its "no" branch.
        look_c_at(*p, pc) ==> edge(p, s, pc, pos, cond_target(*p, pc, false), pos),
{
    reveal(edge);
}

/// A [`specified_cg`] program has no `(*ACCEPT)`.
pub(crate) proof fn lemma_cg_not_accept<U>(prog: Program<U>, pc: int)
    requires
        specified_cg(prog),
        0 <= pc < prog.insts@.len(),
    ensures
        !is_accept(prog.insts@[pc]),
{
    lemma_specified_cg_at(prog, pc);
}

/// A repeat's choice point justified in `A'(p)`.
proof fn lemma_rep_choice_g<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, n: int, c: Config, pc: int, e: int, aux: int, p0: int, sg: Openers)
    requires
        rep_from_g(p, s, at, pc, e, aux, p0, sg),
        0 <= e <= n,
    ensures
        choice_reach_g(p, s, at, n, ChoiceC::Rep(moved(c, pc, e), aux), sg),
{
    let y = moved(c, pc, e);
    assert(y.pc == pc && y.pos == e);
    assert(rep_from_g(p, s, at, y.pc, y.pos, aux, p0, sg));
    assert(exists|q: int| #[trigger] rep_from_g(p, s, at, y.pc, y.pos, aux, q, sg));
    assert(0 <= y.pos <= n);
    assert(choice_reach_g(p, s, at, n, ChoiceC::Rep(y, aux), sg));
}

/// [`lemma_rep_start_reach`] in `A'(p)`.
proof fn lemma_rep_start_g<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, s: Seq<U>, at: int, n: int, c: Config, sg: Openers)
    requires
        window_of(v.s, s),
        // VS-scs: the view's whole subject is `s` (a scanned group's view
        // is cut from it, `spec_scs::cut_scs`).
        v.whole == s,
        // The window bound: the view's length (the bridge for `vm_run_c`)
        // or the subject's (for `vm_run_cv`, over a scanned group's view too).
        v.s.len() <= n <= s.len(),
        cfg_reach_g(&prog, s, at, n, c, sg),
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] is RepeatOne,
        rep_local(prog, c.pc),
    ensures
        prog.insts@[c.pc] matches Inst::RepeatOne { min, max, mode } && (rep_start(prog, v.s, c.pc, c.pos, min, max, mode) matches RepNext::Go(e, ch)
            ==> cfg_reach_g(&prog, s, at, n, moved(c, c.pc + 2, e), sg) && (ch matches Some(x) ==> choice_reach_g(
            &prog,
            s,
            at,
            n,
            lift(x, c),
            sg,
        ))),
{
    lemma_rep_local_is(prog, c.pc);
    if let Inst::RepeatOne { min, max, mode } = prog.insts@[c.pc] {
        let item = prog.insts@[c.pc + 1];
        let want = rep_want(min, max, mode);
        if let RepNext::Go(e, ch) = rep_start(prog, v.s, c.pc, c.pos, min, max, mode) {
            let r = take_run(prog, v.s, item, c.pos, want);
            let fl = take_run(prog, v.s, item, c.pos, min as nat);
            assert(r.0 >= min && e == r.1);
            lemma_take_move(prog, v.s, s, item, c.pos, want);
            lemma_take_move(prog, v.s, s, item, c.pos, min as nat);
            lemma_take_bounds(prog, v.s, item, c.pos, want);
            lemma_take_prefix(prog, v.s, item, c.pos, min as nat, want);
            assert(fl.0 == min && fl.1 <= e);
            assert(width(&prog, item) >= 0);
            lemma_run_count(&prog, s, item, min, c.pos, e, r.0);
            lemma_run_count(&prog, s, item, min, c.pos, fl.1, fl.0);
            lemma_edge_repeat(&prog, s, c.pc, c.pos, e);
            assert(!is_accept(prog.insts@[c.pc]));
            lemma_reach2_edge(&prog, s, at, c.pc, c.pos, c.pc + 2, e, sg);
            if let Some(x) = ch {
                assert(rep_from_g(&prog, s, at, c.pc, e, x->Rep_2, c.pos, sg));
                lemma_rep_choice_g(&prog, s, at, n, c, c.pc, e, x->Rep_2, c.pos, sg);
                assert(lift(x, c) == ChoiceC::Rep(moved(c, c.pc, e), x->Rep_2));
            }
        }
    }
}

/// [`lemma_rep_back_reach`] in `A'(p)`.
proof fn lemma_rep_back_g<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, s: Seq<U>, at: int, n: int, x: Config, aux: int, sg: Openers)
    requires
        window_of(v.s, s),
        // VS-scs: the view's whole subject is `s` (a scanned group's view
        // is cut from it, `spec_scs::cut_scs`).
        v.whole == s,
        // The window bound: the view's length (the bridge for `vm_run_c`)
        // or the subject's (for `vm_run_cv`, over a scanned group's view too).
        v.s.len() <= n <= s.len(),
        choice_reach_g(&prog, s, at, n, ChoiceC::Rep(x, aux), sg),
        // BT-mark part 3: or the run with marks' programs (BT-skipname:
        // `spec_skw::sk_wt`'s too).
        specified_cg(prog) || specified_cv(prog) || super::spec::specified_cm(prog) || super::spec_skw::sk_wt(prog),
        // JIT-NL1 slice 2d: a `\R` repeat's frame is `lemma_nrep_back_g`'s.
        !super::nlrep::nl_rep(prog, x.pc),
        // VS-vlb part 2: no retry (`lemma_retry_v_matched` takes those).
        !super::spec_vlb::retry_x(prog, x),
    ensures
        rep_back(prog, v.s, x.pc, x.pos, aux) matches RepNext::Go(e, ch) ==> cfg_reach_g(
            &prog,
            s,
            at,
            n,
            moved(x, x.pc + 2, e),
            sg,
        ) && (ch matches Some(y) ==> choice_reach_g(&prog, s, at, n, lift(y, x), sg)),
{
    let p0 = choose|p0: int| #[trigger] rep_from_g(&prog, s, at, x.pc, x.pos, aux, p0, sg);
    if specified_cg(prog) {
        lemma_specified_cg_at(prog, x.pc);
    } else if specified_cv(prog) {
        lemma_specified_cv_at(prog, x.pc);
    } else if super::spec::specified_cm(prog) {
        super::spec::lemma_specified_cm_at(prog, x.pc);
    } else {
        super::spec_skw::lemma_sk_at(prog, x.pc);
    }
    lemma_rep_local_is(prog, x.pc);
    let item = prog.insts@[x.pc + 1];
    if let Inst::RepeatOne { min, mode, .. } = prog.insts@[x.pc] {
        if let RepNext::Go(e, ch) = rep_back(prog, v.s, x.pc, x.pos, aux) {
            assert(!is_accept(prog.insts@[x.pc]));
            match mode {
                RepeatMode::Greedy => {
                    if (!(item is AnyUnit || item is Literal) && prog.utf) || item is PropWide {
                        lemma_back_char_le(v.s, x.pos - 1, aux);
                    }
                    assert(aux <= e <= x.pos);
                    lemma_run_between(&prog, s, item, min, p0, aux, x.pos, e);
                    lemma_edge_repeat(&prog, s, x.pc, p0, e);
                    lemma_reach2_edge(&prog, s, at, x.pc, p0, x.pc + 2, e, sg);
                    if let Some(y) = ch {
                        assert(rep_from_g(&prog, s, at, x.pc, e, aux, p0, sg));
                        lemma_rep_choice_g(&prog, s, at, n, x, x.pc, e, aux, p0, sg);
                        assert(lift(y, x) == ChoiceC::Rep(moved(x, x.pc, e), aux));
                    }
                },
                RepeatMode::Lazy => {
                    lemma_local_move(prog, v.s, s, x.pos, item);
                    lemma_run_item(&prog, s, item, min, p0, x.pos, e);
                    lemma_edge_repeat(&prog, s, x.pc, p0, e);
                    lemma_reach2_edge(&prog, s, at, x.pc, p0, x.pc + 2, e, sg);
                    if let Some(y) = ch {
                        assert(rep_from_g(&prog, s, at, x.pc, e, y->Rep_2, p0, sg));
                        lemma_rep_choice_g(&prog, s, at, n, x, x.pc, e, y->Rep_2, p0, sg);
                        assert(lift(y, x) == ChoiceC::Rep(moved(x, x.pc, e), y->Rep_2));
                    }
                },
                RepeatMode::Possessive => {},
            }
        }
    }
}

/// [`lemma_rep_start_g`] with the window's floor, for a local item's
/// repeat or a `\X` one (GB1 item 14, #1356): `xrep_start`'s run of
/// clusters is a run of `A` (each cluster is a unit or more,
/// `xrep::lemma_take_xg_len`), and so is the run to its floor.
proof fn lemma_xrep_start_g<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, s: Seq<U>, at: int, c: Config, sg: Openers)
    requires
        window_of(v.s, s),
        // VS-scs: the view's whole subject is `s` (a scanned group's view
        // is cut from it, `spec_scs::cut_scs`).
        v.whole == s,
        cfg_reach_g(&prog, s, at, s.len() as int, c, sg),
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] is RepeatOne,
        rep_local(prog, c.pc) || super::xrep::xg_rep(prog, c.pc),
    ensures
        prog.insts@[c.pc] matches Inst::RepeatOne { min, max, mode } && (super::xrep::xrep_start(
            prog,
            v.s,
            v.floor,
            c.pc,
            c.pos,
            min,
            max,
            mode,
        ) matches RepNext::Go(e, ch) ==> cfg_reach_g(&prog, s, at, s.len() as int, moved(c, c.pc + 2, e), sg) && (ch matches Some(
            x,
        ) ==> choice_reach_g(&prog, s, at, s.len() as int, lift(x, c), sg))),
{
    if !super::xrep::xg_rep(prog, c.pc) {
        lemma_rep_start_g(prog, v, s, at, s.len() as int, c, sg);
        return;
    }
    if let Inst::RepeatOne { min, max, mode } = prog.insts@[c.pc] {
        let item = prog.insts@[c.pc + 1];
        let want = rep_want(min, max, mode);
        let (w, wf, utf) = (v.s, v.floor, prog.utf);
        if let RepNext::Go(e, ch) = super::xrep::xrep_start(prog, w, wf, c.pc, c.pos, min, max, mode) {
            let r = super::xrep::take_xg(w, wf, utf, c.pos, want);
            let fl = super::xrep::take_xg(w, wf, utf, c.pos, min as nat);
            super::xrep::lemma_take_xg_bounds(w, wf, utf, c.pos, want);
            super::xrep::lemma_take_xg_bounds(w, wf, utf, c.pos, min as nat);
            assert(r.0 >= min && r.0 <= want);
            super::xrep::lemma_take_xg_prefix(w, wf, utf, c.pos, min as nat, want);
            super::xrep::lemma_take_xg_len(w, wf, utf, c.pos, want);
            super::xrep::lemma_take_xg_len(w, wf, utf, c.pos, min as nat);
            assert(r.0 >= min && e == r.1);
            assert(fl.0 == min && fl.1 <= e);
            // VS-scs: past the window nothing is taken, so the run ends where
            // it started, inside the subject.
            assert(e <= s.len());
            assert(run_move(&prog, s, item, min, c.pos, e));
            assert(run_move(&prog, s, item, min, c.pos, fl.1));
            lemma_edge_repeat(&prog, s, c.pc, c.pos, e);
            assert(!is_accept(prog.insts@[c.pc]));
            lemma_reach2_edge(&prog, s, at, c.pc, c.pos, c.pc + 2, e, sg);
            if let Some(x) = ch {
                assert(rep_from_g(&prog, s, at, c.pc, e, x->Rep_2, c.pos, sg));
                lemma_rep_choice_g(&prog, s, at, s.len() as int, c, c.pc, e, x->Rep_2, c.pos, sg);
                assert(lift(x, c) == ChoiceC::Rep(moved(c, c.pc, e), x->Rep_2));
            }
        }
    }
}

/// [`lemma_rep_back_g`] with the window's floor, for a [`specified_cv`]
/// program (GB1 item 14, #1356): a `\X` repeat's give-back lands between
/// its floor and its end (`cluster::lemma_xback_bounds`, item 15), and
/// a lazy one's next cluster ends past the run's end, inside the window;
/// both are runs of `A` from the frame's start. A `\R` repeat's frame
/// steps by `nlrep::nrep_back` ([`lemma_nrep_back_g`], `nlrep::cv_back`;
/// JIT-NL1 slice 2d).
proof fn lemma_xrep_back_g<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, s: Seq<U>, at: int, x: Config, aux: int, sg: Openers)
    requires
        window_of(v.s, s),
        // VS-scs: the view's whole subject is `s` (a scanned group's view
        // is cut from it, `spec_scs::cut_scs`).
        v.whole == s,
        choice_reach_g(&prog, s, at, s.len() as int, ChoiceC::Rep(x, aux), sg),
        // BT-mark part 3: or a program of the run with marks (BT-skipname:
        // `spec_skw::sk_wt`'s too).
        specified_cv(prog) || super::spec::specified_cm(prog) || super::spec_skw::sk_wt(prog),
        // VS-vlb part 2: no retry (`lemma_retry_v_matched` takes those).
        !super::spec_vlb::retry_x(prog, x),
    ensures
        super::nlrep::cv_back(prog, v.s, v.floor, x.pc, x.pos, aux) matches RepNext::Go(e, ch) ==> cfg_reach_g(
            &prog,
            s,
            at,
            s.len() as int,
            moved(x, x.pc + 2, e),
            sg,
        ) && (ch matches Some(y) ==> choice_reach_g(&prog, s, at, s.len() as int, lift(y, x), sg)),
{
    if super::nlrep::nl_rep(prog, x.pc) {
        lemma_nrep_back_g(prog, v, s, at, x, aux, sg);
        return;
    }
    if !super::xrep::xg_rep(prog, x.pc) {
        lemma_rep_back_g(prog, v, s, at, s.len() as int, x, aux, sg);
        return;
    }
    let p0 = choose|p0: int| #[trigger] rep_from_g(&prog, s, at, x.pc, x.pos, aux, p0, sg);
    let item = prog.insts@[x.pc + 1];
    let (w, wf, utf) = (v.s, v.floor, prog.utf);
    if let Inst::RepeatOne { min, mode, .. } = prog.insts@[x.pc] {
        if let RepNext::Go(e, ch) = super::xrep::xrep_back(prog, w, wf, x.pc, x.pos, aux) {
            assert(!is_accept(prog.insts@[x.pc]));
            match mode {
                RepeatMode::Greedy => {
                    super::cluster::lemma_xback_bounds(w, wf, utf, aux, x.pos);
                    assert(aux <= e <= x.pos);
                    lemma_run_between(&prog, s, item, min, p0, aux, x.pos, e);
                    lemma_edge_repeat(&prog, s, x.pc, p0, e);
                    lemma_reach2_edge(&prog, s, at, x.pc, p0, x.pc + 2, e, sg);
                    if let Some(y) = ch {
                        assert(rep_from_g(&prog, s, at, x.pc, e, aux, p0, sg));
                        lemma_rep_choice_g(&prog, s, at, s.len() as int, x, x.pc, e, aux, p0, sg);
                        assert(lift(y, x) == ChoiceC::Rep(moved(x, x.pc, e), aux));
                    }
                },
                RepeatMode::Lazy => {
                    super::xrep::lemma_cluster_end_within(w, wf, utf, x.pos);
                    assert(x.pos < e <= w.len());
                    assert(run_move(&prog, s, item, min, p0, e));
                    lemma_edge_repeat(&prog, s, x.pc, p0, e);
                    lemma_reach2_edge(&prog, s, at, x.pc, p0, x.pc + 2, e, sg);
                    if let Some(y) = ch {
                        assert(rep_from_g(&prog, s, at, x.pc, e, y->Rep_2, p0, sg));
                        lemma_rep_choice_g(&prog, s, at, s.len() as int, x, x.pc, e, y->Rep_2, p0, sg);
                        assert(lift(y, x) == ChoiceC::Rep(moved(x, x.pc, e), y->Rep_2));
                    }
                },
                RepeatMode::Possessive => {},
            }
        }
    }
}

/// [`lemma_rep_start_g`] for a `\R` repeat (JIT-NL1 slice 2d): the step
/// is `nlrep::nrep_start`'s, its run of `\R`s a run of `A` (each at least
/// a unit, past the position and within the window).
proof fn lemma_nrep_start_g<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, s: Seq<U>, at: int, c: Config, sg: Openers)
    requires
        window_of(v.s, s),
        // VS-scs: the view's whole subject is `s` (a scanned group's view
        // is cut from it, `spec_scs::cut_scs`).
        v.whole == s,
        cfg_reach_g(&prog, s, at, s.len() as int, c, sg),
        super::nlrep::nl_rep(prog, c.pc),
    ensures
        prog.insts@[c.pc] matches Inst::RepeatOne { min, max, mode } && (super::nlrep::nrep_start(prog, v.s, c.pc, c.pos, min, max, mode) matches RepNext::Go(e, ch)
            ==> cfg_reach_g(&prog, s, at, s.len() as int, moved(c, c.pc + 2, e), sg) && (ch matches Some(x) ==> choice_reach_g(
            &prog,
            s,
            at,
            s.len() as int,
            lift(x, c),
            sg,
        ))),
{
    if let Inst::RepeatOne { min, max, mode } = prog.insts@[c.pc] {
        let item = prog.insts@[c.pc + 1];
        let want = rep_want(min, max, mode);
        let (utf, bsr) = (super::nlrep::nl_utf(prog, c.pc), prog.bsr);
        if let RepNext::Go(e, ch) = super::nlrep::nrep_start(prog, v.s, c.pc, c.pos, min, max, mode) {
            let r = super::nlrep::take_nl(v.s, utf, bsr, c.pos, want);
            let fl = super::nlrep::take_nl(v.s, utf, bsr, c.pos, min as nat);
            super::nlrep::lemma_take_nl_bounds(v.s, utf, bsr, c.pos, want);
            super::nlrep::lemma_take_nl_bounds(v.s, utf, bsr, c.pos, min as nat);
            super::nlrep::lemma_take_nl_width(v.s, utf, bsr, c.pos, want);
            super::nlrep::lemma_take_nl_width(v.s, utf, bsr, c.pos, min as nat);
            super::nlrep::lemma_take_nl_prefix(v.s, utf, bsr, c.pos, min as nat, want);
            assert(r.0 >= min && e == r.1);
            assert(fl.0 == min && fl.1 <= e);
            assert(width(&prog, item) == 1);
            assert(!reads_unit(item));
            assert(run_move(&prog, s, item, min, c.pos, e));
            assert(run_move(&prog, s, item, min, c.pos, fl.1));
            lemma_edge_repeat(&prog, s, c.pc, c.pos, e);
            assert(!is_accept(prog.insts@[c.pc]));
            lemma_reach2_edge(&prog, s, at, c.pc, c.pos, c.pc + 2, e, sg);
            if let Some(x) = ch {
                assert(rep_from_g(&prog, s, at, c.pc, e, x->Rep_2, c.pos, sg));
                lemma_rep_choice_g(&prog, s, at, s.len() as int, c, c.pc, e, x->Rep_2, c.pos, sg);
                assert(lift(x, c) == ChoiceC::Rep(moved(c, c.pc, e), x->Rep_2));
            }
        }
    }
}

/// [`lemma_rep_back_g`] for a `\R` repeat (JIT-NL1 slice 2d): the step is
/// `nlrep::nrep_back`'s; a greedy one's give-back lands between the floor
/// and the run's end (`nlrep::lemma_give_back_n_bounds`), a lazy one's
/// next `\R` is an item move of `A`.
proof fn lemma_nrep_back_g<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, s: Seq<U>, at: int, x: Config, aux: int, sg: Openers)
    requires
        window_of(v.s, s),
        // VS-scs: the view's whole subject is `s` (a scanned group's view
        // is cut from it, `spec_scs::cut_scs`).
        v.whole == s,
        choice_reach_g(&prog, s, at, s.len() as int, ChoiceC::Rep(x, aux), sg),
        super::nlrep::nl_rep(prog, x.pc),
    ensures
        super::nlrep::nrep_back(prog, v.s, x.pc, x.pos, aux) matches RepNext::Go(e, ch) ==> cfg_reach_g(
            &prog,
            s,
            at,
            s.len() as int,
            moved(x, x.pc + 2, e),
            sg,
        ) && (ch matches Some(y) ==> choice_reach_g(&prog, s, at, s.len() as int, lift(y, x), sg)),
{
    let p0 = choose|p0: int| #[trigger] rep_from_g(&prog, s, at, x.pc, x.pos, aux, p0, sg);
    let item = prog.insts@[x.pc + 1];
    if let Inst::RepeatOne { min, mode, .. } = prog.insts@[x.pc] {
        if let RepNext::Go(e, ch) = super::nlrep::nrep_back(prog, v.s, x.pc, x.pos, aux) {
            assert(!is_accept(prog.insts@[x.pc]));
            match mode {
                RepeatMode::Greedy => {
                    super::nlrep::lemma_give_back_n_bounds(prog, v.s, item, x.pos, aux);
                    assert(aux <= e <= x.pos);
                    lemma_run_between(&prog, s, item, min, p0, aux, x.pos, e);
                    lemma_edge_repeat(&prog, s, x.pc, p0, e);
                    lemma_reach2_edge(&prog, s, at, x.pc, p0, x.pc + 2, e, sg);
                    if let Some(y) = ch {
                        assert(rep_from_g(&prog, s, at, x.pc, e, aux, p0, sg));
                        lemma_rep_choice_g(&prog, s, at, s.len() as int, x, x.pc, e, aux, p0, sg);
                        assert(lift(y, x) == ChoiceC::Rep(moved(x, x.pc, e), aux));
                    }
                },
                RepeatMode::Lazy => {
                    let pos = x.pos;
                    super::spec::lemma_nl_end_within(v.s, super::nlrep::nl_utf(prog, x.pc), prog.bsr, pos);
                    assert(!unit_read(&prog, item)) by {
                        reveal(unit_read);
                    }
                    assert(s[pos] == v.s[pos]);
                    assert(!prog.utf ==> first_unit_ok(&prog, s, item, pos)) by {
                        reveal(super::spec::char_at_spec);
                        reveal(first_unit_ok);
                    }
                    assert(item_move(&prog, s, item, pos, e));
                    lemma_run_item(&prog, s, item, min, p0, pos, e);
                    lemma_edge_repeat(&prog, s, x.pc, p0, e);
                    lemma_reach2_edge(&prog, s, at, x.pc, p0, x.pc + 2, e, sg);
                    if let Some(y) = ch {
                        assert(rep_from_g(&prog, s, at, x.pc, e, y->Rep_2, p0, sg));
                        lemma_rep_choice_g(&prog, s, at, s.len() as int, x, x.pc, e, y->Rep_2, p0, sg);
                        assert(lift(y, x) == ChoiceC::Rep(moved(x, x.pc, e), y->Rep_2));
                    }
                },
                RepeatMode::Possessive => {},
            }
        }
    }
}

/// The witness bridge with groups (BT-group): [`lemma_run_c_matched`] for
/// a [`specified_cg`] program, over `A'(p)`. The configuration is
/// reachable with the stack's open lookarounds ([`opens`]), and each
/// choice point with those below it ([`stack_reach_g`]). An atomic
/// group's start and end are moves of `A`; a lookaround's start opens its
/// body, and its end closes it at the mark's position, past its `LookEnd`;
/// backtracking onto a negative lookaround's mark is `A`'s move past the
/// lookaround from the mark. "Matched" is reached with no lookaround open
/// (`lemma_matched2`).
pub(crate) proof fn lemma_run_g_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    c: Config,
    st: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        specified_cg(prog),
        bodies_closed(&prog),
        0 <= v.floor,
        window_of(v.s, s),
        // VS-scs: the view's whole subject is `s` (a scanned group's view
        // is cut from it, `spec_scs::cut_scs`).
        v.whole == s,
        cfg_reach_g(&prog, s, at, v.s.len() as int, c, opens(st)),
        stack_reach_g(&prog, s, at, v.s.len() as int, st),
    ensures
        vm_run_c(prog, v, c, st, fuel) matches Some(Some(x)) ==> matched(&prog, s, at, x.1),
    decreases fuel, 0nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    let n = v.s.len() as int;
    if fuel == 0 || !(0 <= c.pc < prog.insts@.len()) {
        return;
    }
    let f = (fuel - 1) as nat;
    let inst = prog.insts@[c.pc];
    let pos = c.pos;
    let sg = opens(st);
    lemma_specified_cg_at(prog, c.pc);
    lemma_cg_not_accept(prog, c.pc);
    if look1_at(prog, c.pc) {
        lemma_run_c_look1(prog, v, c, st, f);
        assert(edge(&prog, s, c.pc, pos, c.pc + 3, pos)) by {
            reveal(edge);
        }
        lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 3, pos, sg);
        if look1_holds(prog, v, c.pc, pos) {
            lemma_run_g_matched(prog, v, s, at, moved(c, c.pc + 3, pos), st, f);
        } else {
            lemma_back_g_matched(prog, v, s, at, st, f);
        }
        return;
    }
    match inst {
        Inst::Jump(t) => {
            lemma_edge_ctl(&prog, s, c.pc, pos, t as int);
            lemma_reach2_edge(&prog, s, at, c.pc, pos, t as int, pos, sg);
            lemma_run_g_matched(prog, v, s, at, moved(c, t as int, pos), st, f);
        },
        Inst::Split { first, second } => {
            lemma_edge_ctl(&prog, s, c.pc, pos, first as int);
            lemma_reach2_edge(&prog, s, at, c.pc, pos, first as int, pos, sg);
            lemma_edge_ctl(&prog, s, c.pc, pos, second as int);
            lemma_reach2_edge(&prog, s, at, c.pc, pos, second as int, pos, sg);
            let ch = ChoiceC::At(moved(c, second as int, pos));
            lemma_stack_g_push(&prog, s, at, n, st, ch);
            lemma_opens_push(st, ch);
            lemma_run_g_matched(prog, v, s, at, moved(c, first as int, pos), st.push(ch), f);
        },
        Inst::Fail => {
            lemma_back_g_matched(prog, v, s, at, st, f);
        },
        Inst::Match => {
            if match_ok(state_view(v, c), pos) {
                lemma_edge_match(&prog, s, c.pc, pos);
                lemma_reach2_edge(&prog, s, at, c.pc, pos, matched_pc(&prog), pos, sg);
                lemma_matched2(&prog, s, at, pos, sg);
            } else {
                lemma_back_g_matched(prog, v, s, at, st, f);
            }
        },
        Inst::Assert(_) | Inst::WordBoundary { .. } | Inst::UcpWordBoundary { .. } => {
            lemma_edge_ctl(&prog, s, c.pc, pos, c.pc + 1);
            lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, pos, sg);
            lemma_run_g_matched(prog, v, s, at, moved(c, c.pc + 1, pos), st, f);
            lemma_back_g_matched(prog, v, s, at, st, f);
        },
        Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefCaseless { .. } => {
            lemma_ref_next_c(prog, v, c, inst);
            match ref_next_c(prog, v, c, inst) {
                Some(Some(e)) => {
                    lemma_edge_backref(&prog, s, c.pc, pos, e);
                    lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, e, sg);
                    lemma_run_g_matched(prog, v, s, at, moved(c, c.pc + 1, e), st, f);
                },
                Some(None) => {
                    lemma_back_g_matched(prog, v, s, at, st, f);
                },
                None => {},
            }
        },
        Inst::RepeatOne { min, max, mode } => {
            lemma_rep_start_g(prog, v, s, at, n, c, sg);
            lemma_rep_g_matched(prog, v, s, at, c, rep_start(prog, v.s, c.pc, pos, min, max, mode), st, f);
        },
        _ => {
            if local_item(inst) {
                lemma_back_g_matched(prog, v, s, at, st, f);
                if local_item_spec(prog, v.s, pos, inst) is Some {
                    let e = local_item_spec(prog, v.s, pos, inst)->0;
                    lemma_local_move(prog, v.s, s, pos, inst);
                    lemma_edge_item(&prog, s, c.pc, pos, e);
                    lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, e, sg);
                    lemma_run_g_matched(prog, v, s, at, moved(c, c.pc + 1, e), st, f);
                }
            } else if state_inst(inst) {
                if state_step(inst, c) is Some {
                    let d = state_step(inst, c)->0;
                    lemma_state_step_shape(inst, c);
                    lemma_edge_ctl(&prog, s, c.pc, pos, c.pc + 1);
                    lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, pos, sg);
                    lemma_run_g_matched(prog, v, s, at, d, st, f);
                }
            } else {
                lemma_group_g_matched(prog, v, s, at, c, st, f);
            }
        },
    }
}

/// [`lemma_run_g_matched`] at a group's start or end ([`group_step`]).
#[verifier::spinoff_prover]
proof fn lemma_group_g_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    c: Config,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        specified_cg(prog),
        bodies_closed(&prog),
        0 <= v.floor,
        window_of(v.s, s),
        // VS-scs: the view's whole subject is `s` (a scanned group's view
        // is cut from it, `spec_scs::cut_scs`).
        v.whole == s,
        0 <= c.pc < prog.insts@.len(),
        group_inst(prog, c.pc),
        cfg_reach_g(&prog, s, at, v.s.len() as int, c, opens(st)),
        stack_reach_g(&prog, s, at, v.s.len() as int, st),
    ensures
        match group_step(prog, v, c, st) {
            GroupNext::Go(nc, nst) => vm_run_c(prog, v, nc, nst, f) matches Some(Some(x)) ==> matched(&prog, s, at, x.1),
            GroupNext::Back(nst) => vm_back_c(prog, v, nst, f) matches Some(Some(x)) ==> matched(&prog, s, at, x.1),
            GroupNext::Stuck => true,
        },
    decreases f, 4nat,
{
    let n = v.s.len() as int;
    let pos = c.pos;
    let sg = opens(st);
    lemma_cg_not_accept(prog, c.pc);
    match prog.insts@[c.pc] {
        Inst::AtomicStart => {
            lemma_edge_ctl(&prog, s, c.pc, pos, c.pc + 1);
            lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, pos, sg);
            let ch = ChoiceC::Mark(c, MarkKind::Atomic);
            lemma_stack_g_push(&prog, s, at, n, st, ch);
            lemma_opens_push(st, ch);
            lemma_run_g_matched(prog, v, s, at, moved(c, c.pc + 1, pos), st.push(ch), f);
        },
        Inst::AtomicEnd => {
            let i = top_mark(st, false);
            lemma_top_mark(st, false);
            if 0 <= i && (st[i] matches ChoiceC::Mark(_, k) && k is Atomic) {
                assert forall|j: int| i <= j < st.len() implies passed(#[trigger] st[j], true) by {
                    if j > i {
                        assert(passed(st[j], false));
                    }
                }
                lemma_opens_top(st, i);
                lemma_stack_g_prefix(&prog, s, at, n, st, i);
                lemma_edge_ctl(&prog, s, c.pc, pos, c.pc + 1);
                lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, pos, sg);
                lemma_run_g_matched(prog, v, s, at, moved(c, c.pc + 1, pos), st.subrange(0, i), f);
            }
        },
        Inst::LookStart { look, end, .. } => {
            if look_g_at(prog, c.pc) {
                let ch = ChoiceC::Mark(c, MarkKind::Look);
                lemma_opens_push(st, ch);
                assert(choice_reach_g(&prog, s, at, n, ch, sg));
                lemma_stack_g_push(&prog, s, at, n, st, ch);
                assert(plain_look(prog.insts@[c.pc]));
                match look.kind {
                    LookKind::Behind { max, .. } => {
                        if prog.utf && max > 0 {
                            // VS-lbu-c: in UTF mode, the walk back by
                            // characters (`spec_lbu::behind_u`).
                            crate::vm::spec_lbu::lemma_behind_u_places(prog, v, c, st, max, look.negated, end as int);
                            match crate::vm::spec_lbu::behind_u(prog, v, c, st, max, look.negated, end as int) {
                                GroupNext::Go(nc, nst) => if nc.pc == c.pc + 1 {
                                    let q = nc.pos;
                                    assert(edge2(&prog, s, c.pc, pos, sg, c.pc + 1, q, sg.push((c.pc, pos))));
                                    lemma_reach2_step(&prog, s, at, c.pc, pos, sg, c.pc + 1, q, sg.push((c.pc, pos)));
                                    lemma_run_g_matched(prog, v, s, at, nc, nst, f);
                                } else {
                                    lemma_edge_look_exit(&prog, s, c.pc, pos);
                                    lemma_reach2_edge(&prog, s, at, c.pc, pos, end as int + 1, pos, sg);
                                    lemma_run_g_matched(prog, v, s, at, nc, nst, f);
                                },
                                GroupNext::Back(_) => {
                                    lemma_back_g_matched(prog, v, s, at, st, f);
                                },
                                GroupNext::Stuck => {},
                            }
                        } else if c.pos - v.floor >= max as int {
                            let q = c.pos - max as int;
                            assert(edge2(&prog, s, c.pc, pos, sg, c.pc + 1, q, sg.push((c.pc, pos))));
                            lemma_reach2_step(&prog, s, at, c.pc, pos, sg, c.pc + 1, q, sg.push((c.pc, pos)));
                            lemma_run_g_matched(prog, v, s, at, moved(c, c.pc + 1, q), st.push(ch), f);
                        } else if look.negated {
                            lemma_edge_look_exit(&prog, s, c.pc, pos);
                            lemma_reach2_edge(&prog, s, at, c.pc, pos, end as int + 1, pos, sg);
                            lemma_run_g_matched(prog, v, s, at, moved(c, end as int + 1, pos), st, f);
                        } else {
                            lemma_back_g_matched(prog, v, s, at, st, f);
                        }
                    },
                    _ => {
                        assert(edge2(&prog, s, c.pc, pos, sg, c.pc + 1, pos, sg.push((c.pc, pos))));
                        lemma_reach2_step(&prog, s, at, c.pc, pos, sg, c.pc + 1, pos, sg.push((c.pc, pos)));
                        lemma_run_g_matched(prog, v, s, at, moved(c, c.pc + 1, pos), st.push(ch), f);
                    },
                }
            }
        },
        Inst::LookEnd => {
            lemma_group_g_end(prog, v, s, at, c, st, f);
        },
        _ => {},
    }
}

/// A justified lookaround's mark at a `spec::look_gc_at` lookaround's
/// `LookStart` holds a position inside the subject (VS-vlb part 2): a
/// lemma of its own, so that a caller that hides [`choice_reach_g`] reads
/// it alone.
proof fn lemma_choice_look_pos<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, n: int, m: Config, sg: Openers)
    requires
        choice_reach_g(p, s, at, n, ChoiceC::Mark(m, MarkKind::Look), sg),
        look_gc_at(*p, m.pc),
    ensures
        0 <= m.pos <= n,
{
    reveal(choice_napl);
    reveal(choice_scs);
    reveal(choice_vlb);
}

/// [`lemma_group_g_matched`] at a group lookaround's `LookEnd`, on its
/// own prover (BT-accept: the arms together took it past its limit).
#[verifier::spinoff_prover]
proof fn lemma_group_g_end<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    c: Config,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        specified_cg(prog),
        bodies_closed(&prog),
        0 <= v.floor,
        window_of(v.s, s),
        // VS-scs: the view's whole subject is `s` (a scanned group's view
        // is cut from it, `spec_scs::cut_scs`).
        v.whole == s,
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] is LookEnd,
        cfg_reach_g(&prog, s, at, v.s.len() as int, c, opens(st)),
        stack_reach_g(&prog, s, at, v.s.len() as int, st),
    ensures
        match group_step(prog, v, c, st) {
            GroupNext::Go(nc, nst) => vm_run_c(prog, v, nc, nst, f) matches Some(Some(x)) ==> matched(&prog, s, at, x.1),
            GroupNext::Back(nst) => vm_back_c(prog, v, nst, f) matches Some(Some(x)) ==> matched(&prog, s, at, x.1),
            GroupNext::Stuck => true,
        },
    decreases f, 3nat,
{
    // VS-vlb part 2: the stack's choice points are read through
    // `stack_reach_g` alone (with `choice_vlb` the justification, unfolded,
    // took this query past its rlimit).
    hide(choice_reach_g);
    let n = v.s.len() as int;
    let pos = c.pos;
    let sg = opens(st);
    lemma_cg_not_accept(prog, c.pc);
    let i = top_mark(st, true);
    lemma_top_mark(st, true);
    if 0 <= i < st.len() {
        if let ChoiceC::Mark(m, k) = st[i] {
            if look_g_at(prog, m.pc) && prog.insts@[m.pc]->end as int == c.pc {
                assert(k is Look);
                lemma_opens_top(st, i + 1);
                lemma_opens_at(st, i);
                lemma_stack_g_prefix(&prog, s, at, n, st, i);
                let sg0 = opens(st.subrange(0, i));
                assert(sg == sg0.push((m.pc, m.pos)));
                assert(choice_reach_g(&prog, s, at, n, st[i], sg0));
                lemma_choice_look_pos(&prog, s, at, n, m, sg0);
                if mark_neg(prog, m, MarkKind::Look) {
                    lemma_back_g_matched(prog, v, s, at, st.subrange(0, i), f);
                } else {
                    assert(sg.last() == (m.pc, m.pos));
                    assert(sg.drop_last() =~= sg0);
                    assert(look_exit(&prog, m.pc, c.pc + 1));
                    assert(edge2(&prog, s, c.pc, pos, sg, c.pc + 1, m.pos, sg0));
                    lemma_reach2_step(&prog, s, at, c.pc, pos, sg, c.pc + 1, m.pos, sg0);
                    lemma_run_g_matched(prog, v, s, at, moved(c, c.pc + 1, m.pos), st.subrange(0, i), f);
                }
            }
        }
    }
}

/// One unfolding of `vm_back_c`.
pub(crate) proof fn lemma_back_c_unfold<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, st: Seq<ChoiceC>, fuel: nat)
    ensures
        vm_back_c(prog, v, st, fuel) == if st.len() == 0 {
            Some(None)
        } else {
            match st.last() {
                ChoiceC::At(x) => vm_run_c(prog, v, x, st.drop_last(), fuel),
                ChoiceC::Rep(x, aux) => if fuel == 0 {
                    None
                } else {
                    vm_rep_c(prog, v, x, rep_back(prog, v.s, x.pc, x.pos, aux), st.drop_last(), (fuel - 1) as nat)
                },
                ChoiceC::Mark(x, k) => if mark_neg(prog, x, k) {
                    vm_run_c(prog, v, moved(x, prog.insts@[x.pc]->end as int + 1, x.pos), st.drop_last(), fuel)
                } else if fuel == 0 {
                    None
                } else {
                    vm_back_c(prog, v, st.drop_last(), (fuel - 1) as nat)
                },
                ChoiceC::Verb(..) | ChoiceC::Rec(..) => None,
            }
        },
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
}

/// [`lemma_run_g_matched`] for backtracking onto justified choice points.
pub(crate) proof fn lemma_back_g_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    st: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        specified_cg(prog),
        bodies_closed(&prog),
        0 <= v.floor,
        window_of(v.s, s),
        // VS-scs: the view's whole subject is `s` (a scanned group's view
        // is cut from it, `spec_scs::cut_scs`).
        v.whole == s,
        stack_reach_g(&prog, s, at, v.s.len() as int, st),
    ensures
        vm_back_c(prog, v, st, fuel) matches Some(Some(x)) ==> matched(&prog, s, at, x.1),
    decreases fuel, 1nat,
{
    reveal(choice_napl);
    reveal(choice_scs);
    // VS-vlb part 2: no variable-length lookbehind in its program.
    super::spec_vlb::lemma_cg_no_vlb(prog);
    lemma_back_c_unfold(prog, v, st, fuel);
    let n = v.s.len() as int;
    if st.len() > 0 {
        let rest = st.drop_last();
        let top = st.len() - 1;
        lemma_stack_g_prefix(&prog, s, at, n, st, top);
        assert(st.subrange(0, top) =~= rest);
        assert(st.last() == st[top]);
        let sg = opens(rest);
        assert(choice_reach_g(&prog, s, at, n, st.last(), sg));
        assert(stack_reach_g(&prog, s, at, n, rest));
        match st.last() {
            ChoiceC::At(x) => {
                lemma_run_g_matched(prog, v, s, at, x, rest, fuel);
                assert(vm_back_c(prog, v, st, fuel) == vm_run_c(prog, v, x, rest, fuel));
            },
            ChoiceC::Rep(x, aux) => {
                if fuel > 0 {
                    if super::nlrep::nl_rep(prog, x.pc) {
                        lemma_specified_cg_at(prog, x.pc);
                        super::nlrep::lemma_nl_rep_not_local(prog, x.pc);
                    }
                    lemma_rep_back_g(prog, v, s, at, n, x, aux, sg);
                    lemma_rep_g_matched(prog, v, s, at, x, rep_back(prog, v.s, x.pc, x.pos, aux), rest, (fuel - 1) as nat);
                    assert(vm_back_c(prog, v, st, fuel) == vm_rep_c(prog, v, x, rep_back(prog, v.s, x.pc, x.pos, aux), rest, (fuel - 1) as nat));
                }
            },
            ChoiceC::Mark(x, k) => {
                if mark_neg(prog, x, k) {
                    let e = prog.insts@[x.pc]->end as int;
                    lemma_cg_not_accept(prog, x.pc);
                    lemma_edge_look_exit(&prog, s, x.pc, x.pos);
                    lemma_reach2_edge(&prog, s, at, x.pc, x.pos, e + 1, x.pos, sg);
                    lemma_run_g_matched(prog, v, s, at, moved(x, e + 1, x.pos), rest, fuel);
                } else if fuel > 0 {
                    lemma_back_g_matched(prog, v, s, at, rest, (fuel - 1) as nat);
                }
            },
            ChoiceC::Verb(..) | ChoiceC::Rec(..) => {},
        }
    }
}

/// [`lemma_run_g_matched`] after a `RepeatOne` at `c.pc` answered `r`.
pub(crate) proof fn lemma_rep_g_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    c: Config,
    r: RepNext,
    st: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        specified_cg(prog),
        bodies_closed(&prog),
        0 <= v.floor,
        window_of(v.s, s),
        // VS-scs: the view's whole subject is `s` (a scanned group's view
        // is cut from it, `spec_scs::cut_scs`).
        v.whole == s,
        stack_reach_g(&prog, s, at, v.s.len() as int, st),
        r matches RepNext::Go(e, ch) ==> cfg_reach_g(&prog, s, at, v.s.len() as int, moved(c, c.pc + 2, e), opens(st))
            && (ch matches Some(x) ==> choice_reach_g(&prog, s, at, v.s.len() as int, lift(x, c), opens(st))),
    ensures
        vm_rep_c(prog, v, c, r, st, fuel) matches Some(Some(x)) ==> matched(&prog, s, at, x.1),
    decreases fuel, 2nat,
{
    reveal_with_fuel(vm_run_c, 1);
    reveal_with_fuel(vm_back_c, 1);
    reveal_with_fuel(vm_rep_c, 1);
    let n = v.s.len() as int;
    match r {
        RepNext::Go(e, ch) => {
            let st2 = push_lift(st, ch, c);
            if let Some(x) = ch {
                assert(st2 == st.push(lift(x, c)));
                lemma_stack_g_push(&prog, s, at, n, st, lift(x, c));
                lemma_opens_push(st, lift(x, c));
                assert(!(lift(x, c) is Mark));
            } else {
                assert(st2 == st);
            }
            lemma_run_g_matched(prog, v, s, at, moved(c, c.pc + 2, e), st2, fuel);
        },
        RepNext::Fail => {
            lemma_back_g_matched(prog, v, s, at, st, fuel);
        },
        RepNext::Stuck => {},
    }
}

// ---- The witness bridge with the unnamed verbs (BT-verbs, #1396) ----

/// A [`specified_cv`] program's instruction that is no unnamed
/// `(*ACCEPT)` is no `(*ACCEPT)`: `specified_cv` admits no named one.
pub(crate) proof fn lemma_cv_not_accept<U>(prog: Program<U>, pc: int)
    requires
        specified_cv(prog),
        !super::spec::accept_at(prog, pc),
        0 <= pc < prog.insts@.len(),
    ensures
        !is_accept(prog.insts@[pc]),
{
    lemma_specified_cv_at(prog, pc);
}

/// The witness bridge with verbs (BT-verbs): [`lemma_run_g_matched`] for
/// a [`specified_cv`] program and the run with verbs ([`vm_run_cv`]),
/// over `A'(p)`. A verb is a move of `A` to the next instruction; its
/// choice point needs nothing ([`choice_reach_g`]), as backtracking onto
/// it never resumes its snapshot: a `(*THEN)` marker's goes on below it,
/// a cutting verb's onto its boundary with the stack cut to a prefix of
/// it (justified, `lemma_stack_g_prefix`), or ends the attempt with the
/// verb's outcome, which is no match.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_v_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    c: Config,
    st: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        specified_cv(prog),
        super::spec::no_recurse(prog),
        bodies_closed(&prog),
        0 <= v.floor,
        window_of(v.s, s),
        // VS-scs: the view's whole subject is `s` (a scanned group's view
        // is cut from it, `spec_scs::cut_scs`).
        v.whole == s,
        cfg_reach_g(&prog, s, at, s.len() as int, c, opens(st)),
        stack_reach_g(&prog, s, at, s.len() as int, st),
    ensures
        vm_run_cv(prog, v, c, st, fuel) matches Some(Ended::Match(x)) ==> matched(&prog, s, at, x.1),
    decreases fuel, 0nat,
{
    // The stack's justification passes through whole: each arm hands it on
    // (its prefixes' subranges, unfolded, weigh this query).
    hide(stack_reach_g);
    if let Inst::LookStart { look, end, .. } = prog.insts@[c.pc] {
        if let LookKind::Behind { max, .. } = look.kind {
            // VS-lbu-c: where the UTF walk back goes (#1826).
            crate::vm::spec_lbu::lemma_behind_u_places(prog, v, c, st, max, look.negated, end as int);
        }
    }
    reveal_with_fuel(vm_run_cv, 1);
    reveal_with_fuel(vm_back_cv, 1);
    reveal_with_fuel(vm_rep_cv, 1);
    let n = s.len() as int;
    if fuel == 0 || !(0 <= c.pc < prog.insts@.len()) {
        return;
    }
    let f = (fuel - 1) as nat;
    let inst = prog.insts@[c.pc];
    let pos = c.pos;
    let sg = opens(st);
    lemma_specified_cv_at(prog, c.pc);
    // VS-vlb part 2: a variable-length lookbehind's step, for its cost in
    // fuel, on its own ([`lemma_vlb_v_matched`]).
    if !(super::spec_vlb::vlb_step(prog, v, c, st) is Stuck) {
        lemma_vlb_st(prog, v, s, at, n, c, st);
        super::spec_vlb::lemma_run_cv_vlb(prog, v, c, st, fuel);
        if fuel >= super::spec_vlb::vlb_cost(prog, c, st) {
            lemma_vlb_v_matched(prog, v, s, at, c, st, (fuel - super::spec_vlb::vlb_cost(prog, c, st)) as nat);
        }
        return;
    }
    assert(!super::spec_vlb::look_v_at(prog, c.pc)) by {
        reveal(super::spec_vlb::vlb_step);
    }
    // VS-scs: a scan_substring's start, for three steps' fuel, or a
    // `LookEnd` of a scan_substring program, for two, on their own; any
    // other instruction takes no scan_substring step.
    if super::spec_scs::scs_prog(prog) && super::spec_scs::scs_at(prog, c.pc) {
        if fuel >= 3 {
            super::spec_scs::lemma_run_cv_scs_start(prog, v, c, st, (fuel - 3) as nat);
            lemma_scs_start_v_matched(prog, v, s, at, c, st, (fuel - 3) as nat);
        } else {
            super::spec_scs::lemma_run_cv_scs_short(prog, v, c, st, fuel);
        }
        return;
    }
    if super::spec_scs::scs_prog(prog) && inst is LookEnd && !super::spec_scs::g_end(prog, c.pc) {
        if fuel >= 2 {
            super::spec_scs::lemma_run_cv_scs_end(prog, v, c, st, (fuel - 2) as nat);
            lemma_scs_end_v_matched(prog, v, s, at, c, st, (fuel - 2) as nat);
        } else {
            super::spec_scs::lemma_run_cv_scs_short(prog, v, c, st, fuel);
        }
        return;
    }
    if super::spec_scs::scs_prog(prog) {
        // #2108: a group lookaround's `LookEnd` takes no scan_substring
        // step.
        if inst is LookEnd {
            super::spec_scs::lemma_scs_g_end(prog, v, c, st);
        } else {
            super::spec_scs::lemma_scs_other(prog, v, c, st);
        }
    } else {
        super::spec_scs::lemma_specified_no_scs(prog);
        super::spec_scs::lemma_scs_stuck(prog, v, c, st);
    }
    if super::spec::accept_at(prog, c.pc) {
        // BT-accept: `(*ACCEPT)` ends the attempt with a match at the top
        // level, or ends the innermost lookaround as its `LookEnd` would.
        super::spec::lemma_run_cv_accept(prog, v, c, st, f);
        lemma_accept_v_matched(prog, v, s, at, c, st, f);
        return;
    }
    lemma_cv_not_accept(prog, c.pc);
    if super::spec::sr_at(prog, c.pc) {
        // VS-sr-b: a script run's check, a move of `A` past it, or
        // backtracking, for its cost in fuel.
        let k = super::spec::sr_cost(c, inst->ScriptRun_reg);
        if fuel >= k {
            super::spec::lemma_run_cv_sr(prog, v, c, st, (fuel - k) as nat);
            lemma_sr_v_matched(prog, v, s, at, c, st, (fuel - k) as nat);
        }
        return;
    }
    if super::spec::xg_at(prog, c.pc) {
        // VS-X-b: a lone `\X`, a move of `A` to the end of the cluster
        // that starts at the position, or backtracking, for a step's fuel.
        super::spec::lemma_run_cv_xg(prog, v, c, st, f);
        lemma_xg_v_matched(prog, v, s, at, c, st, f);
        return;
    }
    if super::spec::nl_at(prog, c.pc) {
        // VS-R: a lone `\R`, a move of `A` to the newline's end, or
        // backtracking, for a step's fuel.
        super::spec::lemma_run_cv_nl(prog, v, c, st, f);
        lemma_nl_v_matched(prog, v, s, at, c, st, f);
        return;
    }
    if super::spec::co_at(prog, c.pc) {
        // VS-callout: a callout point, a move of `A` to the next
        // instruction at the same position, for a step's fuel.
        super::spec::lemma_run_cv_co(prog, v, c, st, f);
        lemma_edge_ctl(&prog, s, c.pc, pos, c.pc + 1);
        lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, pos, sg);
        lemma_run_v_matched(prog, v, s, at, moved(c, c.pc + 1, pos), st, f);
        return;
    }
    if look1_at(prog, c.pc) {
        lemma_run_cv_look1(prog, v, c, st, f);
        assert(edge(&prog, s, c.pc, pos, c.pc + 3, pos)) by {
            reveal(edge);
        }
        lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 3, pos, sg);
        if look1_holds(prog, v, c.pc, pos) {
            lemma_run_v_matched(prog, v, s, at, moved(c, c.pc + 3, pos), st, f);
        } else {
            lemma_back_v_matched(prog, v, s, at, st, f);
        }
        return;
    }
    if verb_kind(prog, c.pc) is Some {
        lemma_run_cv_verb(prog, v, c, st, f);
        lemma_edge_ctl(&prog, s, c.pc, pos, c.pc + 1);
        lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, pos, sg);
        let ch = ChoiceC::Verb(c);
        lemma_stack_g_push(&prog, s, at, n, st, ch);
        lemma_opens_push(st, ch);
        lemma_run_v_matched(prog, v, s, at, moved(c, c.pc + 1, pos), st.push(ch), f);
        return;
    }
    match inst {
        Inst::Jump(t) => {
            lemma_edge_ctl(&prog, s, c.pc, pos, t as int);
            lemma_reach2_edge(&prog, s, at, c.pc, pos, t as int, pos, sg);
            lemma_run_v_matched(prog, v, s, at, moved(c, t as int, pos), st, f);
        },
        // A condition on the capture state (VS-cond): a move of `A` into
        // either branch.
        Inst::Cond { .. } => {
            if let Some(t) = cond_next_c(prog, c, inst) {
                lemma_edge_ctl(&prog, s, c.pc, pos, t);
                lemma_reach2_edge(&prog, s, at, c.pc, pos, t, pos, sg);
                lemma_run_v_matched(prog, v, s, at, moved(c, t, pos), st, f);
            }
        },
        // A counted group's test or an empty-iteration check (VS-count): a
        // move of `A` to the body or the exit, with a choice point at the
        // other where it pushes one.
        Inst::Repeat { .. } | Inst::NullCheck { .. } => {
            if let Some((t, x)) = count_next_c(c, inst) {
                lemma_edge_ctl(&prog, s, c.pc, pos, t);
                lemma_reach2_edge(&prog, s, at, c.pc, pos, t, pos, sg);
                match x {
                    Some(d) => {
                        lemma_edge_ctl(&prog, s, c.pc, pos, d.pc);
                        lemma_reach2_edge(&prog, s, at, c.pc, pos, d.pc, pos, sg);
                        let ch = ChoiceC::At(d);
                        lemma_stack_g_push(&prog, s, at, n, st, ch);
                        lemma_opens_push(st, ch);
                        lemma_run_v_matched(prog, v, s, at, moved(c, t, pos), st.push(ch), f);
                    },
                    None => {
                        lemma_run_v_matched(prog, v, s, at, moved(c, t, pos), st, f);
                    },
                }
            }
        },
        Inst::Split { first, second } => {
            lemma_edge_ctl(&prog, s, c.pc, pos, first as int);
            lemma_reach2_edge(&prog, s, at, c.pc, pos, first as int, pos, sg);
            lemma_edge_ctl(&prog, s, c.pc, pos, second as int);
            lemma_reach2_edge(&prog, s, at, c.pc, pos, second as int, pos, sg);
            let ch = ChoiceC::At(moved(c, second as int, pos));
            lemma_stack_g_push(&prog, s, at, n, st, ch);
            lemma_opens_push(st, ch);
            lemma_run_v_matched(prog, v, s, at, moved(c, first as int, pos), st.push(ch), f);
        },
        Inst::Fail => {
            lemma_back_v_matched(prog, v, s, at, st, f);
        },
        Inst::Match => {
            if match_ok(state_view(v, c), pos) {
                lemma_edge_match(&prog, s, c.pc, pos);
                lemma_reach2_edge(&prog, s, at, c.pc, pos, matched_pc(&prog), pos, sg);
                lemma_matched2(&prog, s, at, pos, sg);
            } else {
                lemma_back_v_matched(prog, v, s, at, st, f);
            }
        },
        Inst::Assert(_) | Inst::WordBoundary { .. } | Inst::UcpWordBoundary { .. } => {
            lemma_edge_ctl(&prog, s, c.pc, pos, c.pc + 1);
            lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, pos, sg);
            lemma_run_v_matched(prog, v, s, at, moved(c, c.pc + 1, pos), st, f);
            lemma_back_v_matched(prog, v, s, at, st, f);
        },
        Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefCaseless { .. } => {
            // VS-scs: or past a scanned group's view, where it stays put.
            if pos <= v.s.len() {
                lemma_ref_next_c(prog, v, c, inst);
            } else {
                super::spec_scs::lemma_ref_next_past(prog, v, c, inst);
            }
            match ref_next_c(prog, v, c, inst) {
                Some(Some(e)) => {
                    lemma_edge_backref(&prog, s, c.pc, pos, e);
                    lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, e, sg);
                    lemma_run_v_matched(prog, v, s, at, moved(c, c.pc + 1, e), st, f);
                },
                Some(None) => {
                    lemma_back_v_matched(prog, v, s, at, st, f);
                },
                None => {},
            }
        },
        // A local item's repeat or (GB1 item 14) a `\X` one, its step
        // `xrep_start`'s with the window's floor, or (JIT-NL1 slice 2d) a
        // `\R` one, its step `nrep_start`'s, in a prover of its own.
        Inst::RepeatOne { .. } => {
            lemma_rep1_v_matched(prog, v, s, at, c, st, f);
        },
        _ => {
            if local_item(inst) {
                lemma_back_v_matched(prog, v, s, at, st, f);
                if local_item_spec(prog, v.s, pos, inst) is Some {
                    let e = local_item_spec(prog, v.s, pos, inst)->0;
                    lemma_local_move(prog, v.s, s, pos, inst);
                    lemma_edge_item(&prog, s, c.pc, pos, e);
                    lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, e, sg);
                    lemma_run_v_matched(prog, v, s, at, moved(c, c.pc + 1, e), st, f);
                }
            } else if state_inst(inst) {
                if state_step(inst, c) is Some {
                    let d = state_step(inst, c)->0;
                    lemma_state_step_shape(inst, c);
                    lemma_edge_ctl(&prog, s, c.pc, pos, c.pc + 1);
                    lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, pos, sg);
                    lemma_run_v_matched(prog, v, s, at, d, st, f);
                }
            } else if look_c_at(prog, c.pc) {
                // VS-look-cond: an assertion condition's start.
                lemma_cond_v_matched(prog, v, s, at, c, st, f);
            } else if look_n_at(prog, c.pc) {
                // VS-napl: a non-atomic lookaround's start.
                super::spec_napl::lemma_look_n_apart(prog, c.pc);
                lemma_napl_v_matched(prog, v, s, at, c, st, f);
            } else {
                lemma_group_v_matched(prog, v, s, at, c, st, f);
                if inst is LookEnd {
                    // VS-look-cond: or an assertion condition's end.
                    lemma_cond_v_matched(prog, v, s, at, c, st, f);
                }
                if inst is LookEnd || inst is AtomicEnd {
                    // VS-napl: or a group's end past a closed marker.
                    lemma_napl_v_matched(prog, v, s, at, c, st, f);
                }
            }
        },
    }
}

/// A lookaround's exit is a move of `A` (VS-vlb part 2), as
/// [`lemma_edge_look_exit`] says of a group lookaround's, for a
/// `spec_vlb::look_v_at` lookbehind.
pub(crate) proof fn lemma_edge_look_exit_v<U: CodeUnit>(p: &Program<U>, s: Seq<U>, pc: int, pos: int)
    requires
        super::spec_vlb::look_v_at(*p, pc),
        0 <= pos <= s.len(),
    ensures
        edge(p, s, pc, pos, p.insts@[pc]->end as int + 1, pos),
{
    reveal(edge);
}

/// Where a variable-length lookbehind steps (VS-vlb part 2,
/// `spec_vlb::vlb_step` not `Stuck`) the program is a `spec_vlb::vlb_prog`
/// one, so a justified stack holds no closed marker and its topmost
/// open lookaround's mark is its topmost mark.
proof fn lemma_vlb_st<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, s: Seq<U>, at: int, n: int, c: Config, st: Seq<ChoiceC>)
    requires
        specified_cv(prog),
        0 <= c.pc < prog.insts@.len(),
        !(super::spec_vlb::vlb_step(prog, v, c, st) is Stuck),
        stack_reach_g(&prog, s, at, n, st),
    ensures
        super::spec_vlb::vlb_prog(prog),
        top_open(st, true) == super::spec::top_mark(st, true),
{
    reveal(super::spec_vlb::vlb_step);
    reveal(choice_napl);
    reveal(choice_scs);
    reveal(choice_vlb);
    if prog.insts@[c.pc] is LookStart {
        super::spec_vlb::lemma_specified_cv_vlb(prog, c.pc);
    } else {
        let i = super::spec::top_mark(st, true);
        super::spec_vlb::lemma_specified_cv_vlb(prog, snap(st[i]).pc);
    }
    super::spec_vlb::lemma_vlb_prog(prog);
    assert forall|j: int| 0 <= j < st.len() implies !#[trigger] is_closed(st[j]) by {
        assert(choice_reach_g(&prog, s, at, n, st[j], opens(st.subrange(0, j))));
        if is_closed(st[j]) {
            if let ChoiceC::Mark(m, _) = st[j] {
                assert(!look_gc_at(prog, m.pc));
                assert(!super::spec_vlb::look_v_at(prog, m.pc));
            }
        }
    }
    super::spec_napl::lemma_top_open_none(st, true);
}

/// [`lemma_run_v_matched`] at a variable-length lookbehind's step (VS-vlb
/// part 2, `spec_vlb::vlb_step`), past its cost in fuel: its start is a
/// move of `A'` that opens it at the longest length's start, with its
/// mark and, with a shorter length left, its retry pushed ([`choice_vlb`]);
/// too near the floor, a move of `A` past it (a negative one) or
/// backtracking; its end backtracks with the stack kept where the body
/// ended elsewhere than where it started, else closes it as
/// [`lemma_group_v_matched`] does a group lookaround's.
#[verifier::spinoff_prover]
proof fn lemma_vlb_v_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    c: Config,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        specified_cv(prog),
        super::spec::no_recurse(prog),
        bodies_closed(&prog),
        0 <= v.floor,
        window_of(v.s, s),
        v.whole == s,
        0 <= c.pc < prog.insts@.len(),
        cfg_reach_g(&prog, s, at, s.len() as int, c, opens(st)),
        stack_reach_g(&prog, s, at, s.len() as int, st),
    ensures
        match super::spec_vlb::vlb_step(prog, v, c, st) {
            GroupNext::Go(nc, nst) => vm_run_cv(prog, v, nc, nst, f) matches Some(Ended::Match(x)) ==> matched(&prog, s, at, x.1),
            GroupNext::Back(nst) => vm_back_cv(prog, v, nst, f) matches Some(Ended::Match(x)) ==> matched(&prog, s, at, x.1),
            GroupNext::Stuck => true,
        },
    decreases f, 3nat,
{
    reveal(super::spec_vlb::vlb_step);
    reveal(choice_napl);
    reveal(choice_scs);
    reveal(choice_vlb);
    let n = s.len() as int;
    let pos = c.pos;
    let sg = opens(st);
    match prog.insts@[c.pc] {
        Inst::LookStart { look, end, .. } => {
            if super::spec_vlb::look_v_at(prog, c.pc) {
                super::spec_vlb::lemma_specified_cv_vlb(prog, c.pc);
                let (q, chars) = super::spec_vlbu::lemma_vlb_walk_at(prog, v, c);
                let min = super::spec_vlb::behind_min(prog, c.pc);
                if chars < min {
                    if look.negated {
                        lemma_edge_look_exit_v(&prog, s, c.pc, pos);
                        lemma_reach2_edge(&prog, s, at, c.pc, pos, end as int + 1, pos, sg);
                        lemma_run_v_matched(prog, v, s, at, moved(c, end as int + 1, pos), st, f);
                    } else {
                        lemma_back_v_matched(prog, v, s, at, st, f);
                    }
                } else {
                    let mk = ChoiceC::Mark(c, MarkKind::Look);
                    lemma_opens_push(st, mk);
                    assert(choice_reach_g(&prog, s, at, n, mk, sg));
                    lemma_stack_g_push(&prog, s, at, n, st, mk);
                    let s1 = st.push(mk);
                    let sg1 = sg.push((c.pc, pos));
                    assert(opens(s1) == sg1);
                    assert(plain_look(prog.insts@[c.pc]));
                    assert(0 <= q <= n);
                    assert(edge2(&prog, s, c.pc, pos, sg, c.pc + 1, q, sg1));
                    lemma_reach2_step(&prog, s, at, c.pc, pos, sg, c.pc + 1, q, sg1);
                    let left = chars - min;
                    let s2 = super::spec_vlb::push_retry(s1, c, q, left);
                    if left > 0 {
                        let rc = super::spec_vlb::retry_c(c, q, left);
                        assert(s2 == s1.push(rc));
                        assert(sg1.last() == (c.pc, pos));
                        assert(sg1.drop_last() =~= sg);
                        assert(choice_reach_g(&prog, s, at, n, rc, sg1));
                        lemma_stack_g_push(&prog, s, at, n, s1, rc);
                        lemma_opens_push(s1, rc);
                        assert(opens(s2) == sg1);
                    } else {
                        assert(s2 == s1);
                    }
                    lemma_run_v_matched(prog, v, s, at, moved(c, c.pc + 1, q), s2, f);
                }
            }
        },
        Inst::LookEnd => {
            let i = super::spec::top_mark(st, true);
            super::spec::lemma_top_mark(st, true);
            if 0 <= i < st.len() {
                if let ChoiceC::Mark(m, k) = st[i] {
                    if super::spec_vlb::look_v_at(prog, m.pc) && prog.insts@[m.pc]->end as int == c.pc {
                        if c.pos != m.pos {
                            lemma_back_v_matched(prog, v, s, at, st, f);
                        } else {
                            assert(k is Look);
                            lemma_opens_top(st, i + 1);
                            lemma_opens_at(st, i);
                            lemma_stack_g_prefix(&prog, s, at, n, st, i);
                            let sg0 = opens(st.subrange(0, i));
                            assert(sg == sg0.push((m.pc, m.pos)));
                            if super::spec::mark_neg(prog, m, MarkKind::Look) {
                                lemma_back_v_matched(prog, v, s, at, st.subrange(0, i), f);
                            } else {
                                assert(sg.last() == (m.pc, m.pos));
                                assert(sg.drop_last() =~= sg0);
                                assert(look_exit(&prog, m.pc, c.pc + 1));
                                assert(edge2(&prog, s, c.pc, pos, sg, c.pc + 1, m.pos, sg0));
                                lemma_reach2_step(&prog, s, at, c.pc, pos, sg, c.pc + 1, m.pos, sg0);
                                lemma_run_v_matched(prog, v, s, at, moved(c, c.pc + 1, m.pos), st.subrange(0, i), f);
                            }
                        }
                    }
                }
            }
        },
        _ => {},
    }
}

/// [`lemma_back_v_matched`] onto a variable-length lookbehind's retry
/// (VS-vlb part 2, `spec_vlb::retry_step`), `f` steps on: the next try is
/// a move of `A'` from the lookbehind's `LookStart` (its opener, the
/// innermost of the lookarounds open below the retry, [`choice_vlb`])
/// into its body a character later, with the next retry pushed while a
/// length is left; otherwise backtracking goes on below it.
#[verifier::spinoff_prover]
proof fn lemma_retry_v_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    x: Config,
    aux: int,
    rest: Seq<ChoiceC>,
    f: nat,
)
    requires
        specified_cv(prog),
        super::spec::no_recurse(prog),
        bodies_closed(&prog),
        0 <= v.floor,
        window_of(v.s, s),
        v.whole == s,
        super::spec_vlb::retry_x(prog, x),
        choice_reach_g(&prog, s, at, s.len() as int, ChoiceC::Rep(x, aux), opens(rest)),
        stack_reach_g(&prog, s, at, s.len() as int, rest),
    ensures
        match super::spec_vlb::retry_step(prog, v, x, aux, rest) {
            GroupNext::Go(nc, nst) => vm_run_cv(prog, v, nc, nst, f) matches Some(Ended::Match(y)) ==> matched(&prog, s, at, y.1),
            GroupNext::Back(nst) => vm_back_cv(prog, v, nst, f) matches Some(Ended::Match(y)) ==> matched(&prog, s, at, y.1),
            GroupNext::Stuck => true,
        },
    decreases f, 3nat,
{
    reveal(super::spec_vlb::retry_step);
    reveal(choice_vlb);
    let n = s.len() as int;
    let sg = opens(rest);
    assert(!(0 <= x.pos <= n && rep_reach_g(&prog, s, at, x.pc, x.pos, aux, sg))) by {
        // A repeat's choice point is at an instruction; a retry's is not.
        if rep_reach_g(&prog, s, at, x.pc, x.pos, aux, sg) {
            let p0 = choose|p0: int| #[trigger] rep_from_g(&prog, s, at, x.pc, x.pos, aux, p0, sg);
            assert(0 <= x.pc);
        }
    }
    assert(choice_vlb(&prog, s, at, n, ChoiceC::Rep(x, aux), sg));
    let lpc = sg.last().0;
    let lpos = sg.last().1;
    let sg0 = sg.drop_last();
    match super::spec_vlb::retry_step(prog, v, x, aux, rest) {
        GroupNext::Go(nc, nst) => {
            let next = super::spec_vlbu::lemma_vlb_next_at(prog, v, x.pos);
            assert(nc == moved(x, -1 - x.pc, next));
            assert(lpc == -2 - x.pc && nc.pc == lpc + 1);
            assert(super::spec_vlb::look_v_at(prog, lpc));
            assert(plain_look(prog.insts@[lpc]));
            assert(sg0.push((lpc, lpos)) =~= sg);
            assert(0 <= next <= n);
            assert(edge2(&prog, s, lpc, lpos, sg0, lpc + 1, next, sg));
            lemma_reach2_step(&prog, s, at, lpc, lpos, sg0, lpc + 1, next, sg);
            let y = moved(x, -2 - x.pc, x.pos);
            if aux - 1 > 0 {
                let rc = super::spec_vlb::retry_c(y, next, aux - 1);
                assert(nst == rest.push(rc));
                assert(choice_reach_g(&prog, s, at, n, rc, sg));
                lemma_stack_g_push(&prog, s, at, n, rest, rc);
                lemma_opens_push(rest, rc);
            } else {
                assert(nst == rest);
            }
            lemma_run_v_matched(prog, v, s, at, nc, nst, f);
        },
        GroupNext::Back(nst) => {
            lemma_back_v_matched(prog, v, s, at, nst, f);
        },
        GroupNext::Stuck => {},
    }
}

/// [`lemma_run_v_matched`] at an assertion condition's start or end
/// (VS-look-cond, [`cond_step`]): its start is a move of `A'` that opens
/// it (into its body) or, a lookbehind too near the floor, a move of `A`
/// past it or to its "no" branch; its end closes it, on past it or to
/// its "no" branch at the position it was entered at.
#[verifier::spinoff_prover]
proof fn lemma_cond_v_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    c: Config,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        specified_cv(prog),
        super::spec::no_recurse(prog),
        bodies_closed(&prog),
        0 <= v.floor,
        window_of(v.s, s),
        // VS-scs: the view's whole subject is `s` (a scanned group's view
        // is cut from it, `spec_scs::cut_scs`).
        v.whole == s,
        0 <= c.pc < prog.insts@.len(),
        !super::spec::accept_at(prog, c.pc),
        cfg_reach_g(&prog, s, at, s.len() as int, c, opens(st)),
        stack_reach_g(&prog, s, at, s.len() as int, st),
    ensures
        match cond_step(prog, v, c, st) {
            GroupNext::Go(nc, nst) => vm_run_cv(prog, v, nc, nst, f) matches Some(Ended::Match(x)) ==> matched(&prog, s, at, x.1),
            GroupNext::Back(nst) => vm_back_cv(prog, v, nst, f) matches Some(Ended::Match(x)) ==> matched(&prog, s, at, x.1),
            GroupNext::Stuck => true,
        },
    decreases f, 3nat,
{
    reveal(choice_napl);
    reveal(choice_scs);
    reveal(choice_vlb);
    let n = s.len() as int;
    let pos = c.pos;
    let sg = opens(st);
    lemma_cv_not_accept(prog, c.pc);
    match prog.insts@[c.pc] {
        Inst::LookStart { look, .. } => {
            if look_c_at(prog, c.pc) {
                let ch = ChoiceC::Mark(c, MarkKind::Look);
                lemma_opens_push(st, ch);
                assert(choice_reach_g(&prog, s, at, n, ch, sg));
                lemma_stack_g_push(&prog, s, at, n, st, ch);
                assert(plain_look(prog.insts@[c.pc]));
                match look.kind {
                    LookKind::Behind { max, .. } => {
                        if c.pos - v.floor >= max as int {
                            let q = c.pos - max as int;
                            assert(edge2(&prog, s, c.pc, pos, sg, c.pc + 1, q, sg.push((c.pc, pos))));
                            lemma_reach2_step(&prog, s, at, c.pc, pos, sg, c.pc + 1, q, sg.push((c.pc, pos)));
                            lemma_run_v_matched(prog, v, s, at, moved(c, c.pc + 1, q), st.push(ch), f);
                        } else {
                            let t = cond_target(prog, c.pc, look.negated);
                            lemma_edge_look_exit(&prog, s, c.pc, pos);
                            lemma_reach2_edge(&prog, s, at, c.pc, pos, t, pos, sg);
                            lemma_run_v_matched(prog, v, s, at, moved(c, t, pos), st, f);
                        }
                    },
                    _ => {
                        assert(edge2(&prog, s, c.pc, pos, sg, c.pc + 1, pos, sg.push((c.pc, pos))));
                        lemma_reach2_step(&prog, s, at, c.pc, pos, sg, c.pc + 1, pos, sg.push((c.pc, pos)));
                        lemma_run_v_matched(prog, v, s, at, moved(c, c.pc + 1, pos), st.push(ch), f);
                    },
                }
            }
        },
        Inst::LookEnd => {
            let i = top_mark(st, true);
            lemma_top_mark(st, true);
            if 0 <= i < st.len() {
                if let ChoiceC::Mark(m, k) = st[i] {
                    if look_c_at(prog, m.pc) && prog.insts@[m.pc]->end as int == c.pc {
                        assert(k is Look);
                        lemma_opens_top(st, i + 1);
                        lemma_opens_at(st, i);
                        lemma_stack_g_prefix(&prog, s, at, n, st, i);
                        let sg0 = opens(st.subrange(0, i));
                        assert(sg == sg0.push((m.pc, m.pos)));
                        let t = cond_target(prog, m.pc, !mark_neg(prog, m, MarkKind::Look));
                        let nc = Config { pc: t, pos: m.pos, start: m.start, ..c };
                        assert(sg.last() == (m.pc, m.pos));
                        assert(sg.drop_last() =~= sg0);
                        assert(look_exit(&prog, m.pc, t));
                        assert(edge2(&prog, s, c.pc, pos, sg, t, m.pos, sg0));
                        lemma_reach2_step(&prog, s, at, c.pc, pos, sg, t, m.pos, sg0);
                        lemma_run_v_matched(prog, v, s, at, nc, st.subrange(0, i), f);
                    }
                }
            }
        },
        _ => {},
    }
}

/// [`lemma_run_v_matched`] at a script run's check (VS-sr-b,
/// `spec::sr_next`), `f` the fuel past its cost: going on past it is a
/// move of `A` at the same place, and backtracking needs nothing.
proof fn lemma_sr_v_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    c: Config,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        specified_cv(prog),
        super::spec::no_recurse(prog),
        bodies_closed(&prog),
        0 <= v.floor,
        window_of(v.s, s),
        // VS-scs: the view's whole subject is `s` (a scanned group's view
        // is cut from it, `spec_scs::cut_scs`).
        v.whole == s,
        super::spec::sr_at(prog, c.pc),
        cfg_reach_g(&prog, s, at, s.len() as int, c, opens(st)),
        stack_reach_g(&prog, s, at, s.len() as int, st),
    ensures
        match super::spec::sr_next(prog, v, c, prog.insts@[c.pc]->ScriptRun_reg) {
            Some(ok) => if ok {
                vm_run_cv(prog, v, moved(c, c.pc + 1, c.pos), st, f) matches Some(Ended::Match(x)) ==> matched(&prog, s, at, x.1)
            } else {
                vm_back_cv(prog, v, st, f) matches Some(Ended::Match(x)) ==> matched(&prog, s, at, x.1)
            },
            None => true,
        },
    decreases f, 3nat,
{
    let pos = c.pos;
    let sg = opens(st);
    lemma_edge_ctl(&prog, s, c.pc, pos, c.pc + 1);
    lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, pos, sg);
    lemma_run_v_matched(prog, v, s, at, moved(c, c.pc + 1, pos), st, f);
    lemma_back_v_matched(prog, v, s, at, st, f);
}

/// [`lemma_run_v_matched`] at a lone `\X` (VS-X-b, `spec::xg_next`), `f`
/// the fuel past its step: going on at the end of the cluster that
/// starts at the position is a move of `A` (an `ExtGrapheme` item's,
/// past the position and within the window), and backtracking needs
/// nothing.
proof fn lemma_xg_v_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    c: Config,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        specified_cv(prog),
        super::spec::no_recurse(prog),
        bodies_closed(&prog),
        0 <= v.floor,
        window_of(v.s, s),
        // VS-scs: the view's whole subject is `s` (a scanned group's view
        // is cut from it, `spec_scs::cut_scs`).
        v.whole == s,
        super::spec::xg_at(prog, c.pc),
        cfg_reach_g(&prog, s, at, s.len() as int, c, opens(st)),
        stack_reach_g(&prog, s, at, s.len() as int, st),
    ensures
        match super::cluster::cluster_end(v.s, v.floor, prog.utf, c.pos) {
            Some(e) => vm_run_cv(prog, v, moved(c, c.pc + 1, e), st, f) matches Some(Ended::Match(x)) ==> matched(&prog, s, at, x.1),
            None => vm_back_cv(prog, v, st, f) matches Some(Ended::Match(x)) ==> matched(&prog, s, at, x.1),
        },
    decreases f, 3nat,
{
    let pos = c.pos;
    let sg = opens(st);
    lemma_back_v_matched(prog, v, s, at, st, f);
    if let Some(e) = super::spec::xg_next(prog, v, pos) {
        super::spec::lemma_xg_next_within(prog, v, pos);
        assert(0 <= pos) by {
            reveal(super::spec::char_at_spec);
        }
        assert(pos < e <= v.s.len() <= s.len());
        assert(!unit_read(&prog, prog.insts@[c.pc])) by {
            reveal(unit_read);
        }
        assert(item_move(&prog, s, prog.insts@[c.pc], pos, e));
        lemma_edge_item(&prog, s, c.pc, pos, e);
        lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, e, sg);
        lemma_run_v_matched(prog, v, s, at, moved(c, c.pc + 1, e), st, f);
    }
}

/// [`lemma_run_v_matched`] at a lone `\R` (VS-R, `spec::nl_end`), `f` the
/// fuel past its step: going on where the newline that starts at the
/// position ends is a move of `A` (an `AnyNewline` item's, past the
/// position and within the window, its first unit one a `\R` starts with
/// outside UTF mode), and backtracking needs nothing.
proof fn lemma_nl_v_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    c: Config,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        specified_cv(prog),
        super::spec::no_recurse(prog),
        bodies_closed(&prog),
        0 <= v.floor,
        window_of(v.s, s),
        // VS-scs: the view's whole subject is `s` (a scanned group's view
        // is cut from it, `spec_scs::cut_scs`).
        v.whole == s,
        super::spec::nl_at(prog, c.pc),
        cfg_reach_g(&prog, s, at, s.len() as int, c, opens(st)),
        stack_reach_g(&prog, s, at, s.len() as int, st),
    ensures
        match super::spec::nl_end(v.s, prog.utf, prog.bsr, c.pos) {
            Some(e) => vm_run_cv(prog, v, moved(c, c.pc + 1, e), st, f) matches Some(Ended::Match(x)) ==> matched(&prog, s, at, x.1),
            None => vm_back_cv(prog, v, st, f) matches Some(Ended::Match(x)) ==> matched(&prog, s, at, x.1),
        },
    decreases f, 3nat,
{
    let pos = c.pos;
    let sg = opens(st);
    lemma_back_v_matched(prog, v, s, at, st, f);
    if let Some(e) = super::spec::nl_end(v.s, prog.utf, prog.bsr, pos) {
        super::spec::lemma_nl_end_within(v.s, prog.utf, prog.bsr, pos);
        assert(pos < e <= v.s.len() <= s.len());
        assert(!unit_read(&prog, prog.insts@[c.pc])) by {
            reveal(unit_read);
        }
        assert(s[pos] == v.s[pos]);
        assert(!prog.utf ==> first_unit_ok(&prog, s, prog.insts@[c.pc], pos)) by {
            reveal(super::spec::char_at_spec);
            reveal(first_unit_ok);
        }
        assert(item_move(&prog, s, prog.insts@[c.pc], pos, e));
        lemma_edge_item(&prog, s, c.pc, pos, e);
        lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, e, sg);
        lemma_run_v_matched(prog, v, s, at, moved(c, c.pc + 1, e), st, f);
    }
}

/// [`lemma_accept_v_matched`] inside a lookaround (VS-napl split it off,
/// on a prover of its own): the topmost lookaround's mark is open in
/// `A'`, and `(*ACCEPT)` closes it, on past its `LookEnd` or where a
/// matched condition goes at the position it was entered at, or a
/// negative lookaround backtracks.
#[verifier::spinoff_prover]
proof fn lemma_accept_v_look<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    c: Config,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        specified_cv(prog),
        super::spec::no_recurse(prog),
        bodies_closed(&prog),
        0 <= v.floor,
        window_of(v.s, s),
        // VS-scs: the view's whole subject is `s` (a scanned group's view
        // is cut from it, `spec_scs::cut_scs`).
        v.whole == s,
        super::spec::accept_at(prog, c.pc),
        cfg_reach_g(&prog, s, at, s.len() as int, c, opens(st)),
        stack_reach_g(&prog, s, at, s.len() as int, st),
        super::spec::no_rec_stack(st),
        super::spec::accept_to(prog, st, c.pc, 0) >= 0,
    ensures
        match super::spec::accept_end(prog, v, c, st) {
            Some(e) => e matches Ended::Match(x) ==> matched(&prog, s, at, x.1),
            None => match super::spec::accept_step(prog, v, c, st) {
                GroupNext::Go(nc, nst) => vm_run_cv(prog, v, nc, nst, f) matches Some(Ended::Match(x)) ==> matched(
                    &prog,
                    s,
                    at,
                    x.1,
                ),
                GroupNext::Back(nst) => vm_back_cv(prog, v, nst, f) matches Some(Ended::Match(x)) ==> matched(
                    &prog,
                    s,
                    at,
                    x.1,
                ),
                GroupNext::Stuck => true,
            },
        },
    decreases f, 2nat,
{
    // The stack's justification is read at the topmost mark alone: unfolded
    // everywhere, its prefixes' subranges took this query past its rlimit.
    hide(stack_reach_g);
    // VS-vlb part 2: no variable-length lookbehind in its program.
    if super::spec_vlb::vlb_prog(prog) {
        super::spec_vlb::lemma_vlb_prog(prog);
    }
    // VS-scs: a program with `(*ACCEPT)` has no scan_substring.
    super::spec_scs::lemma_scs_not_at(prog, c.pc);
    let n = s.len() as int;
    let pos = c.pos;
    let sg = opens(st);
    super::spec::lemma_accept_to_norec(prog, st, c.pc);
    let i = super::spec::accept_to(prog, st, c.pc, 0);
    let t = top_mark(st, true);
    lemma_top_mark(st, true);
    // Inside a lookaround: its mark is no choice point the search for
    // the topmost one passes over, so that one is at or above it.
    assert(!super::spec_scs::restore_pc(st[i]->Mark_0.pc));
    assert(!passed(st[i], true));
    assert(t >= i);
    assert(st[t] matches ChoiceC::Mark(_, k) && k is Look);
    // VS-scs: no restore marker (one is passed over).
    assert(!super::spec_scs::is_restore(st[t]));
    let m = st[t]->Mark_0;
    assert(super::spec::accept_end(prog, v, c, st) is None);
    assert(super::spec::accept_step(prog, v, c, st) == super::spec::accept_look(prog, c, st, t));
    if is_closed(st[t]) {
        // VS-napl-acc: a closed marker on top, which `accept_look` reads
        // as no lookaround's mark: no step.
        assert(super::spec::accept_look(prog, c, st, t) == GroupNext::Stuck);
    } else {
        lemma_opens_top(st, t + 1);
        lemma_opens_at(st, t);
        lemma_stack_g_prefix(&prog, s, at, n, st, t);
        let sg0 = opens(st.subrange(0, t));
        assert(sg == sg0.push((m.pc, m.pos)));
        assert(choice_reach_g(&prog, s, at, n, st[t], sg0)) by {
            reveal(stack_reach_g);
        }
        // VS-napl-acc: or a non-atomic lookaround's, in a program with
        // one, which ends as a positive group lookaround's.
        assert(cfg_reach_g(&prog, s, at, n, m, sg0) && (look_gc_at(prog, m.pc) || (napl_prog(prog) && look_n_at(
            prog,
            m.pc,
        )))) by {
            reveal(choice_napl);
        }
        if !look_gc_at(prog, m.pc) {
            super::spec_napl::lemma_look_n_apart(prog, m.pc);
        }
        if look_c_at(prog, m.pc) || !mark_neg(prog, m, MarkKind::Look) {
            let tg = if look_c_at(prog, m.pc) {
                cond_target(prog, m.pc, !mark_neg(prog, m, MarkKind::Look))
            } else {
                prog.insts@[m.pc]->end as int + 1
            };
            // VS-mark-b: an assertion condition puts back its mark's mark.
            let nc = if look_c_at(prog, m.pc) {
                Config { pc: tg, pos: m.pos, start: m.start, mark: m.mark, ..c }
            } else {
                Config { pc: tg, pos: m.pos, start: m.start, ..c }
            };
            assert(super::spec::accept_look(prog, c, st, t) == GroupNext::Go(nc, st.subrange(0, t)));
            assert(sg.last() == (m.pc, m.pos));
            assert(sg.drop_last() =~= sg0);
            assert(look_exit(&prog, m.pc, tg));
            assert(is_accept(prog.insts@[c.pc]));
            assert(edge2(&prog, s, c.pc, pos, sg, tg, m.pos, sg0));
            lemma_reach2_step(&prog, s, at, c.pc, pos, sg, tg, m.pos, sg0);
            lemma_run_v_matched(prog, v, s, at, nc, st.subrange(0, t), f);
        } else {
            assert(super::spec::accept_look(prog, c, st, t) == GroupNext::Back(st.subrange(0, t)));
            lemma_back_v_matched(prog, v, s, at, st.subrange(0, t), f);
        }
    }
}

/// [`lemma_run_v_matched`] at an unnamed `(*ACCEPT)` (BT-accept,
/// `spec::accept_end`, `spec::accept_step`). The stack holds no
/// recursion's mark ([`choice_reach_g`]), so the scan (`spec::accept_to`)
/// finds a lookaround's mark that encloses the verb, or none.
/// - Inside a lookaround: the topmost lookaround's mark is open in
///   `A'`, and `(*ACCEPT)` closes it, on past its `LookEnd` or where a
///   matched condition goes at the position it was entered at, or a
///   negative lookaround backtracks.
/// - At the top level no lookaround is open (the topmost one's body would
///   enclose the verb, `nested`), so the match is a move of `A` to
///   "matched"; or an empty match barred backtracks.
#[verifier::spinoff_prover]
proof fn lemma_accept_v_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    c: Config,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        specified_cv(prog),
        super::spec::no_recurse(prog),
        bodies_closed(&prog),
        0 <= v.floor,
        window_of(v.s, s),
        // VS-scs: the view's whole subject is `s` (a scanned group's view
        // is cut from it, `spec_scs::cut_scs`).
        v.whole == s,
        super::spec::accept_at(prog, c.pc),
        cfg_reach_g(&prog, s, at, s.len() as int, c, opens(st)),
        stack_reach_g(&prog, s, at, s.len() as int, st),
    ensures
        match super::spec::accept_end(prog, v, c, st) {
            Some(e) => e matches Ended::Match(x) ==> matched(&prog, s, at, x.1),
            None => match super::spec::accept_step(prog, v, c, st) {
                GroupNext::Go(nc, nst) => vm_run_cv(prog, v, nc, nst, f) matches Some(Ended::Match(x)) ==> matched(
                    &prog,
                    s,
                    at,
                    x.1,
                ),
                GroupNext::Back(nst) => vm_back_cv(prog, v, nst, f) matches Some(Ended::Match(x)) ==> matched(
                    &prog,
                    s,
                    at,
                    x.1,
                ),
                GroupNext::Stuck => true,
            },
        },
    decreases f, 3nat,
{
    // VS-vlb part 2: no variable-length lookbehind in its program.
    if super::spec_vlb::vlb_prog(prog) {
        super::spec_vlb::lemma_vlb_prog(prog);
    }
    // VS-scs: a program with `(*ACCEPT)` has no scan_substring.
    super::spec_scs::lemma_scs_not_at(prog, c.pc);
    let n = s.len() as int;
    let pos = c.pos;
    let sg = opens(st);
    // VS-napl-acc: a program with `(*ACCEPT)` and a non-atomic lookaround
    // has no recursion either.
    if napl_prog(prog) {
        super::spec_napl::lemma_napl_prog(prog);
    }
    assert(super::spec::no_rec_stack(st)) by {
        assert forall|i: int| 0 <= i < st.len() implies !(#[trigger] st[i] is Rec) by {
            assert(choice_reach_g(&prog, s, at, n, st[i], opens(st.subrange(0, i))));
        }
    }
    super::spec::lemma_accept_to_norec(prog, st, c.pc);
    let i = super::spec::accept_to(prog, st, c.pc, 0);
    let t = top_mark(st, true);
    lemma_top_mark(st, true);
    if i >= 0 {
        lemma_accept_v_look(prog, v, s, at, c, st, f);
    } else {
        // At the top level: no lookaround open.
        assert(sg.len() == 0) by {
            if napl_prog(prog) {
                // VS-napl-acc: closed markers or not.
                super::spec_napl::lemma_accept_top_v(&prog, s, at, n, c, st);
            } else if t < 0 {
                lemma_opens_top(st, 0);
                assert(st.subrange(0, 0) =~= Seq::<ChoiceC>::empty());
            } else {
                assert(st[t] matches ChoiceC::Mark(_, k) && k is Look);
                let m = st[t]->Mark_0;
                assert(!is_closed(st[t])) by {
                    lemma_stack_g_prefix(&prog, s, at, n, st, t);
                }
                lemma_opens_top(st, t + 1);
                lemma_opens_at(st, t);
                let sg0 = opens(st.subrange(0, t));
                assert(sg == sg0.push((m.pc, m.pos)));
                assert(sg.last() == (m.pc, m.pos));
                lemma_reach2_nested(&prog, s, at, c.pc, pos, sg);
                assert(in_body(&prog, m.pc, c.pc));
                assert(plain_look(prog.insts@[m.pc]));
                assert(prog.insts@[body_end(prog.insts@[m.pc])] is LookEnd);
                assert(super::spec::look_encl(prog, m.pc, c.pc));
                super::spec::lemma_accept_to_top(prog, st, c.pc);
                assert(false);
            }
        }
        if super::spec::empty_barred(state_view(v, c), c.pos) {
            assert(super::spec::accept_step(prog, v, c, st) == GroupNext::Back(st));
            lemma_back_v_matched(prog, v, s, at, st, f);
        } else if !(v.endanchored && c.pos != v.s.len()) {
            lemma_edge_match(&prog, s, c.pc, pos);
            lemma_reach2_edge(&prog, s, at, c.pc, pos, matched_pc(&prog), pos, sg);
            lemma_matched2(&prog, s, at, pos, sg);
        }
    }
}

/// [`lemma_run_v_matched`] at a group's start or end ([`group_step`]).
/// On its own prover (BT-count): the module's shared query took it past
/// its limit.
#[verifier::spinoff_prover]
proof fn lemma_group_v_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    c: Config,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        specified_cv(prog),
        super::spec::no_recurse(prog),
        bodies_closed(&prog),
        0 <= v.floor,
        window_of(v.s, s),
        // VS-scs: the view's whole subject is `s` (a scanned group's view
        // is cut from it, `spec_scs::cut_scs`).
        v.whole == s,
        0 <= c.pc < prog.insts@.len(),
        group_inst(prog, c.pc),
        cfg_reach_g(&prog, s, at, s.len() as int, c, opens(st)),
        stack_reach_g(&prog, s, at, s.len() as int, st),
    ensures
        match group_step(prog, v, c, st) {
            GroupNext::Go(nc, nst) => vm_run_cv(prog, v, nc, nst, f) matches Some(Ended::Match(x)) ==> matched(&prog, s, at, x.1),
            GroupNext::Back(nst) => vm_back_cv(prog, v, nst, f) matches Some(Ended::Match(x)) ==> matched(&prog, s, at, x.1),
            GroupNext::Stuck => true,
        },
    decreases f, 3nat,
{
    reveal(choice_napl);
    reveal(choice_scs);
    reveal(choice_vlb);
    let n = s.len() as int;
    let pos = c.pos;
    let sg = opens(st);
    lemma_cv_not_accept(prog, c.pc);
    match prog.insts@[c.pc] {
        Inst::AtomicStart => {
            lemma_edge_ctl(&prog, s, c.pc, pos, c.pc + 1);
            lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, pos, sg);
            let ch = ChoiceC::Mark(c, MarkKind::Atomic);
            lemma_stack_g_push(&prog, s, at, n, st, ch);
            lemma_opens_push(st, ch);
            lemma_run_v_matched(prog, v, s, at, moved(c, c.pc + 1, pos), st.push(ch), f);
        },
        Inst::AtomicEnd => {
            let i = top_mark(st, false);
            lemma_top_mark(st, false);
            if 0 <= i && (st[i] matches ChoiceC::Mark(_, k) && k is Atomic) {
                assert forall|j: int| i <= j < st.len() implies passed(#[trigger] st[j], true) by {
                    if j > i {
                        assert(passed(st[j], false));
                    }
                }
                lemma_opens_top(st, i);
                lemma_stack_g_prefix(&prog, s, at, n, st, i);
                lemma_edge_ctl(&prog, s, c.pc, pos, c.pc + 1);
                lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, pos, sg);
                lemma_run_v_matched(prog, v, s, at, moved(c, c.pc + 1, pos), st.subrange(0, i), f);
            }
        },
        Inst::LookStart { look, end, .. } => {
            if look_g_at(prog, c.pc) {
                let ch = ChoiceC::Mark(c, MarkKind::Look);
                lemma_opens_push(st, ch);
                assert(choice_reach_g(&prog, s, at, n, ch, sg));
                lemma_stack_g_push(&prog, s, at, n, st, ch);
                assert(plain_look(prog.insts@[c.pc]));
                match look.kind {
                    LookKind::Behind { max, .. } => {
                        if prog.utf && max > 0 {
                            // VS-lbu-c: in UTF mode, the walk back by
                            // characters (`spec_lbu::behind_u`).
                            crate::vm::spec_lbu::lemma_behind_u_places(prog, v, c, st, max, look.negated, end as int);
                            match crate::vm::spec_lbu::behind_u(prog, v, c, st, max, look.negated, end as int) {
                                GroupNext::Go(nc, nst) => if nc.pc == c.pc + 1 {
                                    let q = nc.pos;
                                    assert(edge2(&prog, s, c.pc, pos, sg, c.pc + 1, q, sg.push((c.pc, pos))));
                                    lemma_reach2_step(&prog, s, at, c.pc, pos, sg, c.pc + 1, q, sg.push((c.pc, pos)));
                                    lemma_run_v_matched(prog, v, s, at, nc, nst, f);
                                } else {
                                    lemma_edge_look_exit(&prog, s, c.pc, pos);
                                    lemma_reach2_edge(&prog, s, at, c.pc, pos, end as int + 1, pos, sg);
                                    lemma_run_v_matched(prog, v, s, at, nc, nst, f);
                                },
                                GroupNext::Back(_) => {
                                    lemma_back_v_matched(prog, v, s, at, st, f);
                                },
                                GroupNext::Stuck => {},
                            }
                        } else if c.pos - v.floor >= max as int {
                            let q = c.pos - max as int;
                            assert(edge2(&prog, s, c.pc, pos, sg, c.pc + 1, q, sg.push((c.pc, pos))));
                            lemma_reach2_step(&prog, s, at, c.pc, pos, sg, c.pc + 1, q, sg.push((c.pc, pos)));
                            lemma_run_v_matched(prog, v, s, at, moved(c, c.pc + 1, q), st.push(ch), f);
                        } else if look.negated {
                            lemma_edge_look_exit(&prog, s, c.pc, pos);
                            lemma_reach2_edge(&prog, s, at, c.pc, pos, end as int + 1, pos, sg);
                            lemma_run_v_matched(prog, v, s, at, moved(c, end as int + 1, pos), st, f);
                        } else {
                            lemma_back_v_matched(prog, v, s, at, st, f);
                        }
                    },
                    _ => {
                        assert(edge2(&prog, s, c.pc, pos, sg, c.pc + 1, pos, sg.push((c.pc, pos))));
                        lemma_reach2_step(&prog, s, at, c.pc, pos, sg, c.pc + 1, pos, sg.push((c.pc, pos)));
                        lemma_run_v_matched(prog, v, s, at, moved(c, c.pc + 1, pos), st.push(ch), f);
                    },
                }
            }
        },
        Inst::LookEnd => {
            let i = top_mark(st, true);
            lemma_top_mark(st, true);
            if 0 <= i < st.len() {
                if let ChoiceC::Mark(m, k) = st[i] {
                    if look_g_at(prog, m.pc) && prog.insts@[m.pc]->end as int == c.pc {
                        assert(k is Look);
                        lemma_opens_top(st, i + 1);
                        lemma_opens_at(st, i);
                        lemma_stack_g_prefix(&prog, s, at, n, st, i);
                        let sg0 = opens(st.subrange(0, i));
                        assert(sg == sg0.push((m.pc, m.pos)));
                        if mark_neg(prog, m, MarkKind::Look) {
                            lemma_back_v_matched(prog, v, s, at, st.subrange(0, i), f);
                        } else {
                            assert(sg.last() == (m.pc, m.pos));
                            assert(sg.drop_last() =~= sg0);
                            assert(look_exit(&prog, m.pc, c.pc + 1));
                            assert(edge2(&prog, s, c.pc, pos, sg, c.pc + 1, m.pos, sg0));
                            lemma_reach2_step(&prog, s, at, c.pc, pos, sg, c.pc + 1, m.pos, sg0);
                            lemma_run_v_matched(prog, v, s, at, moved(c, c.pc + 1, m.pos), st.subrange(0, i), f);
                        }
                    }
                }
            }
        },
        _ => {},
    }
}

/// [`lemma_run_v_matched`] at a non-atomic lookaround's step (VS-napl,
/// `spec_napl::napl_step`), for its cost in fuel: its start is a move of
/// `A'` that opens it; its end a move of `A'` that closes it, on past it
/// at the position it was entered at, with the closed marker pushed,
/// which opens nothing; a group's end that meets a closed marker first
/// ends the group whose mark `spec_napl::top_open` finds, as
/// [`lemma_group_v_matched`] does.
#[verifier::spinoff_prover]
proof fn lemma_napl_v_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    c: Config,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        specified_cv(prog),
        super::spec::no_recurse(prog),
        bodies_closed(&prog),
        0 <= v.floor,
        window_of(v.s, s),
        // VS-scs: the view's whole subject is `s` (a scanned group's view
        // is cut from it, `spec_scs::cut_scs`).
        v.whole == s,
        0 <= c.pc < prog.insts@.len(),
        !is_accept(prog.insts@[c.pc]),
        cfg_reach_g(&prog, s, at, s.len() as int, c, opens(st)),
        stack_reach_g(&prog, s, at, s.len() as int, st),
    ensures
        match napl_step(prog, v, c, st) {
            GroupNext::Go(nc, nst) => f + 1 >= napl_cost(prog, c) ==> (vm_run_cv(
                prog,
                v,
                nc,
                nst,
                (f + 1 - napl_cost(prog, c)) as nat,
            ) matches Some(Ended::Match(x)) ==> matched(&prog, s, at, x.1)),
            GroupNext::Back(nst) => f + 1 >= napl_cost(prog, c) ==> (vm_back_cv(
                prog,
                v,
                nst,
                (f + 1 - napl_cost(prog, c)) as nat,
            ) matches Some(Ended::Match(x)) ==> matched(&prog, s, at, x.1)),
            GroupNext::Stuck => true,
        },
    decreases f, 3nat,
{
    reveal(super::spec_napl::napl_step);
    match prog.insts@[c.pc] {
        Inst::LookStart { .. } => {
            lemma_napl_start_v_matched(prog, v, s, at, c, st, f);
        },
        Inst::AtomicEnd => {
            lemma_napl_atomic_v_matched(prog, v, s, at, c, st, f);
        },
        Inst::LookEnd => {
            lemma_napl_end_v_matched(prog, v, s, at, c, st, f);
        },
        _ => {},
    }
}

/// [`lemma_napl_v_matched`] at an atomic group's end: a lemma of its own
/// (VS-nlw-rep), as the start's and the lookaround end's are.
#[verifier::spinoff_prover]
proof fn lemma_napl_atomic_v_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    c: Config,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        specified_cv(prog),
        super::spec::no_recurse(prog),
        bodies_closed(&prog),
        0 <= v.floor,
        window_of(v.s, s),
        v.whole == s,
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] is AtomicEnd,
        cfg_reach_g(&prog, s, at, s.len() as int, c, opens(st)),
        stack_reach_g(&prog, s, at, s.len() as int, st),
    ensures
        match napl_step(prog, v, c, st) {
            GroupNext::Go(nc, nst) => f + 1 >= napl_cost(prog, c) ==> (vm_run_cv(
                prog,
                v,
                nc,
                nst,
                (f + 1 - napl_cost(prog, c)) as nat,
            ) matches Some(Ended::Match(x)) ==> matched(&prog, s, at, x.1)),
            GroupNext::Back(nst) => f + 1 >= napl_cost(prog, c) ==> (vm_back_cv(
                prog,
                v,
                nst,
                (f + 1 - napl_cost(prog, c)) as nat,
            ) matches Some(Ended::Match(x)) ==> matched(&prog, s, at, x.1)),
            GroupNext::Stuck => true,
        },
    decreases f, 2nat,
{
    reveal(choice_napl);
    reveal(choice_scs);
    reveal(choice_vlb);
    reveal(super::spec_napl::napl_step);
    let n = s.len() as int;
    let pos = c.pos;
    let sg = opens(st);
    let t = top_open(st, false);
    super::spec_napl::lemma_top_open(st, false);
    if 0 <= t < st.len() && (st[t] matches ChoiceC::Mark(_, k) && k is Atomic) {
        lemma_opens_top_open(st, false);
        lemma_opens_at(st, t);
        lemma_stack_g_prefix(&prog, s, at, n, st, t);
        lemma_edge_ctl(&prog, s, c.pc, pos, c.pc + 1);
        lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, pos, sg);
        lemma_run_v_matched(prog, v, s, at, moved(c, c.pc + 1, pos), st.subrange(0, t), f);
    }
}

/// [`lemma_napl_v_matched`] at a lookaround's start: a lemma of its own
/// (VS-nlw-rep), so that its case and the atomic end's are not weighed in
/// one query.
#[verifier::spinoff_prover]
proof fn lemma_napl_start_v_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    c: Config,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        specified_cv(prog),
        super::spec::no_recurse(prog),
        bodies_closed(&prog),
        0 <= v.floor,
        window_of(v.s, s),
        v.whole == s,
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] is LookStart,
        cfg_reach_g(&prog, s, at, s.len() as int, c, opens(st)),
        stack_reach_g(&prog, s, at, s.len() as int, st),
    ensures
        match napl_step(prog, v, c, st) {
            GroupNext::Go(nc, nst) => f + 1 >= napl_cost(prog, c) ==> (vm_run_cv(
                prog,
                v,
                nc,
                nst,
                (f + 1 - napl_cost(prog, c)) as nat,
            ) matches Some(Ended::Match(x)) ==> matched(&prog, s, at, x.1)),
            GroupNext::Back(nst) => f + 1 >= napl_cost(prog, c) ==> (vm_back_cv(
                prog,
                v,
                nst,
                (f + 1 - napl_cost(prog, c)) as nat,
            ) matches Some(Ended::Match(x)) ==> matched(&prog, s, at, x.1)),
            GroupNext::Stuck => true,
        },
    decreases f, 2nat,
{
    reveal(choice_napl);
    reveal(choice_scs);
    reveal(choice_vlb);
    reveal(super::spec_napl::napl_step);
    let n = s.len() as int;
    let pos = c.pos;
    let sg = opens(st);
    match prog.insts@[c.pc] {
        Inst::LookStart { look, end, .. } => {
            if look_n_at(prog, c.pc) {
                lemma_specified_cv_at(prog, c.pc);
                let ch = ChoiceC::Mark(c, MarkKind::Look);
                lemma_opens_push(st, ch);
                assert(choice_reach_g(&prog, s, at, n, ch, sg));
                lemma_stack_g_push(&prog, s, at, n, st, ch);
                assert(plain_look(prog.insts@[c.pc]));
                match look.kind {
                    LookKind::Behind { max, .. } => {
                        if prog.utf && max > 0 {
                            // N-lb-w (#2402): in UTF mode, the walk back by
                            // characters (`spec_lbu::behind_u`).
                            crate::vm::spec_lbu::lemma_behind_u_places(prog, v, c, st, max, false, end as int);
                            match crate::vm::spec_lbu::behind_u(prog, v, c, st, max, false, end as int) {
                                GroupNext::Go(nc, nst) => {
                                    let q = nc.pos;
                                    assert(edge2(&prog, s, c.pc, pos, sg, c.pc + 1, q, sg.push((c.pc, pos))));
                                    lemma_reach2_step(&prog, s, at, c.pc, pos, sg, c.pc + 1, q, sg.push((c.pc, pos)));
                                    if f >= 1 {
                                        lemma_run_v_matched(prog, v, s, at, nc, nst, (f - 1) as nat);
                                    }
                                },
                                GroupNext::Back(_) => {
                                    if f >= 1 { lemma_back_v_matched(prog, v, s, at, st, (f - 1) as nat); }
                                },
                                GroupNext::Stuck => {},
                            }
                        } else if c.pos - v.floor >= max as int {
                            let q = c.pos - max as int;
                            assert(edge2(&prog, s, c.pc, pos, sg, c.pc + 1, q, sg.push((c.pc, pos))));
                            lemma_reach2_step(&prog, s, at, c.pc, pos, sg, c.pc + 1, q, sg.push((c.pc, pos)));
                            if f >= 1 {
                                lemma_run_v_matched(prog, v, s, at, moved(c, c.pc + 1, q), st.push(ch), (f - 1) as nat);
                            }
                        } else {
                            if f >= 1 { lemma_back_v_matched(prog, v, s, at, st, (f - 1) as nat); }
                        }
                    },
                    _ => {
                        assert(edge2(&prog, s, c.pc, pos, sg, c.pc + 1, pos, sg.push((c.pc, pos))));
                        lemma_reach2_step(&prog, s, at, c.pc, pos, sg, c.pc + 1, pos, sg.push((c.pc, pos)));
                        if f >= 1 {
                            lemma_run_v_matched(prog, v, s, at, moved(c, c.pc + 1, pos), st.push(ch), (f - 1) as nat);
                        }
                    },
                }
            }
        },
        _ => {},
    }
}

/// [`lemma_napl_v_matched`] at a lookaround's end: a lemma of its own
/// (VS-callout), so that the start's and the atomic end's cases and
/// this one's prefixes of the stack are not weighed in one query.
#[verifier::spinoff_prover]
proof fn lemma_napl_end_v_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    c: Config,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        specified_cv(prog),
        super::spec::no_recurse(prog),
        bodies_closed(&prog),
        0 <= v.floor,
        window_of(v.s, s),
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] is LookEnd,
        // VS-scs: the view's whole subject is `s` (a scanned group's view
        // is cut from it, `spec_scs::cut_scs`).
        v.whole == s,
        cfg_reach_g(&prog, s, at, s.len() as int, c, opens(st)),
        stack_reach_g(&prog, s, at, s.len() as int, st),
    ensures
        match napl_step(prog, v, c, st) {
            GroupNext::Go(nc, nst) => f + 1 >= napl_cost(prog, c) ==> (vm_run_cv(
                prog,
                v,
                nc,
                nst,
                (f + 1 - napl_cost(prog, c)) as nat,
            ) matches Some(Ended::Match(x)) ==> matched(&prog, s, at, x.1)),
            GroupNext::Back(nst) => f + 1 >= napl_cost(prog, c) ==> (vm_back_cv(
                prog,
                v,
                nst,
                (f + 1 - napl_cost(prog, c)) as nat,
            ) matches Some(Ended::Match(x)) ==> matched(&prog, s, at, x.1)),
            GroupNext::Stuck => true,
        },
    decreases f, 2nat,
{
    // VS-vlb part 2: or a variable-length lookbehind's mark ([`choice_vlb`]).
    reveal(choice_vlb);
    reveal(choice_napl);
    reveal(super::spec_napl::napl_step);
    let n = s.len() as int;
    let pos = c.pos;
    let sg = opens(st);
    let t = top_open(st, true);
    super::spec_napl::lemma_top_open(st, true);
    if 0 <= t < st.len() {
        if let ChoiceC::Mark(m, k) = st[t] {
            let ends = prog.insts@[m.pc]->end as int == c.pc;
            if (look_n_at(prog, m.pc) || look_g_at(prog, m.pc)) && ends {
                // VS-scs: a non-atomic lookaround's program has no
                // scan_substring (#2108: a positive group's may).
                if look_n_at(prog, m.pc) {
                    super::spec_scs::lemma_scs_not_at(prog, m.pc);
                }
                assert(k is Look);
                lemma_opens_top_open(st, true);
                lemma_opens_at(st, t);
                lemma_stack_g_prefix(&prog, s, at, n, st, t);
                let sg0 = opens(st.subrange(0, t));
                assert(sg == sg0.push((m.pc, m.pos)));
                assert(sg.last() == (m.pc, m.pos));
                assert(sg.drop_last() =~= sg0);
                // #2108: a group lookaround's mark in a scan_substring
                // program is neither a closed nor a restore marker, nor
                // a scan_substring's.
                if super::spec_scs::scs_prog(prog) && look_g_at(prog, m.pc) {
                    reveal(choice_scs);
                    if super::spec_scs::scs_at(prog, m.pc) {
                        super::spec_scs::lemma_scs_apart(prog, m.pc);
                    }
                    assert(!super::spec_scs::restore_pc(m.pc));
                }
                assert(cfg_reach_g(&prog, s, at, n, m, sg0));
                if look_n_at(prog, m.pc) {
                    assert(look_exit(&prog, m.pc, c.pc + 1));
                    assert(edge2(&prog, s, c.pc, pos, sg, c.pc + 1, m.pos, sg0));
                    lemma_reach2_step(&prog, s, at, c.pc, pos, sg, c.pc + 1, m.pos, sg0);
                    let cm = closed_mark(c, t);
                    assert(choice_reach_g(&prog, s, at, n, cm, sg));
                    lemma_stack_g_push(&prog, s, at, n, st, cm);
                    lemma_opens_closed(st, c, t);
                    lemma_run_v_matched(prog, v, s, at, moved(c, c.pc + 1, m.pos), st.push(cm), f);
                } else if mark_neg(prog, m, MarkKind::Look) {
                    lemma_back_v_matched(prog, v, s, at, st.subrange(0, t), f);
                } else {
                    assert(look_exit(&prog, m.pc, c.pc + 1));
                    assert(edge2(&prog, s, c.pc, pos, sg, c.pc + 1, m.pos, sg0));
                    lemma_reach2_step(&prog, s, at, c.pc, pos, sg, c.pc + 1, m.pos, sg0);
                    lemma_run_v_matched(prog, v, s, at, moved(c, c.pc + 1, m.pos), st.subrange(0, t), f);
                }
            }
        }
    }
}

/// [`lemma_run_v_matched`] for backtracking onto justified choice points.
/// A verb's choice point never resumes: a marker's backtracks on below
/// it, a cutting verb's onto the prefix up to its boundary, or ends with
/// the verb's outcome ([`verb_end`]), which is not a match. On its own
/// prover: the module's shared query took it from 0.8M to 14.6M with
/// BT-accept's lemmas beside it; alone it takes 0.4M.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_back_v_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    st: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        specified_cv(prog),
        super::spec::no_recurse(prog),
        bodies_closed(&prog),
        0 <= v.floor,
        window_of(v.s, s),
        // VS-scs: the view's whole subject is `s` (a scanned group's view
        // is cut from it, `spec_scs::cut_scs`).
        v.whole == s,
        stack_reach_g(&prog, s, at, s.len() as int, st),
    ensures
        vm_back_cv(prog, v, st, fuel) matches Some(Ended::Match(x)) ==> matched(&prog, s, at, x.1),
    decreases fuel, 1nat,
{
    hide(local_item_spec);
    hide(super::spec::give_back_spec);
    // #2310: with `btcall::bt_searched` reading `spec::no_skip_name`, its
    // quantifier reached this query (12.2M to 21.9M of 30M); hidden, 1.6M.
    hide(super::spec::no_skip_name);
    reveal(choice_napl);
    reveal(choice_scs);
    reveal(choice_vlb);
    let n = s.len() as int;
    if st.len() == 0 {
        lemma_back_cv_empty(prog, v, st, fuel);
        return;
    }
    let rest = st.drop_last();
    let top = st.len() - 1;
    lemma_stack_g_prefix(&prog, s, at, n, st, top);
    assert(st.subrange(0, top) =~= rest);
    assert(st.last() == st[top]);
    let sg = opens(rest);
    assert(choice_reach_g(&prog, s, at, n, st.last(), sg));
    assert(stack_reach_g(&prog, s, at, n, rest));
    match st.last() {
        ChoiceC::At(x) => {
            lemma_back_cv_at(prog, v, st, fuel);
            lemma_run_v_matched(prog, v, s, at, x, rest, fuel);
        },
        ChoiceC::Rep(x, aux) => {
            if fuel > 0 && super::spec_vlb::retry_x(prog, x) {
                // VS-vlb part 2: a variable-length lookbehind's retry, its
                // next try (`spec_vlb::retry_step`) for a step's fuel.
                super::spec_vlb::lemma_back_cv_retry(prog, v, st, (fuel - 1) as nat);
                lemma_retry_v_matched(prog, v, s, at, x, aux, rest, (fuel - 1) as nat);
            } else if fuel > 0 {
                // A local item's repeat or (GB1 item 14) a `\X` one, its
                // step `xrep_back`'s with the window's floor, or (JIT-NL1
                // slice 2d) a `\R` one, its step `nrep_back`'s (`cv_back`).
                lemma_back_cv_rep(prog, v, st, (fuel - 1) as nat);
                lemma_xrep_back_g(prog, v, s, at, x, aux, sg);
                lemma_rep_v_matched(
                    prog,
                    v,
                    s,
                    at,
                    x,
                    super::nlrep::cv_back(prog, v.s, v.floor, x.pc, x.pos, aux),
                    rest,
                    (fuel - 1) as nat,
                );
            } else {
                lemma_back_cv_rep(prog, v, st, 0);
            }
        },
        ChoiceC::Mark(x, k) => {
            if mark_neg(prog, x, k) {
                lemma_back_cv_mark(prog, v, st, fuel);
                let e = prog.insts@[x.pc]->end as int;
                lemma_cv_not_accept(prog, x.pc);
                if super::spec_vlb::look_v_at(prog, x.pc) {
                    // VS-vlb part 2: a negative variable-length lookbehind's.
                    lemma_edge_look_exit_v(&prog, s, x.pc, x.pos);
                } else {
                    lemma_edge_look_exit(&prog, s, x.pc, x.pos);
                }
                lemma_reach2_edge(&prog, s, at, x.pc, x.pos, e + 1, x.pos, sg);
                lemma_run_v_matched(prog, v, s, at, moved(x, e + 1, x.pos), rest, fuel);
            } else if mark_cond(prog, x, k) {
                // VS-look-cond: a positive condition's body failed, a move
                // of `A` to its "no" branch.
                lemma_back_cv_mark(prog, v, st, fuel);
                let t = cond_target(prog, x.pc, false);
                lemma_cv_not_accept(prog, x.pc);
                lemma_edge_look_exit(&prog, s, x.pc, x.pos);
                lemma_reach2_edge(&prog, s, at, x.pc, x.pos, t, x.pos, sg);
                lemma_run_v_matched(prog, v, s, at, moved(x, t, x.pos), rest, fuel);
            } else if fuel > 0 {
                lemma_back_cv_mark(prog, v, st, (fuel - 1) as nat);
                if super::spec_scs::is_restore(st.last()) {
                    // VS-scs: a restore marker puts back its view, a window
                    // of `s` ([`choice_scs`]), and backtracking goes on.
                    reveal(choice_scs);
                    reveal(choice_vlb);
                    reveal(super::spec_scs::back_view);
                    let w = super::spec_scs::back_view(v, st.last());
                    assert(w.s =~= s.subrange(0, w.s.len() as int));
                    lemma_back_v_matched(prog, w, s, at, rest, (fuel - 1) as nat);
                } else {
                    super::spec_scs::lemma_back_view(v, st.last());
                    lemma_back_v_matched(prog, v, s, at, rest, (fuel - 1) as nat);
                }
            } else {
                lemma_back_cv_mark(prog, v, st, 0);
            }
        },
        ChoiceC::Verb(x) => {
            if fuel > 0 {
                let f = (fuel - 1) as nat;
                lemma_back_cv_verb(prog, v, st, f);
                if let Some(kd) = verb_kind(prog, x.pc) {
                    if kd is Branch || kd is GroupEnd {
                        lemma_back_v_matched(prog, v, s, at, rest, f);
                    } else {
                        let b = verb_boundary(prog, rest, kd is Then, x.pc, 0);
                        lemma_verb_boundary(prog, rest, kd is Then, x.pc, 0);
                        if b >= 0 {
                            lemma_stack_g_prefix(&prog, s, at, n, st, b + 1);
                            lemma_back_v_matched(prog, v, s, at, st.subrange(0, b + 1), f);
                        }
                    }
                }
            } else {
                lemma_back_cv_verb(prog, v, st, 0);
            }
        },
        // A recursion's mark (VS-recurse): backtracking goes on below it.
        ChoiceC::Rec(_) => {
            if fuel > 0 {
                lemma_back_cv_rec(prog, v, st, (fuel - 1) as nat);
                lemma_back_v_matched(prog, v, s, at, rest, (fuel - 1) as nat);
            } else {
                lemma_back_cv_rec(prog, v, st, 0);
            }
        },
    }
}

/// [`lemma_run_v_matched`] past a scan_substring's `LookStart` (VS-scs,
/// `spec_scs::scs_step`), `k` steps on: with no group of its list set,
/// backtracking; with one, a move of `A'` into its body (a covered
/// `LookStart` opens it at any position), over the view cut at the group's
/// end, a window of `s`, with its mark and the restore marker of the view
/// pushed.
#[verifier::spinoff_prover]
proof fn lemma_scs_start_v_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    c: Config,
    st: Seq<ChoiceC>,
    k: nat,
)
    requires
        specified_cv(prog),
        super::spec::no_recurse(prog),
        bodies_closed(&prog),
        0 <= v.floor,
        window_of(v.s, s),
        v.whole == s,
        cfg_reach_g(&prog, s, at, s.len() as int, c, opens(st)),
        stack_reach_g(&prog, s, at, s.len() as int, st),
        super::spec_scs::scs_prog(prog),
        super::spec_scs::scs_at(prog, c.pc),
    ensures
        match super::spec_scs::scs_step(prog, v, c, st) {
            super::spec_scs::ScsNext::Go(w, n, nst) => vm_run_cv(prog, w, n, nst, k) matches Some(Ended::Match(x)) ==> matched(
                &prog,
                s,
                at,
                x.1,
            ),
            super::spec_scs::ScsNext::Back(nst) => vm_back_cv(prog, v, nst, k) matches Some(Ended::Match(x)) ==> matched(
                &prog,
                s,
                at,
                x.1,
            ),
            super::spec_scs::ScsNext::Stuck => true,
        },
    decreases k, 4nat,
{
    let n = s.len() as int;
    let sg = opens(st);
    super::spec_scs::lemma_scs_look_start(prog, v, c, st);
    match super::spec_scs::scs_span_at(prog, c) {
        Some(None) => {
            lemma_back_v_matched(prog, v, s, at, st, k);
        },
        Some(Some((from, to))) => {
            if v.floor <= from <= to <= v.end && to <= v.whole.len() {
                let w = super::spec_scs::cut_scs(v, to);
                let nc = moved(c, c.pc + 1, from);
                let mk = ChoiceC::Mark(c, MarkKind::Look);
                let rm = super::spec_scs::restore_mark(c, v.s.len() as int, v.noteol, v.in_scs);
                let st1 = st.push(mk);
                let nst = st1.push(rm);
                // The open lookarounds: the mark opens it, the restore
                // marker nothing.
                lemma_opens_push(st, mk);
                assert(opens(st1) == sg.push((c.pc, c.pos)));
                assert(nst.drop_last() =~= st1);
                assert(nst.last() == rm);
                assert(!closes_c(nst));
                assert(opens(nst) == opens(st1));
                // `A'` opens the lookaround at the group's start.
                assert(plain_look(prog.insts@[c.pc]));
                assert(edge2(&prog, s, c.pc, c.pos, sg, c.pc + 1, from, sg.push((c.pc, c.pos))));
                lemma_reach2_step(&prog, s, at, c.pc, c.pos, sg, c.pc + 1, from, sg.push((c.pc, c.pos)));
                // The stack: the mark is the lookaround's reachable place,
                // the restore marker a window of `s`.
                reveal(choice_scs);
                reveal(choice_vlb);
                assert(choice_reach_g(&prog, s, at, n, mk, sg));
                lemma_stack_g_push(&prog, s, at, n, st, mk);
                assert(choice_reach_g(&prog, s, at, n, rm, opens(st1)));
                lemma_stack_g_push(&prog, s, at, n, st1, rm);
                assert(w.s =~= s.subrange(0, w.s.len() as int));
                lemma_run_v_matched(prog, w, s, at, nc, nst, k);
            }
        },
        None => {},
    }
}

/// [`lemma_run_v_matched`] past a `LookEnd` of a scan_substring program
/// (VS-scs, `spec_scs::scs_step`), `k` steps on: where it ends the
/// scan_substring whose mark `spec_napl::top_open` finds, a move of `A'`
/// that closes it, back at its start, over the view its restore marker
/// holds with `NOTEOL` off, a window of `s`, with the restore marker of the
/// scanned view and the closed marker pushed.
#[verifier::spinoff_prover]
proof fn lemma_scs_end_v_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    c: Config,
    st: Seq<ChoiceC>,
    k: nat,
)
    requires
        specified_cv(prog),
        super::spec::no_recurse(prog),
        bodies_closed(&prog),
        0 <= v.floor,
        window_of(v.s, s),
        v.whole == s,
        cfg_reach_g(&prog, s, at, s.len() as int, c, opens(st)),
        stack_reach_g(&prog, s, at, s.len() as int, st),
        super::spec_scs::scs_prog(prog),
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] is LookEnd,
    ensures
        match super::spec_scs::scs_step(prog, v, c, st) {
            super::spec_scs::ScsNext::Go(w, n, nst) => vm_run_cv(prog, w, n, nst, k) matches Some(Ended::Match(x)) ==> matched(
                &prog,
                s,
                at,
                x.1,
            ),
            super::spec_scs::ScsNext::Back(nst) => vm_back_cv(prog, v, nst, k) matches Some(Ended::Match(x)) ==> matched(
                &prog,
                s,
                at,
                x.1,
            ),
            super::spec_scs::ScsNext::Stuck => true,
        },
    decreases k, 4nat,
{
    // The stack's justification is read at the mark and the restore marker
    // alone (its prefixes' subranges, unfolded, weigh this query).
    hide(stack_reach_g);
    // VS-vlb part 2: no variable-length lookbehind in its program.
    if super::spec_vlb::vlb_prog(prog) {
        super::spec_vlb::lemma_vlb_prog(prog);
    }
    reveal(super::spec_scs::scs_step);
    let n = s.len() as int;
    let sg = opens(st);
    let t = super::spec_napl::top_open(st, true);
    super::spec_napl::lemma_top_open(st, true);
    if 0 <= t && t + 1 < st.len() && super::spec_scs::is_restore(st[t + 1]) {
        if let ChoiceC::Mark(m, _) = st[t] {
            if super::spec_scs::scs_at(prog, m.pc) && prog.insts@[m.pc]->end as int == c.pc {
                let w0 = super::spec_scs::back_view(v, st[t + 1]);
                let w = AttemptView { noteol: false, ..w0 };
                let nc = moved(c, c.pc + 1, m.pos);
                let rm = super::spec_scs::restore_mark(c, v.s.len() as int, false, true);
                let cm = super::spec_napl::closed_mark(c, t);
                let st1 = st.push(rm);
                let nst = st1.push(cm);
                // The open lookarounds: the innermost is this one.
                super::spec_scs::lemma_scs_apart(prog, m.pc);
                assert(!super::spec_napl::is_closed(st[t]));
                assert(!super::spec_scs::is_restore(st[t]));
                lemma_opens_top_open(st, true);
                lemma_opens_at(st, t);
                let sg0 = opens(st.subrange(0, t));
                assert(st.subrange(0, t + 1).subrange(0, t) =~= st.subrange(0, t));
                assert(sg == sg0.push((m.pc, m.pos)));
                lemma_stack_g_prefix(&prog, s, at, n, st, t);
                lemma_stack_g_prefix(&prog, s, at, n, st, t + 1);
                reveal(choice_scs);
                reveal(choice_vlb);
                assert(choice_reach_g(&prog, s, at, n, st[t], sg0)) by {
                    reveal(stack_reach_g);
                }
                // A scan_substring program has no non-atomic lookaround, so
                // the mark is justified as a scan_substring's.
                super::spec_scs::lemma_scs_prog(prog);
                assert(!napl_prog(prog)) by {
                    reveal(napl_prog);
                    assert(super::spec_napl::no_look_n(prog));
                }
                assert(cfg_reach_g(&prog, s, at, n, m, sg0));
                assert(0 <= m.pos <= n);
                // `A'` closes it, back at its start.
                assert(sg.last() == (m.pc, m.pos));
                assert(sg.drop_last() =~= sg0);
                assert(look_exit(&prog, m.pc, c.pc + 1));
                assert(edge2(&prog, s, c.pc, c.pos, sg, c.pc + 1, m.pos, sg0));
                lemma_reach2_step(&prog, s, at, c.pc, c.pos, sg, c.pc + 1, m.pos, sg0);
                // The stack: the restore marker of the scanned view and the
                // closed marker.
                assert(choice_reach_g(&prog, s, at, n, rm, sg));
                lemma_stack_g_push(&prog, s, at, n, st, rm);
                assert(choice_reach_g(&prog, s, at, n, cm, opens(st1)));
                lemma_stack_g_push(&prog, s, at, n, st1, cm);
                lemma_opens_closed(st1, c, t);
                assert(st1.subrange(0, t) =~= st.subrange(0, t));
                assert(opens(nst) == sg0);
                // The view: the restore marker's, a window of `s`.
                let opens_t1 = opens(st.subrange(0, t + 1));
                assert(choice_reach_g(&prog, s, at, n, st[t + 1], opens_t1)) by {
                    reveal(stack_reach_g);
                }
                reveal(super::spec_scs::back_view);
                assert(w.s =~= s.subrange(0, w.s.len() as int));
                lemma_run_v_matched(prog, w, s, at, nc, nst, k);
            }
        }
    }
}

/// [`lemma_run_v_matched`] at a `RepeatOne` (GB1 item 14, #1356): a local
/// item's repeat or a `\X` one, whose step is `xrep::xrep_start`'s with the
/// window's floor ([`lemma_xrep_start_g`]), or (JIT-NL1 slice 2d) a `\R`
/// one, whose step is `nlrep::nrep_start`'s ([`lemma_nrep_start_g`]); the
/// two are `nlrep::cv_start`. Its own prover, so that
/// [`lemma_run_v_matched`]'s does not weigh the run of clusters.
proof fn lemma_rep1_v_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    c: Config,
    st: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        specified_cv(prog),
        super::spec::no_recurse(prog),
        bodies_closed(&prog),
        0 <= v.floor,
        window_of(v.s, s),
        // VS-scs: the view's whole subject is `s` (a scanned group's view
        // is cut from it, `spec_scs::cut_scs`).
        v.whole == s,
        cfg_reach_g(&prog, s, at, s.len() as int, c, opens(st)),
        stack_reach_g(&prog, s, at, s.len() as int, st),
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] is RepeatOne,
    ensures
        prog.insts@[c.pc] matches Inst::RepeatOne { min, max, mode } && (vm_rep_cv(
            prog,
            v,
            c,
            super::nlrep::cv_start(prog, v.s, v.floor, c.pc, c.pos, min, max, mode),
            st,
            fuel,
        ) matches Some(Ended::Match(x)) ==> matched(&prog, s, at, x.1)),
    decreases fuel, 3nat,
{
    lemma_specified_cv_at(prog, c.pc);
    if let Inst::RepeatOne { min, max, mode } = prog.insts@[c.pc] {
        let r = super::nlrep::cv_start(prog, v.s, v.floor, c.pc, c.pos, min, max, mode);
        if super::nlrep::nl_rep(prog, c.pc) {
            lemma_nrep_start_g(prog, v, s, at, c, opens(st));
        } else {
            lemma_xrep_start_g(prog, v, s, at, c, opens(st));
        }
        lemma_rep_v_matched(prog, v, s, at, c, r, st, fuel);
    }
}

/// [`lemma_run_v_matched`] after a `RepeatOne` at `c.pc` answered `r`.
pub(crate) proof fn lemma_rep_v_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    c: Config,
    r: RepNext,
    st: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        specified_cv(prog),
        super::spec::no_recurse(prog),
        bodies_closed(&prog),
        0 <= v.floor,
        window_of(v.s, s),
        // VS-scs: the view's whole subject is `s` (a scanned group's view
        // is cut from it, `spec_scs::cut_scs`).
        v.whole == s,
        stack_reach_g(&prog, s, at, s.len() as int, st),
        r matches RepNext::Go(e, ch) ==> cfg_reach_g(&prog, s, at, s.len() as int, moved(c, c.pc + 2, e), opens(st))
            && (ch matches Some(x) ==> choice_reach_g(&prog, s, at, s.len() as int, lift(x, c), opens(st))),
    ensures
        vm_rep_cv(prog, v, c, r, st, fuel) matches Some(Ended::Match(x)) ==> matched(&prog, s, at, x.1),
    decreases fuel, 2nat,
{
    lemma_rep_cv_next(prog, v, c, r, st, fuel);
    let n = s.len() as int;
    match r {
        RepNext::Go(e, ch) => {
            let st2 = push_lift(st, ch, c);
            if let Some(x) = ch {
                assert(st2 == st.push(lift(x, c)));
                lemma_stack_g_push(&prog, s, at, n, st, lift(x, c));
                lemma_opens_push(st, lift(x, c));
                assert(!(lift(x, c) is Mark));
            } else {
                assert(st2 == st);
            }
            lemma_run_v_matched(prog, v, s, at, moved(c, c.pc + 2, e), st2, fuel);
        },
        RepNext::Fail => {
            lemma_back_v_matched(prog, v, s, at, st, fuel);
        },
        RepNext::Stuck => {
            reveal_with_fuel(vm_rep_cv, 1);
        },
    }
}


// ---- The witness bridge with marks (BT-mark part 3, #1941) ----

/// The programs the witness bridge with marks covers (BT-mark part 3,
/// #1941): [`super::spec::specified_cm`] ones outside UTF mode, with no
/// recursion, no scan_substring, no non-atomic lookaround or
/// variable-length lookbehind (`spec_napl::no_napl`) and no `(*ACCEPT)`,
/// whose bodies keep control inside them. They are the programs the
/// backtracking JIT lays out with the mark's words (`btsim::mark_lay`).
/// BT-skipname (#2232): or with `(*SKIP:NAME)` too, `spec_skw::sk_wt`'s
/// (every `specified_cm` program is one, `spec_skw::lemma_sk_wt_cm`).
/// BT-verbs-mu: in UTF mode too, with no lookaround (`btutf_mark::cm_ok`;
/// only [`lemma_group_m_matched`]'s lookbehind arm reads the mode).
pub(crate) open spec fn mark_wt<U>(prog: Program<U>) -> bool {
    &&& super::spec_skw::sk_wt(prog)
    &&& (!prog.utf || forall|k: int| 0 <= k < prog.insts@.len() ==> !(#[trigger] prog.insts@[k] is LookStart))
    &&& super::spec::no_recurse(prog)
    &&& super::spec_scs::no_scs(prog)
    &&& super::spec_napl::no_napl(prog)
    &&& super::spec::no_accept(prog)
    &&& bodies_closed(&prog)
}

/// A [`mark_wt`] program is none of the programs whose marks
/// [`choice_napl`], [`choice_scs`] and [`choice_vlb`] justify, so a
/// justified stack of one holds only marks of [`look_gc_at`]
/// lookarounds: no closed marker and no restore marker.
proof fn lemma_m_progs<U: CodeUnit>(prog: Program<U>)
    requires
        mark_wt(prog),
    ensures
        !napl_prog(prog),
        !super::spec_scs::scs_prog(prog),
        !super::spec_vlb::vlb_prog(prog),
        super::spec_vlb::no_vlb(prog),
{
    super::spec_napl::lemma_no_napl_prog(prog);
    reveal(super::spec_scs::scs_prog);
    reveal(super::spec_vlb::vlb_prog);
    assert(super::spec_vlb::no_vlb(prog));
}

/// A justified stack of a [`mark_wt`] program has no closed marker.
proof fn lemma_m_no_closed<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, n: int, st: Seq<ChoiceC>)
    requires
        mark_wt(*p),
        stack_reach_g(p, s, at, n, st),
    ensures
        super::spec_napl::no_closed(st),
{
    lemma_m_progs(*p);
    assert forall|i: int| 0 <= i < st.len() implies !#[trigger] is_closed(st[i]) by {
        assert(choice_reach_g(p, s, at, n, st[i], opens(st.subrange(0, i))));
    }
}

/// A [`super::spec::specified_cm`] instruction that is no unnamed
/// `(*ACCEPT)` is none, named or not: `specified_cm` admits no named one
/// (BT-skipname: nor `spec_skw::sk_wt`).
proof fn lemma_cm_not_accept<U>(prog: Program<U>, pc: int)
    requires
        super::spec_skw::sk_wt(prog),
        !super::spec::accept_at(prog, pc),
        0 <= pc < prog.insts@.len(),
    ensures
        !is_accept(prog.insts@[pc]),
{
    if super::spec::mark_name(prog, pc) is None && super::spec::skip_named(prog, pc) is None {
        super::spec_skw::lemma_sk_at(prog, pc);
    }
}

/// A verb of the run with marks, named or not (`spec::verb_kind_m`): one
/// step sets its mark, pushes its choice point and goes on past it, as
/// `spec::lemma_run_cm_mark` says of a mark-setting one.
proof fn lemma_run_cm_verb_w<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, last: int, c: Config, st: Seq<ChoiceC>, k: nat)
    requires
        super::spec::verb_kind_m(prog, c.pc) is Some,
    ensures
        super::spec::vm_run_cm(prog, v, last, c, st, k + 1) == super::spec::vm_run_cm(
            prog,
            v,
            super::spec::last_set(prog, c.pc, last),
            moved(super::spec::mark_set(prog, c), c.pc + 1, c.pos),
            st.push(ChoiceC::Verb(super::spec::mark_set(prog, c))),
            k,
        ),
{
    reveal_with_fuel(super::spec::vm_run_cm, 1);
    super::spec::lemma_verb_kind_m(prog, c.pc);
    assert(!look1_at(prog, c.pc));
}

/// `spec::lemma_run_cv_xg` in the run with marks.
proof fn lemma_run_cm_xg_w<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, last: int, c: Config, st: Seq<ChoiceC>, f: nat)
    requires
        super::spec::xg_at(prog, c.pc),
    ensures
        super::spec::vm_run_cm(prog, v, last, c, st, f + 1) == match super::cluster::cluster_end(v.s, v.floor, prog.utf, c.pos) {
            Some(e) => super::spec::vm_run_cm(prog, v, last, moved(c, c.pc + 1, e), st, f),
            None => super::spec::vm_back_cm(prog, v, last, st, f),
        },
{
    reveal_with_fuel(super::spec::vm_run_cm, 1);
    reveal_with_fuel(super::spec::vm_back_cm, 1);
    reveal_with_fuel(super::spec::vm_rep_cm, 1);
}

/// `spec::lemma_run_cv_co` in the run with marks.
proof fn lemma_run_cm_co_w<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, last: int, c: Config, st: Seq<ChoiceC>, f: nat)
    requires
        super::spec::co_at(prog, c.pc),
    ensures
        super::spec::vm_run_cm(prog, v, last, c, st, f + 1) == super::spec::vm_run_cm(
            prog,
            v,
            last,
            moved(c, c.pc + 1, c.pos),
            st,
            f,
        ),
{
    reveal_with_fuel(super::spec::vm_run_cm, 1);
}

/// The witness bridge with marks (BT-mark part 3, #1941):
/// [`lemma_run_v_matched`] for a [`mark_wt`] program and the run with
/// marks (`spec::vm_run_cm`), from any last mark, over `A'(p)`. A verb,
/// named or not, is a move of `A` to the next instruction whatever mark
/// it sets (`spec::lemma_run_cm_mark`); its choice point needs nothing
/// ([`choice_reach_g`]), as backtracking onto it never resumes its
/// snapshot: a `(*MARK)`'s goes on below it, a named cutting verb's as
/// the unnamed one's. The marks are in no configuration's place, so the
/// invariant is [`lemma_run_v_matched`]'s; each arm is its arm with the
/// last mark carried.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_run_m_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    last: int,
    c: Config,
    st: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        mark_wt(prog),
        0 <= v.floor,
        window_of(v.s, s),
        v.whole == s,
        cfg_reach_g(&prog, s, at, s.len() as int, c, opens(st)),
        stack_reach_g(&prog, s, at, s.len() as int, st),
    ensures
        super::spec::vm_run_cm(prog, v, last, c, st, fuel) matches Some((Ended::Match(x), _)) ==> matched(&prog, s, at, x.1),
    decreases fuel, 0nat,
{
    hide(stack_reach_g);
    reveal_with_fuel(super::spec::vm_run_cm, 1);
    reveal_with_fuel(super::spec::vm_back_cm, 1);
    reveal_with_fuel(super::spec::vm_rep_cm, 1);
    let n = s.len() as int;
    if fuel == 0 || !(0 <= c.pc < prog.insts@.len()) {
        return;
    }
    let f = (fuel - 1) as nat;
    let inst = prog.insts@[c.pc];
    let pos = c.pos;
    let sg = opens(st);
    lemma_m_progs(prog);
    super::spec_scs::lemma_scs_stuck(prog, v, c, st);
    assert(!super::spec::accept_at(prog, c.pc));
    super::spec::lemma_verb_kind_m(prog, c.pc);
    if super::spec::verb_kind_m(prog, c.pc) is Some {
        // A verb, named or not (VS-mark-b): a move of `A` past it.
        lemma_run_cm_verb_w(prog, v, last, c, st, f);
        lemma_edge_ctl(&prog, s, c.pc, pos, c.pc + 1);
        lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, pos, sg);
        let m = super::spec::mark_set(prog, c);
        let ch = ChoiceC::Verb(m);
        lemma_stack_g_push(&prog, s, at, n, st, ch);
        lemma_opens_push(st, ch);
        lemma_run_m_matched(prog, v, s, at, super::spec::last_set(prog, c.pc, last), moved(m, c.pc + 1, pos), st.push(ch), f);
        return;
    }
    if super::spec::skip_named(prog, c.pc) is Some {
        // BT-skipname: a `(*SKIP:NAME)`, a move of `A` past it.
        super::spec::lemma_run_cm_skip(prog, v, last, c, st, f);
        lemma_edge_ctl(&prog, s, c.pc, pos, c.pc + 1);
        lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, pos, sg);
        let ch = ChoiceC::Verb(c);
        lemma_stack_g_push(&prog, s, at, n, st, ch);
        lemma_opens_push(st, ch);
        lemma_run_m_matched(prog, v, s, at, last, moved(c, c.pc + 1, pos), st.push(ch), f);
        return;
    }
    super::spec_skw::lemma_sk_at(prog, c.pc);
    lemma_cm_not_accept(prog, c.pc);
    assert(!super::spec_vlb::look_v_at(prog, c.pc));
    assert(!look_n_at(prog, c.pc));
    if super::spec::sr_at(prog, c.pc) {
        let k = super::spec::sr_cost(c, inst->ScriptRun_reg);
        if fuel >= k {
            super::spec::lemma_run_cm_sr(prog, v, last, c, st, (fuel - k) as nat);
            lemma_sr_m_matched(prog, v, s, at, last, c, st, (fuel - k) as nat);
        }
        return;
    }
    if super::spec::xg_at(prog, c.pc) {
        lemma_run_cm_xg_w(prog, v, last, c, st, f);
        lemma_xg_m_matched(prog, v, s, at, last, c, st, f);
        return;
    }
    if super::spec::nl_at(prog, c.pc) {
        super::spec::lemma_run_cm_nl(prog, v, last, c, st, f);
        lemma_nl_m_matched(prog, v, s, at, last, c, st, f);
        return;
    }
    if super::spec::co_at(prog, c.pc) {
        lemma_run_cm_co_w(prog, v, last, c, st, f);
        lemma_edge_ctl(&prog, s, c.pc, pos, c.pc + 1);
        lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, pos, sg);
        lemma_run_m_matched(prog, v, s, at, last, moved(c, c.pc + 1, pos), st, f);
        return;
    }
    if look1_at(prog, c.pc) {
        super::spec::lemma_run_cm_look1(prog, v, last, c, st, f);
        assert(edge(&prog, s, c.pc, pos, c.pc + 3, pos)) by {
            reveal(edge);
        }
        lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 3, pos, sg);
        if look1_holds(prog, v, c.pc, pos) {
            lemma_run_m_matched(prog, v, s, at, last, moved(c, c.pc + 3, pos), st, f);
        } else {
            lemma_back_m_matched(prog, v, s, at, last, st, f);
        }
        return;
    }
    match inst {
        Inst::Jump(t) => {
            lemma_edge_ctl(&prog, s, c.pc, pos, t as int);
            lemma_reach2_edge(&prog, s, at, c.pc, pos, t as int, pos, sg);
            lemma_run_m_matched(prog, v, s, at, last, moved(c, t as int, pos), st, f);
        },
        Inst::Cond { .. } => {
            if let Some(t) = cond_next_c(prog, c, inst) {
                lemma_edge_ctl(&prog, s, c.pc, pos, t);
                lemma_reach2_edge(&prog, s, at, c.pc, pos, t, pos, sg);
                lemma_run_m_matched(prog, v, s, at, last, moved(c, t, pos), st, f);
            }
        },
        Inst::Repeat { .. } | Inst::NullCheck { .. } => {
            if let Some((t, x)) = count_next_c(c, inst) {
                lemma_edge_ctl(&prog, s, c.pc, pos, t);
                lemma_reach2_edge(&prog, s, at, c.pc, pos, t, pos, sg);
                match x {
                    Some(d) => {
                        lemma_edge_ctl(&prog, s, c.pc, pos, d.pc);
                        lemma_reach2_edge(&prog, s, at, c.pc, pos, d.pc, pos, sg);
                        let ch = ChoiceC::At(d);
                        lemma_stack_g_push(&prog, s, at, n, st, ch);
                        lemma_opens_push(st, ch);
                        lemma_run_m_matched(prog, v, s, at, last, moved(c, t, pos), st.push(ch), f);
                    },
                    None => {
                        lemma_run_m_matched(prog, v, s, at, last, moved(c, t, pos), st, f);
                    },
                }
            }
        },
        Inst::Split { first, second } => {
            lemma_edge_ctl(&prog, s, c.pc, pos, first as int);
            lemma_reach2_edge(&prog, s, at, c.pc, pos, first as int, pos, sg);
            lemma_edge_ctl(&prog, s, c.pc, pos, second as int);
            lemma_reach2_edge(&prog, s, at, c.pc, pos, second as int, pos, sg);
            let ch = ChoiceC::At(moved(c, second as int, pos));
            lemma_stack_g_push(&prog, s, at, n, st, ch);
            lemma_opens_push(st, ch);
            lemma_run_m_matched(prog, v, s, at, last, moved(c, first as int, pos), st.push(ch), f);
        },
        Inst::Fail => {
            lemma_back_m_matched(prog, v, s, at, last, st, f);
        },
        Inst::Match => {
            if match_ok(state_view(v, c), pos) {
                lemma_edge_match(&prog, s, c.pc, pos);
                lemma_reach2_edge(&prog, s, at, c.pc, pos, matched_pc(&prog), pos, sg);
                lemma_matched2(&prog, s, at, pos, sg);
            } else {
                lemma_back_m_matched(prog, v, s, at, last, st, f);
            }
        },
        Inst::Assert(_) | Inst::WordBoundary { .. } | Inst::UcpWordBoundary { .. } => {
            lemma_edge_ctl(&prog, s, c.pc, pos, c.pc + 1);
            lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, pos, sg);
            lemma_run_m_matched(prog, v, s, at, last, moved(c, c.pc + 1, pos), st, f);
            lemma_back_m_matched(prog, v, s, at, last, st, f);
        },
        Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefCaseless { .. } => {
            if pos <= v.s.len() {
                lemma_ref_next_c(prog, v, c, inst);
            } else {
                super::spec_scs::lemma_ref_next_past(prog, v, c, inst);
            }
            match ref_next_c(prog, v, c, inst) {
                Some(Some(e)) => {
                    lemma_edge_backref(&prog, s, c.pc, pos, e);
                    lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, e, sg);
                    lemma_run_m_matched(prog, v, s, at, last, moved(c, c.pc + 1, e), st, f);
                },
                Some(None) => {
                    lemma_back_m_matched(prog, v, s, at, last, st, f);
                },
                None => {},
            }
        },
        Inst::RepeatOne { .. } => {
            lemma_rep1_m_matched(prog, v, s, at, last, c, st, f);
        },
        _ => {
            if local_item(inst) {
                lemma_back_m_matched(prog, v, s, at, last, st, f);
                if local_item_spec(prog, v.s, pos, inst) is Some {
                    let e = local_item_spec(prog, v.s, pos, inst)->0;
                    lemma_local_move(prog, v.s, s, pos, inst);
                    lemma_edge_item(&prog, s, c.pc, pos, e);
                    lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, e, sg);
                    lemma_run_m_matched(prog, v, s, at, last, moved(c, c.pc + 1, e), st, f);
                }
            } else if state_inst(inst) {
                if state_step(inst, c) is Some {
                    let d = state_step(inst, c)->0;
                    lemma_state_step_shape(inst, c);
                    lemma_edge_ctl(&prog, s, c.pc, pos, c.pc + 1);
                    lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, pos, sg);
                    lemma_run_m_matched(prog, v, s, at, last, d, st, f);
                }
            } else if look_c_at(prog, c.pc) {
                lemma_cond_m_matched(prog, v, s, at, last, c, st, f);
            } else {
                lemma_group_m_matched(prog, v, s, at, last, c, st, f);
                if inst is LookEnd {
                    lemma_cond_m_matched(prog, v, s, at, last, c, st, f);
                }
                if group_step(prog, v, c, st) is Stuck {
                    // No non-atomic lookaround's step: the stack holds no
                    // closed marker.
                    reveal(stack_reach_g);
                    lemma_m_no_closed(&prog, s, at, n, st);
                    super::spec_napl::lemma_napl_stuck(prog, v, c, st);
                }
            }
        },
    }
}

/// [`lemma_back_v_matched`] in the run with marks: a `(*MARK)`'s choice
/// point backtracks on below it, a named cutting verb's onto the prefix
/// up to its boundary or ends with its outcome, which is not a match.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_back_m_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    last: int,
    st: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        mark_wt(prog),
        0 <= v.floor,
        window_of(v.s, s),
        v.whole == s,
        stack_reach_g(&prog, s, at, s.len() as int, st),
    ensures
        super::spec::vm_back_cm(prog, v, last, st, fuel) matches Some((Ended::Match(x), _)) ==> matched(&prog, s, at, x.1),
    decreases fuel, 1nat,
{
    let n = s.len() as int;
    if st.len() == 0 {
        super::spec::lemma_back_cm_empty(prog, v, last, st, fuel);
        return;
    }
    lemma_m_progs(prog);
    let rest = st.drop_last();
    let top = st.len() - 1;
    lemma_stack_g_prefix(&prog, s, at, n, st, top);
    assert(st.subrange(0, top) =~= rest);
    assert(st.last() == st[top]);
    let sg = opens(rest);
    assert(choice_reach_g(&prog, s, at, n, st.last(), sg));
    assert(stack_reach_g(&prog, s, at, n, rest));
    match st.last() {
        ChoiceC::At(x) => {
            super::spec::lemma_back_cm_at(prog, v, last, st, fuel);
            lemma_run_m_matched(prog, v, s, at, last, x, rest, fuel);
        },
        ChoiceC::Rep(x, aux) => {
            assert(!super::spec_vlb::retry_x(prog, x));
            if fuel > 0 {
                super::spec::lemma_back_cm_rep(prog, v, last, st, (fuel - 1) as nat);
                lemma_xrep_back_g(prog, v, s, at, x, aux, sg);
                lemma_rep_m_matched(
                    prog,
                    v,
                    s,
                    at,
                    last,
                    x,
                    super::nlrep::cv_back(prog, v.s, v.floor, x.pc, x.pos, aux),
                    rest,
                    (fuel - 1) as nat,
                );
            } else {
                super::spec::lemma_back_cm_rep(prog, v, last, st, 0);
            }
        },
        ChoiceC::Mark(x, k) => {
            assert(!super::spec_scs::is_restore(st.last()));
            super::spec::lemma_back_cm_gmark(prog, v, last, st, fuel);
            if mark_neg(prog, x, k) {
                let e = prog.insts@[x.pc]->end as int;
                lemma_cm_not_accept(prog, x.pc);
                lemma_edge_look_exit(&prog, s, x.pc, x.pos);
                lemma_reach2_edge(&prog, s, at, x.pc, x.pos, e + 1, x.pos, sg);
                lemma_run_m_matched(prog, v, s, at, last, moved(x, e + 1, x.pos), rest, fuel);
            } else if mark_cond(prog, x, k) {
                let t = cond_target(prog, x.pc, false);
                lemma_cm_not_accept(prog, x.pc);
                lemma_edge_look_exit(&prog, s, x.pc, x.pos);
                lemma_reach2_edge(&prog, s, at, x.pc, x.pos, t, x.pos, sg);
                lemma_run_m_matched(prog, v, s, at, last, moved(x, t, x.pos), rest, fuel);
            } else if fuel > 0 {
                super::spec::lemma_back_cm_gmark(prog, v, last, st, (fuel - 1) as nat);
                lemma_back_m_matched(prog, v, s, at, last, rest, (fuel - 1) as nat);
            }
        },
        ChoiceC::Verb(_) => {
            lemma_back_m_verb(prog, v, s, at, last, st, fuel);
        },
        ChoiceC::Rec(_) => {
            if fuel > 0 {
                super::spec::lemma_back_cm_rec(prog, v, last, st, (fuel - 1) as nat);
                lemma_back_m_matched(prog, v, s, at, last, rest, (fuel - 1) as nat);
            } else {
                super::spec::lemma_back_cm_rec(prog, v, last, st, 0);
            }
        },
    }
}

/// [`lemma_back_m_matched`] onto a verb's choice point, on a prover of
/// its own: a `(*MARK)`'s goes on below it, a named cutting verb's as the
/// unnamed one's, onto the prefix up to its boundary or to the verb's
/// outcome, which is not a match.
#[verifier::spinoff_prover]
proof fn lemma_back_m_verb<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    last: int,
    st: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        mark_wt(prog),
        0 <= v.floor,
        window_of(v.s, s),
        v.whole == s,
        stack_reach_g(&prog, s, at, s.len() as int, st),
        st.len() > 0,
        st.last() is Verb,
    ensures
        super::spec::vm_back_cm(prog, v, last, st, fuel) matches Some((Ended::Match(x), _)) ==> matched(&prog, s, at, x.1),
    decreases fuel, 0nat,
{
    let n = s.len() as int;
    let rest = st.drop_last();
    let x = st.last()->Verb_0;
    lemma_stack_g_prefix(&prog, s, at, n, st, st.len() - 1);
    assert(st.subrange(0, st.len() - 1) =~= rest);
    if fuel == 0 {
        reveal_with_fuel(super::spec::vm_back_cm, 1);
        return;
    }
    let f = (fuel - 1) as nat;
    let named = super::spec::mark_name(prog, x.pc) is Some;
    super::spec::lemma_verb_kind_m(prog, x.pc);
    if named && super::spec::verb_kind_m(prog, x.pc) == Some(super::spec::VerbKind::Mark) {
        // A `(*MARK)`'s (VS-mark-b): on below it.
        super::spec::lemma_back_cm_mark(prog, v, last, st, f);
        lemma_back_m_matched(prog, v, s, at, last, rest, f);
        return;
    }
    let kd = if named {
        // A named cutting verb's: as the unnamed one's.
        super::spec::lemma_back_cm_cut(prog, v, last, st, f);
        super::spec::verb_kind_m(prog, x.pc)->0
    } else {
        super::spec::lemma_back_cm_verb(prog, v, last, st, f);
        if verb_kind(prog, x.pc) is None {
            // BT-skipname: a `(*SKIP:NAME)`'s or an inert one's
            // ([`lemma_back_m_skip`]); any other's, the run has not ended.
            lemma_back_m_skip(prog, v, s, at, last, st, f);
            return;
        }
        let kd = verb_kind(prog, x.pc)->0;
        if kd is Branch || kd is GroupEnd {
            lemma_back_m_matched(prog, v, s, at, last, rest, f);
            return;
        }
        kd
    };
    let b = verb_boundary(prog, rest, kd is Then, x.pc, 0);
    lemma_verb_boundary(prog, rest, kd is Then, x.pc, 0);
    if b >= 0 {
        lemma_stack_g_prefix(&prog, s, at, n, st, b + 1);
        lemma_back_m_matched(prog, v, s, at, last, st.subrange(0, b + 1), f);
    }
}

/// [`lemma_back_m_verb`] onto a choice point of no verb `spec::verb_kind`
/// names and no mark-setting one (BT-skipname, #2232), on a prover of its
/// own: a `(*SKIP:NAME)`'s search ends the attempt with no match or goes
/// on over a prefix of the stack or the stack made inert
/// (`spec_skw::lemma_stack_inert`); an inert one's goes on below it; any
/// other's has not ended.
#[verifier::spinoff_prover]
proof fn lemma_back_m_skip<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    last: int,
    st: Seq<ChoiceC>,
    k: nat,
)
    requires
        mark_wt(prog),
        0 <= v.floor,
        window_of(v.s, s),
        v.whole == s,
        stack_reach_g(&prog, s, at, s.len() as int, st),
        st.len() > 0,
        st.last() is Verb,
        super::spec::mark_name(prog, st.last()->Verb_0.pc) is None,
        verb_kind(prog, st.last()->Verb_0.pc) is None,
    ensures
        super::spec::vm_back_cm(prog, v, last, st, k + 1) matches Some((Ended::Match(x), _)) ==> matched(&prog, s, at, x.1),
    decreases k, 2nat,
{
    let n = s.len() as int;
    let rest = st.drop_last();
    let x = st.last()->Verb_0;
    lemma_stack_g_prefix(&prog, s, at, n, st, st.len() - 1);
    assert(st.subrange(0, st.len() - 1) =~= rest);
    super::spec::lemma_back_cm_verb(prog, v, last, st, k);
    if let Some(nm) = super::spec::skip_named(prog, x.pc) {
        super::spec::lemma_back_cm_skip(prog, v, last, st, k);
        super::spec::lemma_skip_search(prog, rest, nm);
        match super::spec::skip_search(prog, rest, nm) {
            super::spec::SkipFound::Mark(a) => {
                let y = snap(rest[a]);
                let b = verb_boundary(prog, rest.subrange(0, a), false, y.pc, 0);
                lemma_verb_boundary(prog, rest.subrange(0, a), false, y.pc, 0);
                if b >= 0 {
                    lemma_stack_g_prefix(&prog, s, at, n, st, b + 1);
                    assert(rest.subrange(0, b + 1) =~= st.subrange(0, b + 1));
                    lemma_back_m_matched(prog, v, s, at, last, st.subrange(0, b + 1), k);
                }
            },
            super::spec::SkipFound::NotFound => {
                super::spec_skw::lemma_stack_inert(&prog, s, at, n, rest);
                lemma_back_m_matched(prog, v, s, at, last, super::spec::inert_c(prog, rest), k);
            },
            super::spec::SkipFound::Call => {},
        }
    } else if super::spec::inert_at(prog, x.pc) {
        super::spec::lemma_back_cm_inert(prog, v, last, st, k);
        lemma_back_m_matched(prog, v, s, at, last, rest, k);
    }
}

/// [`lemma_rep_v_matched`] in the run with marks.
pub(crate) proof fn lemma_rep_m_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    last: int,
    c: Config,
    r: RepNext,
    st: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        mark_wt(prog),
        0 <= v.floor,
        window_of(v.s, s),
        v.whole == s,
        stack_reach_g(&prog, s, at, s.len() as int, st),
        r matches RepNext::Go(e, ch) ==> cfg_reach_g(&prog, s, at, s.len() as int, moved(c, c.pc + 2, e), opens(st))
            && (ch matches Some(x) ==> choice_reach_g(&prog, s, at, s.len() as int, lift(x, c), opens(st))),
    ensures
        super::spec::vm_rep_cm(prog, v, last, c, r, st, fuel) matches Some((Ended::Match(x), _)) ==> matched(&prog, s, at, x.1),
    decreases fuel, 2nat,
{
    super::spec::lemma_rep_cm_next(prog, v, last, c, r, st, fuel);
    let n = s.len() as int;
    match r {
        RepNext::Go(e, ch) => {
            let st2 = push_lift(st, ch, c);
            if let Some(x) = ch {
                assert(st2 == st.push(lift(x, c)));
                lemma_stack_g_push(&prog, s, at, n, st, lift(x, c));
                lemma_opens_push(st, lift(x, c));
                assert(!(lift(x, c) is Mark));
            } else {
                assert(st2 == st);
            }
            lemma_run_m_matched(prog, v, s, at, last, moved(c, c.pc + 2, e), st2, fuel);
        },
        RepNext::Fail => {
            lemma_back_m_matched(prog, v, s, at, last, st, fuel);
        },
        RepNext::Stuck => {
            reveal_with_fuel(super::spec::vm_rep_cm, 1);
        },
    }
}

/// [`lemma_rep1_v_matched`] in the run with marks.
proof fn lemma_rep1_m_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    last: int,
    c: Config,
    st: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        mark_wt(prog),
        0 <= v.floor,
        window_of(v.s, s),
        v.whole == s,
        cfg_reach_g(&prog, s, at, s.len() as int, c, opens(st)),
        stack_reach_g(&prog, s, at, s.len() as int, st),
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] is RepeatOne,
    ensures
        prog.insts@[c.pc] matches Inst::RepeatOne { min, max, mode } && (super::spec::vm_rep_cm(
            prog,
            v,
            last,
            c,
            super::nlrep::cv_start(prog, v.s, v.floor, c.pc, c.pos, min, max, mode),
            st,
            fuel,
        ) matches Some((Ended::Match(x), _)) ==> matched(&prog, s, at, x.1)),
    decreases fuel, 3nat,
{
    super::spec_skw::lemma_sk_at(prog, c.pc);
    if let Inst::RepeatOne { min, max, mode } = prog.insts@[c.pc] {
        let r = super::nlrep::cv_start(prog, v.s, v.floor, c.pc, c.pos, min, max, mode);
        if super::nlrep::nl_rep(prog, c.pc) {
            lemma_nrep_start_g(prog, v, s, at, c, opens(st));
        } else {
            lemma_xrep_start_g(prog, v, s, at, c, opens(st));
        }
        lemma_rep_m_matched(prog, v, s, at, last, c, r, st, fuel);
    }
}

/// [`lemma_sr_v_matched`] in the run with marks.
proof fn lemma_sr_m_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    last: int,
    c: Config,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        mark_wt(prog),
        0 <= v.floor,
        window_of(v.s, s),
        v.whole == s,
        super::spec::sr_at(prog, c.pc),
        cfg_reach_g(&prog, s, at, s.len() as int, c, opens(st)),
        stack_reach_g(&prog, s, at, s.len() as int, st),
    ensures
        super::spec::vm_run_cm(prog, v, last, moved(c, c.pc + 1, c.pos), st, f) matches Some((Ended::Match(x), _)) ==> matched(
            &prog,
            s,
            at,
            x.1,
        ),
        super::spec::vm_back_cm(prog, v, last, st, f) matches Some((Ended::Match(x), _)) ==> matched(&prog, s, at, x.1),
    decreases f, 3nat,
{
    let pos = c.pos;
    let sg = opens(st);
    lemma_edge_ctl(&prog, s, c.pc, pos, c.pc + 1);
    lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, pos, sg);
    lemma_run_m_matched(prog, v, s, at, last, moved(c, c.pc + 1, pos), st, f);
    lemma_back_m_matched(prog, v, s, at, last, st, f);
}

/// [`lemma_xg_v_matched`] in the run with marks.
proof fn lemma_xg_m_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    last: int,
    c: Config,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        mark_wt(prog),
        0 <= v.floor,
        window_of(v.s, s),
        v.whole == s,
        super::spec::xg_at(prog, c.pc),
        cfg_reach_g(&prog, s, at, s.len() as int, c, opens(st)),
        stack_reach_g(&prog, s, at, s.len() as int, st),
    ensures
        match super::cluster::cluster_end(v.s, v.floor, prog.utf, c.pos) {
            Some(e) => super::spec::vm_run_cm(prog, v, last, moved(c, c.pc + 1, e), st, f) matches Some((Ended::Match(x), _))
                ==> matched(&prog, s, at, x.1),
            None => super::spec::vm_back_cm(prog, v, last, st, f) matches Some((Ended::Match(x), _)) ==> matched(
                &prog,
                s,
                at,
                x.1,
            ),
        },
    decreases f, 3nat,
{
    let pos = c.pos;
    let sg = opens(st);
    lemma_back_m_matched(prog, v, s, at, last, st, f);
    if let Some(e) = super::spec::xg_next(prog, v, pos) {
        super::spec::lemma_xg_next_within(prog, v, pos);
        assert(0 <= pos) by {
            reveal(super::spec::char_at_spec);
        }
        assert(pos < e <= v.s.len() <= s.len());
        assert(!unit_read(&prog, prog.insts@[c.pc])) by {
            reveal(unit_read);
        }
        assert(item_move(&prog, s, prog.insts@[c.pc], pos, e));
        lemma_edge_item(&prog, s, c.pc, pos, e);
        lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, e, sg);
        lemma_run_m_matched(prog, v, s, at, last, moved(c, c.pc + 1, e), st, f);
    }
}

/// [`lemma_nl_v_matched`] in the run with marks.
proof fn lemma_nl_m_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    last: int,
    c: Config,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        mark_wt(prog),
        0 <= v.floor,
        window_of(v.s, s),
        v.whole == s,
        super::spec::nl_at(prog, c.pc),
        cfg_reach_g(&prog, s, at, s.len() as int, c, opens(st)),
        stack_reach_g(&prog, s, at, s.len() as int, st),
    ensures
        match super::spec::nl_end(v.s, prog.utf, prog.bsr, c.pos) {
            Some(e) => super::spec::vm_run_cm(prog, v, last, moved(c, c.pc + 1, e), st, f) matches Some((Ended::Match(x), _))
                ==> matched(&prog, s, at, x.1),
            None => super::spec::vm_back_cm(prog, v, last, st, f) matches Some((Ended::Match(x), _)) ==> matched(
                &prog,
                s,
                at,
                x.1,
            ),
        },
    decreases f, 3nat,
{
    let pos = c.pos;
    let sg = opens(st);
    lemma_back_m_matched(prog, v, s, at, last, st, f);
    if let Some(e) = super::spec::nl_end(v.s, prog.utf, prog.bsr, pos) {
        super::spec::lemma_nl_end_within(v.s, prog.utf, prog.bsr, pos);
        assert(pos < e <= v.s.len() <= s.len());
        assert(!unit_read(&prog, prog.insts@[c.pc])) by {
            reveal(unit_read);
        }
        assert(s[pos] == v.s[pos]);
        assert(!prog.utf ==> first_unit_ok(&prog, s, prog.insts@[c.pc], pos)) by {
            reveal(super::spec::char_at_spec);
            reveal(first_unit_ok);
        }
        assert(item_move(&prog, s, prog.insts@[c.pc], pos, e));
        lemma_edge_item(&prog, s, c.pc, pos, e);
        lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, e, sg);
        lemma_run_m_matched(prog, v, s, at, last, moved(c, c.pc + 1, e), st, f);
    }
}

/// [`lemma_cond_v_matched`] in the run with marks.
proof fn lemma_cond_m_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    last: int,
    c: Config,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        mark_wt(prog),
        0 <= v.floor,
        window_of(v.s, s),
        v.whole == s,
        0 <= c.pc < prog.insts@.len(),
        !super::spec::accept_at(prog, c.pc),
        cfg_reach_g(&prog, s, at, s.len() as int, c, opens(st)),
        stack_reach_g(&prog, s, at, s.len() as int, st),
    ensures
        match cond_step(prog, v, c, st) {
            GroupNext::Go(nc, nst) => super::spec::vm_run_cm(prog, v, last, nc, nst, f) matches Some((Ended::Match(x), _))
                ==> matched(&prog, s, at, x.1),
            GroupNext::Back(nst) => super::spec::vm_back_cm(prog, v, last, nst, f) matches Some((Ended::Match(x), _))
                ==> matched(&prog, s, at, x.1),
            GroupNext::Stuck => true,
        },
    decreases f, 3nat,
{
    lemma_m_progs(prog);
    let n = s.len() as int;
    let pos = c.pos;
    let sg = opens(st);
    lemma_cm_not_accept(prog, c.pc);
    match prog.insts@[c.pc] {
        Inst::LookStart { look, .. } => {
            if look_c_at(prog, c.pc) {
                let ch = ChoiceC::Mark(c, MarkKind::Look);
                lemma_opens_push(st, ch);
                assert(choice_reach_g(&prog, s, at, n, ch, sg));
                lemma_stack_g_push(&prog, s, at, n, st, ch);
                assert(plain_look(prog.insts@[c.pc]));
                match look.kind {
                    LookKind::Behind { max, .. } => {
                        if c.pos - v.floor >= max as int {
                            let q = c.pos - max as int;
                            assert(edge2(&prog, s, c.pc, pos, sg, c.pc + 1, q, sg.push((c.pc, pos))));
                            lemma_reach2_step(&prog, s, at, c.pc, pos, sg, c.pc + 1, q, sg.push((c.pc, pos)));
                            lemma_run_m_matched(prog, v, s, at, last, moved(c, c.pc + 1, q), st.push(ch), f);
                        } else {
                            let t = cond_target(prog, c.pc, look.negated);
                            lemma_edge_look_exit(&prog, s, c.pc, pos);
                            lemma_reach2_edge(&prog, s, at, c.pc, pos, t, pos, sg);
                            lemma_run_m_matched(prog, v, s, at, last, moved(c, t, pos), st, f);
                        }
                    },
                    _ => {
                        assert(edge2(&prog, s, c.pc, pos, sg, c.pc + 1, pos, sg.push((c.pc, pos))));
                        lemma_reach2_step(&prog, s, at, c.pc, pos, sg, c.pc + 1, pos, sg.push((c.pc, pos)));
                        lemma_run_m_matched(prog, v, s, at, last, moved(c, c.pc + 1, pos), st.push(ch), f);
                    },
                }
            }
        },
        Inst::LookEnd => {
            let i = top_mark(st, true);
            lemma_top_mark(st, true);
            if 0 <= i < st.len() {
                if let ChoiceC::Mark(m, k) = st[i] {
                    if look_c_at(prog, m.pc) && prog.insts@[m.pc]->end as int == c.pc {
                        assert(k is Look);
                        lemma_opens_top(st, i + 1);
                        lemma_opens_at(st, i);
                        lemma_stack_g_prefix(&prog, s, at, n, st, i);
                        let sg0 = opens(st.subrange(0, i));
                        assert(sg == sg0.push((m.pc, m.pos)));
                        let t = cond_target(prog, m.pc, !mark_neg(prog, m, MarkKind::Look));
                        let nc = Config { pc: t, pos: m.pos, start: m.start, ..c };
                        assert(sg.last() == (m.pc, m.pos));
                        assert(sg.drop_last() =~= sg0);
                        assert(look_exit(&prog, m.pc, t));
                        assert(edge2(&prog, s, c.pc, pos, sg, t, m.pos, sg0));
                        lemma_reach2_step(&prog, s, at, c.pc, pos, sg, t, m.pos, sg0);
                        lemma_run_m_matched(prog, v, s, at, last, nc, st.subrange(0, i), f);
                    }
                }
            }
        },
        _ => {},
    }
}

/// [`lemma_group_v_matched`] in the run with marks, outside UTF mode or
/// in it with no lookaround ([`mark_wt`]).
#[verifier::spinoff_prover]
proof fn lemma_group_m_matched<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    s: Seq<U>,
    at: int,
    last: int,
    c: Config,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        mark_wt(prog),
        0 <= v.floor,
        window_of(v.s, s),
        v.whole == s,
        0 <= c.pc < prog.insts@.len(),
        group_inst(prog, c.pc),
        cfg_reach_g(&prog, s, at, s.len() as int, c, opens(st)),
        stack_reach_g(&prog, s, at, s.len() as int, st),
    ensures
        match group_step(prog, v, c, st) {
            GroupNext::Go(nc, nst) => super::spec::vm_run_cm(prog, v, last, nc, nst, f) matches Some((Ended::Match(x), _))
                ==> matched(&prog, s, at, x.1),
            GroupNext::Back(nst) => super::spec::vm_back_cm(prog, v, last, nst, f) matches Some((Ended::Match(x), _))
                ==> matched(&prog, s, at, x.1),
            GroupNext::Stuck => true,
        },
    decreases f, 3nat,
{
    lemma_m_progs(prog);
    let n = s.len() as int;
    let pos = c.pos;
    let sg = opens(st);
    assert(!super::spec::accept_at(prog, c.pc));
    lemma_cm_not_accept(prog, c.pc);
    match prog.insts@[c.pc] {
        Inst::AtomicStart => {
            lemma_edge_ctl(&prog, s, c.pc, pos, c.pc + 1);
            lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, pos, sg);
            let ch = ChoiceC::Mark(c, MarkKind::Atomic);
            lemma_stack_g_push(&prog, s, at, n, st, ch);
            lemma_opens_push(st, ch);
            lemma_run_m_matched(prog, v, s, at, last, moved(c, c.pc + 1, pos), st.push(ch), f);
        },
        Inst::AtomicEnd => {
            let i = top_mark(st, false);
            lemma_top_mark(st, false);
            if 0 <= i && (st[i] matches ChoiceC::Mark(_, k) && k is Atomic) {
                assert forall|j: int| i <= j < st.len() implies passed(#[trigger] st[j], true) by {
                    if j > i {
                        assert(passed(st[j], false));
                    }
                }
                lemma_opens_top(st, i);
                lemma_stack_g_prefix(&prog, s, at, n, st, i);
                lemma_edge_ctl(&prog, s, c.pc, pos, c.pc + 1);
                lemma_reach2_edge(&prog, s, at, c.pc, pos, c.pc + 1, pos, sg);
                lemma_run_m_matched(prog, v, s, at, last, moved(c, c.pc + 1, pos), st.subrange(0, i), f);
            }
        },
        Inst::LookStart { look, end, .. } => {
            if look_g_at(prog, c.pc) {
                let ch = ChoiceC::Mark(c, MarkKind::Look);
                lemma_opens_push(st, ch);
                assert(choice_reach_g(&prog, s, at, n, ch, sg));
                lemma_stack_g_push(&prog, s, at, n, st, ch);
                assert(plain_look(prog.insts@[c.pc]));
                match look.kind {
                    LookKind::Behind { max, .. } => {
                        if c.pos - v.floor >= max as int {
                            let q = c.pos - max as int;
                            assert(edge2(&prog, s, c.pc, pos, sg, c.pc + 1, q, sg.push((c.pc, pos))));
                            lemma_reach2_step(&prog, s, at, c.pc, pos, sg, c.pc + 1, q, sg.push((c.pc, pos)));
                            lemma_run_m_matched(prog, v, s, at, last, moved(c, c.pc + 1, q), st.push(ch), f);
                        } else if look.negated {
                            lemma_edge_look_exit(&prog, s, c.pc, pos);
                            lemma_reach2_edge(&prog, s, at, c.pc, pos, end as int + 1, pos, sg);
                            lemma_run_m_matched(prog, v, s, at, last, moved(c, end as int + 1, pos), st, f);
                        } else {
                            lemma_back_m_matched(prog, v, s, at, last, st, f);
                        }
                    },
                    _ => {
                        assert(edge2(&prog, s, c.pc, pos, sg, c.pc + 1, pos, sg.push((c.pc, pos))));
                        lemma_reach2_step(&prog, s, at, c.pc, pos, sg, c.pc + 1, pos, sg.push((c.pc, pos)));
                        lemma_run_m_matched(prog, v, s, at, last, moved(c, c.pc + 1, pos), st.push(ch), f);
                    },
                }
            }
        },
        Inst::LookEnd => {
            let i = top_mark(st, true);
            lemma_top_mark(st, true);
            if 0 <= i < st.len() {
                if let ChoiceC::Mark(m, k) = st[i] {
                    if look_g_at(prog, m.pc) && prog.insts@[m.pc]->end as int == c.pc {
                        assert(k is Look);
                        lemma_opens_top(st, i + 1);
                        lemma_opens_at(st, i);
                        lemma_stack_g_prefix(&prog, s, at, n, st, i);
                        let sg0 = opens(st.subrange(0, i));
                        assert(sg == sg0.push((m.pc, m.pos)));
                        if mark_neg(prog, m, MarkKind::Look) {
                            lemma_back_m_matched(prog, v, s, at, last, st.subrange(0, i), f);
                        } else {
                            assert(sg.last() == (m.pc, m.pos));
                            assert(sg.drop_last() =~= sg0);
                            assert(look_exit(&prog, m.pc, c.pc + 1));
                            assert(edge2(&prog, s, c.pc, pos, sg, c.pc + 1, m.pos, sg0));
                            lemma_reach2_step(&prog, s, at, c.pc, pos, sg, c.pc + 1, m.pos, sg0);
                            lemma_run_m_matched(prog, v, s, at, last, moved(c, c.pc + 1, m.pos), st.subrange(0, i), f);
                        }
                    }
                }
            }
        },
        _ => {},
    }
}

} // verus!
