//! Backtracking control verbs and `(*MARK)` for the VM (design 4.3,
//! `pcre2pattern` "Backtracking control").
//!
//! [`step`] runs [`Inst::Verb`]; [`backtrack`] handles
//! [`GroupKind::Verb`] frames. `(*FAIL)` is [`Inst::Fail`] and needs
//! nothing here.
//!
//! **Frames.** Every verb except `(*ACCEPT)` pushes a verb frame: `pc` is
//! the verb's instruction, `pos` the subject position, `aux`
//! [`ACTIVE`] or [`INERT`]. Backtracking onto a
//! `(*MARK)`, `ThenBranch` or `ThenGroupEnd` frame does nothing (the trail
//! has already restored the mark). Backtracking onto `(*COMMIT)`,
//! `(*PRUNE)`, `(*SKIP)` or `(*THEN)` finds the verb's *boundary* frame
//! below it, drops every frame above the boundary and lets the normal
//! backtracking loop pop the boundary frame, so its owner decides what a
//! failed body means there. The owner of each dropped atomic, lookaround
//! or recursion frame is still called, so it can restore what it keeps
//! outside the trail (the subject of a scan-substring assertion, a
//! recursion's call record); what it decides is ignored, and any frame it
//! pushes is dropped too. With no boundary the attempt ends with the
//! verb's [`Outcome`]: `Commit`, `Prune` (also for `(*THEN)`) or
//! `Skip { to }`, which the driver (#19) turns into the next start
//! position.
//!
//! **Boundaries.** Scanning down from the verb:
//!
//! - an open recursion is a boundary for every verb: the subroutine call
//!   fails;
//! - an enclosing lookaround is a boundary for `(*THEN)` always, and for
//!   `(*COMMIT)`, `(*PRUNE)` and `(*SKIP)` when it is negative or a
//!   condition (the assertion becomes true, or the condition false); a
//!   standalone positive assertion lets them through;
//! - for `(*THEN)`, the `ThenBranch` frame of the innermost enclosing
//!   alternative (the compiler's [`Verb::ThenBranch`] /
//!   [`Verb::ThenGroupEnd`] markers; a group end seen on the way skips the
//!   branch frame it closes);
//! - atomic groups are never boundaries: a verb inside an unfinished
//!   atomic group acts on the whole pattern, and a finished one has had
//!   its frames cut.
//!
//! **Frame protocol with `assert` (#16) and `recurse` (#17).** Verbs
//! classify the other modules' frames from the instruction at their `pc`:
//!
//! - every `Look` frame has its `LookStart` index as `pc`, and the one
//!   with `aux` [`LOOK_OPEN`] stays on the stack while the body runs; it
//!   encloses a verb whose index lies between the `LookStart` and its
//!   `LookEnd`. Other `Look` frames (`aux` not 0) are the owner's
//!   bookkeeping and are never boundaries;
//! - a `Recurse` frame whose `pc` is a `Recurse` instruction is a call; one
//!   whose `pc` is a `GroupEnd` marks a recursion that has returned and
//!   pairs with the nearest unpaired call below it. A call without a later
//!   return is open.
//!
//! Anything else is `PCRE2_ERROR_INTERNAL`.
//!
//! **`(*ACCEPT)`** ends the innermost enclosing lookaround (through
//! `assert::look_end`, which skips the lookbehind end check) or open
//! recursion (continuing at the called group's
//! `GroupEnd`), whichever is nearer; otherwise it ends the match, with the
//! empty-match and `PCRE2_ENDANCHORED` rules of upstream's `OP_ACCEPT`.
//! Either way the frames pushed inside the lookaround or the recursion are
//! cut, as upstream's `OP_ACCEPT` returns from them (even from a
//! non-atomic assertion), so no `ThenBranch` frame is left unpaired. The
//! compiler closes open capture groups first ([`Verb::Accept`]).
//!
//! **`(*SKIP:NAME)`** looks for the most recent `(*MARK)` frame with the
//! same name (the names of `(*PRUNE:NAME)` and `(*THEN:NAME)` do not
//! count), passing through lookarounds but not an open recursion, and then
//! acts as `(*SKIP)` at the mark's position. A finished iteration of a
//! `*+` or `++` group (of a `{n,}+` group, from the `n`th) has had its
//! mark frames made inert by the unnamed
//! `(*MARK)` the compiler ends it with in such a pattern ([`hide_step`],
//! #2079), as upstream's `OP_KETRPOS` drops the iteration's frames, so
//! the search passes them. If none is found, upstream
//! re-runs the attempt ignoring that `(*SKIP:NAME)` and every earlier one.
//! Here, when no earlier `(*SKIP:NAME)` of the attempt has acted
//! (`MatchState::skip_end` is `SKIP_ACTED`: one found its mark or an
//! open call), those
//! frames become [`INERT`] and backtracking goes on, which reaches the
//! re-run's result without it: the re-run takes the same path up to the
//! failing verb, as every earlier one is still on the stack or was
//! dropped without being backtracked onto. Once one has acted and the
//! attempt went on (its skip confined by a negative assertion, or the
//! call failed), the re-run ignores that one too and can take another
//! path, so the attempt ends with no match, keeping the ignore count, and
//! `exec::exec_attempt` runs it again at the same start (`exec::rerun`,
//! #1949). When the driver will try
//! no other attempt at this start position (`MatchState::no_rerun`:
//! the search is anchored, or `PCRE2_FIRSTLINE` stops at a newline here),
//! upstream never re-runs, so the attempt ends with no match, keeping the
//! no-match mark, and the ignore count carries into the next attempt
//! (#244, #258).
//!
//! Upstream's re-run counts the `(*SKIP:NAME)`s it runs and ignores the
//! first N, N being how many had run when the one with no mark failed.
//! That count (`ignore_skip_arg`) is cleared by every attempt outcome
//! except a forward `(*SKIP)`, so the attempt after one also ignores its
//! first N `(*SKIP:NAME)`s (#88). Here `MatchState::skip_count` counts
//! them per attempt and `MatchState::skip_ignore` is N: a failing `(*SKIP:NAME)` sets it, an ignored one pushes no frame
//! (as upstream sets no backtracking point), and [`attempt_end`] clears it
//! unless the attempt ended with a forward `(*SKIP)`. The driver clears it
//! once per match call.
//!
//! **Marks.** `(*MARK:N)`, `(*COMMIT:N)`, `(*PRUNE:N)`, `(*THEN:N)` and
//! `(*ACCEPT:N)` set the current mark (trailed, so a match reports the
//! last mark on the matching path) and the sticky
//! [`MatchState::nomatch_mark`](super::stack::MatchState::nomatch_mark),
//! which a no-match reports. `(*SKIP:NAME)` sets no mark, as upstream.

// Verus does not support `while let` or let chains, so the verified code
// here writes them as `loop` with `let`-`else` and as nested `if`s.
#![allow(clippy::while_let_loop, clippy::collapsible_if)]

use cg_pcre2_syntax::codes;

use super::assert as groups;
#[cfg(verus_keep_ghost)]
use super::exec::PartialMode;
#[cfg(verus_keep_ghost)]
use super::exec::limit_code;
use super::exec::{Backtrack, CodeUnit, Machine, Outcome, Step};
#[cfg(verus_keep_ghost)]
use super::exec::{back_counted, outcome_ended, snaps_of};
#[cfg(verus_keep_ghost)]
use super::exec::{charged, uncharged};
use super::prog::{Inst, Look, Program, Verb};
use super::recurse;
#[cfg(verus_keep_ghost)]
use super::spec::{ChoiceC, mark_name, mark_set, verb_kind_m};
#[cfg(verus_keep_ghost)]
use super::spec::{
    Config, VerbKind, look_encl, look_g_at, look_gc_at, marks_sorted, moved, recurse_inst,
    snap_mark, snaps, verb_boundary, verb_boundary_in, verb_end, verb_kind,
};
#[cfg(verus_keep_ghost)]
use super::spec::{
    Ended, SkipFound, c_len, lemma_c_len, mark_only, names_match, skip_named, skip_search, snap,
};
#[cfg(verus_keep_ghost)]
use super::spec::{accept_at, accept_ret, accept_to as accept_to_c, empty_barred, end_from};
#[cfg(verus_keep_ghost)]
use super::stack::Undo;
use super::stack::layouts;
#[cfg(verus_keep_ghost)]
use super::stack::lemma_mul_add;
use super::stack::{Frame, GroupKind, MatchState};
use super::stack::{SKIP_ACTED, SKIP_UNFOUND};
#[cfg(verus_keep_ghost)]
use super::witness::{
    alpha, bodies_closed, body_end, is_accept, lemma_alpha_frame, lemma_frames_covered,
    lemma_group_outside, lemma_log_alike, lemma_log_pop_frame, lemma_pop_wt, lemma_reach2_nested,
    lemma_verbs_wt, lemma_wt_closed, mark, open_look, opener, plain_look, reach2, wt_prog,
};
use vstd::prelude::*;

verus! {

const INTERNAL: i32 = codes::ERROR_INTERNAL;

/// `aux` of a frame pushed by its verb instruction.
pub(crate) const ACTIVE: usize = 0;
/// `aux` of a `(*SKIP:NAME)` frame that is ignored (no mark was found for
/// a later `(*SKIP:NAME)`), or of a `(*MARK)` frame that a
/// `(*SKIP:NAME)` no longer sees (its possessive group repeat's iteration
/// ended, [`hide_step`], #2079).
pub(crate) const INERT: usize = 1;

/// `aux` of the `Look` frame that `assert` keeps while an assertion's body
/// runs.
pub(crate) const LOOK_OPEN: usize = 0;

/// What a verb frame is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Role {
    Mark(u32),
    Commit,
    Prune,
    Skip,
    SkipName(u32),
    Then,
    Branch,
    GroupEnd,
    Inert,
}

/// What backtracking onto a verb does until it reaches a boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
enum Mode {
    Commit,
    Prune,
    /// `(*SKIP)`: the next attempt starts here.
    Skip(usize),
    Then,
}

impl Mode {
    fn outcome(self) -> (r: Outcome)
        ensures
            !(r is Match),
            r == mode_out(self),
    {
        match self {
            Mode::Commit => Outcome::Commit,
            Mode::Prune | Mode::Then => Outcome::Prune,
            Mode::Skip(to) => Outcome::Skip { to },
        }
    }
}

/// What a `Recurse` frame is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RecurseFrame {
    Call,
    Return,
}

/// What an unnamed verb does from `a` (VS-verbs), as `spec::vm_run_cv`'s
/// step says: it pushes its frame, which marks the trail, and goes on at
/// the same place with the same state.
#[verifier::opaque]
pub(crate) open spec fn verb_pushed<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>) -> bool {
    r is Ok ==> {
        &&& r == Ok::<Step, i32>(Step::Next)
        &&& a.pc <= u32::MAX
        &&& groups::group_kept(a, b)
        &&& b.config() == a.config()
        &&& b.state.trail@ == a.state.trail@
        &&& b.state.stack@ == a.state.stack@.push(
            Frame::Group { kind: GroupKind::Verb, pc: a.pc as u32, pos: a.pos, trail: a.state.trail@.len() as usize, aux: ACTIVE },
        )
        &&& b.same_ext(a)
    }
}

/// What a mark-setting verb does from `a` (VS-mark-b, part 2), as
/// `spec::vm_run_cm`'s step says: `set_mark` writes both marks, the
/// current one trailed, so the config's mark is `spec::mark_set`'s, then
/// `push` pushes the verb's frame over the trail as it stands, at the same
/// place; its choice point is the config with the mark set.
#[verifier::opaque]
pub(crate) open spec fn mark_pushed<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>) -> bool {
    r is Ok ==> {
        &&& r == Ok::<Step, i32>(Step::Next)
        &&& a.pc <= u32::MAX
        &&& groups::group_kept(a, b)
        &&& mark_name(*a.prog, a.pc as int) matches Some(n) && b.state.mark == Some(n) && b.state.nomatch_mark == Some(n)
        &&& b.config() == mark_set(*a.prog, a.config())
        &&& b.state.stack@.len() > 0
        &&& b.state.stack@.drop_last() == a.state.stack@
        &&& b.state.stack@.last() == Frame::Group {
            kind: GroupKind::Verb,
            pc: a.pc as u32,
            pos: a.pos,
            trail: b.state.trail@.len() as usize,
            aux: ACTIVE,
        }
        &&& marks_sorted(a.state.stack@, a.state.trail@.len() as int) ==> marks_sorted(
            b.state.stack@,
            b.state.trail@.len() as int,
        ) && snaps_of(b) == snaps_of(a).push(ChoiceC::Verb(mark_set(*a.prog, a.config())))
        &&& b.same_ext(a)
    }
}

/// `set_mark` from `a` to `mid`, then `push` from `mid` to `b` with `r`,
/// is [`mark_pushed`] (VS-mark-b, part 2).
proof fn lemma_mark_pushed<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    mid: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    r: Result<Step, i32>,
    n: u32,
)
    requires
        mark_name(*a.prog, a.pc as int) == Some(n),
        mid.pos == a.pos && mid.pc == a.pc,
        mid.state.mark == Some(n) && mid.state.nomatch_mark == Some(n),
        mid.config() == (Config { mark: n as int + 1, ..a.config() }),
        mid.wrote(a),
        mid.same_ext(a),
        groups::group_kept(a, mid),
        verb_pushed(mid, b, r),
        r is Ok ==> b.state.mark == mid.state.mark && b.state.nomatch_mark == mid.state.nomatch_mark,
    ensures
        mark_pushed(a, b, r),
{
    reveal(mark_pushed);
    reveal(verb_pushed);
    reveal(super::spec::verb_pc);
    if r is Ok {
        let c = mark_set(*a.prog, a.config());
        assert(c == mid.config());
        vstd::std_specs::vec::axiom_spec_len(&mid.state.trail);
        super::exec::lemma_wrote_snaps(a, mid);
        reveal(Machine::snaps_kept);
        reveal(Machine::wrote);
        let f = Frame::Group {
            kind: GroupKind::Verb,
            pc: mid.pc as u32,
            pos: mid.pos,
            trail: mid.state.trail@.len() as usize,
            aux: ACTIVE,
        };
        assert(b.state.stack@ == mid.state.stack@.push(f));
        assert(b.state.stack@.drop_last() =~= a.state.stack@);
        if marks_sorted(a.state.stack@, a.state.trail@.len() as int) {
            super::spec::lemma_snaps_push(mid.state.stack@, mid.state.trail@, c, f);
            assert(moved(c, (mid.pc as u32) as int, mid.pos as int) == c);
        }
    }
}

/// A mark-setting `(*MARK:NAME)`, or a named `(*COMMIT)`, `(*PRUNE)` or
/// `(*THEN)`, named `n` (VS-mark-b): sets both marks (`set_mark`) and
/// pushes the verb's frame, as [`step`] states it. In a prover of its
/// own (part 2c), so that `step`'s does not weigh the marks' frames.
#[verifier::spinoff_prover]
fn mark_step<U: CodeUnit>(m: &mut Machine<'_, '_, U>, Ghost(inst): Ghost<Inst>, n: u32) -> (r: Result<Step, i32>)
    requires
        old(m).window(),
        old(m).step_ready(inst),
        inst matches Inst::Verb { name: Some(x), .. } && x == n,
        mark_name(*old(m).prog, old(m).pc as int) == Some(n),
    ensures
        // VS-mark-b, part 2g: a trailed write and a push, a step's worth.
        final(m).charged(old(m), r),
        r is Ok ==> inst is Verb,
        // VS-mark-b (part 2c): a verb that sets the last mark steps as
        // `Machine::step_rr` allows, any other as `Machine::step_from` does.
        r is Ok && super::spec::sets_mark(*old(m).prog, old(m).pc as int) ==> final(m).step_rr(old(m)),
        r is Ok && !super::spec::sets_mark(*old(m).prog, old(m).pc as int) ==> final(m).step_from(old(m)),
        r matches Ok(s) ==> final(m).step_wt(old(m), inst, s),
        // VS-verbs: an unnamed verb pushes its frame, a push's worth.
        (old(m).pc as int) < old(m).prog.insts@.len() && old(m).prog.insts@[old(m).pc as int] == inst && verb_kind(
            *old(m).prog,
            old(m).pc as int,
        ) is Some ==> verb_pushed(old(m), final(m), r) && final(m).push_charged(old(m), r),
        // VS-mark-b (part 2): a mark-setting verb sets both marks, the
        // current one trailed, and pushes its frame.
        (old(m).pc as int) < old(m).prog.insts@.len() && old(m).prog.insts@[old(m).pc as int] == inst && mark_name(
            *old(m).prog,
            old(m).pc as int,
        ) is Some ==> (r is Ok ==> mark_pushed(old(m), final(m), r)) && final(m).charged(old(m), r),
        // VS-accept-b: an unnamed `(*ACCEPT)` over the frames of groups the
        // state model runs (VS-accept-c: with recursion too).
        (old(m).pc as int) < old(m).prog.insts@.len() && old(m).prog.insts@[old(m).pc as int] == inst && accept_at(
            *old(m).prog,
            old(m).pc as int,
        ) && groups::frames_g(*old(m).prog, old(m).stack_seq()) ==> accept_stepped(
            old(m),
            final(m),
            r,
        ) && final(m).charged(old(m), r),
{
    proof {
        reveal(super::spec::sets_mark);
        reveal(accept_stepped);
        reveal(super::witness::frame_wt);
        reveal(super::witness::edge);
        reveal(super::witness::stack_wt);
        reveal(Machine::step_wt);
        reveal(Machine::step_wt);
    }
    let ghost m0 = *m;
    set_mark(m, n)?;
    let ghost m1 = *m;
    let r = push(m);
    proof {
        lemma_mark_pushed(&m0, &m1, m, r, n);
        if r is Ok {
            super::exec::lemma_mark_step_rr(&m0, &m1, m);
        }
    }
    r
}

/// Runs a verb instruction.
#[verifier::spinoff_prover]
pub(crate) fn step<U: CodeUnit>(m: &mut Machine<'_, '_, U>, inst: Inst) -> (r: Result<Step, i32>)
    requires
        old(m).window(),
        old(m).step_ready(inst),
    ensures
        r is Ok ==> inst is Verb,
        // VS-skipname: a `(*SKIP:NAME)`, with no ignore count carried in,
        // pushes its frame as an unnamed verb does, as `spec::vm_run_cm`
        // pushes its choice point (`spec::lemma_run_cm_skip`). Part 2:
        // so does one past the ignored ones (an ignore count no more than
        // the attempt's count, as a not-found search in this attempt
        // leaves it).
        (old(m).pc as int) < old(m).prog.insts@.len() && old(m).prog.insts@[old(m).pc as int] == inst && skip_named(
            *old(m).prog,
            old(m).pc as int,
        ) is Some && old(m).state.skip_ignore <= old(m).state.skip_count ==> (r is Ok ==> verb_pushed(old(m), final(m), r)
            && final(m).push_charged(old(m), r)),
        // VS-mark-b (part 2c): a verb that sets the last mark steps as
        // `Machine::step_rr` allows, any other as `Machine::step_from` does.
        r is Ok && super::spec::sets_mark(*old(m).prog, old(m).pc as int) ==> final(m).step_rr(old(m)),
        r is Ok && !super::spec::sets_mark(*old(m).prog, old(m).pc as int) ==> final(m).step_from(old(m)),
        r matches Ok(s) ==> final(m).step_wt(old(m), inst, s),
        // VS-verbs: an unnamed verb pushes its frame, a push's worth.
        (old(m).pc as int) < old(m).prog.insts@.len() && old(m).prog.insts@[old(m).pc as int] == inst && verb_kind(
            *old(m).prog,
            old(m).pc as int,
        ) is Some ==> verb_pushed(old(m), final(m), r) && final(m).push_charged(old(m), r),
        // VS-mark-b (part 2): a mark-setting verb sets both marks, the
        // current one trailed, and pushes its frame.
        (old(m).pc as int) < old(m).prog.insts@.len() && old(m).prog.insts@[old(m).pc as int] == inst && mark_name(
            *old(m).prog,
            old(m).pc as int,
        ) is Some ==> (r is Ok ==> mark_pushed(old(m), final(m), r)) && final(m).charged(old(m), r),
        // VS-accept-b: an unnamed `(*ACCEPT)` over the frames of groups the
        // state model runs (VS-accept-c: with recursion too), in a program
        // the witness invariant covers or with no non-atomic lookaround
        // (VS-napl-acc).
        (old(m).pc as int) < old(m).prog.insts@.len() && old(m).prog.insts@[old(m).pc as int] == inst && accept_at(
            *old(m).prog,
            old(m).pc as int,
        ) && groups::frames_g(*old(m).prog, old(m).stack_seq()) && (old(m).covered() || !super::spec_scs::nc_prog(
            *old(m).prog,
        )) ==> final(m).charged(old(m), r) && (super::exec::rec_ok_acc(old(m)) ==> accept_stepped(old(m), final(m), r)),
{
    proof {
        reveal(super::spec::sets_mark);
        reveal(accept_stepped);
        reveal(super::witness::frame_wt);
        reveal(super::witness::edge);
        reveal(super::witness::stack_wt);
        reveal(Machine::step_wt);
        reveal(Machine::step_wt);
    }
    // (`let Inst::Verb { verb, name } = inst else`.)
    let (verb, name) = match inst {
        Inst::Verb { verb, name } => (verb, name),
        _ => return Err(INTERNAL),
    };
    match verb {
        Verb::Accept => {
            let ghost m0 = *m;
            if let Some(n) = name {
                set_mark(m, n)?;
            }
            let ghost m1 = *m;
            proof {
                // VS-napl-acc: in a `napl_prog` program an unnamed
                // `(*ACCEPT)` is in a lone non-atomic body (`acc_n_at`).
                if accept_at(*m.prog, m.pc as int) {
                    super::spec_napl::lemma_napl_not_at(*m.prog, m.pc as int);
                    super::spec_scs::lemma_scs_not_at(*m.prog, m.pc as int);
                }
            }
            let r = accept(m);
            proof {
                // VS-mark-b (part 2c): a named `(*ACCEPT)` sets the last mark.
                if name is Some && r is Ok {
                    super::exec::lemma_mark_step_rr(&m0, &m1, m);
                }
            }
            r
        },
        Verb::Mark => match name {
            Some(n) => mark_step(m, Ghost(inst), n),
            // The end of a possessive group repeat's iteration (#2079).
            None => hide_step(m),
        },
        Verb::Commit | Verb::Prune | Verb::Then => {
            if let Some(n) = name {
                return mark_step(m, Ghost(inst), n);
            }
            push(m)
        },
        // (Arms `Skip if name.is_some()` and `Skip | ThenBranch |
        // ThenGroupEnd`.)
        Verb::Skip => {
            let ghost m0 = *m;
            if name.is_some() {
                let count = m.state.skip_count.checked_add(1).ok_or(INTERNAL)?;
                m.state.skip_count = count;
                if count <= m.state.skip_ignore {
                    // Ignored, after an earlier failure: no backtracking point.
                    return Ok(Step::Next);
                }
            }
            let ghost m1 = *m;
            let r = push(m);
            proof {
                // VS-skipname: counting the verb changes nothing a push's
                // frame condition reads.
                assert(m1.config() == m0.config());
                assert(m1.core_need() == m0.core_need());
                assert(m1.state.stack@ == m0.state.stack@ && m1.state.trail@ == m0.state.trail@);
                reveal(verb_pushed);
                assert(verb_pushed(&m0, m, r));
            }
            r
        },
        Verb::ThenBranch | Verb::ThenGroupEnd => push(m),
    }
}

/// Ends an attempt that started at `at`: upstream keeps the
/// `(*SKIP:NAME)` ignore count into the next attempt only after a forward
/// `(*SKIP)`.
pub(crate) fn attempt_end(state: &mut MatchState, at: usize, outcome: &Result<Outcome, i32>)
    ensures
        final(state).skip_ignore == if old(state).skip_end != SKIP_UNFOUND && !(*outcome matches Ok(Outcome::Skip { to })
            && to > at) {
            0
        } else {
            old(state).skip_ignore
        },
        final(state).stack == old(state).stack,
        final(state).skip_count == old(state).skip_count,
        final(state).skip_end == old(state).skip_end,
        final(state).slots@ == old(state).slots@,
        final(state).runs == old(state).runs,
        // #1720: the Regional_Indicator cache kept, for the next attempt.
        final(state).ri_run == old(state).ri_run,
        // VS-mark-b, part 2h: the marks kept, for the attempt's answer
        // and the search's next attempt.
        final(state).mark == old(state).mark,
        final(state).nomatch_mark == old(state).nomatch_mark,
{
    if state.skip_end != SKIP_UNFOUND && !matches!(*outcome, Ok(Outcome::Skip { to }) if to > at) {
        state.skip_ignore = 0;
    }
}

/// The frames of `s` that the state model's verbs scan and drop
/// (VS-verbs): every frame one the state model snapshots
/// (`spec::snap_mark`), every group's frame an atomic group's, the open
/// frame of a lookaround the state model runs as a group
/// (`spec::look_g_at`) or (VS-look-cond) an assertion condition's
/// (`spec::look_c_at`), or the frame of an unnamed verb
/// (`spec::verb_kind`), as `assert::frames_g` names them, or
/// (VS-recurse-b) a recursion's frame at a recursion's instruction
/// (`spec::recurse_inst`), or (BT-napl-verb) a non-atomic lookaround's
/// frame, open or closed (`spec_napl::napl_frame`), or (VS-skipname,
/// part 2) a `(*SKIP:NAME)`'s frame, active or inert ([`verb_frame_ok`]).
pub(crate) open spec fn verb_frames<U>(prog: Program<U>, s: Seq<Frame>) -> bool {
    forall|i: int|
        0 <= i < s.len() ==> #[trigger] snap_mark(s[i]) is Some && (s[i] matches Frame::Group { kind, pc, aux, .. } ==> (kind
            == GroupKind::Atomic && (pc as int) < prog.insts@.len() && prog.insts@[pc as int] is AtomicStart) || (kind
            == GroupKind::Look && ((aux == LOOK_OPEN && look_gc_at(prog, pc as int)) || super::spec_napl::napl_frame(
            prog,
            pc as int,
            aux,
        ) || super::spec_scs::scs_vframe(prog, pc as int, aux))) || (kind == GroupKind::Verb && verb_frame_ok(prog, pc as int, aux)) || (kind
            == GroupKind::Recurse && (pc as int) < prog.insts@.len()
            && recurse_inst(prog.insts@[pc as int])))
}

/// A verb's frame with instruction `pc` and `aux` is one the state
/// model's verbs scan: an active frame of a verb the run with marks takes
/// ([`verb_kind_m`]), or (VS-skipname, part 2) a `(*SKIP:NAME)`'s
/// ([`skip_named`]), active or inert.
pub(crate) open spec fn verb_frame_ok<U>(prog: Program<U>, pc: int, aux: usize) -> bool {
    (aux == ACTIVE && verb_kind_m(prog, pc) is Some) || ((aux == ACTIVE || aux == INERT) && skip_named(prog, pc) is Some)
}

/// The recursion frame at `pc` is a call's: its instruction is the
/// `Recurse` (`recurse_frame`'s `Call`).
pub(crate) open spec fn call_pc<U>(prog: Program<U>, pc: u32) -> bool {
    (pc as int) < prog.insts@.len() && prog.insts@[pc as int] is Recurse
}

/// The boundary `boundary` finds scanning down the frames `s` (VS-verbs),
/// as [`verb_boundary`] finds it over their snapshots
/// ([`lemma_frame_boundary`]): the topmost open look frame whose
/// lookaround encloses `pc` and stops the verb (any for `(*THEN)`, else a
/// negative one or a condition), or for `(*THEN)` the topmost `ThenBranch`
/// frame no `ThenGroupEnd` frame above it closes, `ends` counting those
/// not yet paired; or (VS-recurse-b) the topmost call frame no return
/// frame above it pairs with, below a return frame the scan going on
/// inside the recursion it closed ([`frame_boundary_in`]). -1 when there
/// is none.
pub(crate) open spec fn frame_boundary<U>(prog: Program<U>, s: Seq<Frame>, then: bool, pc: int, ends: nat) -> int
    decreases s.len(), 1nat,
{
    if s.len() == 0 {
        -1
    } else {
        let d = s.drop_last();
        match s.last() {
            Frame::Group { kind: GroupKind::Look, pc: lp, aux, .. } => if aux == LOOK_OPEN && look_stops(
                prog,
                lp as int,
                then,
            ) && look_encl(prog, lp as int, pc) {
                s.len() - 1
            } else {
                frame_boundary(prog, d, then, pc, ends)
            },
            Frame::Group { kind: GroupKind::Verb, pc: vp, .. } => if then {
                match verb_kind(prog, vp as int) {
                    Some(VerbKind::GroupEnd) => frame_boundary(prog, d, then, pc, ends + 1),
                    Some(VerbKind::Branch) => if ends > 0 {
                        frame_boundary(prog, d, then, pc, (ends - 1) as nat)
                    } else {
                        s.len() - 1
                    },
                    _ => frame_boundary(prog, d, then, pc, ends),
                }
            } else {
                frame_boundary(prog, d, then, pc, ends)
            },
            Frame::Group { kind: GroupKind::Recurse, pc: rp, .. } => if call_pc(prog, rp) {
                s.len() - 1
            } else {
                frame_boundary_in(prog, d, then, pc, ends, 1)
            },
            _ => frame_boundary(prog, d, then, pc, ends),
        }
    }
}

/// [`frame_boundary`]'s scan inside `rets` recursions that have returned
/// (VS-recurse-b), as `boundary` scans while its `returns` is not 0: a
/// look frame is passed over, a return frame opens one more, and the
/// call frame that pairs with the outermost one ends them; the verb
/// frames count as they do outside.
pub(crate) open spec fn frame_boundary_in<U>(prog: Program<U>, s: Seq<Frame>, then: bool, pc: int, ends: nat, rets: nat) -> int
    decreases s.len(), 0nat,
{
    if s.len() == 0 {
        -1
    } else {
        let d = s.drop_last();
        match s.last() {
            Frame::Group { kind: GroupKind::Verb, pc: vp, .. } => if then {
                match verb_kind(prog, vp as int) {
                    Some(VerbKind::GroupEnd) => frame_boundary_in(prog, d, then, pc, ends + 1, rets),
                    Some(VerbKind::Branch) => if ends > 0 {
                        frame_boundary_in(prog, d, then, pc, (ends - 1) as nat, rets)
                    } else {
                        s.len() - 1
                    },
                    _ => frame_boundary_in(prog, d, then, pc, ends, rets),
                }
            } else {
                frame_boundary_in(prog, d, then, pc, ends, rets)
            },
            Frame::Group { kind: GroupKind::Recurse, pc: rp, .. } => if !call_pc(prog, rp) {
                frame_boundary_in(prog, d, then, pc, ends, rets + 1)
            } else if rets <= 1 {
                frame_boundary(prog, d, then, pc, ends)
            } else {
                frame_boundary_in(prog, d, then, pc, ends, (rets - 1) as nat)
            },
            _ => frame_boundary_in(prog, d, then, pc, ends, rets),
        }
    }
}

/// The frames below the top of `s` are [`verb_frames`]'s too.
pub(crate) proof fn lemma_verb_frames_drop<U>(prog: Program<U>, s: Seq<Frame>)
    requires
        verb_frames(prog, s),
        s.len() > 0,
    ensures
        verb_frames(prog, s.drop_last()),
{
    let d = s.drop_last();
    assert forall|i: int| 0 <= i < d.len() implies #[trigger] snap_mark(d[i]) is Some && (d[i] matches Frame::Group {
        kind,
        pc,
        aux,
        ..
    } ==> (kind == GroupKind::Atomic && (pc as int) < prog.insts@.len() && prog.insts@[pc as int] is AtomicStart) || (kind
        == GroupKind::Look && ((aux == LOOK_OPEN && look_gc_at(prog, pc as int)) || super::spec_napl::napl_frame(
        prog,
        pc as int,
        aux,
    ) || super::spec_scs::scs_vframe(prog, pc as int, aux))) || (kind == GroupKind::Verb && verb_frame_ok(prog, pc as int, aux)) || (kind
        == GroupKind::Recurse && (pc as int) < prog.insts@.len() && recurse_inst(
        prog.insts@[pc as int],
    ))) by {
        assert(d[i] == s[i]);
    }
}

/// The lookaround at `lp` stops a verb backtracked onto, as `boundary`
/// tests: always for `(*THEN)`, else when it is negative or a condition.
pub(crate) open spec fn look_stops<U>(prog: Program<U>, lp: int, then: bool) -> bool {
    &&& 0 <= lp < prog.insts@.len()
    &&& prog.insts@[lp] matches Inst::LookStart { look, cond_no, .. }
    &&& (then || look.negated || cond_no is Some)
}

/// Over the frames the state model's verbs scan ([`verb_frames`]),
/// [`frame_boundary`] is the state model's [`verb_boundary`] of their
/// snapshots, whatever the trail and the state.
pub(crate) proof fn lemma_frame_boundary<U>(
    prog: Program<U>,
    s: Seq<Frame>,
    tr: Seq<super::stack::Undo>,
    c: Config,
    then: bool,
    pc: int,
    ends: nat,
)
    requires
        verb_frames(prog, s),
    ensures
        frame_boundary(prog, s, then, pc, ends) == verb_boundary(prog, snaps(s, tr, c), then, pc, ends),
    decreases s.len(), 1nat,
{
    reveal(super::spec::verb_pc);
    if s.len() > 0 {
        let d = s.drop_last();
        let n = s.len() - 1;
        assert(s.last() == s[n]);
        lemma_verb_frames_drop(prog, s);
        let sn = snaps(s, tr, c);
        assert(snaps(d, tr, c) =~= sn.drop_last());
        assert(sn.last() == sn[n]);
        assert(snap_mark(s[n]) is Some);
        lemma_frame_boundary(prog, d, tr, c, then, pc, ends);
        lemma_frame_boundary(prog, d, tr, c, then, pc, ends + 1);
        if ends > 0 {
            lemma_frame_boundary(prog, d, tr, c, then, pc, (ends - 1) as nat);
        }
        lemma_frame_boundary_in(prog, d, tr, c, then, pc, ends, 1);
    }
}

/// [`lemma_frame_boundary`] inside `rets` returned recursions:
/// [`frame_boundary_in`] is [`spec::verb_boundary_in`] of the snapshots.
pub(crate) proof fn lemma_frame_boundary_in<U>(
    prog: Program<U>,
    s: Seq<Frame>,
    tr: Seq<super::stack::Undo>,
    c: Config,
    then: bool,
    pc: int,
    ends: nat,
    rets: nat,
)
    requires
        verb_frames(prog, s),
    ensures
        frame_boundary_in(prog, s, then, pc, ends, rets) == verb_boundary_in(prog, snaps(s, tr, c), then, pc, ends, rets),
    decreases s.len(), 0nat,
{
    reveal(super::spec::verb_pc);
    if s.len() > 0 {
        let d = s.drop_last();
        let n = s.len() - 1;
        assert(s.last() == s[n]);
        lemma_verb_frames_drop(prog, s);
        let sn = snaps(s, tr, c);
        assert(snaps(d, tr, c) =~= sn.drop_last());
        assert(sn.last() == sn[n]);
        assert(snap_mark(s[n]) is Some);
        lemma_frame_boundary_in(prog, d, tr, c, then, pc, ends, rets);
        lemma_frame_boundary_in(prog, d, tr, c, then, pc, ends + 1, rets);
        lemma_frame_boundary_in(prog, d, tr, c, then, pc, ends, rets + 1);
        if ends > 0 {
            lemma_frame_boundary_in(prog, d, tr, c, then, pc, (ends - 1) as nat, rets);
        }
        if rets > 1 {
            lemma_frame_boundary_in(prog, d, tr, c, then, pc, ends, (rets - 1) as nat);
        }
        lemma_frame_boundary(prog, d, tr, c, then, pc, ends);
    }
}

/// What [`backtrack`]'s cut leaves of `a` in `b` (VS-verbs): the frames
/// below `keep`, with their snapshots as they were (the trail undone to
/// the lowest frame dropped), in order, and no limit spent.
pub(crate) open spec fn unwound<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, keep: int) -> bool {
    &&& 0 <= keep <= a.stack_view().len()
    &&& b.stack_view() == a.stack_view().subrange(0, keep)
    &&& snaps_of(b) == snaps_of(a).subrange(0, keep)
    &&& marks_sorted(b.stack_view(), b.trail_view().len() as int)
    &&& b.prog == a.prog && b.input == a.input && b.whole == a.whole && b.floor == a.floor && b.true_end_extra
        == a.true_end_extra && b.in_scs == a.in_scs
    &&& back_counted(a, b, 0)
}

/// What [`backtrack`] does onto the frame `frame` of an unnamed verb
/// (VS-verbs), from `a`, the frame popped and the trail undone to its
/// mark, to `b`, as `spec::vm_back_cv` does onto its choice point: a
/// `(*THEN)` marker's goes on backtracking as it is; a cutting verb with
/// a boundary ([`verb_boundary`] of `a`'s snapshots) cuts the stack to it
/// and goes on backtracking onto it; with none, the attempt ends with the
/// verb's outcome (`spec::verb_end`). Over frames the state model's verbs
/// scan ([`verb_frames`]), with their marks in order.
pub(crate) open spec fn verb_backed<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    r: Result<Backtrack, i32>,
    frame: Frame,
) -> bool {
    match frame {
        Frame::Group { kind: GroupKind::Verb, pc, pos, aux, .. } => aux == ACTIVE && verb_kind(*a.prog, pc as int) is Some
            ==> {
            let k = verb_kind(*a.prog, pc as int)->0;
            let i = verb_boundary(*a.prog, snaps_of(a), k is Then, pc as int, 0);
            &&& (k is Branch || k is GroupEnd) ==> (r is Ok ==> r == Ok::<Backtrack, i32>(Backtrack::Continue) && *b == *a)
            &&& !(k is Branch || k is GroupEnd) && i < 0 ==> (r is Ok ==> (r matches Ok(Backtrack::Done(o))
                && outcome_ended(o) == verb_end(k, moved(a.config(), pc as int, pos as int))))
            &&& !(k is Branch || k is GroupEnd) && i >= 0 ==> (r is Ok ==> r == Ok::<Backtrack, i32>(Backtrack::Continue)
                && unwound(a, b, i + 1))
        },
        _ => true,
    }
}

/// [`verb_backed`] over the run with marks' kinds (VS-mark-b, part 2),
/// as `spec::vm_back_cm` does onto a verb's choice point: a `(*MARK)`'s
/// frame goes on backtracking as it is, as a `(*THEN)` marker's does, and
/// a named `(*COMMIT)`, `(*PRUNE)` or `(*THEN)` acts as the unnamed one.
pub(crate) open spec fn verb_backed_m<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    r: Result<Backtrack, i32>,
    frame: Frame,
) -> bool {
    match frame {
        Frame::Group { kind: GroupKind::Verb, pc, pos, aux, .. } => aux == ACTIVE && verb_kind_m(*a.prog, pc as int) is Some
            ==> {
            let k = verb_kind_m(*a.prog, pc as int)->0;
            let i = verb_boundary(*a.prog, snaps_of(a), k is Then, pc as int, 0);
            &&& (k is Branch || k is GroupEnd || k is Mark) ==> (r is Ok ==> r == Ok::<Backtrack, i32>(Backtrack::Continue)
                && *b == *a)
            &&& !(k is Branch || k is GroupEnd || k is Mark) && i < 0 ==> (r is Ok ==> (r matches Ok(Backtrack::Done(o))
                && outcome_ended(o) == verb_end(k, moved(a.config(), pc as int, pos as int))))
            &&& !(k is Branch || k is GroupEnd || k is Mark) && i >= 0 ==> (r is Ok ==> r == Ok::<Backtrack, i32>(
                Backtrack::Continue,
            ) && unwound(a, b, i + 1))
        },
        _ => true,
    }
}

/// What [`backtrack`] does onto the active frame `frame` of a
/// `(*SKIP:NAME)` (VS-skipname): [`skip_backed`] for its name.
pub(crate) open spec fn verb_skip_backed<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    r: Result<Backtrack, i32>,
    frame: Frame,
) -> bool {
    match frame {
        Frame::Group { kind: GroupKind::Verb, pc, aux, .. } => aux == ACTIVE && skip_named(*a.prog, pc as int) is Some
            ==> skip_backed(a, b, r, skip_named(*a.prog, pc as int)->0),
        _ => true,
    }
}

/// The frame `f` as [`make_inert`] leaves it (VS-skipname, part 2): an
/// active `(*SKIP:NAME)`'s frame made inert, any other frame as it is.
pub(crate) open spec fn inert_of<U>(prog: Program<U>, f: Frame) -> Frame {
    match f {
        Frame::Group { kind: GroupKind::Verb, pc, pos, trail, aux } => if aux == ACTIVE && skip_named(prog, pc as int) is Some {
            Frame::Group { kind: GroupKind::Verb, pc, pos, trail, aux: INERT }
        } else {
            f
        },
        _ => f,
    }
}

/// What [`skip_name`] does when its search finds nothing (VS-skipname,
/// part 2), from `a`, the `(*SKIP:NAME)`'s frame popped and the trail
/// undone to its mark, to `b`: this verb and every earlier one are
/// ignored from now on (`skip_ignore` takes the attempt's count); where
/// the driver will not re-run the attempt (`no_rerun`, #244, #258), or an
/// earlier `(*SKIP:NAME)` of the attempt acted (`skip_end` is
/// `SKIP_ACTED`, #1949), it ends with no match, the stack as it was, and
/// `skip_end` set to `SKIP_UNFOUND`, so the count carries into the next
/// attempt or the re-run; else `skip_end` is cleared, every
/// `(*SKIP:NAME)` frame on the stack is made inert ([`inert_of`]) and
/// backtracking goes on, the trail, the state and the position as they
/// were. Over the frames
/// the state model's verbs scan, `frame_skip` is `spec::skip_search` of
/// their snapshots ([`lemma_frame_skip`]): the not-found arm of
/// `spec::skip_next`.
pub(crate) open spec fn skip_unfound<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    r: Result<Backtrack, i32>,
    name: u32,
) -> bool {
    frame_skip(*a.prog, a.stack_view(), name) is NotFound ==> (r is Ok ==> {
        &&& b.state.skip_ignore == a.state.skip_count
        &&& b.state.skip_count == a.state.skip_count
        &&& b.state.no_rerun == a.state.no_rerun
        &&& b.trail_view() == a.trail_view()
        &&& b.config() == a.config()
        &&& b.stack_view().len() == a.stack_view().len()
        &&& if a.state.no_rerun || a.state.skip_end == SKIP_ACTED {
            &&& r == Ok::<Backtrack, i32>(Backtrack::Done(Outcome::NoMatch))
            &&& b.state.skip_end == SKIP_UNFOUND
            &&& b.stack_view() == a.stack_view()
        } else {
            &&& r == Ok::<Backtrack, i32>(Backtrack::Continue)
            &&& b.state.skip_end == 0
            &&& forall|j: int| 0 <= j < b.stack_view().len() ==> #[trigger] b.stack_view()[j] == inert_of(*a.prog, a.stack_view()[j])
        }
    })
}

/// What [`backtrack`] does onto the active frame `frame` of a
/// `(*SKIP:NAME)` whose search finds nothing (VS-skipname, part 2):
/// [`skip_unfound`] for its name.
pub(crate) open spec fn verb_skip_unfound<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    r: Result<Backtrack, i32>,
    frame: Frame,
) -> bool {
    match frame {
        Frame::Group { kind: GroupKind::Verb, pc, aux, .. } => aux == ACTIVE && skip_named(*a.prog, pc as int) is Some
            ==> skip_unfound(a, b, r, skip_named(*a.prog, pc as int)->0),
        _ => true,
    }
}

/// Backtracking reached a verb frame.
pub(crate) fn backtrack<U: CodeUnit>(m: &mut Machine<'_, '_, U>, frame: Frame) -> (r: Result<Backtrack, i32>)
    requires
        old(m).window(),
        old(m).ext_ok(),
    ensures
        r is Ok ==> final(m).no_gain_len(old(m)),
        r matches Ok(b) ==> !(b is Resume) && !(b matches Backtrack::Done(Outcome::Match { .. })),
        // VS-verbs: over the frames the state model's verbs scan, what
        // `spec::vm_back_cv` does, and no limit's error.
        verb_frames(*old(m).prog, old(m).stack_view()) && marks_sorted(old(m).stack_view(), old(m).trail_view().len() as int)
            ==> verb_backed(old(m), final(m), r, frame) && (frame matches Frame::Group { kind: GroupKind::Verb, pc, aux, .. }
            && aux == ACTIVE && verb_kind(*old(m).prog, pc as int) is Some ==> (r matches Err(e) ==> !super::exec::limit_code(e))),
        // VS-recurse-b: the records keep agreeing with the snapshots left.
        verb_frames(*old(m).prog, old(m).stack_view()) && marks_sorted(old(m).stack_view(), old(m).trail_view().len() as int)
            && super::exec::rec_ok(old(m)) && (frame matches Frame::Group {
            kind: GroupKind::Verb,
            pc,
            aux,
            ..
        } && aux == ACTIVE && verb_kind(*old(m).prog, pc as int) is Some) ==> (r is Ok ==> super::exec::rec_ok(final(m))),
        // VS-mark-b (part 2): the same over the run with marks' kinds,
        // a mark-setting verb's frame among them.
        verb_frames(*old(m).prog, old(m).stack_view()) && marks_sorted(old(m).stack_view(), old(m).trail_view().len() as int)
            ==> verb_backed_m(old(m), final(m), r, frame) && (frame matches Frame::Group { kind: GroupKind::Verb, pc, aux, .. }
            && aux == ACTIVE && verb_kind_m(*old(m).prog, pc as int) is Some ==> (r matches Err(e) ==> !super::exec::limit_code(
            e,
        ))),
        verb_frames(*old(m).prog, old(m).stack_view()) && marks_sorted(old(m).stack_view(), old(m).trail_view().len() as int)
            && super::exec::rec_ok(old(m)) && (frame matches Frame::Group {
            kind: GroupKind::Verb,
            pc,
            aux,
            ..
        } && aux == ACTIVE && verb_kind_m(*old(m).prog, pc as int) is Some) ==> (r is Ok ==> super::exec::rec_ok(final(m))),
        // VS-skipname: onto a `(*SKIP:NAME)`'s frame, the found arm of its
        // search, as `spec::vm_back_cm` takes it.
        verb_frames(*old(m).prog, old(m).stack_view()) && marks_sorted(old(m).stack_view(), old(m).trail_view().len() as int)
            ==> verb_skip_backed(old(m), final(m), r, frame),
        // VS-skipname, part 2: and the not-found arm; an inert frame is
        // passed, the machine as it was.
        verb_skip_unfound(old(m), final(m), r, frame),
        frame matches Frame::Group { kind: GroupKind::Verb, aux, .. } && aux == INERT ==> (r is Ok ==> r == Ok::<
            Backtrack,
            i32,
        >(Backtrack::Continue) && *final(m) == *old(m)),
{
    // (`let Frame::Group { kind: GroupKind::Verb, pc, pos, aux, .. } = frame else`.)
    let (pc, pos, aux) = match frame {
        Frame::Group { kind: GroupKind::Verb, pc, pos, aux, .. } => (pc, pos, aux),
        _ => return Err(INTERNAL),
    };
    proof {
        super::spec::lemma_verb_kind_m(*m.prog, pc as int);
    }
    let ghost on = verb_frames(*m.prog, m.stack_view()) && marks_sorted(m.stack_view(), m.trail_view().len() as int) && aux
        == ACTIVE && verb_kind_m(*m.prog, pc as int) is Some;
    let verb_pc = idx(pc)?;
    let mode = match role(m.prog, pc, aux)? {
        Role::Mark(_) | Role::Branch | Role::GroupEnd | Role::Inert => {
            return Ok(Backtrack::Continue);
        },
        Role::Commit => Mode::Commit,
        Role::Prune => Mode::Prune,
        Role::Skip => Mode::Skip(pos),
        Role::Then => Mode::Then,
        Role::SkipName(n) => return skip_name(m, n),
    };
    let from = m.state.stack.len();
    proof {
        if on {
            assert(verbs_named(*m.prog, m.stack_view()));
            lemma_frame_boundary(*m.prog, m.stack_view(), m.trail_view(), m.config(), mode is Then, pc as int, 0);
            lemma_frames_kept(*m.prog, m.stack_view());
            // #2122: the verbs' frames hold no retry frame (VS-vlb part 2),
            // and a restore frame (VS-scs) only in a scan_substring's
            // program, whose verb has no boundary (`unwind` drops every
            // frame).
            super::spec_scs::lemma_verb_frames_rs(*m.prog, m.stack_view());
            if !super::spec_scs::no_rs_frames(m.stack_view()) {
                super::spec::lemma_no_mark_kind(*m.prog);
                super::spec_scs::lemma_scs_boundary(*m.prog, snaps(m.stack_view(), m.trail_view(), m.config()), pc as int, 0);
            }
        }
    }
    let target = boundary(m.prog, &m.state.stack, mode, verb_pc, from, 0)?;
    let ghost a = *m;
    let r = unwind(m, mode, target);
    proof {
        if on {
            super::spec_scs::lemma_verb_frames_rs(*a.prog, a.stack_view());
            if !super::spec_scs::no_rs_frames(a.stack_view()) {
                // #2122: a scan_substring's program, whose verb has no
                // boundary, so `unwind` drops every frame.
                assert(verbs_named(*a.prog, a.stack_view()));
                lemma_frame_boundary(*a.prog, a.stack_view(), a.trail_view(), a.config(), mode is Then, pc as int, 0);
                super::spec::lemma_no_mark_kind(*a.prog);
                super::spec_scs::lemma_scs_boundary(*a.prog, snaps(a.stack_view(), a.trail_view(), a.config()), pc as int, 0);
                assert(target is None);
            }
            let k = verb_kind_m(*a.prog, pc as int)->0;
            assert(snaps_of(&a) == snaps(a.stack_view(), a.trail_view(), a.config()));
            if let Ok(Backtrack::Done(o)) = r {
                assert(o == mode_out(mode));
                assert(outcome_ended(o) == verb_end(k, moved(a.config(), pc as int, pos as int)));
            }
        }
    }
    r
}

/// Sets the current mark (trailed) and the no-match mark.
fn set_mark<U: CodeUnit>(m: &mut Machine<'_, '_, U>, name: u32) -> (r: Result<(), i32>)
    requires
        old(m).window(),
        // VS-mark-b (part 2c): at a verb that writes the last mark.
        super::spec::sets_mark(*old(m).prog, old(m).pc as int),
    ensures
        r is Ok ==> final(m).same_run_m(old(m)),
        r is Ok ==> final(m).pos == old(m).pos,
        // VS-mark-b: both marks are the name's, the state model's mark is
        // `spec::mark_set`'s, and the write is trailed.
        r is Ok ==> final(m).state.mark == Some(name) && final(m).state.nomatch_mark == Some(name),
        r is Ok ==> final(m).config() == (Config { mark: name as int + 1, ..old(m).config() }),
        r is Ok ==> final(m).wrote(old(m)),
        r is Ok ==> final(m).same_ext(old(m)) && groups::group_kept(old(m), final(m)) && final(m).pc == old(m).pc,
        // VS-mark-b, part 2g: a trailed write's charges.
        final(m).write_charged(old(m), r),
{
    let ghost m0 = *m;
    m.set_mark(Some(name))?;
    m.state.nomatch_mark = Some(name);
    proof {
        super::spec::lemma_enc(Some(name));
        assert(m.config().regs =~= m0.config().regs);
        assert(m.config().slots =~= m0.config().slots);
        reveal(Machine::wrote);
    }
    Ok(())
}

/// Pushes the current verb's frame and continues.
fn push<U: CodeUnit>(m: &mut Machine<'_, '_, U>) -> (r: Result<Step, i32>)
    requires
        old(m).window(),
        old(m).covered() ==> old(m).settled(),
    ensures
        r is Ok ==> final(m).step_from(old(m)),
        r matches Ok(s) ==> s is Next && final(m).pos == old(m).pos && final(m).pc == old(m).pc,
        r is Ok ==> final(m).looks() == old(m).looks(),
        r is Ok ==> (old(m).covered() ==> final(m).settled()),
        verb_pushed(old(m), final(m), r) && final(m).push_charged(old(m), r),
        // VS-mark-b (part 2): both marks kept.
        r is Ok ==> final(m).state.mark == old(m).state.mark && final(m).state.nomatch_mark == old(m).state.nomatch_mark,
{
    proof {
        reveal(super::witness::frame_wt);
        reveal(super::witness::edge);
        reveal(super::witness::stack_wt);
        reveal(Machine::step_wt);
        reveal(verb_pushed);
    }
    let ghost m0 = *m;
    m.push_group(GroupKind::Verb, m.pc, m.pos, ACTIVE)?;
    proof {
        assert(m.config().regs =~= m0.config().regs);
        assert(m.config().slots =~= m0.config().slots);
    }
    Ok(Step::Next)
}

/// The end of an iteration of a possessive group repeat in a pattern with
/// a `(*SKIP:NAME)` (#2079, `compile::mark_hider`, an unnamed `(*MARK)`):
/// the iteration's `(*MARK)` frames are made [`INERT`] ([`hide_marks`]),
/// so that no later `(*SKIP:NAME)` finds them, as upstream's
/// `OP_KETRPOS` returns from the iteration and drops its frames. Nothing
/// else changes: an inert mark's frame backtracks on as an active one
/// does, and no boundary is either.
#[verifier::spinoff_prover]
fn hide_step<U: CodeUnit>(m: &mut Machine<'_, '_, U>) -> (r: Result<Step, i32>)
    requires
        old(m).window(),
        old(m).covered() ==> old(m).settled(),
    ensures
        r is Ok ==> final(m).step_from(old(m)),
        r matches Ok(s) ==> s is Next && final(m).pos == old(m).pos && final(m).pc == old(m).pc,
        r is Ok ==> final(m).looks() == old(m).looks(),
        r is Ok ==> (old(m).covered() ==> final(m).settled()),
        r is Ok ==> final(m).state.mark == old(m).state.mark && final(m).state.nomatch_mark == old(m).state.nomatch_mark,
{
    let ghost m0 = *m;
    let ghost s0 = m.state.stack@;
    let prog = m.prog;
    hide_marks(prog, &mut m.state.stack)?;
    proof {
        let s1 = m.state.stack@;
        assert forall|j: int| 0 <= j < s0.len() implies #[trigger] super::witness::alike(s0[j], s1[j]) by {
            if s1[j] != s0[j] {
                assert(s1[j] matches Frame::Group { kind: GroupKind::Verb, .. });
                assert(s0[j] matches Frame::Group { kind: GroupKind::Verb, .. });
            }
        }
        super::witness::lemma_alpha_alike(m.prog, s0, s1, s0.len() as int);
        assert(s0.subrange(0, s0.len() as int) =~= s0);
        assert(s1.subrange(0, s1.len() as int) =~= s1);
        if m.partial != PartialMode::Hard {
            lemma_verbs_wt(m.prog, m.whole@, m.input.at as int, s0, s1);
            if wt_prog(m.prog) {
                lemma_log_alike(m.prog, s0, s1, m.state.trail@, m.state.open_look);
            }
        }
        assert forall|j: int| 0 <= j < s1.len() implies crate::vm::exec::frame_at_floor(
            m.prog,
            #[trigger] s1[j],
            m.floor,
            m.whole@.len() as int,
            m.attempt_end(),
        ) by {
            if s1[j] == s0[j] {
                assert(crate::vm::exec::frame_at_floor(m.prog, s0[j], m.floor, m.whole@.len() as int, m.attempt_end()));
            }
        }
        if m0.ext_ok() {
            m0.lemma_ext_same_rec(s0, s1);
        }
        assert(m.config().regs =~= m0.config().regs);
        assert(m.config().slots =~= m0.config().slots);
    }
    Ok(Step::Next)
}

/// Makes the active `(*MARK)` frames of a possessive group repeat's
/// iteration [`INERT`] (#2079): scanning down from the top, every one up
/// to the iteration's start, which is the choice point the loop's last
/// `Split` pushed (resuming at the group's `AtomicEnd`), or a `{n,}+`
/// loop's head pushed (resuming at its exit check, [`iteration_start`]),
/// or, in a plus loop's first iteration, the group's atomic frame (a
/// `{n,}+` loop's first hider, right after it). The frames between
/// are the iteration's: an atomic group the iteration opened has been
/// cut by its `AtomicEnd`, with every choice point that resumes there.
fn hide_marks<U>(prog: &Program<U>, stack: &mut [Frame]) -> (r: Result<(), i32>)
    ensures
        final(stack)@.len() == old(stack)@.len(),
        forall|j: int| 0 <= j < final(stack)@.len() ==> (#[trigger] final(stack)@[j] == old(stack)@[j]
            || (final(stack)@[j] matches Frame::Group { kind: GroupKind::Verb, .. } && old(stack)@[j] matches Frame::Group {
            kind: GroupKind::Verb,
            ..
        }) && mark(final(stack)@[j]) == mark(old(stack)@[j])),
        r is Ok ==> charged(final(stack)@) == charged(old(stack)@),
{
    let mut k = stack.len();
    let mut more = true;
    while more && k > 0
        invariant
            stack@.len() == old(stack)@.len(),
            k <= stack@.len(),
            forall|j: int| 0 <= j < stack@.len() ==> uncharged(#[trigger] stack@[j]) == uncharged(old(stack)@[j]),
            forall|j: int| 0 <= j < stack@.len() ==> (#[trigger] stack@[j] == old(stack)@[j]
                || (stack@[j] matches Frame::Group { kind: GroupKind::Verb, .. } && old(stack)@[j] matches Frame::Group {
                kind: GroupKind::Verb,
                ..
            }) && mark(stack@[j]) == mark(old(stack)@[j])),
        decreases k,
    {
        k -= 1;
        match stack[k] {
            Frame::Group { kind: GroupKind::Atomic, .. } => more = false,
            Frame::Choice { pc, .. } => {
                if iteration_start(prog, pc)? {
                    more = false;
                }
            },
            Frame::Group { kind: GroupKind::Verb, pc, aux, .. } => {
                let named = matches!(prog.insts.get(idx(pc)?), Some(&Inst::Verb { verb: Verb::Mark, name: Some(_) }));
                if aux == ACTIVE && named {
                    if let Some(Frame::Group { aux, .. }) = stack.get_mut(k) {
                        *aux = INERT;
                    }
                }
            },
            _ => {},
        }
    }
    proof {
        lemma_charged_same(stack@, old(stack)@);
    }
    Ok(())
}

/// Whether a choice point resuming at `pc` starts an iteration of a
/// possessive group repeat that hides its marks (#2079): it resumes at
/// the group's `AtomicEnd` (a `*+` or `++` loop's exit), or at the exit
/// check of a `{n,}+` loop, `Repeat { min: n, max: n, exit: pc + 2 }`
/// then `Fail`, which the compiler emits for nothing else.
fn iteration_start<U>(prog: &Program<U>, pc: u32) -> (r: Result<bool, i32>)
    ensures
        r matches Err(e) ==> e == INTERNAL,
{
    let i = idx(pc)?;
    match prog.insts.get(i) {
        Some(&Inst::AtomicEnd) => Ok(true),
        Some(&Inst::Repeat { min, max, exit, .. }) => {
            if min != max || i >= prog.insts.len() - 1 {
                return Ok(false);
            }
            let past = idx(exit)?;
            match i.checked_add(2) {
                Some(j) => Ok(j == past && matches!(prog.insts.get(i + 1), Some(&Inst::Fail))),
                None => Ok(false),
            }
        },
        _ => Ok(false),
    }
}

/// `(*ACCEPT)`: end the innermost lookaround or recursion, or the match.
#[verifier::spinoff_prover]
fn accept<U: CodeUnit>(m: &mut Machine<'_, '_, U>) -> (r: Result<Step, i32>)
    requires
        old(m).window(),
        old(m).cur_wt(),
        (old(m).pc as int) < old(m).prog.insts@.len(),
        is_accept(old(m).prog.insts@[old(m).pc as int]),
    ensures
        r is Ok ==> final(m).step_from(old(m)),
        r matches Ok(s) ==> final(m).step_wt(old(m), old(m).prog.insts@[old(m).pc as int], s),
        // VS-accept-b: over the frames of groups the state model runs, as
        // `accept_stepped` says (VS-accept-c: with recursion too), in a
        // program the witness invariant covers or with no non-atomic
        // lookaround (VS-napl-acc), whose recursion register agrees with
        // its frames (#2209).
        groups::frames_g(*old(m).prog, old(m).stack_seq()) && (old(m).covered() || !super::spec_scs::nc_prog(*old(m).prog))
            ==> final(m).charged(old(m), r) && (super::exec::rec_ok_acc(old(m)) ==> accept_stepped(old(m), final(m), r)),
{
    proof {
        reveal(super::witness::frame_wt);
        reveal(super::witness::edge);
        reveal(super::witness::stack_wt);
        reveal(Machine::step_wt);
        reveal(accept_stepped);
        reveal(groups::accept_end_g);
        // VS-scs: a program with an `(*ACCEPT)` has no scan_substring's frames.
        super::spec_scs::lemma_scs_not_at(*old(m).prog, old(m).pc as int);
    }
    proof {
        // An error, or a path that ends no recursion, says nothing
        // `accept_returned` asks.
        reveal(accept_returned);
    }
    let ghost gv0 = groups::frames_g(*m.prog, m.stack_seq()) && (m.covered() || !super::spec_scs::nc_prog(*m.prog));
    let ghost gv = gv0 && super::exec::rec_ok_acc(&*m);
    let ghost m0 = *m;
    let rec_live = m.state.recursion.is_some();
    let to = accept_to(m.prog, m.state.stack.as_slice(), m.pc, rec_live)?;
    proof {
        // #2209: the walk ended early with no recursion register set and
        // no lookaround around the verb, so the frames' answer is the
        // innermost open call's, and the register says there is none.
        if gv && to is None && frames_accept_to(*m.prog, m.state.stack@, m.pc as int, 0) != -1 {
            reveal(super::exec::rec_ok_acc);
            let sn = snaps_of(&*m);
            lemma_frames_accept_to_rec(*m.prog, m.state.stack@, m.trail_view(), m.config(), m.pc as int, 0);
            if super::spec::no_recurse(*m.prog) {
                super::spec::lemma_rec_open_nr(*m.prog, sn, 0);
            } else {
                super::spec::lemma_rec_open(*m.prog, sn, 0);
            }
        }
    }
    match to {
        // End the assertion through `assert`, which skips the lookbehind
        // end-position check.
        Some(AcceptTo::Look) => {
            let r = groups::look_end(m, true);
            proof {
                if gv0 {
                    reveal(groups::accept_end_g);
                    reveal(groups::err_g);
                    lemma_accept_look_charged(&m0, &*m, r);
                }
            }
            r
        },
        Some(AcceptTo::Return { keep, target }) => {
            proof {
                if m.partial != PartialMode::Hard {
                    lemma_group_outside(m.prog, m.whole@, m.input.at as int, m.state.stack@, keep - 1);
                }
            }
            // Upstream's `OP_ACCEPT` goes back to the frame of the call:
            // the choices made inside the recursion are gone, and the call
            // frame stays for the return to pair with.
            m.cut_to(keep);
            proof {
                // VS-accept-c: as `accept_returned` says.
                assert(m.config().regs =~= m0.config().regs);
                assert(m.config().slots =~= m0.config().slots);
            }
            Ok(Step::Goto(target))
        },
        None => {
            proof {
                if m.covered() {
                    lemma_wt_closed(m.prog);
                    lemma_frames_covered(m.prog, m.whole@, m.input.at as int, m.state.stack@);
                    lemma_no_open(m.prog, m.whole@, m.input.at as int, m.pc as int, m.pos as int, m.state.stack@);
                }
            }
            accept_match(m)
        },
    }
}

/// What `(*ACCEPT)` does from `a` over the frames of groups the state
/// model runs (VS-accept-b), by where [`frames_accept_to`] says it ends:
/// inside a lookaround, as `assert::accept_end_g` says; inside an open
/// recursion (VS-accept-c), as [`accept_returned`] says; else at the top
/// level, as [`accept_matched`] says. It charges a step's worth.
#[verifier::opaque]
pub(crate) open spec fn accept_stepped<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>) -> bool {
    let j = frames_accept_to(*a.prog, a.state.stack@, a.pc as int, 0);
    &&& b.charged(a, r)
    &&& j >= 0 && !recurse::is_rec(a.state.stack@[j]) ==> groups::accept_end_g(a, b, r)
    &&& j >= 0 && recurse::is_rec(a.state.stack@[j]) ==> accept_returned(a, b, r, j)
    &&& j < 0 ==> accept_matched(a, b, r)
}

/// What `(*ACCEPT)` inside an open recursion does from `a` (VS-accept-c),
/// as `spec::accept_step`'s `Rec` case says, where the call's frame is
/// `j`: the stack cut to just above the call's frame, which stays for the
/// return to pair with, and on at the called group's `GroupEnd`
/// (`spec::accept_ret`), at the same place with the same state, the
/// trail, the ext stack and the recursion register kept. Opaque, so that
/// [`accept`]'s other paths do not carry it.
#[verifier::opaque]
pub(crate) open spec fn accept_returned<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    r: Result<Step, i32>,
    j: int,
) -> bool {
    r is Ok ==> {
        &&& 0 <= j < a.state.stack@.len()
        &&& r == Ok::<Step, i32>(Step::Goto(accept_ret(*a.prog, a.state.stack@[j]->Group_pc as int) as usize))
        &&& 0 <= accept_ret(*a.prog, a.state.stack@[j]->Group_pc as int) < a.prog.insts@.len()
        &&& groups::group_kept(a, b)
        &&& b.same_ext(a)
        &&& b.pc == a.pc
        &&& b.config() == a.config()
        &&& b.state.stack@ == a.state.stack@.subrange(0, j + 1)
        &&& b.state.trail@ == a.state.trail@
        &&& b.step_charged(a)
    }
}

/// What `(*ACCEPT)` at the top level does from `a` (VS-accept-b), as
/// `spec::accept_step` and `spec::accept_end` say: an empty match that
/// `NOTEMPTY` or `NOTEMPTY_ATSTART` forbid fails in place
/// (`spec::empty_barred`); else under `ENDANCHORED` short of the
/// subject's end the attempt ends with no match, in place; else with the
/// match from the match start to the position, group 0's pair written
/// over the slots. An error is no limit's.
pub(crate) open spec fn accept_matched<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>) -> bool {
    &&& r matches Err(e) ==> !limit_code(e)
    &&& r is Ok ==> ((r == Ok::<Step, i32>(Step::Fail)) == empty_barred(a.attempt_view(), a.pos as int))
    &&& r == Ok::<Step, i32>(Step::Fail) ==> *b == *a
    &&& r is Ok && r != Ok::<Step, i32>(Step::Fail) ==> (r matches Ok(Step::Done(o)) && ((o is NoMatch) == (
    a.input.flags.endanchored && a.pos != a.input.subject@.len())) && (o is NoMatch || o is Match))
    &&& r == Ok::<Step, i32>(Step::Done(Outcome::NoMatch)) ==> *b == *a
    &&& r matches Ok(Step::Done(Outcome::Match { start, end })) ==> start == a.state.start && end == a.pos
        && a.state.slots@.len() >= 2 && b.state.slots@ == a.state.slots@.update(0, Some(start)).update(1, Some(end))
        && b.pos == a.pos && b.state.stack@ == a.state.stack@ && b.state.trail@ == a.state.trail@ && b.state.start
        == a.state.start && b.state.regs@ == a.state.regs@
        // VS-mark-b, part 2f: the match's mark kept.
        && b.state.mark == a.state.mark
}

/// `look_end(m, true)`'s answer from `a` charges a step's worth
/// (VS-accept-b): its error is no limit's or one `a` hit.
proof fn lemma_accept_look_charged<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>)
    requires
        groups::accept_end_g(a, b, r),
    ensures
        b.charged(a, r),
{
    reveal(groups::accept_end_g);
    reveal(groups::accept_ended);
    reveal(groups::hit_g);
}

/// `(*ACCEPT)` at `pc` with no open frame whose body holds it is inside
/// no lookaround.
proof fn lemma_no_open<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, pc: int, pos: int, st: Seq<Frame>)
    requires
        reach2(p, s, at, pc, pos, alpha(st)),
        bodies_closed(p),
        0 <= pc < p.insts@.len(),
        pc <= usize::MAX,
        is_accept(p.insts@[pc]),
        forall|j: int| 0 <= j < st.len() && open_look(#[trigger] st[j]) ==> !encl(p, st[j], pc as usize),
    ensures
        alpha(st).len() == 0,
{
    let sg = alpha(st);
    lemma_reach2_nested(p, s, at, pc, pos, sg);
    if sg.len() > 0 {
        let j = lemma_alpha_frame(st);
        let o = sg.last().0;
        assert(sg.last() == sg[sg.len() - 1]);
        assert(plain_look(p.insts@[sg[sg.len() - 1].0]));
        assert(p.insts@[body_end(p.insts@[o])] is LookEnd);
        assert(encl(p, st[j], pc as usize));
    }
}

/// A recursion frame.
spec fn is_recurse(f: Frame) -> bool {
    f matches Frame::Group { kind: GroupKind::Recurse, .. }
}

/// The lookaround whose frame `f` is encloses instruction `verb_pc`, its
/// `LookEnd` left out.
spec fn encl<U>(prog: &Program<U>, f: Frame, verb_pc: usize) -> bool {
    let s = opener(f).0;
    &&& 0 <= s < prog.insts@.len()
    &&& prog.insts@[s] is LookStart
    &&& s < verb_pc < body_end(prog.insts@[s])
}

/// Where `(*ACCEPT)` at `pc` ends over the frames `s` (VS-accept-b), as
/// [`accept_to`] scans for it from the top down: the index of the topmost
/// open look frame whose lookaround encloses `pc` ([`look_encl`]) with
/// no return frame unpaired above it, or of the topmost call frame no
/// return frame above it pairs with, `rets` counting the returns not yet
/// paired; -1 for none. It is the state model's `spec::accept_to` over
/// the frames' snapshots ([`lemma_frames_accept_to`]).
pub(crate) open spec fn frames_accept_to<U>(prog: Program<U>, s: Seq<Frame>, pc: int, rets: nat) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        -1
    } else {
        let d = s.drop_last();
        match s.last() {
            Frame::Group { kind, pc: fp, aux, .. } => if kind == GroupKind::Look {
                if rets == 0 && aux == LOOK_OPEN && look_encl(prog, fp as int, pc) {
                    s.len() - 1
                } else {
                    frames_accept_to(prog, d, pc, rets)
                }
            } else if kind == GroupKind::Recurse {
                if !call_pc(prog, fp) {
                    frames_accept_to(prog, d, pc, rets + 1)
                } else if rets == 0 {
                    s.len() - 1
                } else {
                    frames_accept_to(prog, d, pc, (rets - 1) as nat)
                }
            } else {
                frames_accept_to(prog, d, pc, rets)
            },
            _ => frames_accept_to(prog, d, pc, rets),
        }
    }
}

/// Every look frame of `s` is open: those [`verb_frames`] names.
pub(crate) open spec fn looks_open(s: Seq<Frame>) -> bool {
    forall|i: int|
        0 <= i < s.len() ==> (#[trigger] s[i] matches Frame::Group { kind, aux, .. } ==> (kind == GroupKind::Look ==> aux
            == LOOK_OPEN))
}

/// [`frames_accept_to`] is the state model's `spec::accept_to` over the
/// frames' snapshots (VS-accept-b): a look frame's snapshot is a
/// lookaround's mark at its `LookStart`, a recursion frame's a
/// recursion's mark at its instruction, and every other frame's a choice
/// point the scan passes over.
pub(crate) proof fn lemma_frames_accept_to<U>(prog: Program<U>, s: Seq<Frame>, tr: Seq<Undo>, c: Config, pc: int, rets: nat)
    requires
        looks_open(s),
    ensures
        frames_accept_to(prog, s, pc, rets) == accept_to_c(prog, snaps(s, tr, c), pc, rets),
    decreases s.len(),
{
    let sn = snaps(s, tr, c);
    if s.len() > 0 {
        let d = s.drop_last();
        assert(snaps(d, tr, c) =~= sn.drop_last());
        assert(looks_open(d)) by {
            assert forall|i: int| 0 <= i < d.len() implies (#[trigger] d[i] matches Frame::Group { kind, aux, .. } ==> (kind
                == GroupKind::Look ==> aux == LOOK_OPEN)) by {
                assert(d[i] == s[i]);
            }
        }
        assert(s.last() == s[s.len() - 1]);
        assert(sn.last() == sn[sn.len() - 1]);
        lemma_frames_accept_to(prog, d, tr, c, pc, rets);
        lemma_frames_accept_to(prog, d, tr, c, pc, rets + 1);
        if rets > 0 {
            lemma_frames_accept_to(prog, d, tr, c, pc, (rets - 1) as nat);
        }
    }
}

/// [`end_from`] from `from` is -1 where no `GroupEnd` of `group` is at or
/// after `from`.
proof fn lemma_end_from_none<U>(prog: Program<U>, from: int, group: u32)
    requires
        0 <= from,
        forall|j: int| from <= j < prog.insts@.len() ==> #[trigger] prog.insts@[j] != (Inst::GroupEnd { group }),
    ensures
        end_from(prog, from, group) == -1,
    decreases prog.insts@.len() - from,
{
    if from < prog.insts@.len() {
        lemma_end_from_none(prog, from + 1, group);
    }
}

/// [`end_from`] from `from` is `k`, the first `GroupEnd` of `group` at or
/// after `from`.
proof fn lemma_end_from_some<U>(prog: Program<U>, from: int, k: int, group: u32)
    requires
        0 <= from <= k < prog.insts@.len(),
        prog.insts@[k] == (Inst::GroupEnd { group }),
        forall|j: int| from <= j < k ==> #[trigger] prog.insts@[j] != (Inst::GroupEnd { group }),
    ensures
        end_from(prog, from, group) == k,
    decreases k - from,
{
    if from < k {
        lemma_end_from_some(prog, from + 1, k, group);
    }
}

/// No lookaround of `prog` encloses `pc` ([`look_encl`]): `(*ACCEPT)` at
/// `pc` ends an open recursion or the match (#2209,
/// [`lemma_frames_accept_to_rec`]).
pub(crate) open spec fn accept_look_free<U>(prog: Program<U>, pc: int) -> bool {
    forall|k: int| 0 <= k < prog.insts@.len() ==> !#[trigger] look_encl(prog, k, pc)
}

/// Over a program [`accept_look_free`] at `pc`, [`frames_accept_to`] is
/// the innermost open call the state model's [`recurse::rec_open`] finds
/// over the frames' snapshots (#2209): no look frame's lookaround encloses
/// `pc`, so only the recursion frames count, as their snapshots do.
pub(crate) proof fn lemma_frames_accept_to_rec<U>(prog: Program<U>, s: Seq<Frame>, tr: Seq<Undo>, c: Config, pc: int, rets: nat)
    requires
        accept_look_free(prog, pc),
    ensures
        frames_accept_to(prog, s, pc, rets) == super::spec::rec_open(prog, snaps(s, tr, c), rets),
    decreases s.len(),
{
    let sn = snaps(s, tr, c);
    if s.len() > 0 {
        let d = s.drop_last();
        assert(snaps(d, tr, c) =~= sn.drop_last());
        assert(s.last() == s[s.len() - 1]);
        assert(sn.last() == sn[sn.len() - 1]);
        lemma_frames_accept_to_rec(prog, d, tr, c, pc, rets);
        lemma_frames_accept_to_rec(prog, d, tr, c, pc, rets + 1);
        if rets > 0 {
            lemma_frames_accept_to_rec(prog, d, tr, c, pc, (rets - 1) as nat);
        }
        if let Frame::Group { pc: fp, .. } = s.last() {
            if (fp as int) < prog.insts@.len() {
                assert(!look_encl(prog, fp as int, pc));
            }
        }
    }
}

/// Whether `(*ACCEPT)` at `verb_pc` may end a lookaround or a recursion:
/// with a recursion open (`rec_live`, the VM's recursion register,
/// upstream's `Fcurrent_recurse`), or where a lookaround encloses the
/// verb. False only where [`accept_look_free`] holds and no recursion is
/// open. Not inlined, so that the walk in [`accept_to`] keeps its
/// registers.
#[inline(never)]
fn accept_scoped<U>(prog: &Program<U>, verb_pc: usize, rec_live: bool) -> (r: bool)
    ensures
        !r ==> !rec_live && accept_look_free(*prog, verb_pc as int),
{
    if rec_live {
        return true;
    }
    let n = prog.insts.len();
    let mid = if verb_pc < n {
        verb_pc
    } else {
        n
    };
    // Below the verb, nearest first: a lookaround around it starts there.
    let mut k = mid;
    while k > 0
        invariant
            k <= mid <= n == prog.insts@.len(),
            mid <= verb_pc,
            forall|j: int| k <= j < mid ==> !#[trigger] look_encl(*prog, j, verb_pc as int),
        decreases k,
    {
        k -= 1;
        if let Some(&Inst::LookStart { end, .. }) = prog.insts.get(k) {
            if verb_pc < end as usize {
                return true;
            }
        }
    }
    // From the verb on, no lookaround encloses it.
    proof {
        assert forall|j: int| 0 <= j < n implies !#[trigger] look_encl(*prog, j, verb_pc as int) by {
            if j >= mid {
                assert(mid == verb_pc || mid == n);
            }
        }
    }
    false
}

/// Where `(*ACCEPT)` goes.
enum AcceptTo {
    /// The end of the innermost enclosing lookaround.
    Look,
    /// The called group's `GroupEnd` at `target`, keeping the frames
    /// below `keep` (the open recursion's call frame and those under it).
    Return { keep: usize, target: usize },
}

/// Where `(*ACCEPT)` at `verb_pc` goes, scanning `stack` down from the
/// top: the innermost lookaround or open recursion, whichever is nearer;
/// `None` for the end of the match.
fn accept_to<U>(prog: &Program<U>, stack: &[Frame], verb_pc: usize, rec_live: bool) -> (r: Result<
    Option<AcceptTo>,
    i32,
>)
    ensures
        r matches Ok(Some(AcceptTo::Return { keep, target })) ==> 1 <= keep <= stack@.len() && target < prog.insts@.len(),
        r matches Ok(Some(AcceptTo::Return { keep, .. })) ==> stack@[keep - 1] matches Frame::Group {
            kind: GroupKind::Recurse,
            ..
        },
        r matches Ok(None) ==> ((forall|j: int| 0 <= j < stack@.len() ==> !is_recurse(#[trigger] stack@[j])) ==> forall|j: int|
            0 <= j < stack@.len() && open_look(#[trigger] stack@[j]) ==> !encl(prog, stack@[j], verb_pc)),
        // VS-accept-b: the scan is `frames_accept_to`'s, and an error is
        // no limit's.
        r matches Err(e) ==> !limit_code(e),
        // #2209: or the walk ended early, with no recursion open by the
        // register and no lookaround around the verb.
        r matches Ok(None) ==> frames_accept_to(*prog, stack@, verb_pc as int, 0) == -1 || (!rec_live
            && accept_look_free(*prog, verb_pc as int)),
        r matches Ok(Some(AcceptTo::Look)) ==> ({
            let j = frames_accept_to(*prog, stack@, verb_pc as int, 0);
            0 <= j < stack@.len() && stack@[j] matches Frame::Group { kind: GroupKind::Look, .. }
        }),
        r matches Ok(Some(AcceptTo::Return { keep, target })) ==> keep - 1 == frames_accept_to(
            *prog,
            stack@,
            verb_pc as int,
            0,
        ) && target as int == accept_ret(*prog, stack@[keep - 1]->Group_pc as int),
{
    // #2069, #2209: with no recursion open (the VM's register, as
    // upstream's `OP_ACCEPT` reads `Fcurrent_recurse`) and no lookaround
    // around the verb, no frame can stop the walk, so it ends early.
    // The program is read only once the walk has read as many frames as
    // it has instructions, so an answer near the top of the stack costs
    // no scan, and the scan never costs more than the walk it ends. The
    // walk runs as two passes, down to `stop` and then (unless the scan
    // ends it) to the bottom, so that no frame pays for the check.
    let stop = stack.len() - if prog.insts.len() < stack.len() {
        prog.insts.len()
    } else {
        stack.len()
    };
    let mut returns = 0usize;
    let mut i = stack.len();
    let mut lo = stop;
    proof {
        assert(stack@.subrange(0, i as int) =~= stack@);
    }
    loop
        invariant
            lo <= i <= stack@.len(),
            stack@.len() - i >= returns,
            (forall|j: int| i <= j < stack@.len() ==> !is_recurse(#[trigger] stack@[j])) ==> returns == 0 && forall|j: int|
                i <= j < stack@.len() && open_look(#[trigger] stack@[j]) ==> !encl(prog, stack@[j], verb_pc),
            frames_accept_to(*prog, stack@, verb_pc as int, 0) == frames_accept_to(
                *prog,
                stack@.subrange(0, i as int),
                verb_pc as int,
                returns as nat,
            ),
        decreases lo,
    {
        while i > lo
            invariant
                lo <= i <= stack@.len(),
                stack@.len() - i >= returns,
                (forall|j: int| i <= j < stack@.len() ==> !is_recurse(#[trigger] stack@[j])) ==> returns == 0 && forall|j: int|
                    i <= j < stack@.len() && open_look(#[trigger] stack@[j]) ==> !encl(prog, stack@[j], verb_pc),
                frames_accept_to(*prog, stack@, verb_pc as int, 0) == frames_accept_to(
                    *prog,
                    stack@.subrange(0, i as int),
                    verb_pc as int,
                    returns as nat,
                ),
            decreases i,
        {
            let ghost s1 = stack@.subrange(0, i as int);
            i -= 1;
            proof {
                assert(s1.drop_last() =~= stack@.subrange(0, i as int));
                assert(s1.last() == stack@[i as int]);
            }
            let (kind, pc, aux) = match stack.get(i) {
                Some(&Frame::Group { kind, pc, aux, .. }) => (kind, pc, aux),
                _ => continue,
            };
            match kind {
                GroupKind::Look => {
                    if returns == 0 && aux == LOOK_OPEN {
                        let (_, end, _) = look_at(prog, pc)?;
                        if encloses(idx(pc)?, end, verb_pc) {
                            return Ok(Some(AcceptTo::Look));
                        }
                    }
                },
                GroupKind::Recurse => match recurse_frame(prog, pc)? {
                    RecurseFrame::Return => {
                        returns = returns.checked_add(1).ok_or(INTERNAL)?;
                    },
                    RecurseFrame::Call => {
                        if returns > 0 {
                            returns -= 1;
                        } else {
                            let target = group_end(prog, pc)?;
                            return Ok(Some(AcceptTo::Return { keep: i + 1, target }));
                        }
                    },
                },
                _ => {},
            }
        }
        if lo == 0 {
            return Ok(None);
        }
        if !accept_scoped(prog, verb_pc, rec_live) {
            proof {
                assert forall|j: int| 0 <= j < stack@.len() && open_look(#[trigger] stack@[j]) implies !encl(
                    prog,
                    stack@[j],
                    verb_pc,
                ) by {
                    let s = opener(stack@[j]).0;
                    if 0 <= s < prog.insts@.len() {
                        assert(!look_encl(*prog, s, verb_pc as int));
                    }
                }
            }
            return Ok(None);
        }
        lo = 0;
    }
}

/// `(*ACCEPT)` at the top level: upstream's `OP_ACCEPT` checks, then the
/// match.
fn accept_match<U: CodeUnit>(m: &mut Machine<'_, '_, U>) -> (r: Result<Step, i32>)
    requires
        old(m).window(),
    ensures
        r is Ok ==> final(m).same_run(old(m)),
        r matches Ok(Step::Done(Outcome::Match { end, .. })) ==> end == old(m).pos,
        r matches Ok(s) ==> s is Fail || s is Done,
        // VS-accept-b: as `spec::accept_step` and `spec::accept_end` say at
        // the top level, a step's worth.
        accept_matched(old(m), final(m), r),
        final(m).charged(old(m), r),
{
    let start = m.state.start;
    let end = m.pos;
    let flags = m.input.flags;
    if start == end && (flags.notempty || (flags.notempty_atstart && start == m.input.start_offset)) {
        return Ok(Step::Fail);
    }
    if flags.endanchored && end != m.input.subject.len() {
        // Unlike the end of the pattern, an early (*ACCEPT) fails the
        // whole attempt without backtracking.
        return Ok(Step::Done(Outcome::NoMatch));
    }
    m.check_start(start, end)?;
    // (`let [s0, s1, ..] = m.state.slots.as_mut_slice() else`.)
    let slots = m.state.slots.as_mut_slice();
    if slots.len() < 2 {
        return Err(INTERNAL);
    }
    slots[0] = Some(start);
    slots[1] = Some(end);
    Ok(Step::Done(Outcome::Match { start, end }))
}

/// What [`skip_name`] does when its search finds the mark (VS-skipname),
/// from `a`, the `(*SKIP:NAME)`'s frame popped and the trail undone to its
/// mark, to `b`, as `spec::vm_back_cm` does onto its choice point
/// (`spec::skip_next`'s found arm): with no boundary below the mark's
/// frame ([`verb_boundary`] of `a`'s snapshots below it, for the mark's
/// instruction) the attempt ends skipping to the mark's position; with
/// one, the stack is cut to it and backtracking goes on onto it. The
/// not-found arm and an open recursion are not stated here.
pub(crate) open spec fn skip_backed<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    r: Result<Backtrack, i32>,
    name: u32,
) -> bool {
    match skip_search(*a.prog, snaps_of(a), name) {
        SkipFound::Mark(at) => {
            let y = snap(snaps_of(a)[at]);
            let i = verb_boundary(*a.prog, snaps_of(a).subrange(0, at), false, y.pc, 0);
            &&& i < 0 ==> (r is Ok ==> (r matches Ok(Backtrack::Done(o)) && outcome_ended(o) == Ended::Skip(y.pos)))
            &&& i >= 0 ==> (r is Ok ==> r == Ok::<Backtrack, i32>(Backtrack::Continue) && unwound(a, b, i + 1))
        },
        _ => true,
    }
}

/// `(*SKIP:NAME)` was backtracked onto.
#[verifier::spinoff_prover]
fn skip_name<U: CodeUnit>(m: &mut Machine<'_, '_, U>, name: u32) -> (r: Result<Backtrack, i32>)
    requires
        old(m).window(),
        old(m).ext_ok(),
    ensures
        r is Ok ==> final(m).no_gain_len(old(m)),
        r matches Ok(b) ==> !(b is Resume) && !(b matches Backtrack::Done(Outcome::Match { .. })),
        // VS-skipname: over the frames the state model's verbs scan, with
        // their marks in order, the found arm of `spec::vm_back_cm`'s step.
        verb_frames(*old(m).prog, old(m).stack_view()) && marks_sorted(old(m).stack_view(), old(m).trail_view().len() as int)
            ==> skip_backed(old(m), final(m), r, name),
        // VS-skipname, part 2: the not-found arm.
        skip_unfound(old(m), final(m), r, name),
{
    // Whether an earlier `(*SKIP:NAME)` of this attempt acted (#1949): set
    // here for this one, cleared below if it finds nothing and none had.
    let acted = m.state.skip_end == SKIP_ACTED;
    m.state.skip_end = SKIP_ACTED;

    let prog = m.prog;
    let ghost on = verb_frames(*m.prog, m.stack_view()) && marks_sorted(m.stack_view(), m.trail_view().len() as int);
    proof {
        if on {
            lemma_frame_skip(*m.prog, m.stack_view(), m.trail_view(), m.config(), name);
        }
    }
    match skip_to(prog, &m.state.stack, name)? {
        SkipTo::Mark { at, pc, pos, returns } => {
            // Now a (*SKIP) at the mark, from the mark down.
            let mode = Mode::Skip(pos);
            let verb_pc = idx(pc)?;
            let target = boundary(prog, &m.state.stack, mode, verb_pc, at, returns)?;
            let ghost a = *m;
            proof {
                if on && skip_search(*a.prog, snaps_of(&a), name) is Mark {
                    let s = a.stack_view();
                    let sn = snaps_of(&a);
                    assert(sn == snaps(s, a.trail_view(), a.config()));
                    super::spec::lemma_skip_search(*a.prog, sn, name);
                    lemma_verb_frames_sub(*a.prog, s, at as int);
                    lemma_frame_boundary(*a.prog, s.subrange(0, at as int), a.trail_view(), a.config(), false, pc as int, 0);
                    assert(snaps(s.subrange(0, at as int), a.trail_view(), a.config()) =~= sn.subrange(0, at as int));
                    assert(snap_mark(s[at as int]) is Some);
                    // VS-skipname, part 2: the mark's frame is active, its
                    // choice point at its own instruction.
                    lemma_frame_skip_at(*a.prog, s, name);
                    super::spec::lemma_verb_pc(pc as int, ACTIVE);
                    assert(snap(sn[at as int]).pc == pc as int && snap(sn[at as int]).pos == pos as int);
                    // The verbs' frames hold no restore frame, nor a retry
                    // frame (`spec_scs::no_rs_frames`), as in `backtrack`:
                    // a restore frame only where no mark is set (#2122),
                    // where the search finds none.
                    super::spec_scs::lemma_verb_frames_rs(*a.prog, s);
                    if !super::spec_scs::no_rs_frames(s) {
                        super::spec_scs::lemma_no_mark_skip(*a.prog, s, name);
                    }
                    assert forall|i: int| 0 <= i < s.len() implies !(#[trigger] s[i] matches Frame::Group {
                        kind,
                        aux,
                        ..
                    } && kind == GroupKind::Look && groups::SCS <= aux) by {
                        assert(snap_mark(s[i]) is Some);
                    }
                }
            }
            let r = unwind(m, mode, target);
            return r;
        },
        SkipTo::Call(i) => return unwind(m, Mode::Prune, Some(i)),
        SkipTo::NotFound => {},
    }
    // No such mark: ignore this (*SKIP:NAME) and every earlier one, as
    // upstream's re-run with `ignore_skip_arg` set to the count does.
    let ghost a0 = *m;
    m.state.skip_ignore = m.state.skip_count;
    if m.state.no_rerun || acted {
        // Upstream never re-runs an anchored attempt (or a FIRSTLINE one
        // at a newline): no match here (#244, #258). After an earlier
        // (*SKIP:NAME) acted and the attempt went on, the re-run, which
        // ignores that one too, can take another path, so the attempt
        // ends here and `exec_attempt` re-runs it at the same start with
        // the ignore count (`exec::rerun`, #1949).
        m.state.skip_end = SKIP_UNFOUND;
        proof {
            // VS-skipname, part 2: nothing the state reads is written.
            assert(m.config() == a0.config());
        }
        return Ok(Backtrack::Done(Outcome::NoMatch));
    }
    m.state.skip_end = 0;
    let ghost s0 = m.state.stack@;
    make_inert(prog, &mut m.state.stack)?;
    proof {
        // VS-skipname, part 2: nothing the state reads is written.
        assert(m.config() == a0.config());
        if m.partial != PartialMode::Hard {
            lemma_verbs_wt(m.prog, m.whole@, m.input.at as int, s0, m.state.stack@);
            if wt_prog(m.prog) {
                lemma_log_alike(m.prog, s0, m.state.stack@, m.state.trail@, m.state.open_look);
            }
        }
        assert forall|j: int| 0 <= j < m.state.stack@.len() implies crate::vm::exec::frame_at_floor(
            m.prog,
            #[trigger] m.state.stack@[j],
            m.floor,
            m.whole@.len() as int,
            m.attempt_end(),
        ) by {
            if m.state.stack@[j] == s0[j] {
                assert(crate::vm::exec::frame_at_floor(m.prog, s0[j], m.floor, m.whole@.len() as int, m.attempt_end()));
            }
        }
        m.lemma_ext_same_rec(s0, m.state.stack@);
    }
    Ok(Backtrack::Continue)
}

/// What a `(*SKIP:NAME)` finds, scanning down the stack.
enum SkipTo {
    /// The most recent `(*MARK)` with the name: its frame's index,
    /// instruction and position, and the recursion returns passed.
    Mark { at: usize, pc: u32, pos: usize, returns: usize },
    /// An open recursion's call frame first, at this index.
    Call(usize),
    /// Neither.
    NotFound,
}

/// What a `(*SKIP:NAME)` named `name` finds down the frames `s`
/// (VS-skipname), as [`skip_to`] scans them before any recursion's frame:
/// the topmost active `(*MARK)` frame whose name matches
/// (`spec::names_match`), a recursion's frame first
/// ([`SkipFound::Call`], where `skip_to` goes on inside a returned
/// recursion and stops at an open one), or neither. Over the frames the
/// state model's verbs scan, it is `spec::skip_search` of their snapshots
/// ([`lemma_frame_skip`]).
pub(crate) open spec fn frame_skip<U: CodeUnit>(prog: Program<U>, s: Seq<Frame>, name: u32) -> SkipFound
    decreases s.len(),
{
    if s.len() == 0 {
        SkipFound::NotFound
    } else {
        match s.last() {
            Frame::Group { kind: GroupKind::Verb, pc, aux, .. } => if aux == ACTIVE && mark_only(prog, pc as int) is Some
                && names_match(prog, mark_only(prog, pc as int)->0, name) {
                SkipFound::Mark(s.len() - 1)
            } else {
                frame_skip(prog, s.drop_last(), name)
            },
            Frame::Group { kind: GroupKind::Recurse, .. } => SkipFound::Call,
            _ => frame_skip(prog, s.drop_last(), name),
        }
    }
}

/// The frame [`frame_skip`] finds is an active one (VS-skipname, part 2).
pub(crate) proof fn lemma_frame_skip_at<U: CodeUnit>(prog: Program<U>, s: Seq<Frame>, name: u32)
    ensures
        frame_skip(prog, s, name) matches SkipFound::Mark(at) ==> 0 <= at < s.len() && (s[at] matches Frame::Group {
            kind: GroupKind::Verb,
            aux,
            ..
        } && aux == ACTIVE),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_frame_skip_at(prog, s.drop_last(), name);
        assert(s.last() == s[s.len() - 1]);
    }
}

/// Over the frames the state model's verbs scan ([`verb_frames`]),
/// making the `(*SKIP:NAME)` frames inert ([`inert_of`], as
/// [`make_inert`] does) makes their choice points inert
/// (`spec::inert_c`), whatever the trail and the state (VS-skipname,
/// part 2): an inert frame keeps its trail mark and is snapshotted at
/// `spec::inert_pc` of its instruction.
pub(crate) proof fn lemma_inert_snaps<U>(prog: Program<U>, s: Seq<Frame>, t: Seq<Frame>, tr: Seq<Undo>, c: Config)
    requires
        verb_frames(prog, s),
        t.len() == s.len(),
        forall|j: int| 0 <= j < t.len() ==> #[trigger] t[j] == inert_of(prog, s[j]),
    ensures
        snaps(t, tr, c) == super::spec::inert_c(prog, snaps(s, tr, c)),
        verb_frames(prog, t),
{
    reveal(super::spec::verb_pc);
    let a = snaps(t, tr, c);
    let b = super::spec::inert_c(prog, snaps(s, tr, c));
    assert forall|j: int| 0 <= j < a.len() implies #[trigger] a[j] == b[j] by {
        assert(snap_mark(s[j]) is Some);
        assert(snaps(s, tr, c)[j] == super::spec::snap_of(s[j], tr, c));
    }
    assert(a =~= b);
    assert forall|j: int| 0 <= j < t.len() implies #[trigger] snap_mark(t[j]) is Some && (t[j] matches Frame::Group {
        kind,
        pc,
        aux,
        ..
    } ==> (kind == GroupKind::Atomic && (pc as int) < prog.insts@.len() && prog.insts@[pc as int] is AtomicStart) || (kind
        == GroupKind::Look && ((aux == LOOK_OPEN && look_gc_at(prog, pc as int)) || super::spec_napl::napl_frame(
        prog,
        pc as int,
        aux,
    ) || super::spec_scs::scs_vframe(prog, pc as int, aux))) || (kind == GroupKind::Verb && verb_frame_ok(prog, pc as int, aux)) || (kind == GroupKind::Recurse && (pc as int)
        < prog.insts@.len() && recurse_inst(prog.insts@[pc as int]))) by {
        assert(snap_mark(s[j]) is Some);
    }
}

/// What [`skip_name`] leaves when its search finds nothing, the attempt
/// may be re-run and no earlier `(*SKIP:NAME)` of it acted (VS-skipname,
/// part 2; #1949), from `a`, the
/// `(*SKIP:NAME)`'s frame popped and the trail undone, over the frames the
/// state model's verbs scan: `spec::skip_next`'s not-found arm, the
/// snapshots made inert, backtracking going on.
pub(crate) proof fn lemma_skip_unfound_snaps<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    r: Result<Backtrack, i32>,
    name: u32,
)
    requires
        verb_frames(*a.prog, a.stack_view()),
        skip_unfound(a, b, r, name),
        frame_skip(*a.prog, a.stack_view(), name) is NotFound,
        !a.state.no_rerun,
        a.state.skip_end != SKIP_ACTED,
        r is Ok,
        *b.prog == *a.prog,
    ensures
        r == Ok::<Backtrack, i32>(Backtrack::Continue),
        super::spec::skip_next(*a.prog, snaps_of(a), name) == super::spec::SkipNext::Back(snaps_of(b)),
        verb_frames(*b.prog, b.stack_view()),
{
    lemma_frame_skip(*a.prog, a.stack_view(), a.trail_view(), a.config(), name);
    lemma_inert_snaps(*a.prog, a.stack_view(), b.stack_view(), a.trail_view(), a.config());
}

/// Over the frames the state model's verbs scan ([`verb_frames`]),
/// [`frame_skip`] is the state model's search (`spec::skip_search`) of
/// their snapshots, whatever the trail and the state (VS-skipname).
pub(crate) proof fn lemma_frame_skip<U: CodeUnit>(prog: Program<U>, s: Seq<Frame>, tr: Seq<Undo>, c: Config, name: u32)
    requires
        verb_frames(prog, s),
    ensures
        frame_skip(prog, s, name) == skip_search(prog, snaps(s, tr, c), name),
    decreases s.len(),
{
    reveal(super::spec::verb_pc);
    if s.len() > 0 {
        let d = s.drop_last();
        let n = s.len() - 1;
        assert(s.last() == s[n]);
        lemma_verb_frames_drop(prog, s);
        let sn = snaps(s, tr, c);
        assert(snaps(d, tr, c) =~= sn.drop_last());
        assert(sn.last() == sn[n]);
        assert(snap_mark(s[n]) is Some);
        lemma_frame_skip(prog, d, tr, c, name);
    }
}

/// The frames below `k` of [`verb_frames`]'s frames are its too
/// (VS-skipname).
pub(crate) proof fn lemma_verb_frames_sub<U>(prog: Program<U>, s: Seq<Frame>, k: int)
    requires
        verb_frames(prog, s),
        0 <= k <= s.len(),
    ensures
        verb_frames(prog, s.subrange(0, k)),
    decreases s.len() - k,
{
    if k < s.len() {
        lemma_verb_frames_drop(prog, s);
        assert(s.drop_last().subrange(0, k) =~= s.subrange(0, k));
        lemma_verb_frames_sub(prog, s.drop_last(), k);
    } else {
        assert(s.subrange(0, k) =~= s);
    }
}

/// The most recent `(*MARK)` named as verb name `name` in `stack`,
/// passing through lookarounds but not an open recursion.
fn skip_to<U: CodeUnit>(prog: &Program<U>, stack: &[Frame], name: u32) -> (r: Result<SkipTo, i32>)
    ensures
        r matches Ok(SkipTo::Mark { at, .. }) ==> at < stack@.len(),
        r matches Ok(SkipTo::Call(i)) ==> i < stack@.len(),
        // VS-skipname: before any recursion's frame, what `frame_skip`
        // finds: the mark's frame, its instruction and position, with no
        // recursion's return passed, or nothing.
        r is Ok ==> (frame_skip(*prog, stack@, name) matches SkipFound::Mark(at) ==> (r matches Ok(SkipTo::Mark {
            at: a,
            pc,
            pos,
            returns,
        }) && a == at && returns == 0 && (stack@[at] matches Frame::Group { kind: GroupKind::Verb, pc: p, pos: q, .. } && p
            == pc && q == pos))),
        r is Ok && frame_skip(*prog, stack@, name) is NotFound ==> r matches Ok(SkipTo::NotFound),
{
    let wanted = c_name(verb_name(prog, name)?);
    proof {
        let w = prog.verb_names@[name as int]@;
        lemma_c_len(w, wanted@.len() as int);
        U::lemma_eq_spec();
    }
    let mut returns = 0usize;
    let mut i = stack.len();
    // VS-skipname: a recursion's frame passed, where `frame_skip` stops.
    let ghost mut seen = false;
    proof {
        assert(stack@.subrange(0, i as int) =~= stack@);
    }
    while i > 0
        invariant
            i <= stack@.len(),
            (name as int) < prog.verb_names@.len(),
            wanted@ == prog.verb_names@[name as int]@.subrange(0, c_len(prog.verb_names@[name as int]@) as int),
            !seen ==> returns == 0 && frame_skip(*prog, stack@, name) == frame_skip(*prog, stack@.subrange(0, i as int), name),
            seen ==> frame_skip(*prog, stack@, name) is Call,
        decreases i,
    {
        i -= 1;
        let ghost q = stack@.subrange(0, i + 1);
        proof {
            assert(q.drop_last() =~= stack@.subrange(0, i as int));
            assert(q.last() == stack@[i as int]);
        }
        let (kind, pc, pos, aux) = match stack.get(i) {
            Some(&Frame::Group { kind, pc, pos, aux, .. }) => (kind, pc, pos, aux),
            _ => continue,
        };
        match kind {
            GroupKind::Verb => {
                if let Role::Mark(n) = role(prog, pc, aux)? {
                    let got = c_name(verb_name(prog, n)?);
                    proof {
                        let w = prog.verb_names@[n as int]@;
                        lemma_c_len(w, got@.len() as int);
                        U::lemma_eq_spec();
                    }
                    if *got == *wanted {
                        proof {
                            assert forall|j: int| 0 <= j < got@.len() implies got@[j] == wanted@[j] by {
                                assert(<U as vstd::std_specs::cmp::PartialEqSpec>::eq_spec(&got@[j], &wanted@[j]));
                            }
                            assert(got@ =~= wanted@);
                            assert(names_match(*prog, n, name));
                        }
                        return Ok(SkipTo::Mark { at: i, pc, pos, returns });
                    }
                    proof {
                        if names_match(*prog, n, name) {
                            assert(got@ =~= wanted@);
                            assert forall|j: int| 0 <= j < got@.len() implies <U as vstd::std_specs::cmp::PartialEqSpec>::eq_spec(
                                &got@[j],
                                &wanted@[j],
                            ) by {
                                assert(got@[j] == wanted@[j]);
                            }
                        }
                    }
                }
            },
            GroupKind::Recurse => {
                proof {
                    seen = true;
                }
                match recurse_frame(prog, pc)? {
                    RecurseFrame::Return => returns = returns.checked_add(1).ok_or(INTERNAL)?,
                    RecurseFrame::Call => {
                        if returns > 0 {
                            returns -= 1;
                        } else {
                            return Ok(SkipTo::Call(i));
                        }
                    },
                }
            },
            GroupKind::Atomic | GroupKind::Look => {},
        }
    }
    Ok(SkipTo::NotFound)
}

/// Makes every `(*SKIP:NAME)` frame on `stack` inert.
fn make_inert<U>(prog: &Program<U>, stack: &mut [Frame]) -> (r: Result<(), i32>)
    ensures
        final(stack)@.len() == old(stack)@.len(),
        forall|j: int| 0 <= j < final(stack)@.len() ==> (#[trigger] final(stack)@[j] == old(stack)@[j]
            || (final(stack)@[j] matches Frame::Group { kind: GroupKind::Verb, .. } && old(stack)@[j] matches Frame::Group {
            kind: GroupKind::Verb,
            ..
        }) && mark(final(stack)@[j]) == mark(old(stack)@[j])),
        r is Ok ==> charged(final(stack)@) == charged(old(stack)@),
        // VS-skipname, part 2: exactly the active `(*SKIP:NAME)` frames
        // made inert.
        r is Ok ==> forall|j: int| 0 <= j < final(stack)@.len() ==> #[trigger] final(stack)@[j] == inert_of(*prog, old(stack)@[j]),
{
    let mut k: usize = 0;
    while k < stack.len()
        invariant
            stack@.len() == old(stack)@.len(),
            k <= stack@.len(),
            forall|j: int| 0 <= j < k ==> #[trigger] stack@[j] == inert_of(*prog, old(stack)@[j]),
            forall|j: int| k <= j < stack@.len() ==> #[trigger] stack@[j] == old(stack)@[j],
            forall|j: int| 0 <= j < stack@.len() ==> uncharged(#[trigger] stack@[j]) == uncharged(old(stack)@[j]),
            forall|j: int| 0 <= j < stack@.len() ==> (#[trigger] stack@[j] == old(stack)@[j]
                || (stack@[j] matches Frame::Group { kind: GroupKind::Verb, .. } && old(stack)@[j] matches Frame::Group {
                kind: GroupKind::Verb,
                ..
            }) && mark(stack@[j]) == mark(old(stack)@[j])),
        decreases stack@.len() - k,
    {
        if let Some(Frame::Group { kind: GroupKind::Verb, pc, aux, .. }) = stack.get_mut(k) {
            if let Role::SkipName(_) = role(prog, *pc, *aux)? {
                *aux = INERT;
            }
        }
        k += 1;
    }
    proof {
        lemma_charged_same(stack@, old(stack)@);
    }
    Ok(())
}

/// The instruction at `k` is a `(*SKIP:NAME)` (#1949).
pub(crate) open spec fn named_skip_at<U>(prog: Program<U>, k: int) -> bool {
    0 <= k < prog.insts@.len() && prog.insts@[k] matches Inst::Verb { verb: Verb::Skip, name: Some(_) }
}

/// Whether `prog` has a `(*SKIP:NAME)`: `exec_attempt` re-runs an attempt
/// (#1949) only for such a program, which no state model admits
/// ([`lemma_named_skip_unspecified`]).
pub(crate) fn has_named_skip<U>(prog: &Program<U>) -> (r: bool)
    ensures
        r ==> exists|k: int| #[trigger] named_skip_at(*prog, k),
{
    let mut k: usize = 0;
    while k < prog.insts.len()
        invariant
            k <= prog.insts@.len(),
        decreases prog.insts@.len() - k,
    {
        if let Inst::Verb { verb: Verb::Skip, name: Some(_) } = prog.insts[k] {
            proof {
                assert(named_skip_at(*prog, k as int));
            }
            return true;
        }
        k += 1;
    }
    false
}

/// A program with a `(*SKIP:NAME)` is none the state models admit
/// (`spec::specified`, `specified_c`, `specified_cv`, `specified_cm`), so
/// their answers say nothing of an attempt `exec_attempt` re-runs (#1949).
pub(crate) proof fn lemma_named_skip_unspecified<U>(prog: Program<U>, k: int)
    requires
        named_skip_at(prog, k),
    ensures
        !super::spec::specified(prog),
        !super::spec::specified_c(prog),
        !super::spec::specified_cv(prog),
        !super::spec::specified_cm(prog),
{
    super::spec::lemma_verb_kind_m(prog, k);
    assert(mark_name(prog, k) is None);
    if super::spec::specified(prog) {
        super::spec::lemma_specified_at(prog, k);
    }
    if super::spec::specified_cm(prog) {
        super::spec::lemma_specified_cm_at(prog, k);
    }
    if super::spec::specified_cv(prog) {
        super::spec::lemma_specified_cv_cm(prog);
        super::spec::lemma_specified_cm_at(prog, k);
    }
    if super::spec::specified_c(prog) {
        super::spec::lemma_specified_c_cl(prog);
        super::spec::lemma_specified_cl_cg(prog);
        super::spec::lemma_specified_cg_cv(prog);
        super::spec::lemma_specified_cv_cm(prog);
        super::spec::lemma_specified_cm_at(prog, k);
    }
}

/// Two stacks whose frames are pointwise alike in being [`uncharged`]
/// have as many charged frames.
proof fn lemma_charged_same(s: Seq<Frame>, t: Seq<Frame>)
    requires
        s.len() == t.len(),
        forall|j: int| 0 <= j < s.len() ==> uncharged(#[trigger] s[j]) == uncharged(t[j]),
    ensures
        charged(s) == charged(t),
    decreases s.len(),
{
    if s.len() > 0 {
        assert forall|j: int| 0 <= j < s.drop_last().len() implies uncharged(#[trigger] s.drop_last()[j])
            == uncharged(t.drop_last()[j]) by {
            assert(s.drop_last()[j] == s[j]);
            assert(t.drop_last()[j] == t[j]);
        }
        lemma_charged_same(s.drop_last(), t.drop_last());
        assert(uncharged(s.last()) == uncharged(t.last()));
    }
}

/// The index of the boundary frame for a verb at `verb_pc` backtracked onto
/// in `mode`, scanning down `stack` from below index `from`; `None` if the
/// verb acts on the whole attempt. `passed` counts recursion returns
/// already passed.
fn boundary<U>(
    prog: &Program<U>,
    stack: &[Frame],
    mode: Mode,
    verb_pc: usize,
    from: usize,
    passed: usize,
) -> (r: Result<Option<usize>, i32>)
    ensures
        r matches Ok(Some(i)) ==> i < from && i < stack@.len(),
        r matches Err(e) ==> e == INTERNAL,
        // VS-verbs, VS-recurse-b: from the top, with no recursion passed,
        // the boundary `frame_boundary` names.
        passed == 0 && from == stack@.len() && verbs_named(*prog, stack@) ==> (r matches Ok(Some(i)) ==> i as int
            == frame_boundary(*prog, stack@, mode is Then, verb_pc as int, 0)),
        passed == 0 && from == stack@.len() && verbs_named(*prog, stack@) ==> (r matches Ok(None) ==> frame_boundary(
            *prog,
            stack@,
            mode is Then,
            verb_pc as int,
            0,
        ) == -1),
        // VS-skipname: for any verb but `(*THEN)`, from below `from`, the
        // boundary `frame_boundary` names over the frames below `from`, as
        // `skip_name` scans from a mark's frame.
        passed == 0 && from <= stack@.len() && !(mode is Then) ==> (r matches Ok(Some(i)) ==> i as int == frame_boundary(
            *prog,
            stack@.subrange(0, from as int),
            false,
            verb_pc as int,
            0,
        )),
        passed == 0 && from <= stack@.len() && !(mode is Then) ==> (r matches Ok(None) ==> frame_boundary(
            *prog,
            stack@.subrange(0, from as int),
            false,
            verb_pc as int,
            0,
        ) == -1),
{
    let ghost then = mode is Then;
    let ghost on = passed == 0 && from <= stack@.len() && (then ==> from == stack@.len() && verbs_named(*prog, stack@));
    let ghost sub = stack@.subrange(0, from as int);
    let mut returns = passed;
    let mut group_ends = 0usize;
    let mut i = from;
    proof {
        if from == stack@.len() {
            assert(sub =~= stack@);
        }
    }
    while i > 0
        invariant
            i <= from,
            sub == stack@.subrange(0, from as int),
            from == stack@.len() ==> sub == stack@,
            on == (passed == 0 && from <= stack@.len() && (then ==> from == stack@.len() && verbs_named(*prog, stack@))),
            on ==> from <= stack@.len() && (then ==> from == stack@.len() && verbs_named(*prog, stack@)),
            on ==> frame_boundary(*prog, sub, then, verb_pc as int, 0) == boundary_at(
                *prog,
                stack@.subrange(0, i as int),
                then,
                verb_pc as int,
                group_ends as nat,
                returns as nat,
            ),
            then == mode is Then,
        decreases i,
    {
        i -= 1;
        proof {
            if on {
                let q = stack@.subrange(0, i + 1);
                assert(q.drop_last() =~= stack@.subrange(0, i as int));
                assert(q.last() == stack@[i as int]);
            }
        }
        let (kind, pc, aux) = match stack.get(i) {
            Some(&Frame::Group { kind, pc, aux, .. }) => (kind, pc, aux),
            _ => continue,
        };
        match kind {
            GroupKind::Atomic => {},
            GroupKind::Look => {
                if returns > 0 || aux != LOOK_OPEN {
                    continue;
                }
                let (look, end, cond) = look_at(prog, pc)?;
                let stops = mode == Mode::Then || look.negated || cond;
                proof {
                    if on {
                        assert(stops == look_stops(*prog, pc as int, then));
                    }
                }
                if stops && encloses(idx(pc)?, end, verb_pc) {
                    proof {
                        if on {
                            let q = stack@.subrange(0, i + 1);
                            assert(look_encl(*prog, pc as int, verb_pc as int));
                            assert(q.last() matches Frame::Group { kind: GroupKind::Look, pc: lp, aux: a, .. } && lp == pc && a == aux);
                            assert(frame_boundary(*prog, q, then, verb_pc as int, group_ends as nat) == i as int);
                            assert(frame_boundary(*prog, sub, then, verb_pc as int, 0) == i as int);
                        }
                    }
                    return Ok(Some(i));
                }
            },
            GroupKind::Recurse => match recurse_frame(prog, pc)? {
                RecurseFrame::Return => returns = returns.checked_add(1).ok_or(INTERNAL)?,
                RecurseFrame::Call => {
                    if returns > 0 {
                        returns -= 1;
                    } else {
                        proof {
                            if on {
                                let q = stack@.subrange(0, i + 1);
                                assert(call_pc(*prog, pc));
                                assert(frame_boundary(*prog, q, then, verb_pc as int, group_ends as nat) == i as int);
                            }
                        }
                        return Ok(Some(i));
                    }
                },
            },
            GroupKind::Verb => {
                if mode == Mode::Then {
                    match role(prog, pc, aux)? {
                        Role::GroupEnd => group_ends = group_ends.checked_add(1).ok_or(INTERNAL)?,
                        Role::Branch => {
                            if group_ends > 0 {
                                group_ends -= 1;
                            } else {
                                proof {
                                    if on {
                                        let q = stack@.subrange(0, i + 1);
                                        assert(verb_kind(*prog, pc as int) == Some(VerbKind::Branch));
                                        assert(boundary_at(*prog, q, then, verb_pc as int, group_ends as nat, returns as nat)
                                            == i as int);
                                    }
                                }
                                return Ok(Some(i));
                            }
                        },
                        _ => {},
                    }
                }
            },
        }
    }
    Ok(None)
}

/// Where `boundary`'s scan stands with `rets` returns counted
/// (VS-recurse-b): [`frame_boundary`] of the frames left, or inside the
/// recursions those returns closed, [`frame_boundary_in`].
pub(crate) open spec fn boundary_at<U>(prog: Program<U>, s: Seq<Frame>, then: bool, pc: int, ends: nat, rets: nat) -> int {
    if rets == 0 {
        frame_boundary(prog, s, then, pc, ends)
    } else {
        frame_boundary_in(prog, s, then, pc, ends, rets)
    }
}

/// Every verb frame of `s` is that of an unnamed verb as its verb pushed
/// it ([`role_of`]), or (VS-skipname, part 2) a `(*SKIP:NAME)`'s, active
/// or inert ([`verb_frame_ok`]).
pub(crate) open spec fn verbs_named<U>(prog: Program<U>, s: Seq<Frame>) -> bool {
    forall|i: int|
        0 <= i < s.len() ==> (#[trigger] s[i] matches Frame::Group { kind: GroupKind::Verb, pc, aux, .. } ==> verb_frame_ok(
            prog,
            pc as int,
            aux,
        ))
}

/// The [`Role`] of an unnamed verb's frame (VS-verbs).
spec fn role_of(k: VerbKind) -> Role {
    match k {
        VerbKind::Commit => Role::Commit,
        VerbKind::Prune => Role::Prune,
        VerbKind::Skip => Role::Skip,
        VerbKind::Then => Role::Then,
        VerbKind::Branch => Role::Branch,
        VerbKind::GroupEnd => Role::GroupEnd,
        // VS-mark-b: never `verb_kind`'s; its name is the frame's, not the
        // kind's.
        VerbKind::Mark => Role::Mark(0),
    }
}

/// Drops the frames above the boundary and lets the backtracking loop pop
/// it, or ends the attempt with the verb's outcome.
#[verifier::spinoff_prover]
fn unwind<U: CodeUnit>(m: &mut Machine<'_, '_, U>, mode: Mode, boundary: Option<usize>) -> (r: Result<
    Backtrack,
    i32,
>)
    requires
        old(m).window(),
        old(m).ext_ok(),
    ensures
        r is Ok ==> final(m).no_gain_len(old(m)),
        r matches Ok(b) ==> !(b is Resume) && !(b matches Backtrack::Done(Outcome::Match { .. })),
        // VS-verbs: what it decides, and over frames whose marks are in
        // order, the cut (`spec::vm_back_cv`'s), with no limit's error.
        r matches Ok(b) ==> b == match boundary {
            Some(_) => Backtrack::Continue,
            None => Backtrack::Done(mode_out(mode)),
        },
        super::spec_scs::no_rs_frames(old(m).stack_view()) && marks_sorted(old(m).stack_view(), old(m).trail_view().len() as int) && (boundary matches Some(b) ==> b < old(
            m,
        ).stack_view().len()) ==> (r is Ok ==> unwound(old(m), final(m), keep_of(boundary))) && (r matches Err(e)
            ==> !super::exec::limit_code(e)),
        // VS-recurse-b: each recursion frame dropped moves the register as
        // `recurse::backtrack` does, so the records keep agreeing.
        super::spec_scs::no_rs_frames(old(m).stack_view()) && marks_sorted(old(m).stack_view(), old(m).trail_view().len() as int) && (boundary matches Some(b) ==> b < old(
            m,
        ).stack_view().len()) && super::exec::rec_ok(old(m)) && frames_kept(*old(m).prog, old(m).stack_view()) ==> (r is Ok ==> super::exec::rec_ok(
            final(m),
        )),
        // #2122: with no boundary, over frames with no retry frame
        // (restore frames among them), no limit's error.
        boundary is None && super::spec_scs::no_retry(old(m).stack_view()) ==> (r matches Err(e) ==> !super::exec::limit_code(e)),
{
    // #1879: its context, under max-share once `Machine` grew a field.
    hide(super::exec::undo_within);
    let keep = match boundary {
        Some(b) => b.checked_add(1).ok_or(INTERNAL)?,
        None => 0,
    };
    let ghost on = super::spec_scs::no_rs_frames(old(m).stack_view()) && marks_sorted(old(m).stack_view(), old(m).trail_view().len() as int) && (boundary matches Some(b) ==> b
        < old(m).stack_view().len());
    let ghost onr = on && super::exec::rec_ok(old(m)) && frames_kept(*old(m).prog, old(m).stack_view());
    let ghost ond = boundary is None && super::spec_scs::no_retry(old(m).stack_view());
    proof {
        if on {
            assert(old(m).stack_view().subrange(0, old(m).stack_view().len() as int) =~= old(m).stack_view());
            assert(snaps_of(old(m)).subrange(0, old(m).stack_view().len() as int) =~= snaps_of(old(m)));
        }
    }
    // (A `while let Some(top) = len.checked_sub(1) && top >= keep` loop.)
    loop
        invariant
            m.window(),
            m.ext_ok(),
            m.no_gain_len(old(m)),
            keep == keep_of(boundary),
            on == (super::spec_scs::no_rs_frames(old(m).stack_view()) && marks_sorted(old(m).stack_view(), old(m).trail_view().len() as int) && (boundary matches Some(b) ==> b
                < old(m).stack_view().len())),
            on ==> keep <= m.stack_view().len() && unwound(old(m), m, m.stack_view().len() as int),
            onr == (on && super::exec::rec_ok(old(m)) && frames_kept(*old(m).prog, old(m).stack_view())),
            onr ==> super::exec::rec_ok(m),
            ond == (boundary is None && super::spec_scs::no_retry(old(m).stack_view())),
            ond ==> super::spec_scs::no_retry(m.stack_view()),
        ensures
            m.stack_view().len() <= keep,
        decreases m.state.stack@.len(),
    {
        let top = match m.state.stack.len().checked_sub(1) {
            Some(t) => t,
            None => break,
        };
        if top < keep {
            break;
        }
        let ghost before = *m;
        // (`let Some(frame) = m.state.stack.pop() else`.)
        let frame = match m.state.stack.pop() {
            Some(f) => f,
            None => return Err(INTERNAL),
        };
        layouts();
        proof {
            lemma_charged_pop(before.state.stack@);
            before.lemma_ext_pop(before.state.stack@);
            lemma_mul_add(m.state.stack@.len() as int, 1, vstd::layout::size_of::<Frame>() as int);
            if m.partial != PartialMode::Hard {
                lemma_pop_wt(m.prog, m.whole@, m.input.at as int, before.state.stack@);
                if wt_prog(m.prog) {
                    lemma_log_pop_frame(m.prog, before.state.stack@, m.state.trail@, m.state.open_look);
                }
            }
        }
        let ghost popped = *m;
        proof {
            assert(popped.same_ext(&before));
            if on {
                let n = before.stack_view().len() - 1;
                assert(frame == before.stack_view().last());
                assert(before.stack_view().last() == before.stack_view()[n]);
                assert(snap_mark(frame) is Some);
                lemma_unwind_pop(&before, &popped);
            }
            if ond {
                // #2122: no retry frame popped, none left.
                let n = before.stack_view().len() - 1;
                assert(before.stack_view().last() == before.stack_view()[n]);
                super::spec_scs::lemma_no_retry_sub(before.stack_view(), 0);
            }
        }
        m.undo_to(frame.trail())?;
        let ghost u = *m;
        proof {
            if on {
                super::exec::lemma_elem_bytes_le(
                    popped.state.stack@.len() as int,
                    before.state.stack@.len() as int,
                    vstd::layout::size_of::<Frame>() as int,
                );
                assert(popped.core_need() <= before.core_need());
                lemma_unwind_undone(&old(m), &before, &popped, &u);
            }
            if onr {
                // VS-recurse-b: the frame dropped and its snapshot.
                reveal(Machine::undone);
                assert(u.same_ext(&before));
                assert(frame == before.stack_view().last());
                assert(snaps_of(&u) =~= snaps_of(&before).drop_last());
                if !(frame is Group) {
                    super::exec::lemma_rec_ok_drop(&before, &u, &u, &u, frame);
                }
            }
        }
        if let Frame::Group { .. } = frame {
            proof {
                if on {
                    assert(before.stack_view() == old(m).stack_view().subrange(0, top + 1));
                }
            }
            unwind_group(m, frame, top, Ghost(*old(m)), Ghost(before), Ghost(on), Ghost(onr))?;
        }
    }
    proof {
        if on {
            assert(m.stack_view().len() == keep);
            assert(unwound(old(m), m, keep as int));
        }
    }
    Ok(match boundary {
        Some(_) => Backtrack::Continue,
        None => Backtrack::Done(mode.outcome()),
    })
}

/// [`unwind`]'s step over a group frame it has popped and undone: the
/// group's own backtracking, then the cut to `top` (#1879: a query of its
/// own, which keeps `unwind` under max-share once `Machine` grew a field).
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
fn unwind_group<'a, 's, U: CodeUnit>(
    m: &mut Machine<'a, 's, U>,
    frame: Frame,
    top: usize,
    Ghost(o): Ghost<Machine<'a, 's, U>>,
    Ghost(before): Ghost<Machine<'a, 's, U>>,
    Ghost(on): Ghost<bool>,
    Ghost(onr): Ghost<bool>,
) -> (r: Result<(), i32>)
    requires
        frame is Group,
        old(m).window(),
        old(m).ext_ok(),
        old(m).no_gain_len(&o),
        old(m).pushable(frame),
        old(m).ext_pushable(frame),
        before.stack_view().len() == top + 1,
        frame == before.stack_view().last(),
        old(m).stack_view() == before.stack_view().drop_last(),
        on ==> {
            &&& super::spec_scs::no_rs_frames(o.stack_view())
            &&& marks_sorted(before.stack_view(), before.trail_view().len() as int)
            &&& top < o.stack_view().len()
            &&& before.stack_view() == o.stack_view().subrange(0, top + 1)
            &&& unwound(&o, old(m), old(m).stack_view().len() as int)
        },
        onr ==> {
            &&& on
            &&& super::exec::rec_ok(&before)
            &&& frames_kept(*o.prog, o.stack_view())
            &&& old(m).same_ext(&before)
            &&& *old(m).prog == *before.prog
            &&& snaps_of(old(m)) == snaps_of(&before).drop_last()
        },
    ensures
        r is Ok ==> {
            &&& final(m).window()
            &&& final(m).ext_ok()
            &&& final(m).no_gain_len(&o)
            &&& final(m).state.stack@.len() <= top
            &&& on ==> top <= final(m).stack_view().len() && unwound(&o, final(m), final(m).stack_view().len() as int)
            &&& onr ==> super::exec::rec_ok(final(m))
        },
        on ==> (r matches Err(e) ==> !super::exec::limit_code(e)),
        // #2122: no retry frame, no limit's error, and none left.
        !(frame matches Frame::Group { kind: GroupKind::Look, aux, .. } && groups::RETRY <= aux) ==> (r matches Err(e)
            ==> !super::exec::limit_code(e)),
        !(frame matches Frame::Group { kind: GroupKind::Look, aux, .. } && groups::RETRY <= aux)
            && super::spec_scs::no_retry(old(m).stack_view()) ==> (r is Ok ==> super::spec_scs::no_retry(final(m).stack_view())),
{
    let ghost u = *m;
    if let Frame::Group { kind, .. } = frame {
        // The decision is ignored: matching does not resume here.
        match kind {
            GroupKind::Atomic | GroupKind::Look => {
                groups::backtrack(m, frame)?;
            },
            GroupKind::Recurse => {
                proof {
                    // VS-recurse-b: what the state model reads is kept
                    // (`recurse::rec_backed`), and no error is a limit's.
                    reveal(recurse::rec_backed);
                    assert(u.ext_pushable(frame));
                }
                recurse::backtrack(m, frame)?;
            },
            GroupKind::Verb => {},
        }
        let ghost g = *m;
        proof {
            if on {
                let n = before.stack_view().len() - 1;
                assert(before.stack_view().last() == before.stack_view()[n]);
                assert(snap_mark(before.stack_view()[n]) is Some);
                assert(g.state.stack@ == u.state.stack@);
                assert(g.state.stack@.subrange(0, top as int) =~= g.state.stack@);
            }
        }
        m.cut_to(top);
        proof {
            // #2122: a frame but a retry frame keeps the stack, so none
            // is left.
            if !(frame matches Frame::Group { kind: GroupKind::Look, aux, .. } && groups::RETRY <= aux)
                && super::spec_scs::no_retry(u.stack_view()) {
                reveal(recurse::rec_backed);
                if let Frame::Group { kind: GroupKind::Look, aux, pos, .. } = frame {
                    if groups::scs_frame(aux) {
                        assert(groups::scs::scs_restored(&u, &g, pos as int, aux));
                        reveal(groups::scs::scs_restored);
                    }
                }
                assert(g.state.stack@ == u.state.stack@);
                super::spec_scs::lemma_no_retry_sub(u.stack_view(), top as int);
                assert(u.stack_view().subrange(0, top as int) =~= u.stack_view());
            }
            if on {
                // VS-scs: no restore frame, so the view is kept.
                assert(frame == o.stack_view()[top as int]);
                lemma_unwind_group(&o, &before, &u, &g, &*m, frame, top as int);
            }
            if onr && !super::spec::no_recurse(*m.prog) {
                assert(frame == o.stack_view()[top as int]);
                lemma_unwind_kept(*o.prog, o.stack_view(), top as int, frame, &u, &g);
                assert(snaps_of(&*m) =~= snaps_of(&before).drop_last());
                super::exec::lemma_rec_ok_drop(&before, &u, &g, &*m, frame);
            }
        }
    }
    Ok(())
}

/// [`unwind`] drops a frame of `verb_frames`' kinds at `top` of `s`
/// (VS-recurse-b): an atomic group's leaves the machine as it was and an
/// open lookaround's keeps the state (`assert::backtrack`,
/// `look_backed`), so a frame that is not a recursion's keeps the records
/// and the register.
proof fn lemma_unwind_kept<'a, 's, U: CodeUnit>(
    prog: Program<U>,
    s: Seq<Frame>,
    top: int,
    frame: Frame,
    u: &Machine<'a, 's, U>,
    g: &Machine<'a, 's, U>,
)
    requires
        frames_kept(prog, s),
        0 <= top < s.len(),
        s[top] == frame,
        frame is Group,
        frame matches Frame::Group { kind: GroupKind::Atomic, .. } ==> *g == *u,
        frame matches Frame::Group { kind: GroupKind::Look, aux, .. } ==> (aux == groups::OPEN ==> *g.state == *u.state),
        frame matches Frame::Group { kind: GroupKind::Verb, .. } ==> *g == *u,
        !super::spec::no_recurse(prog),
    ensures
        !recurse::is_rec(frame) ==> g.same_ext(u),
{
    reveal(frames_kept);
    assert(snap_mark(s[top]) is Some);
    // BT-napl-verb: a closed frame only in a program with no recursion.
    if super::spec_napl::napl_prog(prog) {
        super::spec_napl::lemma_napl_prog(prog);
    }
    // #2122: and a scan_substring's frame.
    if super::spec_scs::scs_prog(prog) {
        super::spec_scs::lemma_scs_prog(prog);
    }
}

/// The frames [`unwind`] drops keep the records (VS-recurse-b): those
/// of [`verb_frames`], opaque so that `unwind`'s loop does not unfold
/// them ([`lemma_unwind_kept`]).
#[verifier::opaque]
pub(crate) open spec fn frames_kept<U>(prog: Program<U>, s: Seq<Frame>) -> bool {
    verb_frames(prog, s)
}

/// [`verb_frames`] gives [`frames_kept`].
proof fn lemma_frames_kept<U>(prog: Program<U>, s: Seq<Frame>)
    requires
        verb_frames(prog, s),
    ensures
        frames_kept(prog, s),
{
    reveal(frames_kept);
}

/// How many frames [`unwind`] keeps for `boundary`.
pub(crate) open spec fn keep_of(boundary: Option<usize>) -> int {
    match boundary {
        Some(b) => b + 1,
        None => 0,
    }
}

/// The outcome of a verb backtracked onto with no boundary, in `mode`.
spec fn mode_out(mode: Mode) -> Outcome {
    match mode {
        Mode::Commit => Outcome::Commit,
        Mode::Prune | Mode::Then => Outcome::Prune,
        Mode::Skip(to) => Outcome::Skip { to },
    }
}

/// [`unwind`]'s pop of its top frame from `before` as `popped`: the frames
/// below it, the state as it was.
proof fn lemma_unwind_pop<'a, 's, U: CodeUnit>(before: &Machine<'a, 's, U>, popped: &Machine<'a, 's, U>)
    requires
        before.stack_view().len() > 0,
        popped.stack_view() == before.stack_view().drop_last(),
        popped.state.trail@ == before.state.trail@,
        popped.state.regs@ == before.state.regs@,
        popped.state.slots@ == before.state.slots@,
        popped.state.start == before.state.start,
        popped.state.mark == before.state.mark,
        popped.pc == before.pc && popped.pos == before.pos,
    ensures
        popped.config() == before.config(),
{
}

/// [`unwind`]'s frame popped and the trail undone to its mark, from
/// `before` to `u`: the frames below it with their snapshots, in order.
proof fn lemma_unwind_undone<'a, 's, U: CodeUnit>(
    old: &Machine<'a, 's, U>,
    before: &Machine<'a, 's, U>,
    popped: &Machine<'a, 's, U>,
    u: &Machine<'a, 's, U>,
)
    requires
        unwound(old, before, before.stack_view().len() as int),
        before.stack_view().len() > 0,
        popped.stack_view() == before.stack_view().drop_last(),
        popped.config() == before.config(),
        popped.state.trail@ == before.state.trail@,
        u.undone(popped, super::spec::mark_of(before.stack_view().last())),
        u.stack_view() == popped.stack_view(),
        u.prog == before.prog && u.input == before.input && u.whole == before.whole && u.floor == before.floor
            && u.true_end_extra == before.true_end_extra && u.in_scs == before.in_scs,
        back_counted(old, u, 0),
    ensures
        unwound(old, u, u.stack_view().len() as int),
{
    reveal(Machine::undone);
    let st = before.stack_view();
    let tr = before.trail_view();
    let c = before.config();
    super::spec::lemma_snaps_pop(st, tr, c);
    let mk = super::spec::mark_of(st.last());
    assert(tr.subrange(0, mk) =~= u.trail_view()) by {
        if tr.len() <= mk {
            assert(tr.subrange(0, mk) =~= tr);
        }
    }
    let n = u.stack_view().len() as int;
    assert(u.stack_view() =~= old.stack_view().subrange(0, n));
    assert(snaps_of(u) =~= snaps_of(old).subrange(0, n));
}

/// [`unwind`]'s group frame `frame` left to its owner from `u` to `g`
/// (the decision ignored) and the stack cut to its length as `after`: the
/// state, the frames and the trail as they were.
proof fn lemma_unwind_group<'a, 's, U: CodeUnit>(
    old: &Machine<'a, 's, U>,
    before: &Machine<'a, 's, U>,
    u: &Machine<'a, 's, U>,
    g: &Machine<'a, 's, U>,
    after: &Machine<'a, 's, U>,
    frame: Frame,
    top: int,
)
    requires
        unwound(old, u, u.stack_view().len() as int),
        u.stack_view().len() + 1 == before.stack_view().len(),
        marks_sorted(before.stack_view(), before.trail_view().len() as int),
        frame == before.stack_view().last(),
        frame is Group,
        // VS-scs: no restore frame, nor (VS-vlb part 2) a retry frame
        // (`unwind`'s `spec_scs::no_rs_frames`, read here at the frame).
        super::spec_scs::no_rs_frames(old.stack_view()),
        0 <= top < old.stack_view().len(),
        frame == old.stack_view()[top],
        frame matches Frame::Group { kind: GroupKind::Atomic, .. } ==> *g == *u,
        frame matches Frame::Group { kind: GroupKind::Verb, .. } ==> *g == *u,
        frame matches Frame::Group { kind: GroupKind::Look, pc, pos, aux, .. } ==> (aux == LOOK_OPEN ==> groups::group_kept(u, g)
            && *g.state == *u.state && *g.budget == *u.budget),
        // VS-napl: a closed frame is left as it is.
        frame matches Frame::Group { kind: GroupKind::Look, aux, .. } && aux == 1 ==> *g == *u,
        frame matches Frame::Group { kind: GroupKind::Recurse, .. } ==> recurse::rec_backed(
            u,
            g,
            Ok::<Backtrack, i32>(Backtrack::Continue),
            frame,
        ),
        after.state.stack@ == g.state.stack@,
        after.state.trail@ == g.state.trail@,
        after.state_kept(g),
        *after.budget == *g.budget,
        after.prog == g.prog,
        after.core_need() <= g.core_need(),
        after.whole == g.whole && after.floor == g.floor && after.true_end_extra == g.true_end_extra,
    ensures
        unwound(old, after, after.stack_view().len() as int),
{
    // VS-scs: no restore frame; VS-vlb part 2: no retry frame.
    assert(!(frame matches Frame::Group { kind, aux, .. } && kind == GroupKind::Look && groups::SCS <= aux));
    reveal(recurse::rec_backed);
    let n = before.stack_view().len() - 1;
    assert(before.stack_view().last() == before.stack_view()[n]);
    assert(snap_mark(before.stack_view()[n]) is Some);
    assert(g.state.stack@ == u.state.stack@ && g.state.trail@ == u.state.trail@);
    assert(g.state.regs@ == u.state.regs@ && g.state.slots@ == u.state.slots@ && g.state.start == u.state.start);
    assert(after.config().regs =~= u.config().regs);
    assert(after.config().slots =~= u.config().slots);
    assert(super::spec::same_state(after.config(), u.config()));
    super::spec::lemma_snaps_state(after.stack_view(), after.trail_view(), after.config(), u.config());
}

/// Popping the top frame takes off one charged frame, or none.
proof fn lemma_charged_pop(s: Seq<Frame>)
    requires
        s.len() > 0,
    ensures
        charged(s.drop_last()) <= charged(s),
{
}

/// What the verb frame with instruction `pc` and `aux` is.
fn role<U>(prog: &Program<U>, pc: u32, aux: usize) -> (r: Result<Role, i32>)
    ensures
        aux == ACTIVE && verb_kind(*prog, pc as int) is Some ==> (r is Ok ==> r == Ok::<Role, i32>(role_of(
            verb_kind(*prog, pc as int)->0,
        ))),
        // VS-mark-b (part 2): over the run with marks' kinds, a mark-setting
        // verb's frame among them, a `(*MARK)`'s a mark's role.
        aux == ACTIVE && verb_kind_m(*prog, pc as int) is Some ==> (r is Ok ==> if verb_kind_m(*prog, pc as int)->0 is Mark {
            r matches Ok(Role::Mark(_))
        } else {
            r == Ok::<Role, i32>(role_of(verb_kind_m(*prog, pc as int)->0))
        }),
        // VS-skipname: a `(*MARK)`'s frame, and only an active one, is a
        // mark's with its name, and a `(*SKIP:NAME)`'s active frame is a
        // named skip's.
        r matches Ok(Role::Mark(n)) ==> aux == ACTIVE && mark_only(*prog, pc as int) == Some(n),
        aux == ACTIVE && mark_only(*prog, pc as int) is Some ==> (r is Ok ==> r == Ok::<Role, i32>(
            Role::Mark(mark_only(*prog, pc as int)->0),
        )),
        aux == ACTIVE && skip_named(*prog, pc as int) is Some ==> (r is Ok ==> r == Ok::<Role, i32>(
            Role::SkipName(skip_named(*prog, pc as int)->0),
        )),
        // VS-skipname, part 2: and only an active `(*SKIP:NAME)`'s frame is.
        r matches Ok(Role::SkipName(_)) ==> aux == ACTIVE && skip_named(*prog, pc as int) is Some,
        // An inert frame's role is `Inert`.
        aux == INERT ==> r == Ok::<Role, i32>(Role::Inert),
        r matches Err(e) ==> e == INTERNAL,
{
    match aux {
        ACTIVE => {},
        INERT => return Ok(Role::Inert),
        _ => return Err(INTERNAL),
    }
    let (verb, name) = match prog.insts.get(idx(pc)?) {
        Some(&Inst::Verb { verb, name }) => (verb, name),
        _ => return Err(INTERNAL),
    };
    Ok(match (verb, name) {
        (Verb::Mark, Some(n)) => Role::Mark(n),
        (Verb::Commit, _) => Role::Commit,
        (Verb::Prune, _) => Role::Prune,
        (Verb::Skip, None) => Role::Skip,
        (Verb::Skip, Some(n)) => Role::SkipName(n),
        (Verb::Then, _) => Role::Then,
        (Verb::ThenBranch, _) => Role::Branch,
        (Verb::ThenGroupEnd, _) => Role::GroupEnd,
        // Neither pushes a frame.
        (Verb::Accept, _) | (Verb::Mark, None) => return Err(INTERNAL),
    })
}

/// The `LookStart` at `pc`: the assertion, its `LookEnd` index and whether
/// it is a condition.
fn look_at<U>(prog: &Program<U>, pc: u32) -> (r: Result<(Look, usize, bool), i32>)
    ensures
        r matches Ok((_, end, _)) ==> (pc as int) < prog.insts@.len() && prog.insts@[pc as int] is LookStart && end
            == body_end(prog.insts@[pc as int]),
        r matches Ok((look, end, cond)) ==> prog.insts@[pc as int] matches Inst::LookStart { look: l, end: e, cond_no } && l == look
            && end == e && cond == (cond_no is Some),
        r matches Err(e) ==> e == INTERNAL,
{
    match prog.insts.get(idx(pc)?) {
        Some(&Inst::LookStart { look, end, cond_no }) => Ok((look, idx(end)?, cond_no.is_some())),
        _ => Err(INTERNAL),
    }
}

/// True if the instruction at `verb_pc` is inside the lookaround body
/// between `start` and `end`.
fn encloses(start: usize, end: usize, verb_pc: usize) -> (r: bool)
    ensures
        r == (start < verb_pc && verb_pc < end),
{
    start < verb_pc && verb_pc < end
}

/// Classifies a `Recurse` frame by its instruction.
fn recurse_frame<U>(prog: &Program<U>, pc: u32) -> (r: Result<RecurseFrame, i32>)
    ensures
        r matches Err(e) ==> e == INTERNAL,
        r matches Ok(k) ==> (k == RecurseFrame::Call) == call_pc(*prog, pc),
{
    match prog.insts.get(idx(pc)?) {
        Some(Inst::Recurse { .. }) => Ok(RecurseFrame::Call),
        Some(Inst::GroupEnd { .. }) => Ok(RecurseFrame::Return),
        _ => Err(INTERNAL),
    }
}

/// The first `GroupEnd { group }` in `insts` at or after `from`
/// (`position` over `insts[from..]`, offset by `from`).
fn group_end_from(insts: &[Inst], from: usize, group: u32) -> (r: Option<usize>)
    ensures
        r matches Some(k) ==> from <= k < insts@.len() && insts@[k as int] == (Inst::GroupEnd { group }),
        // VS-accept-b: the first one.
        r matches Some(k) ==> forall|j: int| from <= j < k ==> #[trigger] insts@[j] != (Inst::GroupEnd { group }),
        r is None ==> forall|j: int| from <= j < insts@.len() ==> #[trigger] insts@[j] != (Inst::GroupEnd { group }),
{
    let mut k = from;
    while k < insts.len()
        invariant
            from <= k,
            forall|j: int| from <= j < k ==> #[trigger] insts@[j] != (Inst::GroupEnd { group }),
        decreases insts@.len() - k,
    {
        if let Some(&Inst::GroupEnd { group: g }) = insts.get(k) {
            if g == group {
                return Some(k);
            }
        }
        k += 1;
    }
    None
}

/// The `GroupEnd` of the group that the `Recurse` instruction at `pc`
/// calls: the first one after the group's start, else the first one
/// anywhere.
fn group_end<U>(prog: &Program<U>, pc: u32) -> (r: Result<usize, i32>)
    ensures
        r matches Ok(k) ==> k < prog.insts@.len(),
        // VS-accept-b: the state model's return target.
        r matches Ok(k) ==> k as int == accept_ret(*prog, pc as int),
        r matches Err(e) ==> e == INTERNAL,
{
    let (group, target) = match prog.insts.get(idx(pc)?) {
        Some(&Inst::Recurse { group, target, .. }) => (group, target),
        _ => return Err(INTERNAL),
    };
    let start = idx(target)?;
    let mut found = None;
    if start <= prog.insts.len() {
        found = group_end_from(&prog.insts, start, group);
    }
    proof {
        match found {
            Some(k) => lemma_end_from_some(*prog, start as int, k as int, group),
            None => lemma_end_from_none(*prog, start as int, group),
        }
    }
    if found.is_none() {
        found = group_end_from(&prog.insts, 0, group);
        proof {
            match found {
                Some(k) => lemma_end_from_some(*prog, 0, k as int, group),
                None => {},
            }
        }
    }
    found.ok_or(INTERNAL)
}

/// Verb name `n`, in code units.
fn verb_name<U>(prog: &Program<U>, n: u32) -> (r: Result<&[U], i32>)
    ensures
        // VS-skipname: the name's code units.
        r matches Ok(s) ==> (n as int) < prog.verb_names@.len() && s@ == prog.verb_names@[n as int]@,
        r matches Err(e) ==> e == INTERNAL,
{
    match prog.verb_names.get(idx(n)?) {
        Some(name) => Ok(name.as_slice()),
        None => Err(INTERNAL),
    }
}

/// A verb name up to its first zero code unit. Upstream finds the mark of
/// a `(*SKIP:NAME)` with `PRIV(strcmp)`, which stops at a NUL, so `n\0x`
/// names the mark `n` (#315); the mark it reports keeps its whole name.
fn c_name<U: CodeUnit>(name: &[U]) -> (r: &[U])
    ensures
        r@.len() <= name@.len(),
        r@ == name@.subrange(0, r@.len() as int),
        forall|i: int| 0 <= i < r@.len() ==> (#[trigger] name@[i]).spec_value() != 0,
        r@.len() < name@.len() ==> name@[r@.len() as int].spec_value() == 0,
{
    // (`name.iter().position(..).unwrap_or(name.len())`.)
    let mut end: usize = 0;
    while end < name.len() && name[end].value() != 0
        invariant
            end <= name@.len(),
            forall|i: int| 0 <= i < end ==> (#[trigger] name@[i]).spec_value() != 0,
        decreases name@.len() - end,
    {
        end += 1;
    }
    vstd::slice::slice_subrange(name, 0, end)
}

/// A `u32` operand as an index.
fn idx(v: u32) -> (r: Result<usize, i32>)
    ensures
        r matches Ok(i) ==> i == v,
        r matches Err(e) ==> e == INTERNAL,
{
    usize::try_from(v).map_err(|_| INTERNAL)
}

} // verus!

// The census check for `spec::ctx_ok` (VS-verbs-b, #1400): every program
// of upstream's testinput 1 and 2 with an unnamed verb, of the kinds
// `spec::specified_cv` admits, has a context map. `ctx_map` builds one by
// following the run's moves from instruction 0, and `ctx_at` checks
// `spec::ctx_at`'s rules for every instruction, as the spec states them.
#[cfg(test)]
// Casts between usize and i64 of instruction indices, at most the
// program's length; an i64 index is checked non-negative before it
// becomes a usize.
#[allow(
    clippy::cast_possible_wrap,
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss
)]
mod ctx_census {
    use super::super::prog::{Inst, Program, Verb};
    use crate::linear::native::btenc::{look_g_x, look1_x};

    fn kind<U>(p: &Program<U>, k: i64) -> Option<Verb> {
        if k < 0 || k as usize >= p.insts.len() {
            return None;
        }
        match p.insts[k as usize] {
            Inst::Verb { verb, name: None }
                if matches!(
                    verb,
                    Verb::Commit
                        | Verb::Prune
                        | Verb::Skip
                        | Verb::Then
                        | Verb::ThenBranch
                        | Verb::ThenGroupEnd
                ) =>
            {
                Some(verb)
            }
            _ => None,
        }
    }

    fn look_g<U>(p: &Program<U>, s: i64) -> bool {
        s >= 0 && look_g_x(p, s as usize)
    }

    fn opener<U>(p: &Program<U>, o: i64) -> bool {
        look_g(p, o)
            || (o >= 0
                && (o as usize) < p.insts.len()
                && matches!(p.insts[o as usize], Inst::AtomicStart))
            || kind(p, o) == Some(Verb::ThenBranch)
    }

    fn in_look<U>(p: &Program<U>, s: i64, k: i64) -> bool {
        look_g(p, s)
            && match p.insts[s as usize] {
                Inst::LookStart { end, .. } => s < k && k <= end as i64,
                _ => false,
            }
    }

    // `spec::at_ctx`.
    fn at_ctx<U>(p: &Program<U>, ctx: &[i64], o: i64, pc: i64) -> bool {
        if kind(p, pc) == Some(Verb::ThenGroupEnd) {
            kind(p, o) == Some(Verb::ThenBranch) && at_ctx(p, ctx, ctx[o as usize], pc + 1)
        } else {
            pc >= 0 && (pc as usize) < ctx.len() && o == ctx[pc as usize]
        }
    }

    // The moves from `k`: (the context they carry, where they go).
    fn moves<U>(p: &Program<U>, ctx: &[i64], k: usize) -> Option<Vec<(i64, i64)>> {
        let o = ctx[k];
        let ki = k as i64;
        Some(match p.insts[k] {
            Inst::Jump(t) => vec![(o, t as i64)],
            Inst::Split { first, second } => vec![(o, first as i64), (o, second as i64)],
            Inst::Fail | Inst::Match | Inst::LookEnd => vec![],
            Inst::RepeatOne { .. } => vec![(o, ki + 2)],
            Inst::AtomicStart => vec![(ki, ki + 1)],
            Inst::AtomicEnd => {
                if o < 0 || !matches!(p.insts[o as usize], Inst::AtomicStart) {
                    return None;
                }
                vec![(ctx[o as usize], ki + 1)]
            }
            Inst::LookStart { end, .. } => {
                if look_g(p, ki) {
                    vec![(ki, ki + 1), (ki, end as i64), (o, end as i64 + 1)]
                } else if look1_x(p, k) {
                    vec![(o, ki + 3)]
                } else {
                    vec![]
                }
            }
            Inst::Verb { .. } => match kind(p, ki) {
                Some(Verb::ThenBranch) => vec![(ki, ki + 1)],
                Some(Verb::ThenGroupEnd) | None => vec![],
                Some(_) => vec![(o, ki + 1)],
            },
            _ => vec![(o, ki + 1)],
        })
    }

    // `spec::ctx_at` at `k`.
    fn ctx_at<U>(p: &Program<U>, ctx: &[i64], k: usize) -> bool {
        let o = ctx[k];
        let ki = k as i64;
        if !(-1 <= o && o < ki) || (o >= 0 && !opener(p, o)) {
            return false;
        }
        for s in 0..p.insts.len() as i64 {
            let rhs = (s == o && look_g(p, s)) || (o >= 0 && in_look(p, s, o));
            if in_look(p, s, ki) != rhs {
                return false;
            }
        }
        if let Inst::LookStart { end, .. } = p.insts[k] {
            if look_g(p, ki) {
                return at_ctx(p, ctx, ki, ki + 1)
                    && ctx[end as usize] == ki
                    && at_ctx(p, ctx, o, end as i64 + 1);
            }
        }
        match moves(p, ctx, k) {
            Some(m) => m.iter().all(|&(c, t)| at_ctx(p, ctx, c, t)),
            None => false,
        }
    }

    // Records that control reaches `pc` in context `o` (`at_ctx`), or
    // fails on a clash.
    fn reach<U>(
        p: &Program<U>,
        ctx: &mut [i64],
        set: &mut [bool],
        work: &mut Vec<usize>,
        o: i64,
        pc: i64,
    ) -> bool {
        if pc < 0 || pc as usize >= ctx.len() {
            return false;
        }
        if kind(p, pc) == Some(Verb::ThenGroupEnd) {
            if kind(p, o) != Some(Verb::ThenBranch) {
                return false;
            }
            return reach(p, ctx, set, work, ctx[o as usize], pc + 1);
        }
        let i = pc as usize;
        if set[i] {
            return ctx[i] == o;
        }
        ctx[i] = o;
        set[i] = true;
        work.push(i);
        true
    }

    // A context map for `p` that `ctx_at` holds of everywhere, if the
    // moves from 0 (and from each instruction they do not reach) build one.
    fn ctx_map<U>(p: &Program<U>) -> Option<Vec<i64>> {
        let n = p.insts.len();
        let mut ctx = vec![-1i64; n];
        let mut set = vec![false; n];
        let mut work = Vec::new();
        if !reach(p, &mut ctx, &mut set, &mut work, -1, 0) {
            return None;
        }
        loop {
            while let Some(k) = work.pop() {
                for (c, t) in moves(p, &ctx, k)? {
                    if !reach(p, &mut ctx, &mut set, &mut work, c, t) {
                        return None;
                    }
                }
            }
            // An instruction no move reaches: a group end takes the
            // context past it, anything else the one before it.
            let Some(k) = (0..n).find(|&k| !set[k]) else {
                break;
            };
            let o = if kind(p, k as i64) == Some(Verb::ThenGroupEnd) {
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
            ctx[k] = o;
            set[k] = true;
            if kind(p, k as i64) != Some(Verb::ThenGroupEnd) {
                work.push(k);
            }
        }
        let start = n == 0 || at_ctx(p, &ctx, -1, 0);
        (start && (0..n).all(|k| ctx_at(p, &ctx, k))).then_some(ctx)
    }

    // The instruction kinds `spec::specified_cv` admits, roughly: what
    // `ctx_at` has rules for.
    fn shaped<U>(p: &Program<U>) -> bool {
        (0..p.insts.len()).all(|k| match p.insts[k] {
            Inst::Verb { .. } => kind(p, k as i64).is_some(),
            Inst::LookStart { .. } => look_g_x(p, k) || look1_x(p, k),
            Inst::Repeat { .. }
            | Inst::NullCheck { .. }
            | Inst::Recurse { .. }
            | Inst::GroupEnd { .. }
            | Inst::Cond { .. }
            | Inst::Callout(_)
            | Inst::ScriptRun { .. }
            | Inst::BackrefCaseless { .. }
            | Inst::BackrefListCaseless { .. } => false,
            _ => true,
        })
    }

    #[test]
    fn ctx_census() {
        use crate::options::{CASELESS, CompileOptions, DOTALL, EXTENDED, MULTILINE, UCP, UTF};
        use crate::regex::Regex;
        let (mut verbs, mut kept, mut ok) = (0, 0, 0);
        let mut bad = Vec::new();
        for file in [1, 2] {
            let tf = cg_pcre2_testdata::load(file).unwrap();
            'block: for block in &tf.blocks {
                let (Ok(pattern), Ok(mods)) = (&block.pattern, &block.modifiers) else {
                    continue;
                };
                let mut options = 0;
                for m in mods {
                    let bit = match m.name {
                        "caseless" => CASELESS,
                        "multiline" => MULTILINE,
                        "dotall" => DOTALL,
                        "extended" => EXTENDED,
                        "utf" => UTF,
                        "ucp" => UCP,
                        _ => continue 'block,
                    };
                    if m.off {
                        options &= !bit;
                    } else {
                        options |= bit;
                    }
                }
                let Ok(re) = Regex::new_tiered_up(pattern, &CompileOptions::with_options(options))
                else {
                    continue;
                };
                let Some(vm) = re.program().vm() else {
                    continue;
                };
                let p = vm.as_program();
                if !(0..p.insts.len()).any(|k| kind(p, k as i64).is_some()) {
                    continue;
                }
                verbs += 1;
                if !shaped(p) {
                    continue;
                }
                kept += 1;
                if ctx_map(p).is_some() {
                    ok += 1;
                } else {
                    bad.push(String::from_utf8_lossy(pattern).into_owned());
                }
            }
        }
        eprintln!(
            "ctx census: {verbs} programs with an unnamed verb, {kept} of specified_cv's kinds, {ok} with a context map"
        );
        assert!(bad.is_empty(), "no context map: {bad:?}");
        assert!(kept > 0);
    }
}
