//! Selective memoization for the backtracking VM (design 4.3
//! "Memoization", #192; Davis, Servant and Lee, "Using Selective
//! Memoization to Defeat Regular Expression Denial of Service", IEEE S&P
//! 2021).
//!
//! The VM remembers the states `(pc, pos)` from which matching has already
//! failed, so it never explores the same failing subtree twice. A pattern
//! with lookaround or atomic groups but no backreferences then backtracks
//! in time linear in the subject (times the program size), where it could
//! take exponential time before.
//!
//! **Keys.** A memo point is an instruction whose state is remembered: a
//! `Split` that more than one edge reaches (a loop head, a join; Davis et
//! al.'s selection: a split reached by one edge is explored at most as
//! often as what reaches it), or the instruction a `RepeatOne` goes on to
//! (where each count it tries resumes). A program with a single repeat,
//! no such split and no loop reaches no state twice in an attempt and does
//! not memoize; nor does one with no choice to backtrack to: no `Split`,
//! no `RepeatOne` that is greedy or lazy with `min` below `max`, and no
//! `Repeat` (a counted group) with `min` below `max`. An entry `(pc, pos)` means "matching from instruction `pc`
//! at position `pos` fails". It is
//! recorded only when
//! backtracking passes the state: it pops the `Frame::Repeat` of a count,
//! or, for a state whose last branch runs with no frame of its own (a
//! `Split`'s second branch, a repeat's last count), it pops below the
//! stack length the state was noted at. Everything explored from the state
//! was then tried and failed. An atomic group or atomic assertion whose
//! end is reached from the state cuts below that point instead, and
//! nothing is recorded: what fails inside such a body never depends on
//! what follows it. A memoized `Split` pushes a `Frame::Memo`, the same
//! size as the choice point it replaces, and a noted state lives in the
//! memo memory, not on the stack, so the stack is never deeper or larger
//! than without memoization.
//!
//! **Eligibility** ([`Plan::of_counted`], run by the verifier). A program
//! memoizes only if what follows a state depends on nothing but the
//! instruction, the position and the call's fixed inputs: no
//! backreference, recursion or subroutine call, condition, verb, callout,
//! `\K`, script run, non-atomic assertion or `(*scan_substring:)`. Inside
//! that, an instruction is not a memo point when it is inside a lookbehind
//! body (the body must end where the assertion started, which is not part
//! of the key), or when a loop counter (`Repeat`) is live there (the count
//! changes what follows). An unbounded loop whose body can match empty
//! checks its iteration's start register (`NullCheck`); a state inside
//! that body is only used while the position is past the iteration's
//! start, where the check cannot fire on what follows.
//!
//! **Sessions.** The table lives in the [`MatchState`](super::MatchState)
//! and is kept from one attempt to the next of the same search (the same
//! program, subject, start offset, flags and bounds, at increasing start
//! positions after a no-match, in one driver call): a state that failed in
//! one attempt fails in the next. `PCRE2_NOTEMPTY` and
//! `PCRE2_NOTEMPTY_ATSTART` make the match test depend on the attempt's
//! start, so the table is cleared per attempt then, and each attempt warms
//! up and refills it: one call would take time quadratic in the subject,
//! with no attempt near the match limit. So a call switches memoization on
//! at most [`CALL_RESTARTS`] times; past that its remaining attempts run
//! without it, and the match limit bounds each as on libpcre2 (#2067). A
//! new driver call
//! always starts a new session: the driver clears the callout flags per
//! call, and the VM sets `STARTMATCH` at each attempt (a memoizing program
//! has no callouts to clear it). A skipped state's inspected text was
//! counted in the attempt that explored it; an attempt that matches after
//! skipping states from earlier attempts runs again with an empty table,
//! so the match's inspected bounds are the attempt's own.
//!
//! **When it runs.** Never with partial matching, and never when the match
//! or depth limit is below upstream's default ([`UPSTREAM_LIMIT`]): a
//! limit the caller or the pattern lowered, or the hardened profile's
//! defaults, then trips as on libpcre2 (ABI-021, design 7). Otherwise it
//! switches on once a search has charged more match calls than
//! [`WARM_UP`] plus the program size times the subject span inspected:
//! ordinary searches stay below that and never pay for the table. If two
//! attempts and as many calls again later it has found no state in the
//! table (a loop whose iterations end in an atomic cut records nothing),
//! it switches off for the rest of the search.
//!
//! **Memory.** One bit per memo point and position, in chunks of 64
//! positions, grown on demand with `try_reserve`, charged to the heap
//! limit as matcher memory, and capped at [`CAP_BYTES`]. When it cannot
//! grow (the cap, the allocator, or the heap limit), the table is dropped
//! and the search goes on without it, so memoization never makes
//! `heap_limit` trip; when another matcher structure needs the heap the
//! table holds, the table is dropped first. Positions below the current
//! attempt's start are never keys again, so the table drops them as the
//! search moves on.
//!
//! **Proofs.** Everything here but the per-thread test switch is inside
//! `verus!` (verus/theorems/MR1.md): the table's byte counts and its
//! capacity, and [`Plan::of_counted`]'s eligibility rule, stated as
//! [`memoizes`] and proved of the plan it builds.

// Verus does not support `while let` or let chains, so the verified code
// here writes them as `loop` with a `match` and as nested `if`s.
#![allow(clippy::while_let_loop, clippy::collapsible_if)]

#[cfg(any(test, feature = "test-util"))]
use std::cell::Cell;
use std::fmt;

use super::exec::ExecFlags;
use super::prog::{Inst, LookKind, Program, RepeatMode};
use crate::budget;
use crate::compile::work::Meter;
use vstd::prelude::*;

verus! {

/// No memo point.
const NONE: u32 = u32::MAX;

/// Upstream's default match and depth limits (design 7). A search whose
/// match or depth limit is below this, set by the caller, the pattern or
/// the hardened profile's defaults, does not memoize.
pub const UPSTREAM_LIMIT: u32 = 10_000_000;

/// Match calls a search may charge before memoization switches on, on top
/// of the program size times the subject span inspected.
pub const WARM_UP: u64 = 1000;

/// Times memoization may switch on in one driver call whose session is
/// per attempt (`PCRE2_NOTEMPTY`, `PCRE2_NOTEMPTY_ATSTART`): each such
/// attempt warms up and refills a table of its own, so past this many the
/// call's remaining attempts run without memoization and the match limit
/// bounds each, as on libpcre2 (#2067).
pub const CALL_RESTARTS: u32 = 4;

/// While memoization warms up, the VM checks the warm-up each time the
/// frames and trail entries it pushes use up this many bytes (about 256
/// frames): the check rides on the heap limit's, so a search that does not
/// warm up pays nothing for it.
pub exec const WARM_SLACK: usize = 256usize.saturating_mul(std::mem::size_of::<super::stack::Frame>());

/// The error an attempt ends with when the warm-up switched memoization
/// on, so that it runs again with it (never returned by [`super::exec`]).
pub(crate) const RESTART: i32 = i32::MIN;

/// The most bytes the table and its noted states may hold (32 MiB).
pub const CAP_BYTES: usize = 1 << 25;

/// Passes the register liveness analysis may take before the program is
/// treated as ineligible.
const MAX_PASSES: usize = 256;

/// What memoization knows about a program: computed once by the verifier
/// and kept with the [`VerifiedProgram`](super::VerifiedProgram).
#[derive(Clone, Default, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct Plan {
    /// Per instruction: its memo point, or [`NONE`]. Empty when the
    /// program does not memoize.
    point: Vec<u32>,
    /// Per memo point: the range of `null_regs` holding the `NullCheck`
    /// registers live there.
    null: Vec<(u32, u32)>,
    /// `NullCheck` registers, by memo point.
    null_regs: Vec<u32>,
}

/// The plan of a program that does not memoize.
pub(crate) exec static NO_PLAN: Plan = Plan { point: Vec::new(), null: Vec::new(), null_regs: Vec::new() };

/// What a register is for, as far as memoization cares.
#[derive(Clone, Copy, PartialEq, Eq, StructuralEq)]
enum RegUse {
    /// A capture start or nothing: never changes whether matching fails.
    Other,
    /// An empty-iteration check's start position.
    Null,
    /// A loop counter.
    Counter,
}

impl Plan {
    /// The number of memo points ([`Plan::points`]).
    pub closed spec fn spec_points(&self) -> nat {
        self.null@.len()
    }

    /// The memo point of instruction `pc`, if it has one
    /// ([`Plan::point`]).
    pub closed spec fn spec_point(&self, pc: int) -> Option<u32> {
        if 0 <= pc < self.point@.len() && self.point@[pc] != NONE {
            Some(self.point@[pc])
        } else {
            None
        }
    }

    /// The plan is `other`'s: the same memo points, null ranges and
    /// registers.
    pub(crate) closed spec fn same(&self, other: Plan) -> bool {
        &&& self.point@ == other.point@
        &&& self.null@ == other.null@
        &&& self.null_regs@ == other.null_regs@
    }

    /// A copy of the plan; `None` when memory runs out.
    pub(crate) fn copy(&self) -> (r: Option<Plan>)
        ensures
            r matches Some(q) ==> q.same(*self) && q.spec_points() == self.spec_points()
                && forall|pc: int| #[trigger] q.spec_point(pc) == self.spec_point(pc),
    {
        let point = super::verify::copy_vec(self.point.as_slice())?;
        let null = super::verify::copy_vec(self.null.as_slice())?;
        let null_regs = super::verify::copy_vec(self.null_regs.as_slice())?;
        Some(Plan { point, null, null_regs })
    }

    /// The number of memo points; 0 when the program does not memoize.
    pub fn points(&self) -> (r: usize)
        ensures
            r == self.spec_points(),
    {
        self.null.len()
    }

    /// The bytes the plan holds beside the program.
    pub fn size(&self) -> usize {
        use std::mem::size_of;
        self.point.len().saturating_add(self.null_regs.len()).saturating_mul(size_of::<u32>()).saturating_add(
            self.null.len().saturating_mul(size_of::<(u32, u32)>()),
        )
    }

    /// The memo point of instruction `pc`.
    #[inline]
    pub(crate) fn point(&self, pc: usize) -> (r: Option<u32>)
        ensures
            r == self.spec_point(pc as int),
    {
        // (`self.point.get(pc).copied().filter(|&p| p != NONE)`.)
        match self.point.get(pc) {
            Some(&p) => {
                if p != NONE {
                    Some(p)
                } else {
                    None
                }
            },
            None => None,
        }
    }

    /// The `NullCheck` registers live at memo point `point`.
    pub(crate) fn null_regs(&self, point: u32) -> &[u32] {
        // (`usize::try_from(point).ok().and_then(|p| self.null.get(p))`,
        // each end through `usize::try_from`, and
        // `self.null_regs.get(a..b).unwrap_or_default()`.)
        let range = match usize::try_from(point) {
            Ok(p) => match self.null.get(p) {
                Some(&(a, b)) => match (usize::try_from(a), usize::try_from(b)) {
                    (Ok(a), Ok(b)) => Some((a, b)),
                    _ => None,
                },
                None => None,
            },
            Err(_) => None,
        };
        match range {
            Some((a, b)) => {
                if a <= b && b <= self.null_regs.len() {
                    vstd::slice::slice_subrange(self.null_regs.as_slice(), a, b)
                } else {
                    &[]
                }
            },
            None => &[],
        }
    }
}

/// How a call uses memoization (a test switch, per thread; see
/// [`set_mode`]).
#[doc(hidden)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, StructuralEq)]
pub enum Mode {
    /// As built: on after the warm-up, where eligible.
    #[default]
    Auto,
    /// Never.
    Off,
    /// From the first step, where eligible (the warm-up skipped).
    Always,
}

/// What memoization did, summed per thread for the tests ([`take_stats`]).
/// Counted for every attempt of an eligible program under
/// [`Mode::Off`] and [`Mode::Always`], and for the attempts in which it
/// was on under [`Mode::Auto`].
#[doc(hidden)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stats {
    /// Attempts counted.
    pub attempts: u64,
    /// The match calls those attempts charged.
    pub calls: u64,
    /// Times memoization switched on.
    pub activations: u64,
    /// States found in the table (subtrees skipped).
    pub hits: u64,
    /// States recorded.
    pub records: u64,
    /// Times the table was dropped (heap limit, cap or allocator).
    pub dropped: u64,
}

impl Stats {
    const ZERO: Stats = Stats { attempts: 0, calls: 0, activations: 0, hits: 0, records: 0, dropped: 0 };

    #[cfg(any(test, feature = "test-util"))]
    fn add(&mut self, o: &Stats) {
        self.attempts = self.attempts.saturating_add(o.attempts);
        self.calls = self.calls.saturating_add(o.calls);
        self.activations = self.activations.saturating_add(o.activations);
        self.hits = self.hits.saturating_add(o.hits);
        self.records = self.records.saturating_add(o.records);
        self.dropped = self.dropped.saturating_add(o.dropped);
    }
}

/// How matches use memoization: as built in a shipped build. A test
/// build's switch, `set_mode`, sets it for its thread.
#[cfg(not(any(test, feature = "test-util")))]
#[inline(always)]
fn thread_mode() -> Mode {
    Mode::Auto
}

/// Adds an attempt's counts to the tests' [`Stats`]: nothing in a shipped
/// build, which keeps none.
#[cfg(not(any(test, feature = "test-util")))]
#[inline(always)]
fn thread_stats_add(_mine: Stats) {}

/// The address of `s`'s first element, which tells one slice from another
/// while both are alive.
///
/// Trusted (verus/theorems/MR1.md, S-mr1-1): a pointer's address, which
/// Verus does not model.
#[verifier::external_body]
#[inline(always)]
pub(crate) fn address<T>(s: &[T]) -> usize {
    s.as_ptr() as usize
}

/// Whether memoization runs in the current attempt.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, StructuralEq)]
pub(crate) enum Status {
    /// Not in this search.
    #[default]
    Off,
    /// Not yet: on once the search charged more than its threshold.
    Warm,
    /// Recording and skipping states.
    On,
}

/// What identifies one search: attempts with the same identity at
/// increasing start positions share the table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
struct Session {
    insts: usize,
    insts_len: usize,
    subject: usize,
    subject_len: usize,
    start_offset: usize,
    flags: ExecFlags,
    end: usize,
    floor: usize,
}

/// The memo table and its session, kept in the
/// [`MatchState`](super::MatchState).
#[derive(Clone, Default)]
#[verifier::allow(autoderive_clone_without_spec)]
pub(crate) struct Memo {
    /// Chunk `c` holds positions `base + 64c ..= base + 64c + 63`: one word
    /// per memo point, bit `pos - base - 64c` set when the state failed.
    words: Vec<u64>,
    /// The first position of chunk 0.
    base: usize,
    /// Memo points: words per chunk.
    stride: usize,
    session: Option<Session>,
    mode: Mode,
    status: Status,
    /// The table was dropped in this session; it stays off.
    dead: bool,
    /// Memoization is off for the rest of the driver call: its attempts
    /// skip the set-up ([`Memo::off_in_call`]).
    off_in_call: bool,
    /// Match calls of the session's finished attempts.
    calls: u64,
    /// The start of the last attempt.
    last_at: usize,
    /// The last attempt ended with no match, so the next can reuse the
    /// table.
    reusable: bool,
    /// This attempt's counts, for [`take_stats`].
    stats: Stats,
    /// Session match calls when memoization switched on, and how many more
    /// it may charge without a hit before it switches off again
    /// ([`Memo::begin`]).
    on_at: u64,
    window: u64,
    /// Attempts finished since memoization switched on.
    on_attempts: u32,
    /// Times memoization switched on in this driver call's sessions, which
    /// a per-attempt session carries to the next attempt's
    /// ([`CALL_RESTARTS`]).
    restarts: u32,
    /// The table held states from earlier attempts when this one began,
    /// and this attempt found one of them (or one of its own).
    carried: bool,
    carried_hit: bool,
    /// The furthest position the session's finished attempts inspected.
    reach: usize,
    /// States found in the table in this session.
    hits: u64,
    /// States whose last branch is running with no frame of their own,
    /// innermost last: `(point, pos, len)` failed once backtracking pops
    /// below stack length `len`.
    pending: Vec<(u32, usize, usize)>,
}

/// Bytes of one noted state, as charged to the heap limit.
pub(crate) exec const PENDING_BYTES: usize
    ensures
        PENDING_BYTES == spec_pending_bytes(),
{
    std::mem::size_of::<(u32, usize, usize)>()
}

/// [`PENDING_BYTES`].
pub(crate) open spec fn spec_pending_bytes() -> usize {
    vstd::layout::size_of::<(u32, usize, usize)>() as usize
}

/// What [`Memo::begin`] needs about the attempt.
pub(crate) struct Attempt<'p> {
    pub(crate) plan: &'p Plan,
    pub(crate) insts: &'p [Inst],
    pub(crate) subject: (usize, usize),
    pub(crate) start_offset: usize,
    pub(crate) at: usize,
    pub(crate) flags: ExecFlags,
    pub(crate) end: usize,
    pub(crate) floor: usize,
    /// Memoization may run: partial matching is off and no limit was
    /// lowered.
    pub(crate) allowed: bool,
    /// The driver has not started a new call since the last attempt
    /// (`STARTMATCH` is still set in the callout flags).
    pub(crate) same_call: bool,
}

/// `x`, or `usize::MAX` when it is larger: a saturating sum or product.
pub(crate) open spec fn sat(x: int) -> usize {
    if x <= usize::MAX {
        x as usize
    } else {
        usize::MAX
    }
}

impl Memo {
    /// The table's length in words ([`Memo::words`]).
    pub(crate) closed spec fn spec_words(&self) -> usize {
        self.words@.len() as usize
    }

    /// The noted states ([`Memo::pend`]).
    pub(crate) closed spec fn spec_pending(&self) -> nat {
        self.pending@.len()
    }

    /// Bytes of table and noted states in use, as charged to the heap
    /// limit ([`Memo::bytes`]).
    pub(crate) closed spec fn spec_bytes(&self) -> usize {
        sat(sat((self.words@.len() * 8) as int) as int + sat((self.pending@.len() * spec_pending_bytes()) as int) as int)
    }

    /// The bytes do not grow when the words and the noted states do not.
    proof fn lemma_bytes_le(a: &Memo, b: &Memo)
        requires
            b.words@.len() <= a.words@.len(),
            b.pending@.len() <= a.pending@.len(),
        ensures
            b.spec_bytes() <= a.spec_bytes(),
    {
        let (wa, wb) = (a.words@.len() as int, b.words@.len() as int);
        let (pa, pb) = (a.pending@.len() as int, b.pending@.len() as int);
        assert(wb * 8 <= wa * 8) by (nonlinear_arith)
            requires
                wb <= wa,
        ;
        assert(pb * spec_pending_bytes() <= pa * spec_pending_bytes()) by (nonlinear_arith)
            requires
                pb <= pa,
        ;
    }

    /// The next attempt of a search still warming up, which has no table
    /// yet, so only the warm-up's count carries over: checked and set up
    /// with a few comparisons, as an ordinary search makes many short
    /// attempts. `false` sends the attempt to [`Memo::begin`].
    #[inline]
    pub(crate) fn warm_continues<U>(
        &mut self,
        insts: &[Inst],
        subject: &[U],
        end: usize,
        at: usize,
        same_call: bool,
    ) -> bool {
        // (`let Some(s) = &self.session else`.)
        let s = match &self.session {
            Some(s) => *s,
            None => {
                return false;
            },
        };
        let same = self.status == Status::Warm && same_call && self.reusable && at > self.last_at && s.insts
            == address(insts) && s.subject == address(subject) && s.subject_len == subject.len() && s.end == end;
        if same {
            self.last_at = at;
            self.reusable = false;
            self.carried = false;
            self.carried_hit = false;
        }
        same
    }

    /// Sets up the table for an attempt; [`Memo::status`] says how it
    /// starts.
    pub(crate) fn begin(&mut self, a: &Attempt<'_>) {
        self.off_in_call = false;
        self.stats = Stats::ZERO;
        self.pending.clear();
        self.carried = false;
        self.carried_hit = false;
        if a.plan.points() == 0 || !a.allowed {
            self.end_session();
            return;
        }
        let session = Session {
            insts: address(a.insts),
            insts_len: a.insts.len(),
            subject: a.subject.0,
            subject_len: a.subject.1,
            start_offset: a.start_offset,
            flags: a.flags,
            end: a.end,
            floor: a.floor,
        };
        // The next attempt of the same search, in the same driver call.
        let next = self.session == Some(session) && a.same_call && self.reusable && a.at > self.last_at;
        // `NOTEMPTY` makes the match test depend on the attempt's start,
        // so the table is the attempt's own.
        let per_attempt = a.flags.notempty || a.flags.notempty_atstart;
        if next && !per_attempt {
            self.rebase(a.at);
            self.carried = !self.words.is_empty();
            // Switched on, but no state was ever found again (a loop whose
            // iterations end in an atomic cut): off for the rest of the
            // search, which then costs what it did without.
            let since = self.calls.saturating_sub(self.on_at);
            if self.status == Status::On && self.hits == 0 && self.on_attempts >= 2 && since > self.window {
                self.drop_table();
            }
        } else {
            // Only a per-attempt session's next attempt carries the count.
            let restarts = if next {
                self.restarts
            } else {
                0
            };
            self.words.clear();
            self.session = Some(session);
            self.base = a.at;
            self.stride = a.plan.points();
            self.calls = 0;
            self.hits = 0;
            self.on_at = 0;
            self.window = 0;
            self.on_attempts = 0;
            self.reach = a.at;
            self.restarts = restarts;
            // Switched on and refilled a table in that many attempts of
            // this call already: off for the rest of it, whose attempts the
            // match limit then bounds one by one, as without memoization
            // (#2067).
            self.dead = restarts >= CALL_RESTARTS;
            self.mode = thread_mode();
            self.status = match self.mode {
                Mode::Off => Status::Off,
                Mode::Auto => Status::Warm,
                Mode::Always => {
                    self.stats.activations = self.stats.activations.saturating_add(1);
                    self.window = u64::MAX;
                    Status::On
                },
            };
        }
        self.last_at = a.at;
        self.reusable = false;
        if self.dead {
            self.status = Status::Off;
        }
        if self.mode != Mode::Auto {
            self.stats.attempts = 1;
        }
    }

    /// Ends the attempt: `calls` match calls charged, `right` the end of
    /// what it inspected, `nomatch` if it found no match (so the next
    /// attempt can reuse the table).
    #[inline]
    pub(crate) fn finish(&mut self, calls: u32, right: usize, nomatch: bool) {
        if self.session.is_none() {
            return;
        }
        self.calls = self.calls.saturating_add(calls as u64);
        self.reach = self.reach.max(right);
        self.reusable = nomatch;
        if self.status == Status::On {
            self.stats.attempts = 1;
            self.on_attempts = self.on_attempts.saturating_add(1);
        }
        if self.stats.attempts > 0 {
            self.stats.calls = calls as u64;
            thread_stats_add(self.stats);
        }
    }

    /// This attempt skipped a state while the table held states from
    /// earlier attempts, so what it inspected may leave out what those
    /// states inspected.
    #[inline]
    pub(crate) fn carried_hit(&self) -> bool {
        self.carried_hit
    }

    /// Empties the table for a run of the current attempt again, with
    /// memoization on (the attempt matched, so the search ends with it).
    pub(crate) fn restart(&mut self, at: usize) {
        self.words.clear();
        self.pending.clear();
        self.base = at;
        self.dead = false;
        self.status = Status::On;
        self.carried = false;
        self.carried_hit = false;
    }

    /// Memoization is off for the rest of this driver call (`same_call`:
    /// the driver has not started a new one since [`Memo::begin`] said so),
    /// so the attempt runs without setting it up.
    #[inline]
    pub(crate) fn off_in_call(&self, same_call: bool) -> bool {
        self.off_in_call && same_call
    }

    /// Notes that [`Memo::begin`] switched memoization off for the rest of
    /// the driver call.
    pub(crate) fn set_off_in_call(&mut self) {
        self.off_in_call = true;
    }

    /// The test switch's mode the session started with.
    pub(crate) fn mode(&self) -> Mode {
        self.mode
    }

    /// A search is under way (the table may hold states).
    #[inline]
    pub(crate) fn in_session(&self) -> bool {
        self.session.is_some()
    }

    /// Forgets the session and the table.
    pub(crate) fn end_session(&mut self) {
        self.session = None;
        self.words.clear();
        self.status = Status::Off;
        self.reusable = false;
    }

    /// Drops the chunks wholly below `at`, whose positions are never keys
    /// again, once they are at least half the table.
    fn rebase(&mut self, at: usize) {
        // (Two `let .. else`s.)
        let off = match at.checked_sub(self.base) {
            Some(off) => off,
            None => {
                return;
            },
        };
        let chunks = off / 64;
        let drop = match chunks.checked_mul(self.stride) {
            Some(drop) => drop,
            None => {
                return;
            },
        };
        if drop == 0 {
            return;
        }
        if drop >= self.words.len() {
            self.words.clear();
        } else if drop.saturating_mul(2) >= self.words.len() {
            drain_front(&mut self.words, drop);
        } else {
            return;
        }
        self.base = self.base.saturating_add(chunks.saturating_mul(64));
    }

    /// The status the attempt should switch to.
    pub(crate) fn status(&self) -> Status {
        self.status
    }

    /// Switches memoization on (the warm-up is over).
    /// The search had charged `calls` match calls, more than `threshold`.
    pub(crate) fn activate(&mut self, calls: u64, threshold: u64)
        ensures
            final(self).spec_bytes() == old(self).spec_bytes(),
    {
        if !self.dead && self.status == Status::Warm {
            self.status = Status::On;
            self.stats.activations = self.stats.activations.saturating_add(1);
            self.restarts = self.restarts.saturating_add(1);
            self.on_at = calls;
            self.window = threshold;
        }
    }

    /// Drops the table for the rest of the session.
    pub(crate) fn drop_table(&mut self)
        ensures
            final(self).spec_bytes() == 0,
            final(self).spec_pending() == 0,
    {
        if !self.words.is_empty() || self.status == Status::On {
            self.stats.dropped = self.stats.dropped.saturating_add(1);
        }
        self.words = Vec::new();
        self.pending = Vec::new();
        self.dead = true;
        self.status = Status::Off;
        proof {
            assert(0 * spec_pending_bytes() == 0) by (nonlinear_arith);
        }
    }

    /// Match calls of the session's finished attempts.
    pub(crate) fn session_calls(&self) -> u64 {
        self.calls
    }

    /// The furthest position the session's finished attempts inspected.
    pub(crate) fn reach(&self) -> usize {
        self.reach
    }

    /// The first position the table can hold.
    pub(crate) fn base(&self) -> usize {
        self.base
    }

    /// Bytes of table (and noted states) in use, as charged to the heap
    /// limit.
    pub(crate) fn bytes(&self) -> (r: usize)
        ensures
            r == self.spec_bytes(),
    {
        self.words.len().saturating_mul(8).saturating_add(self.pending.len().saturating_mul(PENDING_BYTES))
    }

    /// Bytes of table (and noted states) held.
    pub(crate) fn capacity_bytes(&self) -> usize {
        budget::capacity(&self.words).saturating_mul(8).saturating_add(
            budget::capacity(&self.pending).saturating_mul(PENDING_BYTES),
        )
    }

    /// The table's length in words.
    pub(crate) fn words(&self) -> (r: usize)
        ensures
            r == self.spec_words(),
    {
        self.words.len()
    }

    /// Notes state `(point, pos)`, which fails once backtracking pops below
    /// stack length `len`. `false` if the allocator refuses. The note goes
    /// into room `try_reserve` made (verus/theorems/HL2.md).
    pub(crate) fn pend(&mut self, point: u32, pos: usize, len: usize) -> bool
        ensures
            final(self).spec_bytes() as int <= old(self).spec_bytes() as int + spec_pending_bytes(),
            final(self).spec_words() == old(self).spec_words(),
    {
        // (`self.pending.try_reserve(1).is_err()`.)
        if self.bytes().saturating_add(PENDING_BYTES) > CAP_BYTES || budget::try_reserve(&mut self.pending, 1).is_err() {
            return false;
        }
        let ghost before = self.pending@;
        budget::push_within(&mut self.pending, (point, pos, len));
        proof {
            let (p0, w) = (before.len() as int, self.words@.len() as int);
            assert((p0 + 1) * spec_pending_bytes() == p0 * spec_pending_bytes() + spec_pending_bytes()) by (nonlinear_arith);
            assert(p0 * spec_pending_bytes() >= 0 && w * 8 >= 0) by (nonlinear_arith)
                requires
                    p0 >= 0,
                    w >= 0,
            ;
        }
        true
    }

    /// The innermost noted state, if it was noted at stack length `len`
    /// (which backtracking is about to pop below), removed from the notes.
    pub(crate) fn take_pending(&mut self, len: usize) -> (r: Option<(u32, usize)>)
        ensures
            r is Some ==> final(self).spec_pending() < old(self).spec_pending(),
            final(self).spec_pending() <= old(self).spec_pending(),
            final(self).spec_bytes() <= old(self).spec_bytes(),
            final(self).spec_words() == old(self).spec_words(),
    {
        // (A guarded arm, `Some(&(point, pos, l)) if l == len`.)
        let ghost before = *self;
        match self.pending.last() {
            Some(&(point, pos, l)) => {
                if l == len {
                    self.pending.pop();
                    proof {
                        Memo::lemma_bytes_le(&before, self);
                    }
                    Some((point, pos))
                } else {
                    None
                }
            },
            _ => None,
        }
    }

    /// Forgets the noted states above stack length `len`: a cut dropped
    /// them with the frames, so they did not fail.
    pub(crate) fn discard_above(&mut self, len: usize)
        ensures
            final(self).spec_bytes() <= old(self).spec_bytes(),
            final(self).spec_pending() <= old(self).spec_pending(),
    {
        let ghost before = *self;
        // (`while self.pending.last().is_some_and(|&(_, _, l)| l > len)`.)
        loop
            invariant
                self.words@ == before.words@,
                self.pending@.len() <= before.pending@.len(),
            decreases self.pending@.len(),
        {
            match self.pending.last() {
                Some(&(_, _, l)) => {
                    if l <= len {
                        break;
                    }
                },
                None => break,
            }
            self.pending.pop();
        }
        proof {
            Memo::lemma_bytes_le(&before, self);
        }
    }

    /// The word and bit of state `(point, pos)`.
    #[inline]
    fn locate(&self, point: u32, pos: usize) -> Option<(usize, u64)> {
        let off = pos.checked_sub(self.base)?;
        let word = (off / 64).checked_mul(self.stride)?.checked_add(match usize::try_from(point) {
            Ok(p) => p,
            Err(_) => {
                return None;
            },
        })?;
        Some((word, 1u64 << (off % 64)))
    }

    /// True if state `(point, pos)` is known to fail.
    #[inline]
    pub(crate) fn failed(&mut self, point: u32, pos: usize) -> bool
        ensures
            final(self).spec_bytes() == old(self).spec_bytes(),
            final(self).spec_words() == old(self).spec_words(),
            final(self).spec_pending() == old(self).spec_pending(),
    {
        // (`self.locate(point, pos).and_then(|(w, b)| self.words.get(w).map(|&x| x & b != 0)).unwrap_or(false)`.)
        let hit = match self.locate(point, pos) {
            Some((w, b)) => match self.words.get(w) {
                Some(&x) => x & b != 0,
                None => false,
            },
            None => false,
        };
        if hit {
            self.stats.hits = self.stats.hits.saturating_add(1);
            self.hits = self.hits.saturating_add(1);
            self.carried_hit |= self.carried;
        }
        hit
    }

    /// The table length (in words) recording `(point, pos)` needs, if it
    /// is longer than now: `Err` if the state cannot be held at all.
    pub(crate) fn growth(&self, point: u32, pos: usize) -> Result<Option<usize>, ()> {
        // (`self.locate(point, pos).ok_or(())?`.)
        let word = match self.locate(point, pos) {
            Some((word, _)) => word,
            None => {
                return Err(());
            },
        };
        if word < self.words.len() {
            return Ok(None);
        }
        // Whole chunks.
        let chunk = word / self.stride.max(1);
        // (`chunk.checked_add(1).and_then(|c| c.checked_mul(self.stride)).ok_or(())?`.)
        let need = match chunk.checked_add(1) {
            Some(c) => match c.checked_mul(self.stride) {
                Some(need) => need,
                None => {
                    return Err(());
                },
            },
            None => {
                return Err(());
            },
        };
        let bytes = need.saturating_mul(8).saturating_add(self.pending.len().saturating_mul(PENDING_BYTES));
        if bytes > CAP_BYTES {
            return Err(());
        }
        Ok(Some(need))
    }

    /// Grows the table to `len` words (zeroed). `false` if the allocator
    /// refuses. The table grows into room `try_reserve` made
    /// (verus/theorems/HL2.md).
    pub(crate) fn grow(&mut self, len: usize) -> bool
        ensures
            final(self).spec_bytes() as int <= old(self).spec_bytes() as int + (if len > old(self).spec_words() {
                (len - old(self).spec_words()) * 8
            } else {
                0
            }),
            final(self).spec_pending() == old(self).spec_pending(),
    {
        let more = len.saturating_sub(self.words.len());
        let ghost before = *self;
        if budget::try_reserve(&mut self.words, more).is_err() {
            return false;
        }
        budget::resize_within(&mut self.words, len, 0);
        proof {
            let (w0, w1) = (before.words@.len() as int, self.words@.len() as int);
            assert(w1 * 8 == w0 * 8 + (w1 - w0) * 8) by (nonlinear_arith);
            if w1 <= w0 {
                Memo::lemma_bytes_le(&before, self);
            }
        }
        true
    }

    /// Records that state `(point, pos)` fails; the table must already
    /// hold it ([`Memo::growth`]).
    pub(crate) fn set(&mut self, point: u32, pos: usize)
        ensures
            final(self).spec_bytes() == old(self).spec_bytes(),
            final(self).spec_words() == old(self).spec_words(),
            final(self).spec_pending() == old(self).spec_pending(),
    {
        // (A let chain, `if let Some((w, b)) = .. && let Some(x) = self.words.get_mut(w)`.)
        if let Some((w, b)) = self.locate(point, pos) {
            if w < self.words.len() {
                self.words[w] |= b;
                self.stats.records = self.stats.records.saturating_add(1);
            }
        }
    }
}

/// Removes the first `n` elements of `v`, moving the rest down
/// (`v.drain(..n)`).
fn drain_front(v: &mut Vec<u64>, n: usize)
    requires
        n <= old(v)@.len(),
    ensures
        final(v)@ == old(v)@.subrange(n as int, old(v)@.len() as int),
{
    let len = v.len();
    let mut i: usize = 0;
    while i + n < len
        invariant
            n <= len,
            len == v@.len(),
            i + n <= len,
            forall|j: int| 0 <= j < i ==> v@[j] == old(v)@[j + n],
            forall|j: int| i + n <= j < len ==> v@[j] == old(v)@[j],
        decreases len - i - n,
    {
        let x = v[i + n];
        v[i] = x;
        i += 1;
    }
    v.truncate(len - n);
    proof {
        assert(v@ =~= old(v)@.subrange(n as int, old(v)@.len() as int));
    }
}

// ---- the plan's analysis (verus/theorems/MR1.md) ----

/// An instruction no memoizing program has: what follows a state there
/// would depend on more than the instruction, the position and the call's
/// fixed inputs (the module documentation, "Eligibility"): a
/// backreference, a recursion or subroutine call or its end, a condition,
/// a verb, a callout, `\K`, a script run, a non-atomic assertion, an
/// assertion condition or `(*scan_substring:)`.
pub open spec fn excludes(inst: Inst) -> bool {
    match inst {
        Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefCaseless { .. }
        | Inst::BackrefListCaseless { .. } | Inst::Recurse { .. } | Inst::GroupEnd { .. } | Inst::Cond { .. }
        | Inst::Verb { .. } | Inst::Callout(_) | Inst::SetStart | Inst::ScriptRun { .. } => true,
        Inst::LookStart { look, cond_no, .. } => cond_no is Some || (!look.atomic && !look.negated)
            || look.kind is ScanSubstring,
        _ => false,
    }
}

/// The program has no instruction that [`excludes`] memoization.
pub open spec fn eligible<U>(p: &Program<U>) -> bool {
    forall|pc: int| 0 <= pc < p.insts@.len() ==> !excludes(#[trigger] p.insts@[pc])
}

/// `inst` reads loop register `r`: an empty-iteration check or a loop
/// counter's test or increment.
pub open spec fn reads_reg(inst: Inst, r: u32) -> bool {
    match inst {
        Inst::NullCheck { reg, .. } | Inst::Repeat { reg, .. } | Inst::RegIncr { reg } => reg == r,
        _ => false,
    }
}

/// `inst` sets loop register `r` without reading it.
pub open spec fn writes_reg(inst: Inst, r: u32) -> bool {
    match inst {
        Inst::RegSet { reg, .. } | Inst::RegSavePos { reg } => reg == r,
        _ => false,
    }
}

/// `inst` tests or counts loop counter `r`.
pub open spec fn counts_reg(inst: Inst, r: u32) -> bool {
    match inst {
        Inst::Repeat { reg, .. } | Inst::RegIncr { reg } => reg == r,
        _ => false,
    }
}

/// `inst` opens a lookbehind.
pub open spec fn behind_start(inst: Inst) -> bool {
    match inst {
        Inst::LookStart { look, .. } => look.kind is Behind,
        _ => false,
    }
}

/// Register `r` is a loop counter: a `Repeat` tests it or a `RegIncr`
/// counts it.
pub open spec fn counter<U>(p: &Program<U>, r: u32) -> bool {
    exists|pc: int|
        0 <= pc < p.insts@.len() && counts_reg(#[trigger] p.insts@[pc], r)
}

/// The instructions matching goes on to from `inst` at `pc`, the choices
/// backtracking resumes included (a frame restores the registers it was
/// pushed with, so resuming it is an edge from where it was pushed).
pub open spec fn spec_successors(pc: usize, inst: Inst) -> (Option<usize>, Option<usize>) {
    let next = if pc < usize::MAX {
        Some((pc + 1) as usize)
    } else {
        None
    };
    match inst {
        Inst::Split { first, second } => (Some(first as usize), Some(second as usize)),
        Inst::Jump(t) => (Some(t as usize), None),
        Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => (next, Some(exit as usize)),
        Inst::RepeatOne { .. } => (
            if pc + 2 <= usize::MAX {
                Some((pc + 2) as usize)
            } else {
                None
            },
            None,
        ),
        Inst::LookStart { end, .. } => (
            next,
            if end + 1 <= usize::MAX {
                Some((end + 1) as usize)
            } else {
                None
            },
        ),
        Inst::Match | Inst::Fail => (None, None),
        _ => (next, None),
    }
}

/// Some path of at most `n` edges from `pc` reads register `r` before
/// anything sets it: `r`'s value on entry to `pc` can change what
/// follows.
pub open spec fn read_first(insts: Seq<Inst>, pc: usize, r: u32, n: nat) -> bool
    decreases n,
{
    &&& pc < insts.len()
    &&& reads_reg(insts[pc as int], r) || (!writes_reg(insts[pc as int], r) && n > 0 && ((spec_successors(
        pc,
        insts[pc as int],
    ).0 matches Some(s) && read_first(insts, s, r, (n - 1) as nat)) || (spec_successors(pc, insts[pc as int]).1 matches Some(s)
        && read_first(insts, s, r, (n - 1) as nat))))
}

/// How an instruction moves the lookaround nesting: one deeper at a
/// `LookStart`, one shallower at a `LookEnd`.
pub open spec fn nest(inst: Inst) -> int {
    match inst {
        Inst::LookStart { .. } => 1,
        Inst::LookEnd => -1,
        _ => 0,
    }
}

/// The nesting the instructions `a..b` add up to.
pub open spec fn balance(insts: Seq<Inst>, a: int, b: int) -> int
    decreases b - a,
{
    if b <= a {
        0
    } else {
        balance(insts, a, b - 1) + nest(insts[b - 1])
    }
}

/// The lookaround opened at `s` is still open at `p`: no `LookEnd` before
/// `p` closes it (the body runs to its `LookEnd`, which counts as inside).
pub open spec fn open_at(insts: Seq<Inst>, s: int, p: int) -> bool {
    s < p && forall|e: int| s + 1 < e <= p ==> #[trigger] balance(insts, s + 1, e) >= 0
}

/// Instruction `p` is inside a lookbehind body: a lookbehind opened before
/// it is still open there.
pub open spec fn in_behind(insts: Seq<Inst>, p: int) -> bool {
    exists|s: int|
        0 <= s < p && behind_start(#[trigger] insts[s]) && open_at(insts, s, p)
}

/// What [`Plan::of_counted`] promises (verus/theorems/MR1.md): a program that
/// memoizes is eligible, and no memo point lies inside a lookbehind body
/// or where some path reads a loop counter before setting it.
pub open spec fn memoizes<U>(p: &Program<U>, plan: &Plan) -> bool {
    &&& eligible(p)
    &&& forall|pc: int|
        #![trigger plan.spec_point(pc)]
        plan.spec_point(pc) is Some ==> {
            &&& 0 <= pc < p.insts@.len()
            &&& !in_behind(p.insts@, pc)
            &&& forall|r: u32, n: nat|
                r < p.regs && counter(p, r) ==> !(#[trigger] read_first(p.insts@, pc as usize, r, n))
        }
}

/// `a` then `b`: the stronger of two register uses (a counter over an
/// empty-iteration check over anything else). No loop: one step (PW8).
fn stronger(a: RegUse, b: RegUse, Tracked(m): Tracked<&mut Meter>) -> (r: RegUse)
    ensures
        a == RegUse::Counter || b == RegUse::Counter ==> r == RegUse::Counter,
        a != RegUse::Counter && b != RegUse::Counter ==> r != RegUse::Counter,
        final(m).n == old(m).n + 1,
{
    proof {
        m.n = m.n + 1;
    }
    // (`a.max(b)` in the derived order.)
    match (a, b) {
        (RegUse::Counter, _) | (_, RegUse::Counter) => RegUse::Counter,
        (RegUse::Null, _) | (_, RegUse::Null) => RegUse::Null,
        _ => RegUse::Other,
    }
}

/// Marks register `reg` as used `u` at least. No loop: one step, and one
/// for its call into [`stronger`] (PW8).
// A `Vec`, as vstd specifies indexing into one.
#[allow(clippy::ptr_arg)]
fn mark(uses: &mut Vec<RegUse>, reg: u32, u: RegUse, Tracked(m): Tracked<&mut Meter>)
    ensures
        final(uses)@.len() == old(uses)@.len(),
        forall|r: int|
            0 <= r < old(uses)@.len() && old(uses)@[r] == RegUse::Counter ==> #[trigger] final(uses)@[r]
                == RegUse::Counter,
        u == RegUse::Counter && (reg as int) < old(uses)@.len() ==> final(uses)@[reg as int] == RegUse::Counter,
        old(m).n + 1 <= final(m).n <= old(m).n + 2,
{
    proof {
        m.n = m.n + 1;
    }
    // (`if let Some(r) = usize::try_from(reg).ok().and_then(|r| uses.get_mut(r))`.)
    if let Ok(r) = usize::try_from(reg) {
        if r < uses.len() {
            let now = stronger(uses[r], u, Tracked(m));
            uses[r] = now;
        }
    }
}

/// The bit of register `reg`, 0 for one that is not a loop register.
pub open spec fn spec_reg_bit(bit_of: Seq<Option<u64>>, reg: u32) -> u64 {
    if (reg as int) < bit_of.len() {
        match bit_of[reg as int] {
            Some(b) => b,
            None => 0,
        }
    } else {
        0
    }
}

/// [`spec_reg_bit`], computed. No loop: one step (PW8).
fn reg_bit(bit_of: &[Option<u64>], reg: u32, Tracked(m): Tracked<&mut Meter>) -> (r: u64)
    ensures
        r == spec_reg_bit(bit_of@, reg),
        final(m).n == old(m).n + 1,
{
    proof {
        m.n = m.n + 1;
    }
    // (`usize::try_from(reg).ok().and_then(|r| bit_of.get(r).copied().flatten()).unwrap_or(0)`.)
    match usize::try_from(reg) {
        Ok(r) => match bit_of.get(r) {
            Some(&Some(b)) => b,
            _ => 0,
        },
        Err(_) => 0,
    }
}

/// The liveness that `live` assigns to the successor `s`.
pub open spec fn live_of(live: Seq<u64>, s: Option<usize>) -> u64 {
    match s {
        Some(s) => if (s as int) < live.len() {
            live[s as int]
        } else {
            0
        },
        None => 0,
    }
}

/// The loop register bit `inst` reads.
pub open spec fn used_of(bit_of: Seq<Option<u64>>, inst: Inst) -> u64 {
    match inst {
        Inst::NullCheck { reg, .. } | Inst::Repeat { reg, .. } | Inst::RegIncr { reg } => spec_reg_bit(bit_of, reg),
        _ => 0u64,
    }
}

/// The loop register bit `inst` sets without reading it.
pub open spec fn defined_of(bit_of: Seq<Option<u64>>, inst: Inst) -> u64 {
    match inst {
        Inst::RegSet { reg, .. } | Inst::RegSavePos { reg } => spec_reg_bit(bit_of, reg),
        _ => 0u64,
    }
}

/// The registers live after `inst` at `pc`: those live at its successors.
pub open spec fn out_of(live: Seq<u64>, pc: usize, inst: Inst) -> u64 {
    (0u64 | live_of(live, spec_successors(pc, inst).0)) | live_of(live, spec_successors(pc, inst).1)
}

/// The liveness equation at `pc`: the registers it reads, and those live
/// after it that it does not set.
pub open spec fn live_eq(insts: Seq<Inst>, bit_of: Seq<Option<u64>>, live: Seq<u64>, pc: int) -> u64 {
    used_of(bit_of, insts[pc]) | (out_of(live, pc as usize, insts[pc]) & !defined_of(bit_of, insts[pc]))
}

/// `bit_of` gives the loop registers one bit each: no two share one.
pub open spec fn one_bit_each(bit_of: Seq<Option<u64>>) -> bool {
    forall|r: int, q: int|
        0 <= r < bit_of.len() && 0 <= q < bit_of.len() && r != q && #[trigger] bit_of[r] is Some
            && #[trigger] bit_of[q] is Some ==> bit_of[r]->Some_0 & bit_of[q]->Some_0 == 0
}

/// What the instruction at a step of a path that reads `r` first does with
/// `r`'s bit `b`.
proof fn lemma_step_bits(bit_of: Seq<Option<u64>>, inst: Inst, r: u32)
    requires
        one_bit_each(bit_of),
        (r as int) < bit_of.len(),
        bit_of[r as int] is Some,
    ensures
        reads_reg(inst, r) ==> used_of(bit_of, inst) == bit_of[r as int]->Some_0,
        !writes_reg(inst, r) ==> defined_of(bit_of, inst) & bit_of[r as int]->Some_0 == 0,
{
    let b = bit_of[r as int]->Some_0;
    match inst {
        Inst::RegSet { reg, .. } | Inst::RegSavePos { reg } => {
            if reg != r {
                if (reg as int) < bit_of.len() && bit_of[reg as int] is Some {
                    assert(bit_of[reg as int]->Some_0 & b == 0);
                } else {
                    assert(0u64 & b == 0) by (bit_vector);
                }
            }
        },
        _ => {
            assert(0u64 & b == 0) by (bit_vector);
        },
    }
}

/// A path that reads register `r` first sets `r`'s bit in a solution
/// of the liveness equations.
#[verifier::spinoff_prover]
proof fn lemma_read_live(insts: Seq<Inst>, bit_of: Seq<Option<u64>>, live: Seq<u64>, pc: usize, r: u32, n: nat)
    requires
        live.len() == insts.len(),
        forall|q: int| 0 <= q < insts.len() ==> #[trigger] live[q] == live_eq(insts, bit_of, live, q),
        one_bit_each(bit_of),
        (r as int) < bit_of.len(),
        bit_of[r as int] is Some,
        bit_of[r as int]->Some_0 != 0,
        read_first(insts, pc, r, n),
    ensures
        live[pc as int] & bit_of[r as int]->Some_0 != 0,
    decreases n,
{
    let b = bit_of[r as int]->Some_0;
    let inst = insts[pc as int];
    let used = used_of(bit_of, inst);
    let defined = defined_of(bit_of, inst);
    let out = out_of(live, pc, inst);
    assert(live[pc as int] == used | (out & !defined));
    lemma_step_bits(bit_of, inst, r);
    if reads_reg(inst, r) {
        assert((used | (out & !defined)) & b != 0) by (bit_vector)
            requires
                used == b,
                b != 0,
        ;
    } else {
        let (sa, sb) = spec_successors(pc, inst);
        let (la, lb) = (live_of(live, sa), live_of(live, sb));
        assert(out == (0u64 | la) | lb);
        let first = match sa {
            Some(s) => read_first(insts, s, r, (n - 1) as nat),
            None => false,
        };
        if first {
            lemma_read_live(insts, bit_of, live, sa->Some_0, r, (n - 1) as nat);
            assert(((0u64 | la) | lb) & b != 0) by (bit_vector)
                requires
                    la & b != 0,
            ;
        } else {
            lemma_read_live(insts, bit_of, live, sb->Some_0, r, (n - 1) as nat);
            assert(((0u64 | la) | lb) & b != 0) by (bit_vector)
                requires
                    lb & b != 0,
            ;
        }
        assert((used | (out & !defined)) & b != 0) by (bit_vector)
            requires
                out & b != 0,
                defined & b == 0,
        ;
    }
}

/// The instructions matching goes on to from `inst` at `pc`
/// ([`spec_successors`]). No loop: one step (PW8).
fn successors(pc: usize, inst: &Inst, Tracked(m): Tracked<&mut Meter>) -> (r: (Option<usize>, Option<usize>))
    ensures
        r == spec_successors(pc, *inst),
        final(m).n == old(m).n + 1,
{
    proof {
        m.n = m.n + 1;
    }
    let next = pc.checked_add(1);
    // (The closure `to`.)
    match *inst {
        Inst::Split { first, second } => (Some(first as usize), Some(second as usize)),
        Inst::Jump(t) => (Some(t as usize), None),
        Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => (next, Some(exit as usize)),
        Inst::RepeatOne { .. } => (pc.checked_add(2), None),
        Inst::LookStart { end, .. } => (next, (end as usize).checked_add(1)),
        Inst::Match | Inst::Fail => (None, None),
        _ => (next, None),
    }
}

/// Backward liveness of the loop registers (`bit_of` gives each its bit):
/// for each instruction, the registers whose value on entry some path
/// from it reads before writing. `None` if it does not settle. What it
/// returns solves the liveness equations ([`live_eq`]). Its steps
/// (PW8): at most 256 passes of one step and three per instruction (the
/// round, [`successors`] and at most one [`reg_bit`]).
fn liveness(insts: &[Inst], bit_of: &[Option<u64>], Tracked(m): Tracked<&mut Meter>) -> (r: Option<Vec<u64>>)
    ensures
        r matches Some(live) ==> live@.len() == insts@.len() && forall|q: int|
            0 <= q < insts@.len() ==> #[trigger] live@[q] == live_eq(insts@, bit_of@, live@, q),
        final(m).n <= old(m).n + super::verify::mul(256, 3 * insts@.len() as int + 1),
{
    let len = insts.len();
    proof {
        super::verify::lemma_mul_le(0, 256, 3 * len as int + 1);
    }
    let mut live = Vec::new();
    if live.try_reserve_exact(len).is_err() {
        return None;
    }
    live.resize(len, 0u64);
    let mut pass: usize = 0;
    while pass < MAX_PASSES
        invariant
            live@.len() == len,
            len == insts@.len(),
            pass <= MAX_PASSES,
            MAX_PASSES == 256,
            m.n <= old(m).n + super::verify::mul(pass as int, 3 * len + 1),
        decreases MAX_PASSES - pass,
    {
        proof {
            m.n = m.n + 1;
            super::verify::lemma_mul_step(pass as int, 3 * len + 1);
            super::verify::lemma_mul_le(pass as int + 1, 256, 3 * len as int + 1);
        }
        let ghost np = m.n;
        let mut changed = false;
        let ghost start = live@;
        // (`for pc in (0..len).rev()`.)
        let mut k: usize = len;
        while k > 0
            invariant
                live@.len() == len,
                len == insts@.len(),
                k <= len,
                !changed ==> live@ == start,
                forall|q: int| k <= q < len && !changed ==> #[trigger] live@[q] == live_eq(insts@, bit_of@, start, q),
                m.n <= np + 3 * (len - k),
            decreases k,
        {
            proof {
                m.n = m.n + 1;
            }
            k -= 1;
            let pc = k;
            let inst = &insts[pc];
            let mut out = 0u64;
            let (a, b) = successors(pc, inst, Tracked(m));
            // (`for s in successors(pc, inst).into_iter().flatten()` with
            // `live.get(s).copied().unwrap_or(0)`.)
            if let Some(s) = a {
                out |= if s < live.len() {
                    live[s]
                } else {
                    0
                };
            }
            if let Some(s) = b {
                out |= if s < live.len() {
                    live[s]
                } else {
                    0
                };
            }
            let (used, defined) = match *inst {
                Inst::NullCheck { reg, .. } | Inst::Repeat { reg, .. } | Inst::RegIncr { reg } => (
                    reg_bit(bit_of, reg, Tracked(m)),
                    0,
                ),
                Inst::RegSet { reg, .. } | Inst::RegSavePos { reg } => (0, reg_bit(bit_of, reg, Tracked(m))),
                _ => (0, 0),
            };
            let new = used | (out & !defined);
            proof {
                if !changed {
                    assert(out == (0u64 | live_of(start, a)) | live_of(start, b)) by {
                        if a is None {
                            assert(0u64 | 0u64 == 0u64) by (bit_vector);
                        }
                        if b is None {
                            let x = (0u64 | live_of(start, a));
                            assert(x | 0u64 == x) by (bit_vector);
                        }
                    }
                    assert(new == live_eq(insts@, bit_of@, start, pc as int));
                }
            }
            if live[pc] != new {
                live[pc] = new;
                changed = true;
            }
        }
        if !changed {
            proof {
                assert(live@ == start);
            }
            return Some(live);
        }
        pass += 1;
    }
    None
}

/// The lookbehinds among the open lookarounds `open`.
spec fn behinds(open: Seq<bool>) -> nat
    decreases open.len(),
{
    if open.len() == 0 {
        0
    } else {
        behinds(open.drop_last()) + if open.last() {
            1nat
        } else {
            0nat
        }
    }
}

proof fn lemma_behinds(open: Seq<bool>)
    ensures
        behinds(open) > 0 <==> exists|k: int| 0 <= k < open.len() && #[trigger] open[k],
        behinds(open) <= open.len(),
    decreases open.len(),
{
    if open.len() > 0 {
        lemma_behinds(open.drop_last());
        if behinds(open.drop_last()) > 0 {
            let k = choose|k: int| 0 <= k < open.drop_last().len() && #[trigger] open.drop_last()[k];
            assert(open[k]);
        }
        if exists|k: int| 0 <= k < open.len() && #[trigger] open[k] {
            let k = choose|k: int| 0 <= k < open.len() && #[trigger] open[k];
            if k < open.len() - 1 {
                assert(open.drop_last()[k]);
            }
        }
    }
}

/// For each instruction, whether it is inside a lookbehind body (its
/// `LookEnd` included), nested constructs too ([`in_behind`]). The
/// verifier has checked that begins and ends nest in instruction order; a
/// `LookEnd` with nothing open is `None`.
fn in_lookbehind(insts: &[Inst], Tracked(mt): Tracked<&mut Meter>) -> (r: Option<Vec<bool>>)
    ensures
        r matches Some(out) ==> out@.len() == insts@.len() && forall|p: int|
            0 <= p < insts@.len() ==> #[trigger] out@[p] == in_behind(insts@, p),
        final(mt).n <= old(mt).n + insts@.len(),
{
    let mut out = Vec::new();
    if out.try_reserve_exact(insts.len()).is_err() {
        return None;
    }
    // For each open lookaround, whether it is a lookbehind.
    let mut open: Vec<bool> = Vec::new();
    let mut depth = 0usize;
    // Where each open lookaround starts.
    let ghost mut opens: Seq<int> = Seq::empty();
    let mut i: usize = 0;
    // (`for inst in insts`.)
    while i < insts.len()
        invariant
            i <= insts@.len(),
            out@.len() == i,
            forall|p: int| 0 <= p < i ==> #[trigger] out@[p] == in_behind(insts@, p),
            open@.len() == opens.len(),
            opens.len() <= i,
            depth == behinds(open@),
            forall|k: int|
                0 <= k < opens.len() ==> {
                    &&& 0 <= #[trigger] opens[k] < i
                    &&& insts@[opens[k]] is LookStart
                    &&& open@[k] == behind_start(insts@[opens[k]])
                    &&& balance(insts@, opens[k] + 1, i as int) == opens.len() - 1 - k
                },
            forall|k: int, m: int| 0 <= k < m < opens.len() ==> #[trigger] opens[k] < #[trigger] opens[m],
            forall|s: int|
                0 <= s < i && #[trigger] insts@[s] is LookStart ==> (open_at(insts@, s, i as int) <==> exists|k: int|
                    0 <= k < opens.len() && opens[k] == s),
            mt.n == old(mt).n + i,
        decreases insts@.len() - i,
    {
        let ghost here = i as int;
        proof {
            mt.n = mt.n + 1;
            lemma_behinds(open@);
            // `here` is inside a lookbehind exactly when an open one is one.
            if depth > 0 {
                let k = choose|k: int| 0 <= k < open@.len() && #[trigger] open@[k];
                let s = opens[k];
                assert(insts@[s] is LookStart);
                assert(open_at(insts@, s, here));
                assert(in_behind(insts@, here));
            }
            if in_behind(insts@, here) {
                let s = choose|s: int|
                    0 <= s < here && behind_start(#[trigger] insts@[s]) && open_at(insts@, s, here);
                let k = choose|k: int| 0 <= k < opens.len() && opens[k] == s;
                assert(open@[k]);
            }
        }
        let inst = insts[i];
        let ghost before_opens = opens;
        let ghost before_open = open@;
        match inst {
            Inst::LookStart { look, .. } => {
                out.push(depth > 0);
                let behind = matches!(look.kind, LookKind::Behind { .. });
                if behind {
                    depth += 1;
                }
                if open.try_reserve(1).is_err() {
                    return None;
                }
                open.push(behind);
                proof {
                    opens = opens.push(here);
                    assert(open@.drop_last() == before_open);
                }
            },
            Inst::LookEnd => {
                out.push(depth > 0);
                // (`if open.pop()? {`.)
                let top = match open.pop() {
                    Some(top) => top,
                    None => {
                        return None;
                    },
                };
                proof {
                    opens = opens.drop_last();
                    assert(open@ == before_open.drop_last());
                }
                if top {
                    depth = match depth.checked_sub(1) {
                        Some(d) => d,
                        None => {
                            return None;
                        },
                    };
                }
            },
            _ => out.push(depth > 0),
        }
        proof {
            lemma_opens_step(insts@, here, before_opens, opens);
        }
        i += 1;
    }
    Some(out)
}

/// [`in_lookbehind`]'s step at `here`: the lookarounds open before it
/// (`before`, by where each starts) with its `LookStart` pushed, or the
/// last closed by its `LookEnd` (`opens`), are those open after it, each
/// as deep as it was.
proof fn lemma_opens_step(insts: Seq<Inst>, here: int, before: Seq<int>, opens: Seq<int>)
    requires
        0 <= here < insts.len(),
        forall|k: int|
            0 <= k < before.len() ==> {
                &&& 0 <= #[trigger] before[k] < here
                &&& insts[before[k]] is LookStart
                &&& balance(insts, before[k] + 1, here) == before.len() - 1 - k
            },
        forall|k: int, m: int| 0 <= k < m < before.len() ==> #[trigger] before[k] < #[trigger] before[m],
        forall|s: int|
            0 <= s < here && #[trigger] insts[s] is LookStart ==> (open_at(insts, s, here) <==> exists|k: int|
                0 <= k < before.len() && before[k] == s),
        insts[here] is LookStart ==> opens == before.push(here),
        insts[here] is LookEnd ==> before.len() > 0 && opens == before.drop_last(),
        !(insts[here] is LookStart) && !(insts[here] is LookEnd) ==> opens == before,
    ensures
        forall|k: int|
            0 <= k < opens.len() ==> {
                &&& 0 <= #[trigger] opens[k] < here + 1
                &&& insts[opens[k]] is LookStart
                &&& balance(insts, opens[k] + 1, here + 1) == opens.len() - 1 - k
            },
        forall|s: int|
            0 <= s < here + 1 && #[trigger] insts[s] is LookStart ==> (open_at(insts, s, here + 1) <==> exists|k: int|
                0 <= k < opens.len() && opens[k] == s),
{
    let next = here + 1;
    let before_opens = before;
    assert(forall|a: int| a <= here ==> #[trigger] balance(insts, a, next) == balance(insts, a, here) + nest(insts[here]));
    assert forall|k: int| 0 <= k < opens.len() implies {
        &&& 0 <= #[trigger] opens[k] < here + 1
        &&& insts[opens[k]] is LookStart
        &&& balance(insts, opens[k] + 1, here + 1) == opens.len() - 1 - k
    } by {
        if k < before.len() {
            assert(opens[k] == before[k]);
        } else {
            assert(opens[k] == here);
            assert(balance(insts, here + 1, here + 1) == 0);
        }
    }
    assert forall|s: int|
        0 <= s < next && #[trigger] insts[s] is LookStart implies (open_at(insts, s, next) <==> exists|k: int|
            0 <= k < opens.len() && opens[k] == s) by {
        if s == here {
            assert(opens[opens.len() - 1] == s);
        } else {
            let was = exists|k: int| 0 <= k < before_opens.len() && before_opens[k] == s;
            assert(open_at(insts, s, here) == was);
            if was {
                let k = choose|k: int| 0 <= k < before_opens.len() && before_opens[k] == s;
                assert(balance(insts, s + 1, here) == before_opens.len() - 1 - k);
                if opens.len() > k && opens[k] == s {
                    assert forall|e: int| s + 1 < e <= next implies #[trigger] balance(insts, s + 1, e) >= 0 by {
                        if e <= here {
                            assert(open_at(insts, s, here));
                        }
                    }
                } else {
                    // Closed by this `LookEnd`.
                    assert(balance(insts, s + 1, next) < 0);
                    assert(!open_at(insts, s, next));
                    if exists|m: int| 0 <= m < opens.len() && opens[m] == s {
                        let m = choose|m: int| 0 <= m < opens.len() && opens[m] == s;
                        assert(before_opens[m] == s);
                    }
                }
            } else {
                assert(!open_at(insts, s, next)) by {
                    let e = choose|e: int| s + 1 < e <= here && !(#[trigger] balance(insts, s + 1, e) >= 0);
                    assert(s + 1 < e <= next);
                }
                if exists|m: int| 0 <= m < opens.len() && opens[m] == s {
                    let m = choose|m: int| 0 <= m < opens.len() && opens[m] == s;
                    assert(before_opens[m] == s);
                }
            }
        }
    }
}

/// [`Plan::of_counted`]'s rounds (PW8) for `l` instructions and `r`
/// registers: a scan of the registers, at most 256 liveness passes of
/// `3 l + 1` steps (each instruction's round with its [`successors`]
/// and [`reg_bit`]), `l` rounds for each of the other five scans of the
/// instructions, with a step for each [`mark`] (two, with its
/// [`stronger`]) and [`successors`] they call (`7 l` in all), and at
/// most 64 more for each memo point (its loop registers).
pub open spec fn plan_bound(l: int, r: int) -> int {
    r + 841 * l + 256
}

/// [`plan_bound`] is non-negative.
pub proof fn lemma_plan_bound(l: int, r: int)
    requires
        0 <= l,
        0 <= r,
    ensures
        0 <= plan_bound(l, r),
{
}

impl Plan {
    /// The plan of a verified program (see the module documentation): a
    /// plan with memo points only for a program that [`memoizes`].
    #[cfg(test)]
    pub(crate) fn of<U>(prog: &Program<U>) -> (r: Plan)
        ensures
            r.spec_points() > 0 ==> memoizes(prog, &r),
    {
        let tracked mut m = Meter { n: 0 };
        Self::of_counted(prog, Tracked(&mut m))
    }

    /// The plan of a verified program (see the module documentation),
    /// its rounds counted (PW8): at most [`plan_bound`]. The shipped
    /// build reaches it through `verify::plan_of`; [`Plan::of`] is its
    /// test-only wrapper.
    pub(crate) fn of_counted<U>(prog: &Program<U>, Tracked(m): Tracked<&mut Meter>) -> (r: Plan)
        ensures
            r.spec_points() > 0 ==> memoizes(prog, &r),
            final(m).n <= old(m).n + plan_bound(prog.insts@.len() as int, prog.regs as int),
    {
        // (`Self::build(prog).unwrap_or_default()`.)
        match Self::build(prog, Tracked(m)) {
            Some(plan) => plan,
            None => Plan { point: Vec::new(), null: Vec::new(), null_regs: Vec::new() },
        }
    }

    fn build<U>(prog: &Program<U>, Tracked(m): Tracked<&mut Meter>) -> (r: Option<Plan>)
        ensures
            r matches Some(plan) ==> memoizes(prog, &plan),
            final(m).n <= old(m).n + plan_bound(prog.insts@.len() as int, prog.regs as int),
    {
        let insts = &prog.insts;
        let len = insts.len();
        let ghost n0 = m.n;
        let nregs = match usize::try_from(prog.regs) {
            Ok(n) => n,
            Err(_) => {
                return None;
            },
        };
        let mut uses = Vec::new();
        if uses.try_reserve_exact(nregs).is_err() {
            return None;
        }
        uses.resize(nregs, RegUse::Other);
        let mut any_point = false;
        // Some instruction can push a choice to backtrack to.
        let mut choice = false;
        let mut i: usize = 0;
        // (`for inst in insts`, with the closure `mark`.)
        while i < len
            invariant
                len == prog.insts@.len(),
                *insts == prog.insts,
                i <= len,
                uses@.len() == nregs,
                nregs == prog.regs,
                forall|j: int| 0 <= j < i ==> !excludes(#[trigger] prog.insts@[j]),
                forall|r: u32|
                    (r as int) < nregs && (exists|j: int|
                        0 <= j < i && counts_reg(#[trigger] prog.insts@[j], r)) ==> uses@[r as int]
                        == RegUse::Counter,
                m.n <= n0 + 3 * i,
                n0 == old(m).n,
            decreases len - i,
        {
            proof {
                m.n = m.n + 1;
            }
            let ghost before = uses@;
            match insts[i] {
                Inst::Backref { .. } | Inst::BackrefList { .. } | Inst::BackrefCaseless { .. }
                | Inst::BackrefListCaseless { .. } | Inst::Recurse { .. } | Inst::GroupEnd { .. } | Inst::Cond { .. }
                | Inst::Verb { .. } | Inst::Callout(_) | Inst::SetStart | Inst::ScriptRun { .. } => {
                    return None;
                },
                Inst::LookStart { look, cond_no, .. } => {
                    let non_atomic = !look.atomic && !look.negated;
                    let scs = matches!(look.kind, LookKind::ScanSubstring { .. });
                    if cond_no.is_some() || non_atomic || scs {
                        return None;
                    }
                },
                Inst::NullCheck { reg, .. } => mark(&mut uses, reg, RegUse::Null, Tracked(m)),
                Inst::Repeat { reg, min, max, .. } => {
                    mark(&mut uses, reg, RegUse::Counter, Tracked(m));
                    // A count between `min` and `max` is a choice.
                    if min != max {
                        choice = true;
                    }
                },
                Inst::RegIncr { reg } => mark(&mut uses, reg, RegUse::Counter, Tracked(m)),
                Inst::Split { .. } => {
                    any_point = true;
                    choice = true;
                },
                Inst::RepeatOne { min, max, mode } => {
                    any_point = true;
                    // A possessive or fixed-count repeat tries one count only.
                    if !matches!(mode, RepeatMode::Possessive) && min != max {
                        choice = true;
                    }
                },
                _ => {},
            }
            proof {
                assert forall|r: u32|
                    (r as int) < nregs && (exists|j: int|
                        0 <= j < i + 1 && counts_reg(#[trigger] prog.insts@[j], r)) implies uses@[r as int]
                    == RegUse::Counter by {
                    let j = choose|j: int|
                        0 <= j < i + 1 && counts_reg(#[trigger] prog.insts@[j], r);
                    if j < i {
                        assert(before[r as int] == RegUse::Counter);
                    }
                }
            }
            i += 1;
        }
        // With no choice, an attempt never backtracks: nothing to remember.
        if !any_point || !choice {
            return None;
        }
        // The loop registers, one bit each.
        let mut bit_of: Vec<Option<u64>> = Vec::new();
        if bit_of.try_reserve_exact(nregs).is_err() {
            return None;
        }
        let mut null_mask = 0u64;
        let mut counter_mask = 0u64;
        let mut bits = 0u32;
        // The loop registers, in order: those with a bit.
        let mut loop_regs: Vec<usize> = Vec::new();
        // The bit number of each register's bit.
        let ghost mut idx: Seq<u64> = Seq::empty();
        let ghost n1 = m.n;
        let mut k: usize = 0;
        // (`for u in &uses`.)
        while k < uses.len()
            invariant
                k <= uses@.len(),
                bit_of@.len() == k,
                idx.len() == k,
                bits <= 64,
                loop_regs@.len() == bits,
                forall|j: int| 0 <= j < loop_regs@.len() ==> #[trigger] loop_regs@[j] < k,
                m.n == n1 + k,
                n1 <= n0 + 3 * len,
                n0 == old(m).n,
                uses@.len() == nregs,
                nregs == prog.regs,
                len == prog.insts@.len(),
                forall|r: int|
                    0 <= r < k && #[trigger] bit_of@[r] is Some ==> idx[r] < bits && bit_of@[r]->Some_0 == 1u64
                        << idx[r],
                forall|r: int, q: int|
                    0 <= r < q < k && #[trigger] bit_of@[r] is Some && #[trigger] bit_of@[q] is Some ==> idx[r]
                        < idx[q],
                forall|r: int|
                    0 <= r < k && uses@[r] == RegUse::Counter ==> #[trigger] bit_of@[r] is Some && counter_mask
                        & bit_of@[r]->Some_0 == bit_of@[r]->Some_0,
            decreases uses@.len() - k,
        {
            proof {
                m.n = m.n + 1;
            }
            let u = uses[k];
            if u == RegUse::Other {
                bit_of.push(None);
                proof {
                    idx = idx.push(0);
                }
                k += 1;
                continue;
            }
            if bits == 64 {
                return None;
            }
            let b = 1u64 << (bits as u64);
            let ghost m0 = counter_mask;
            match u {
                RegUse::Null => null_mask |= b,
                _ => counter_mask |= b,
            }
            proof {
                assert forall|r: int|
                    0 <= r < k && uses@[r] == RegUse::Counter implies counter_mask & bit_of@[r]->Some_0
                    == bit_of@[r]->Some_0 by {
                    let c = bit_of@[r]->Some_0;
                    assert((m0 | b) & c == c) by (bit_vector)
                        requires
                            m0 & c == c,
                    ;
                }
                if u == RegUse::Counter {
                    assert((m0 | b) & b == b) by (bit_vector);
                }
            }
            if loop_regs.try_reserve(1).is_err() {
                return None;
            }
            loop_regs.push(k);
            bit_of.push(Some(b));
            proof {
                idx = idx.push(bits as u64);
            }
            bits += 1;
            k += 1;
        }
        proof {
            assert forall|r: int, q: int|
                0 <= r < bit_of@.len() && 0 <= q < bit_of@.len() && r != q && #[trigger] bit_of@[r] is Some
                    && #[trigger] bit_of@[q] is Some implies bit_of@[r]->Some_0 & bit_of@[q]->Some_0 == 0 by {
                let (x, y) = (idx[r], idx[q]);
                assert(x != y);
                assert((1u64 << x) & (1u64 << y) == 0) by (bit_vector)
                    requires
                        x != y,
                        x < 64,
                        y < 64,
                ;
            }
            assert forall|r: int| 0 <= r < bit_of@.len() && #[trigger] bit_of@[r] is Some implies bit_of@[r]->Some_0
                != 0 by {
                let x = idx[r];
                assert(1u64 << x != 0) by (bit_vector)
                    requires
                        x < 64,
                ;
            }
        }
        proof {
            super::verify::lemma_mul_is(256, 3 * len as int + 1);
        }
        let live = match liveness(insts, &bit_of, Tracked(m)) {
            Some(live) => live,
            None => {
                return None;
            },
        };
        let behind = match in_lookbehind(insts, Tracked(m)) {
            Some(behind) => behind,
            None => {
                return None;
            },
        };
        // Steps so far: the two scans, the liveness passes and the
        // lookbehind scan.
        let ghost n2 = m.n;
        proof {
            assert(n2 <= n0 + nregs + 772 * len + 256);
        }
        // Edges into each instruction (the start counts as one).
        let mut incoming: Vec<u8> = Vec::new();
        if incoming.try_reserve_exact(len).is_err() {
            return None;
        }
        incoming.resize(len, 0);
        // (`if let Some(first) = incoming.first_mut()`.)
        if len > 0 {
            incoming[0] = 1;
        }
        let mut pc: usize = 0;
        // (`for (pc, inst) in insts.iter().enumerate()`, then each of
        // `successors(pc, inst).into_iter().flatten()`.)
        while pc < len
            invariant
                incoming@.len() == len,
                len == insts@.len(),
                m.n <= n2 + 2 * pc,
                pc <= len,
                n2 <= n0 + nregs + 772 * len + 256,
                n0 == old(m).n,
                nregs == prog.regs,
            decreases len - pc,
        {
            proof {
                m.n = m.n + 1;
            }
            let (a, b) = successors(pc, &insts[pc], Tracked(m));
            if let Some(t) = a {
                if t < incoming.len() {
                    incoming[t] = incoming[t].saturating_add(1);
                }
            }
            if let Some(t) = b {
                if t < incoming.len() {
                    incoming[t] = incoming[t].saturating_add(1);
                }
            }
            pc += 1;
        }
        let mut point: Vec<u32> = Vec::new();
        if point.try_reserve_exact(len).is_err() {
            return None;
        }
        point.resize(len, NONE);
        proof {
            assert forall|q: int| 0 <= q < len implies #[trigger] point@[q] == NONE by {
                assert(cloned::<u32>(NONE, point@[q]));
            }
        }
        let mut null: Vec<(u32, u32)> = Vec::new();
        let mut null_regs: Vec<u32> = Vec::new();
        let ghost n3 = m.n;
        let mut pc: usize = 0;
        // (`for (pc, inst) in insts.iter().enumerate()`.)
        while pc < len
            invariant
                point@.len() == len,
                len == insts@.len(),
                live@.len() == len,
                behind@.len() == len,
                forall|q: int|
                    0 <= q < len && #[trigger] point@[q] != NONE ==> !behind@[q] && live@[q] & counter_mask == 0,
                loop_regs@.len() <= 64,
                forall|j: int| 0 <= j < loop_regs@.len() ==> #[trigger] loop_regs@[j] < bit_of@.len(),
                *insts == prog.insts,
                n3 <= n0 + nregs + 774 * len + 256,
                n0 == old(m).n,
                nregs == prog.regs,
                m.n <= n3 + 65 * pc,
                pc <= len,
            decreases len - pc,
        {
            proof {
                m.n = m.n + 1;
            }
            // A split that only one edge reaches is explored at most as
            // often as what reaches it, so the joins (loop heads among
            // them) are enough, as Davis et al. select them. (A guarded
            // arm, `Split { .. } if incoming.get(pc).is_some_and(..)`.)
            let at = match insts[pc] {
                Inst::Split { .. } => {
                    if pc < incoming.len() && incoming[pc] > 1 {
                        pc
                    } else {
                        pc += 1;
                        continue;
                    }
                },
                Inst::RepeatOne { .. } => match pc.checked_add(2) {
                    Some(at) => at,
                    None => {
                        return None;
                    },
                },
                _ => {
                    pc += 1;
                    continue;
                },
            };
            // (`!behind.get(at).copied().unwrap_or(true)` and
            // `live.get(at).is_some_and(|&l| l & counter_mask == 0)`.)
            let usable = at < len && !behind[at] && live[at] & counter_mask == 0;
            if !usable || point[at] != NONE {
                pc += 1;
                continue;
            }
            let start = match u32::try_from(null_regs.len()) {
                Ok(s) => s,
                Err(_) => {
                    return None;
                },
            };
            let l = live[at];
            let ghost ni = m.n;
            let mut j: usize = 0;
            // (`for &reg in &loop_regs`, with a let chain: the loop
            // registers in order, as a scan of `bit_of` meets them; no
            // other register has a bit.)
            while j < loop_regs.len()
                invariant
                    j <= loop_regs@.len(),
                    loop_regs@.len() <= 64,
                    forall|q: int| 0 <= q < loop_regs@.len() ==> #[trigger] loop_regs@[q] < bit_of@.len(),
                    m.n == ni + j,
                    ni <= n3 + 65 * pc + 1,
                    pc < len,
                    *insts == prog.insts,
                    n3 <= n0 + nregs + 774 * len + 256,
                    n0 == old(m).n,
                    nregs == prog.regs,
                    len == prog.insts@.len(),
                decreases loop_regs@.len() - j,
            {
                proof {
                    m.n = m.n + 1;
                }
                let reg = loop_regs[j];
                if let Some(b) = bit_of[reg] {
                    if b & null_mask & l != 0 {
                        if null_regs.try_reserve(1).is_err() {
                            return None;
                        }
                        match u32::try_from(reg) {
                            Ok(r) => null_regs.push(r),
                            Err(_) => {
                                return None;
                            },
                        }
                    }
                }
                j += 1;
            }
            let end = match u32::try_from(null_regs.len()) {
                Ok(e) => e,
                Err(_) => {
                    return None;
                },
            };
            // (`*point.get_mut(at)? = u32::try_from(null.len()).ok()?`.)
            let p = match u32::try_from(null.len()) {
                Ok(p) => p,
                Err(_) => {
                    return None;
                },
            };
            point[at] = p;
            if null.try_reserve(1).is_err() {
                return None;
            }
            null.push((start, end));
            pc += 1;
        }
        // One repeat's counts, no join and no loop around them reach no
        // state twice within an attempt (`\w+(?=@)`): nothing to gain from
        // a table, and such patterns are common. A loop around the repeat
        // (`(a+)+b`, whose loop head is not a split) reaches its states
        // again. (Two `any`s over `insts.iter().enumerate()`.)
        let mut joins = false;
        let mut looped = false;
        let ghost n4 = m.n;
        let mut pc: usize = 0;
        while pc < len
            invariant
                point@.len() == len,
                len == insts@.len(),
                n4 <= n0 + nregs + 839 * len + 256,
                n0 == old(m).n,
                nregs == prog.regs,
                m.n <= n4 + 2 * pc,
                pc <= len,
            decreases len - pc,
        {
            proof {
                m.n = m.n + 1;
            }
            if !joins {
                if let Inst::Split { .. } = insts[pc] {
                    joins = point[pc] != NONE;
                }
            }
            if !looped {
                let (a, b) = successors(pc, &insts[pc], Tracked(m));
                // (`.any(|t| t <= pc)`.)
                if let Some(t) = a {
                    looped = t <= pc;
                }
                if !looped {
                    if let Some(t) = b {
                        looped = t <= pc;
                    }
                }
            }
            pc += 1;
        }
        if null.is_empty() || (!joins && !looped && null.len() < 2) {
            return None;
        }
        let plan = Plan { point, null, null_regs };
        proof {
            assert forall|q: int| #[trigger] plan.spec_point(q) is Some implies {
                &&& 0 <= q < prog.insts@.len()
                &&& !in_behind(prog.insts@, q)
                &&& forall|r: u32, n: nat|
                    r < prog.regs && counter(prog, r) ==> !(#[trigger] read_first(prog.insts@, q as usize, r, n))
            } by {
                assert(plan.point@[q] != NONE);
                assert forall|r: u32, n: nat| r < prog.regs && counter(prog, r) implies !(#[trigger] read_first(
                    prog.insts@,
                    q as usize,
                    r,
                    n,
                )) by {
                    assert(uses@[r as int] == RegUse::Counter);
                    let c = bit_of@[r as int]->Some_0;
                    let lq = live@[q];
                    assert(lq & c == 0) by (bit_vector)
                        requires
                            lq & counter_mask == 0,
                            counter_mask & c == c,
                    ;
                    if read_first(prog.insts@, q as usize, r, n) {
                        lemma_read_live(prog.insts@, bit_of@, live@, q as usize, r, n);
                    }
                }
            }
        }
        Some(plan)
    }
}

} // verus!

impl fmt::Debug for Plan {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Plan")
            .field("points", &self.points())
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for Memo {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Memo")
            .field("status", &self.status)
            .field("base", &self.base)
            .field("words", &self.words.len())
            .field("pending", &self.pending.len())
            .finish_non_exhaustive()
    }
}

#[cfg(any(test, feature = "test-util"))]
thread_local! {
    static MODE: Cell<Mode> = const { Cell::new(Mode::Auto) };
    static STATS: Cell<Stats> = const { Cell::new(Stats::ZERO) };
}

/// [`thread_mode`] in a test build: this thread's switch ([`set_mode`]).
#[cfg(any(test, feature = "test-util"))]
#[inline(always)]
fn thread_mode() -> Mode {
    MODE.with(Cell::get)
}

/// [`thread_stats_add`] in a test build: onto this thread's [`Stats`].
#[cfg(any(test, feature = "test-util"))]
#[inline(always)]
fn thread_stats_add(mine: Stats) {
    STATS.with(|s| {
        let mut t = s.get();
        t.add(&mine);
        s.set(t);
    });
}

/// Sets how this thread's matches use memoization, for tests that compare
/// the matcher with and without it. Read when a search starts. Built only
/// with the `test-util` feature.
#[doc(hidden)]
#[cfg(any(test, feature = "test-util"))]
pub fn set_mode(mode: Mode) {
    MODE.with(|m| m.set(mode));
}

/// This thread's [`Stats`] since the last call, which resets them. Built
/// only with the `test-util` feature.
#[doc(hidden)]
#[cfg(any(test, feature = "test-util"))]
pub fn take_stats() -> Stats {
    STATS.with(|s| s.replace(Stats::ZERO))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::vm::prog::{Look, Program};

    fn plan(insts: Vec<Inst>, regs: u32) -> Plan {
        let mut p: Program<u8> = Program::new(insts, 0);
        p.regs = regs;
        Plan::of(&p)
    }

    #[test]
    fn splits_and_repeat_continuations_are_points() {
        // (?:a|b)*a+c
        let p = plan(
            vec![
                Inst::Split {
                    first: 1,
                    second: 6,
                },
                Inst::Split {
                    first: 2,
                    second: 4,
                },
                Inst::Char(u32::from(b'a')),
                Inst::Jump(5),
                Inst::Char(u32::from(b'b')),
                Inst::Jump(0),
                Inst::RepeatOne {
                    min: 1,
                    max: u32::MAX,
                    mode: crate::vm::RepeatMode::Greedy,
                },
                Inst::Char(u32::from(b'a')),
                Inst::Char(u32::from(b'c')),
                Inst::Match,
            ],
            0,
        );
        // The loop head (two edges reach it) and the repeat's continuation;
        // the alternation's split has one edge in.
        assert_eq!(p.points(), 2);
        assert_eq!(p.point(0), Some(0));
        assert_eq!(p.point(1), None);
        assert_eq!(p.point(8), Some(1));
        assert_eq!(p.point(2), None);
    }

    #[test]
    fn excluded_constructs_never_memoize() {
        let tail = |i: Inst| {
            vec![
                Inst::Split {
                    first: 1,
                    second: 2,
                },
                i,
                Inst::Match,
            ]
        };
        for i in [
            Inst::Backref {
                group: 0,
                caseless: false,
            },
            Inst::SetStart,
            Inst::Callout(0),
            Inst::Verb {
                verb: crate::vm::Verb::Commit,
                name: None,
            },
        ] {
            assert_eq!(plan(tail(i), 0).points(), 0, "{i:?}");
        }
        // No split or repeat: nothing to remember.
        assert_eq!(plan(vec![Inst::Char(1), Inst::Match], 0).points(), 0);
        // One repeat and no join: no state is reached twice.
        let repeat = |mode| Inst::RepeatOne {
            min: 1,
            max: u32::MAX,
            mode,
        };
        let one = vec![
            repeat(crate::vm::RepeatMode::Greedy),
            Inst::Char(1),
            Inst::Char(2),
            Inst::Match,
        ];
        assert_eq!(plan(one, 0).points(), 0);
        // Two in a row: the second's start is reached once per count of
        // the first.
        let two = vec![
            repeat(crate::vm::RepeatMode::Greedy),
            Inst::Char(1),
            repeat(crate::vm::RepeatMode::Greedy),
            Inst::Char(1),
            Inst::Char(2),
            Inst::Match,
        ];
        assert_eq!(plan(two, 0).points(), 2);
        // Possessive and fixed-count repeats with no split (glib's
        // `(\d{4})-(\d{2})`, #1263): no choice point.
        let fixed = |n| Inst::RepeatOne {
            min: n,
            max: n,
            mode: crate::vm::RepeatMode::Greedy,
        };
        let no_choice = vec![
            repeat(crate::vm::RepeatMode::Possessive),
            Inst::Char(1),
            fixed(2),
            Inst::Char(1),
            repeat(crate::vm::RepeatMode::Possessive),
            Inst::Char(2),
            Inst::Match,
        ];
        assert_eq!(plan(no_choice.clone(), 0).points(), 0);
        // One lazy repeat among them is a choice.
        let mut lazy = no_choice;
        lazy[2] = repeat(crate::vm::RepeatMode::Lazy);
        assert_eq!(plan(lazy, 0).points(), 3);
        // A counted group with a count between `min` and `max` is a
        // choice (`(?:ab){0,2}\d{2}c`); one of a fixed count is not.
        let group = |min, max| {
            vec![
                Inst::Repeat {
                    reg: 0,
                    min,
                    max,
                    greedy: true,
                    exit: 5,
                },
                Inst::RegIncr { reg: 0 },
                Inst::Char(1),
                Inst::Char(2),
                Inst::Jump(0),
                fixed(2),
                Inst::Char(3),
                Inst::Char(4),
                Inst::Match,
            ]
        };
        assert!(plan(group(0, 2), 1).points() > 0);
        assert_eq!(plan(group(2, 2), 1).points(), 0);
    }

    #[test]
    fn lookbehind_bodies_and_counters_are_not_points() {
        let behind = Look {
            kind: LookKind::Behind { min: 1, max: 2 },
            negated: false,
            atomic: true,
        };
        // (?<=a|bc)x
        let p = plan(
            vec![
                Inst::LookStart {
                    look: behind,
                    end: 6,
                    cond_no: None,
                },
                Inst::Split {
                    first: 2,
                    second: 4,
                },
                Inst::Char(u32::from(b'a')),
                Inst::Jump(6),
                Inst::Char(u32::from(b'b')),
                Inst::Char(u32::from(b'c')),
                Inst::LookEnd,
                Inst::Split {
                    first: 8,
                    second: 9,
                },
                Inst::Char(u32::from(b'x')),
                Inst::Jump(7),
                Inst::Match,
            ],
            0,
        );
        assert_eq!(p.point(1), None);
        assert_eq!(p.point(7), Some(0));
        // (?:a|b){2,3}c: the split inside the counted loop is not a point,
        // nor the loop's own choice; nothing is left.
        let p = plan(
            vec![
                Inst::RegSet { reg: 0, value: 0 },
                Inst::Repeat {
                    reg: 0,
                    min: 2,
                    max: 3,
                    greedy: true,
                    exit: 8,
                },
                Inst::RegIncr { reg: 0 },
                Inst::Split {
                    first: 4,
                    second: 6,
                },
                Inst::Char(u32::from(b'a')),
                Inst::Jump(7),
                Inst::Char(u32::from(b'b')),
                Inst::Jump(1),
                Inst::Char(u32::from(b'c')),
                Inst::Match,
            ],
            1,
        );
        assert_eq!(p.points(), 0);
    }

    #[test]
    fn null_check_registers_are_listed() {
        // (?:a*)*b, a* as a loop: L: Split; RegSavePos r0; M: Split; a;
        // Jump M; NullCheck r0; Jump L
        let p = plan(
            vec![
                Inst::Split {
                    first: 1,
                    second: 7,
                },
                Inst::RegSavePos { reg: 0 },
                Inst::Split {
                    first: 3,
                    second: 5,
                },
                Inst::Char(u32::from(b'a')),
                Inst::Jump(2),
                Inst::NullCheck { reg: 0, exit: 7 },
                Inst::Jump(0),
                Inst::Char(u32::from(b'b')),
                Inst::Match,
            ],
            1,
        );
        let outer = p.point(0).unwrap_or(NONE);
        let inner = p.point(2).unwrap_or(NONE);
        assert!(p.null_regs(outer).is_empty());
        assert_eq!(p.null_regs(inner), [0]);
    }

    #[test]
    fn null_check_registers_skip_other_registers_in_order() {
        // Registers 0 and 2 are a group's start (no bit), 1 and 3 empty-
        // iteration checks that nothing sets, so both are live at each
        // join: each point lists 1 and 3, in register order (PW8 reads
        // them from the loop registers, not from every register).
        let p = plan(
            vec![
                Inst::Split {
                    first: 1,
                    second: 9,
                },
                Inst::RegSavePos { reg: 0 },
                Inst::RegSavePos { reg: 2 },
                Inst::Split {
                    first: 4,
                    second: 6,
                },
                Inst::Char(u32::from(b'a')),
                Inst::Jump(3),
                Inst::NullCheck { reg: 1, exit: 9 },
                Inst::NullCheck { reg: 3, exit: 9 },
                Inst::Jump(0),
                Inst::Char(u32::from(b'b')),
                Inst::Match,
            ],
            4,
        );
        let outer = p.point(0).unwrap_or(NONE);
        let inner = p.point(3).unwrap_or(NONE);
        assert_ne!(outer, NONE);
        assert_ne!(inner, NONE);
        assert_eq!(p.null_regs(outer), [1, 3]);
        assert_eq!(p.null_regs(inner), [1, 3]);
    }

    #[test]
    fn table_grows_by_chunks_and_rebases() {
        let mut m = Memo {
            stride: 3,
            base: 10,
            ..Memo::default()
        };
        assert_eq!(m.growth(2, 9), Err(()));
        assert_eq!(m.growth(1, 10), Ok(Some(3)));
        assert_eq!(m.growth(0, 10 + 64), Ok(Some(6)));
        assert!(m.grow(6));
        m.set(0, 10 + 64);
        assert!(m.failed(0, 10 + 64));
        assert!(!m.failed(1, 10 + 64));
        assert!(!m.failed(0, 10));
        m.rebase(10 + 64);
        assert_eq!(m.base, 10 + 64);
        assert_eq!(m.words.len(), 3);
        assert!(m.failed(0, 10 + 64));
    }
}
