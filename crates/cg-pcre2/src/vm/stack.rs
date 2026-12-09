//! The backtrack stack, the undo trail and the reusable [`MatchState`]
//! (design 4.3). Everything here is a heap `Vec`; nothing recurses.
//!
//! - The **stack** holds [`Frame`]s: choice points to resume at, the
//!   untried counts of a one-character repeat, and group frames that the
//!   extension modules (atomic groups, lookaround, recursion, verbs) push
//!   and interpret.
//! - The **trail** records the old value of every slot, register, match
//!   start and mark written while a frame is on the stack. Backtracking to
//!   a frame undoes the trail down to the length the frame recorded.
//!   Writes made with an empty stack are not recorded: there is nothing to
//!   go back to.
//! - The **ext** stack is scratch space for the extension modules
//!   (recursion capture snapshots and the like); a frame's `aux` can record
//!   its length.
//!
//! A `MatchState` lives in the match data and is reused across calls, so
//! its capacity is kept between matches.

use super::memo::Memo;
use super::runs::Runs;
use vstd::prelude::*;

use crate::budget::capacity;

verus! {

#[cfg(verus_keep_ghost)]
use vstd::layout::size_of;

/// What a group frame belongs to. The module named for each kind decides
/// what backtracking into it means.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GroupKind {
    /// An atomic group (assert.rs, #16).
    Atomic,
    /// A lookaround (assert.rs, #16).
    Look,
    /// A recursion or subroutine call (recurse.rs, #17).
    Recurse,
    /// A backtracking verb (verbs.rs, #18).
    Verb,
}

/// One backtrack stack entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Frame {
    /// A choice point: on backtracking, undo the trail to `trail` and
    /// resume at instruction `pc`, subject position `pos`.
    Choice {
        /// Instruction to resume at.
        pc: u32,
        /// Subject position to resume at.
        pos: usize,
        /// Trail length when the frame was pushed.
        trail: usize,
    },
    /// A group boundary pushed by an extension module.
    Group {
        /// Which module owns it.
        kind: GroupKind,
        /// An instruction index, as the owner defines.
        pc: u32,
        /// A subject position, as the owner defines.
        pos: usize,
        /// Trail length when the frame was pushed.
        trail: usize,
        /// Owner-defined data (for example an ext-stack length).
        aux: usize,
    },
    /// The counts of an [`Inst::RepeatOne`](super::Inst::RepeatOne) not
    /// yet tried. The extension modules treat it as a choice point. On
    /// backtracking a greedy repeat gives back one item and a lazy one
    /// takes one more (`exec.rs`).
    Repeat {
        /// The `RepeatOne` instruction.
        pc: u32,
        /// Where the item run ends now.
        pos: usize,
        /// Trail length when the frame was pushed.
        trail: usize,
        /// Greedy: where the run ends at the minimum count, the floor for
        /// giving back. Lazy: how many more items may be taken
        /// (`usize::MAX` when unbounded).
        aux: usize,
    },
    /// The choice point of a memoized `Split` at `pc` (`memo.rs`, design
    /// 4.3 "Memoization"): backtracking onto it resumes at the split's
    /// second branch, as a [`Frame::Choice`] would, and notes the state
    /// `(pc, pos)` so that its failure is recorded once that branch fails
    /// too. Other modules treat it as a choice point.
    Memo {
        /// The `Split`.
        pc: u32,
        /// The subject position of the state.
        pos: usize,
        /// Trail length when the frame was pushed.
        trail: usize,
    },
}

impl Frame {
    /// The trail length recorded in the frame.
    pub fn trail(&self) -> (r: usize)
        ensures
            r == match *self {
                Frame::Choice { trail, .. } => trail,
                Frame::Group { trail, .. } => trail,
                Frame::Repeat { trail, .. } => trail,
                Frame::Memo { trail, .. } => trail,
            },
    {
        match *self {
            Frame::Choice { trail, .. }
            | Frame::Group { trail, .. }
            | Frame::Repeat { trail, .. }
            | Frame::Memo { trail, .. } => trail,
        }
    }
}

/// One undo-trail entry: the value something had before a write.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Undo {
    /// A capture slot, with the previous "last capture" group.
    Slot {
        /// Slot index.
        slot: usize,
        /// Previous value.
        old: Option<usize>,
        /// Previous last-closed group.
        old_last: u32,
    },
    /// A register.
    Reg {
        /// Register index.
        reg: usize,
        /// Previous value.
        old: usize,
    },
    /// The reported match start (`\K`).
    Start {
        /// Previous value.
        old: usize,
    },
    /// The current mark (`(*MARK)`, #18).
    Mark {
        /// Previous value.
        old: Option<u32>,
    },
    /// The innermost open non-atomic assertion
    /// ([`MatchState::open_look`]).
    OpenLook {
        /// Previous value.
        old: Option<usize>,
    },
}

/// A run of Regional_Indicator characters a count read, over the units
/// above `floor` of a subject `len` units long: every unit from `start` to
/// `end` is in one of them, each `width` units long, and the character
/// before `start` is not one (or `start` is the floor). A later count in
/// the same run stops at the first character boundary of it that it
/// reaches (`unicode::ext_grapheme`, #445).
#[derive(Clone, Copy, Debug)]
pub(crate) struct RiRun {
    pub(crate) floor: usize,
    pub(crate) len: usize,
    pub(crate) start: usize,
    pub(crate) end: usize,
    /// The units in each of them (0 when the run is empty).
    pub(crate) width: usize,
    /// Always `None`, and never read: the count records nothing in the
    /// inspected range (#600). The field stays because removing it moves
    /// `vm::assert::look_end` to 80.7% of its rlimit and `look_behind` to
    /// 67.8% (57.6% and 57.2% with it), above verus/RLIMIT's max-share.
    /// TODO(#1489): drop it once those proofs are split.
    #[allow(dead_code)]
    pub(crate) reach: Option<usize>,
}

impl RiRun {
    /// The number of Regional_Indicators that end at `pos`, if `pos` is a
    /// character boundary in the run.
    pub(crate) fn count_at(&self, pos: usize) -> (r: Option<usize>)
        ensures
            r matches Some(n) ==> self.start <= pos <= self.end && (pos == self.start ==> n == 0) && (pos
                > self.start ==> self.width > 0 && pos == self.start + n * self.width),
    {
        if pos < self.start || pos > self.end {
            return None;
        }
        let d = pos - self.start;
        if d == 0 {
            Some(0)
        } else if self.width == 0 || !d.is_multiple_of(self.width) {
            None
        } else {
            proof {
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(d as int, self.width as int);
                vstd::arithmetic::mul::lemma_mul_is_commutative(self.width as int, (d / self.width) as int);
            }
            Some(d / self.width)
        }
    }
}

/// [`MatchState::skip_end`]: a `(*SKIP:NAME)` of the attempt acted and the
/// attempt went on (#1949).
pub(crate) const SKIP_ACTED: u8 = 1;
/// [`MatchState::skip_end`]: the attempt ended at a `(*SKIP:NAME)` with no
/// matching mark.
pub(crate) const SKIP_UNFOUND: u8 = 2;

/// Per-match working memory, kept in the match data between calls.
#[derive(Clone, Debug, Default)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct MatchState {
    pub(crate) stack: Vec<Frame>,
    pub(crate) trail: Vec<Undo>,
    pub(crate) ext: Vec<usize>,
    pub(crate) slots: Vec<Option<usize>>,
    pub(crate) regs: Vec<usize>,
    pub(crate) start: usize,
    pub(crate) capture_last: u32,
    pub(crate) mark: Option<u32>,
    /// The innermost active recursion (recurse.rs, #17): the ext-stack
    /// index of its call record.
    pub(crate) recursion: Option<usize>,
    /// The innermost open non-atomic assertion (`(*napla:`,
    /// `(*scan_substring:`, assert.rs): the stack index of its open frame,
    /// so its end finds the frame without scanning the body's frames.
    /// Trailed.
    pub(crate) open_look: Option<usize>,
    /// The furthest position a failure, an assertion's end or a `\b`
    /// look-ahead reached in this attempt (upstream's `last_used_ptr`),
    /// for the recursion loop check.
    pub(crate) last_used: usize,
    /// The name of the last `(*MARK)`, `(*COMMIT)`, `(*PRUNE)` or `(*THEN)`
    /// run, kept through backtracking (upstream's `nomatch_mark`). The VM
    /// never clears it; the driver clears it once per match call.
    pub(crate) nomatch_mark: Option<u32>,
    /// The callout flags for the next callout (`callout.rs`, #40): set
    /// when an attempt starts and when the VM backtracks, cleared by each
    /// callout. The driver clears them once per match call.
    pub(crate) callout_flags: u32,
    /// The `(*SKIP:NAME)`s run in this attempt, in execution order
    /// (upstream's `skip_arg_count`, `verbs.rs`, #88). Reset when an
    /// attempt starts; not trailed.
    pub(crate) skip_count: usize,
    /// How many `(*SKIP:NAME)`s, counted from the start of an attempt, are
    /// ignored (upstream's `ignore_skip_arg`, #88): set when one finds no
    /// mark, kept into the next attempt only after a forward `(*SKIP)`.
    /// The driver clears it once per match call.
    pub(crate) skip_ignore: usize,
    /// The driver runs no other attempt at this start position
    /// (upstream's `anchored`, or `PCRE2_FIRSTLINE` at a newline), so a
    /// `(*SKIP:NAME)` with no matching mark ends the attempt with no match,
    /// as upstream's re-run never happens (`verbs.rs`, #244, #258). Set by
    /// the driver before each attempt.
    pub(crate) no_rerun: bool,
    /// Where the attempt stands with its `(*SKIP:NAME)`s; reset to 0 when
    /// an attempt starts. [`SKIP_UNFOUND`]: the attempt ended at one with
    /// no matching mark, and `skip_ignore` carries into the next attempt
    /// (in the next `PCRE2_MATCH_INVALID_UTF` fragment, or the re-run at
    /// the same start, `exec::rerun`, #1949), as upstream's
    /// `ignore_skip_arg` does. [`SKIP_ACTED`]: one was backtracked onto and
    /// found its mark or an open call, and the attempt went on (its skip
    /// confined by a negative assertion or the call), so one that finds no
    /// mark ends the run for `exec_attempt` to re-run (`verbs.rs`, #1949).
    /// One field,
    /// not two: each field of the state costs the proofs that keep it
    /// whole.
    pub(crate) skip_end: u8,
    /// The memo table and the search it belongs to (`memo.rs`).
    pub(crate) memo: Memo,
    /// For each group, the ext-stack index of the innermost active
    /// recursion into it (`usize::MAX`: none), so the loop check finds it
    /// without walking the chain of calls (recurse.rs, #288). Grown on the
    /// first call into a group; emptied when an attempt starts.
    pub(crate) innermost: Vec<usize>,
    /// Where class runs ended earlier in this match call (`runs.rs`,
    /// #316).
    pub(crate) runs: Runs,
    /// The last count of the Regional_Indicator characters before a
    /// position that `\X` took in this match call (`unicode::ext_grapheme`,
    /// #445). The driver clears it once per match call.
    pub(crate) ri_run: Option<RiRun>,
    /// The backtracking JIT's native attempt's buffers (`bt.rs`): set and
    /// cleared around each VM call.
    pub(crate) bt: super::bt::BtScratch,
}

impl MatchState {
    /// An empty state; it grows on first use.
    pub fn new() -> MatchState {
        MatchState::default()
    }

    /// The capture slots of the last attempt: `2 * (captures + 1)` entries,
    /// slot `2n`/`2n + 1` being group `n`'s start and end. After a match,
    /// slots 0 and 1 hold the reported start and the end.
    pub fn slots(&self) -> &[Option<usize>] {
        &self.slots
    }

    /// The highest-numbered group closed most recently (`capture_last`).
    pub fn capture_last(&self) -> u32 {
        self.capture_last
    }

    /// The current mark: an index into the program's verb names.
    pub fn mark(&self) -> (r: Option<u32>)
        ensures
            r == self.spec_mark(),
    {
        self.mark
    }

    /// The mark to report after a no-match or partial result: the name of
    /// the last named verb run since the driver cleared it, even if
    /// backtracking has passed it since (an index into the program's verb
    /// names).
    pub fn nomatch_mark(&self) -> (r: Option<u32>)
        ensures
            r == self.spec_nomatch_mark(),
    {
        self.nomatch_mark
    }

    /// What [`MatchState::mark`] returns, for its public contract (a
    /// public function's contract cannot name a crate-private field).
    pub closed spec fn spec_mark(&self) -> Option<u32> {
        self.mark
    }

    /// What [`MatchState::nomatch_mark`] returns.
    pub closed spec fn spec_nomatch_mark(&self) -> Option<u32> {
        self.nomatch_mark
    }

    /// The accessors' views are the fields (VS-mark-b, part 2h).
    pub(crate) proof fn lemma_marks(&self)
        ensures
            self.spec_mark() == self.mark,
            self.spec_nomatch_mark() == self.nomatch_mark,
    {
    }

    /// Bytes of memory the state holds (for
    /// `pcre2_get_match_data_heapframes_size`).
    pub fn heap_size(&self) -> usize {
        use std::mem::size_of;
        0usize
            .saturating_add(capacity(&self.stack).saturating_mul(size_of::<Frame>()))
            .saturating_add(capacity(&self.trail).saturating_mul(size_of::<Undo>()))
            .saturating_add(capacity(&self.ext).saturating_mul(size_of::<usize>()))
            .saturating_add(capacity(&self.slots).saturating_mul(size_of::<Option<usize>>()))
            .saturating_add(capacity(&self.regs).saturating_mul(size_of::<usize>()))
            .saturating_add(capacity(&self.innermost).saturating_mul(size_of::<usize>()))
            .saturating_add(runs_capacity_bytes(&self.runs))
            .saturating_add(memo_capacity_bytes(&self.memo))
    }

    /// The bytes [`MatchState::heap_used`] reports: the elements in use
    /// times their sizes, summed, saturating at `usize::MAX`.
    pub(crate) open spec fn spec_heap_used(&self) -> usize {
        saturate(
            saturate((self.stack@.len() * size_of::<Frame>()) as int)
                + saturate((self.trail@.len() * size_of::<Undo>()) as int)
                + saturate((self.ext@.len() * size_of::<usize>()) as int)
                + saturate((self.slots@.len() * size_of::<Option<usize>>()) as int)
                + saturate((self.regs@.len() * size_of::<usize>()) as int)
                + saturate((self.innermost@.len() * size_of::<usize>()) as int)
                + spec_runs_bytes(self.runs) as int
                + spec_memo_bytes(self.memo) as int,
        )
    }

    /// The bytes in use as an unbounded sum: [`MatchState::spec_heap_used`]
    /// before it saturates (verus/theorems/HL1.md).
    pub(crate) open spec fn spec_heap_need(&self) -> int {
        self.stack@.len() * size_of::<Frame>() + self.trail@.len() * size_of::<Undo>() + self.ext@.len()
            * size_of::<usize>() + self.slots@.len() * size_of::<Option<usize>>() + self.regs@.len() * size_of::<
            usize,
        >() + self.innermost@.len() * size_of::<usize>() + spec_runs_bytes(self.runs) as int + spec_memo_bytes(
            self.memo,
        ) as int
    }

    /// [`MatchState::spec_heap_used`] is the need, saturated: never more,
    /// and the same while it is below `usize::MAX`.
    pub(crate) proof fn lemma_used_need(&self)
        ensures
            self.spec_heap_used() <= self.spec_heap_need(),
            self.spec_heap_used() < usize::MAX ==> self.spec_heap_used() == self.spec_heap_need(),
    {
        lemma_mul_nonneg(self.stack@.len() as int, size_of::<Frame>() as int);
        lemma_mul_nonneg(self.trail@.len() as int, size_of::<Undo>() as int);
        lemma_mul_nonneg(self.ext@.len() as int, size_of::<usize>() as int);
        lemma_mul_nonneg(self.slots@.len() as int, size_of::<Option<usize>>() as int);
        lemma_mul_nonneg(self.regs@.len() as int, size_of::<usize>() as int);
        lemma_mul_nonneg(self.innermost@.len() as int, size_of::<usize>() as int);
    }

    /// The need of `b` is at most `a`'s when every part of `b` is at most
    /// `a`'s: popping, truncating and dropping a table never add to it.
    pub(crate) proof fn lemma_need_le(a: &MatchState, b: &MatchState)
        requires
            b.stack@.len() <= a.stack@.len(),
            b.trail@.len() <= a.trail@.len(),
            b.ext@.len() <= a.ext@.len(),
            b.slots@.len() <= a.slots@.len(),
            b.regs@.len() <= a.regs@.len(),
            b.innermost@.len() <= a.innermost@.len(),
            spec_runs_bytes(b.runs) <= spec_runs_bytes(a.runs),
            spec_memo_bytes(b.memo) <= spec_memo_bytes(a.memo),
        ensures
            b.spec_heap_need() <= a.spec_heap_need(),
    {
        lemma_mul_le(b.stack@.len() as int, a.stack@.len() as int, size_of::<Frame>() as int);
        lemma_mul_le(b.trail@.len() as int, a.trail@.len() as int, size_of::<Undo>() as int);
        lemma_mul_le(b.ext@.len() as int, a.ext@.len() as int, size_of::<usize>() as int);
        lemma_mul_le(b.slots@.len() as int, a.slots@.len() as int, size_of::<Option<usize>>() as int);
        lemma_mul_le(b.regs@.len() as int, a.regs@.len() as int, size_of::<usize>() as int);
        lemma_mul_le(b.innermost@.len() as int, a.innermost@.len() as int, size_of::<usize>() as int);
    }

    /// Bytes in use, as charged to the heap limit (the memo table
    /// included).
    pub(crate) fn heap_used(&self) -> (r: usize)
        ensures
            r == self.spec_heap_used(),
    {
        use std::mem::size_of;
        proof {
            self.lemma_used_need();
        }
        0usize
            .saturating_add(self.stack.len().saturating_mul(size_of::<Frame>()))
            .saturating_add(self.trail.len().saturating_mul(size_of::<Undo>()))
            .saturating_add(self.ext.len().saturating_mul(size_of::<usize>()))
            .saturating_add(self.slots.len().saturating_mul(size_of::<Option<usize>>()))
            .saturating_add(self.regs.len().saturating_mul(size_of::<usize>()))
            .saturating_add(self.innermost.len().saturating_mul(size_of::<usize>()))
            .saturating_add(runs_bytes(&self.runs))
            .saturating_add(memo_bytes(&self.memo))
    }

    /// The most elements of `size` bytes a vector of `len` elements may
    /// hold so that its spare room, with the memory in use, stays within
    /// `limit` (verus/theorems/HL4.md): `len`, plus as many whole elements
    /// as `limit` leaves. Computed from lengths, so spare room in one
    /// vector never shrinks another's growth.
    pub(crate) fn max_len(&self, limit: usize, len: usize, size: usize) -> (r: usize)
        ensures
            len <= r,
            r == len || self.spec_heap_need() + (r - len) * size <= limit,
            size > 0 ==> r == saturate(
                len + (if self.spec_heap_used() <= limit {
                    limit - self.spec_heap_used()
                } else {
                    0int
                }) / (size as int),
            ),
    {
        if size == 0 {
            return len;
        }
        let room = limit.saturating_sub(self.heap_used());
        let r = len.saturating_add(room / size);
        proof {
            if r > len {
                self.lemma_used_need();
                let q = (room / size) as int;
                assert(q > 0);
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(room as int, size as int);
                vstd::arithmetic::div_mod::lemma_mod_pos_bound(room as int, size as int);
                vstd::arithmetic::mul::lemma_mul_is_commutative(q, size as int);
                lemma_mul_le(1, q, size as int);
                assert(q * size <= room);
                assert(room > 0);
                assert(self.spec_heap_used() < limit);
                assert(room == limit - self.spec_heap_need());
                assert(r - len <= q);
                lemma_mul_le((r - len) as int, q, size as int);
            }
        }
        r
    }
}

/// The bytes the memo table uses ([`memo_bytes`]).
pub(crate) open spec fn spec_memo_bytes(m: Memo) -> usize {
    m.spec_bytes()
}

/// The bytes the memo table uses (`memo.bytes()`).
#[inline(always)]
fn memo_bytes(memo: &Memo) -> (r: usize)
    ensures
        r == spec_memo_bytes(*memo),
{
    memo.bytes()
}

/// The bytes the memo table holds (`memo.capacity_bytes()`).
#[inline(always)]
fn memo_capacity_bytes(memo: &Memo) -> usize {
    memo.capacity_bytes()
}

/// The bytes the class run table uses ([`runs_bytes`]).
pub(crate) open spec fn spec_runs_bytes(r: Runs) -> usize {
    r.spec_bytes()
}

/// The bytes the class run table uses (`runs.bytes()`).
#[inline(always)]
fn runs_bytes(runs: &Runs) -> (r: usize)
    ensures
        r == spec_runs_bytes(*runs),
{
    runs.bytes()
}

/// The bytes the class run table holds (`runs.capacity_bytes()`).
#[inline(always)]
fn runs_capacity_bytes(runs: &Runs) -> usize {
    runs.capacity_bytes()
}

// A trail entry's size for each pointer width, as the `NodeId` directives
// are pinned (cg-pcre2-syntax's ir/mod.rs); rustc checks each directive
// when it compiles the crate, for Verus or not (VS-recurse-b): a word of a
// call's record or of the innermost table, and a trail entry, are within
// a step's worth of memory, a frame and two trail entries (VS8,
// verus/theorems/VS4l.md).
#[cfg(target_pointer_width = "64")]
global layout Undo is size == 32, align == 8;

#[cfg(target_pointer_width = "32")]
global layout Undo is size == 16, align == 4;

/// A trail entry is 16 to 32 bytes on either width (the layout
/// directives above), which is all VS8's recursion accounting reads.
#[cfg(target_pointer_width = "64")]
pub(crate) proof fn lemma_undo_size()
    ensures
        16 <= vstd::layout::size_of::<Undo>() <= 32,
{
}

/// A trail entry is 16 to 32 bytes on either width (the layout
/// directives above), which is all VS8's recursion accounting reads.
#[cfg(target_pointer_width = "32")]
pub(crate) proof fn lemma_undo_size()
    ensures
        16 <= vstd::layout::size_of::<Undo>() <= 32,
{
}

/// The sizes the heap accounting multiplies by (verus/theorems/HL1.md)
/// each fit in a `usize`, so a size read at run time is the size the
/// proofs count. vstd states this per call of `layout_for_type_is_valid`
/// (a no-op), on any target width.
#[inline(always)]
pub(crate) fn layouts()
    ensures
        size_of::<Frame>() as usize as nat == size_of::<Frame>(),
        size_of::<Undo>() as usize as nat == size_of::<Undo>(),
        size_of::<usize>() as usize as nat == size_of::<usize>(),
        size_of::<Option<usize>>() as usize as nat == size_of::<Option<usize>>(),
{
    vstd::layout::layout_for_type_is_valid::<Frame>();
    vstd::layout::layout_for_type_is_valid::<Undo>();
    vstd::layout::layout_for_type_is_valid::<usize>();
    vstd::layout::layout_for_type_is_valid::<Option<usize>>();
}

/// `a * s` is not negative.
pub(crate) proof fn lemma_mul_nonneg(a: int, s: int)
    requires
        0 <= a,
        0 <= s,
    ensures
        0 <= a * s,
{
    assert(0 <= a * s) by (nonlinear_arith)
        requires
            0 <= a,
            0 <= s,
    ;
}

/// `a * s <= b * s` for `a <= b`.
pub(crate) proof fn lemma_mul_le(a: int, b: int, s: int)
    requires
        0 <= a <= b,
        0 <= s,
    ensures
        a * s <= b * s,
{
    assert(a * s <= b * s) by (nonlinear_arith)
        requires
            0 <= a <= b,
            0 <= s,
    ;
}

/// `(a + k) * s == a * s + k * s`: an element more adds its size.
pub(crate) proof fn lemma_mul_add(a: int, k: int, s: int)
    ensures
        (a + k) * s == a * s + k * s,
{
    assert((a + k) * s == a * s + k * s) by (nonlinear_arith);
}

/// `x`, or `usize::MAX` when it is larger.
pub open spec fn saturate(x: int) -> usize {
    if x <= usize::MAX {
        x as usize
    } else {
        usize::MAX
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn frames_stay_small() {
        assert!(std::mem::size_of::<Frame>() <= 40);
        assert!(std::mem::size_of::<Undo>() <= 32);
    }

    #[test]
    fn heap_accounting() {
        let mut s = MatchState::new();
        assert_eq!(s.heap_used(), 0);
        s.slots = vec![None; 4];
        assert_eq!(s.heap_used(), 4 * std::mem::size_of::<Option<usize>>());
        assert!(s.heap_size() >= s.heap_used());
    }
}
