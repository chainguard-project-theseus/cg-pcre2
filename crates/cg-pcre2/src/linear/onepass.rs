//! The linear engine's one-pass matcher (OP1, design 4.4 "One-pass
//! matcher").
//!
//! A one-pass pattern is one whose leftmost-first match can be found in a
//! single forward scan from a known start, with at most one way forward at
//! each subject unit: regex-automata's one-pass DFA (`dfa::onepass`)
//! decides that, and [`build`] makes the same table from the same NFA
//! (the meta engine's configuration), so the matcher finds the match and
//! groups regex-automata's one-pass DFA does, which is the meta engine's
//! answer for an anchored capture search, which the linear engine's
//! differential tests hold to the VM's.
//!
//! The table is cg-pcre2's own, and so is its executor ([`OnePass::search`],
//! verified): it writes the groups straight into a fixed array, and runs a
//! state that loops on a set of units without side effects as one scan
//! (a *run*, `\S+`, `[^"]*`), a word at a time or with `memchr` where the
//! driver's start bitmap scans can ([`driver::find_in_bitmap`]).
//!
//! The executor is a fixed set of operations over a fixed state (the
//! subject, its length, the position, the table state and the group
//! slots), one per future JIT stencil; verus/theorems/OP1.md lists them and
//! freezes the set.
//!
//! Construction is verified ([`build_table`]) over cg-pcre2's read of
//! regex-automata's NFA ([`nfa_of`], a seam), and it proves every table it
//! makes well formed ([`OnePass::wf`]), which is what the executor relies
//! on. The executor is proved to answer as the table's operations a unit
//! at a time ([`OnePass::steps`]), so each run is the
//! steps it stands for, given that the driver's bitmap scan finds the
//! first unit in the bitmap ([`first_exit`], a seam;
//! verus/theorems/OP1.md).

// Every `as` cast below is of a value Verus proves in range (a state
// below `MAX_STATES`, a slot below `SLOTS`, a unit below 256).
#![allow(clippy::cast_possible_truncation)]
// Comparisons, not `RangeInclusive::contains`: vstd states it only through `contains_spec`.
#![allow(clippy::manual_range_contains)]

use regex_automata::nfa::thompson::{self, NFA, WhichCaptures};
use regex_automata::util::look::LookMatcher;

use regex_syntax::hir::Hir;
use vstd::prelude::*;

use crate::driver::{self, BitmapUnits};
use crate::options::UNSET;

/// regex-automata's limit on the NFA, as the meta engine's (`NFA_SIZE_LIMIT`).
const NFA_LIMIT: usize = 10 << 20;

verus! {

/// The most table states (the transitions are `states * classes`).
pub(crate) const MAX_STATES: usize = 4096;
/// The most table bytes, as regex-automata's one-pass DFA's default.
pub(crate) const MAX_TABLE_BYTES: usize = 1 << 20;

/// The slots of a search of a table with at most 8 groups (2 explicit
/// slots a group): such a search clears and copies 16 slots.
pub(crate) const SLOTS: usize = 16;

/// The most explicit group slots, 16 groups: a table with more than 8
/// groups searches with 32 slots ([`super::Linear::wide`]), so a pattern
/// of 8 groups or fewer never clears or copies the wider array. The save
/// masks are `u32`, so 32 is the most.
pub(crate) const WIDE: usize = 32;

/// The dead state: every transition goes back to it, and the search ends.
pub(crate) const DEAD: u32 = 0;

/// `^` / `\A` (regex-automata's `Look::Start`).
pub(crate) const LOOK_START: u8 = 1;
/// `\z` (`Look::End`).
pub(crate) const LOOK_END: u8 = 2;
/// Multiline `^` (`Look::StartLF`, with the pattern's newline).
pub(crate) const LOOK_START_LINE: u8 = 4;
/// Multiline `$` (`Look::EndLF`).
pub(crate) const LOOK_END_LINE: u8 = 8;
/// `\b` (`Look::WordAscii`).
pub(crate) const LOOK_WORD: u8 = 16;
/// `\B` (`Look::WordAsciiNegate`).
pub(crate) const LOOK_NOT_WORD: u8 = 32;

/// A state with a match ([`OnePass::accept`]) that can hold before the
/// end of the subject: a match that needs `\z` holds only at the end,
/// where the search records it whatever the kind.
pub(crate) const HAS_ACCEPT: u8 = 1;
/// A state with a run ([`OnePass::runs`]).
pub(crate) const HAS_RUN: u8 = 2;

/// One transition: the target state, its row in the table (`state *
/// stride`) and its kind ([`HAS_ACCEPT`], [`HAS_RUN`]), the slots it saves
/// (bit `k`: slot `k`), the looks that must hold before it, and whether a
/// match seen before it in the state wins over it (leftmost-first).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub(crate) struct Trans {
    pub(crate) state: u32,
    pub(crate) row: u32,
    pub(crate) slots: u32,
    pub(crate) looks: u8,
    pub(crate) kind: u8,
    pub(crate) match_wins: bool,
}

/// A state's match: the slots and looks on the way to it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub(crate) struct Accept {
    pub(crate) slots: u32,
    pub(crate) looks: u8,
}

/// A state's run: the units that leave it (`exit`), and how to find them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub(crate) struct Run {
    pub(crate) exit: [u8; 32],
    pub(crate) units: BitmapUnits,
}

/// A one-pass table.
pub(crate) struct OnePass {
    /// The class of each unit.
    pub(crate) classes: [u8; 256],
    /// The number of classes (a state's row length).
    pub(crate) stride: usize,
    /// The start state, as a transition to it (no slots, no looks).
    pub(crate) start: Trans,
    /// `states * stride` transitions, row by row.
    pub(crate) trans: Vec<Trans>,
    /// Each state's match, if it is a match state.
    pub(crate) accept: Vec<Option<Accept>>,
    /// Each state's run, if it has one.
    pub(crate) runs: Vec<Option<Run>>,
    /// The explicit slots in use (`2 * groups`), at most [`WIDE`].
    pub(crate) slots: usize,
    /// The newline the line looks test.
    pub(crate) newline: u8,
    /// The NFA the table was built from, the NFA state each table state
    /// stands for, and the start (for [`OnePass::answers`]). Read only by
    /// the proofs.
    #[allow(dead_code)]
    pub(crate) nfa: Ghost<Seq<Node>>,
    #[allow(dead_code)]
    pub(crate) ids: Ghost<Seq<usize>>,
    #[allow(dead_code)]
    pub(crate) nfa_start: Ghost<int>,
}

/// A transition into the table: its state is one, and its row the
/// state's.
pub(crate) open spec fn trans_wf(t: Trans, n: int, stride: int) -> bool {
    &&& (t.state as int) < n
    &&& t.row as int == t.state as int * stride
}

/// Unit `b` leaves run `r` (`driver::in_bitmap` of its exit set).
pub(crate) open spec fn exits(r: Run, b: u8) -> bool {
    r.exit[(b / 8) as int] & (1u8 << (b & 7)) != 0
}

/// A transition that stays in state `s` and does nothing else.
pub(crate) open spec fn stays(t: Trans, s: int) -> bool {
    &&& t.state as int == s
    &&& t.slots == 0
    &&& t.looks == 0
    &&& !t.match_wins
}

impl OnePass {
    /// State `s` records its match before the end: it has one, and it does
    /// not need `\z`.
    pub(crate) open spec fn records(&self, s: int) -> bool {
        match self.accept@[s] {
            Some(a) => a.looks & LOOK_END == 0,
            None => false,
        }
    }

    /// A transition's kind is its state's: [`HAS_ACCEPT`] when the state
    /// [`records`](OnePass::records), [`HAS_RUN`] when it has a run.
    pub(crate) open spec fn kind_wf(&self, t: Trans) -> bool {
        &&& (t.kind & HAS_ACCEPT != 0) == self.records(t.state as int)
        &&& (t.kind & HAS_RUN != 0) == self.runs@[t.state as int] is Some
    }

    /// State `s`'s run, if it has one, is a run: its units are its exit
    /// set's, every unit outside the set takes a transition that
    /// [`stays`], and the state's match, if it has one, has no looks or
    /// needs `\z`. The dead state has none.
    pub(crate) open spec fn run_wf(&self, s: int) -> bool {
        match self.runs@[s] {
            Some(r) => {
                &&& s != DEAD as int
                &&& r.units == driver::units_of(r.exit)
                &&& forall|b: u8| !exits(r, b) ==> stays(#[trigger] self.trans@[s * self.stride + self.classes[b as int] as int], s)
                &&& match self.accept@[s] {
                    Some(a) => a.looks == 0 || a.looks & LOOK_END != 0,
                    None => true,
                }
            },
            None => true,
        }
    }

    /// The table is well formed: the rows, the classes and the targets are
    /// in range, each transition's kind is its state's, and each run is
    /// one.
    pub(crate) open spec fn wf(&self) -> bool {
        &&& 0 < self.stride <= 256
        &&& self.accept@.len() > 0
        &&& self.runs@.len() == self.accept@.len()
        &&& self.trans@.len() == self.accept@.len() * self.stride
        &&& self.accept@.len() * self.stride <= usize::MAX
        &&& trans_wf(self.start, self.accept@.len() as int, self.stride as int)
        &&& self.kind_wf(self.start)
        &&& self.slots <= WIDE
        &&& forall|b: int| 0 <= b < 256 ==> (#[trigger] self.classes[b] as usize) < self.stride
        &&& forall|i: int|
            0 <= i < self.trans@.len() ==> trans_wf(#[trigger] self.trans@[i], self.accept@.len() as int, self.stride as int)
        &&& forall|i: int| 0 <= i < self.trans@.len() ==> self.kind_wf(#[trigger] self.trans@[i])
        &&& forall|s: int| 0 <= s < self.accept@.len() ==> #[trigger] self.run_wf(s)
    }

    /// The table answers as the NFA it was built from
    /// ([`super::onepass_walk::validated`]), which [`build_table`] proves.
    pub(crate) open spec fn answers(&self) -> bool {
        super::onepass_walk::validated(self, self.nfa@, self.ids@, self.nfa_start@)
    }

    /// The search, a unit at a time from state `s` at `at`, with the path's
    /// slots `path`, the last match `found` and its slots `out`: the
    /// operations of verus/theorems/OP1.md without `run`. Its answer is the
    /// last match and its slots.
    pub(crate) open spec fn steps(
        &self,
        subject: Seq<u8>,
        s: int,
        at: int,
        path: Seq<usize>,
        found: Option<usize>,
        out: Seq<usize>,
    ) -> (Option<usize>, Seq<usize>)
        decreases subject.len() - at,
    {
        let len = subject.len() as int;
        if at >= len {
            // end
            match self.accept@[s] {
                Some(a) => if looks_spec(a.looks, subject, len, self.newline) {
                    (Some(len as usize), record_spec(path, self.slots as int, a.slots, len as usize, out))
                } else {
                    (found, out)
                },
                None => (found, out),
            }
        } else {
            // step(s)
            let t = self.trans@[s * self.stride + self.classes[subject[at] as int] as int];
            // record(s)
            let rec = self.records(s) && match self.accept@[s] {
                Some(a) => looks_spec(a.looks, subject, at, self.newline),
                None => false,
            };
            let found1 = if rec {
                Some(at as usize)
            } else {
                found
            };
            let out1 = if rec {
                match self.accept@[s] {
                    Some(a) => record_spec(path, self.slots as int, a.slots, at as usize, out),
                    None => out,
                }
            } else {
                out
            };
            if rec && t.match_wins {
                (found1, out1)
            } else if s == DEAD as int || (t.looks != 0 && !looks_spec(t.looks, subject, at, self.newline)) {
                // dead(t), looks(t)
                (found1, out1)
            } else {
                // save(t), advance(t)
                let path1 = if t.slots != 0 {
                    save_spec(path, t.slots, at as usize)
                } else {
                    path
                };
                self.steps(subject, t.state as int, at + 1, path1, found1, out1)
            }
        }
    }

    /// Checks [`OnePass::wf`], which [`build_table`] proves of every table
    /// it makes.
    // Read only by the tests, as the oracle for what `build_table` proves.
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn check(&self) -> (r: bool)
        ensures
            r ==> self.wf(),
    {
        let n = self.accept.len();
        if self.stride == 0 || self.stride > 256 || n == 0 || self.runs.len() != n || self.slots > WIDE {
            return false;
        }
        match n.checked_mul(self.stride) {
            Some(t) => if self.trans.len() != t {
                return false;
            },
            None => return false,
        }
        if !trans_ok(self.start, n, self.stride) || !self.kind_ok(self.start) {
            return false;
        }
        let mut b: usize = 0;
        while b < 256
            invariant
                b <= 256,
                forall|c: int| 0 <= c < b ==> (#[trigger] self.classes[c] as usize) < self.stride,
            decreases 256 - b,
        {
            if (self.classes[b] as usize) >= self.stride {
                return false;
            }
            b += 1;
        }
        let mut i: usize = 0;
        while i < self.trans.len()
            invariant
                i <= self.trans@.len(),
                n == self.accept@.len(),
                n == self.runs@.len(),
                forall|j: int| 0 <= j < i ==> trans_wf(#[trigger] self.trans@[j], n as int, self.stride as int),
                forall|j: int| 0 <= j < i ==> self.kind_wf(#[trigger] self.trans@[j]),
            decreases self.trans@.len() - i,
        {
            if !trans_ok(self.trans[i], n, self.stride) || !self.kind_ok(self.trans[i]) {
                return false;
            }
            i += 1;
        }
        let mut s: usize = 0;
        while s < n
            invariant
                s <= n == self.accept@.len(),
                n == self.runs@.len(),
                0 < self.stride <= 256,
                n * self.stride <= usize::MAX,
                self.trans@.len() == n * self.stride,
                forall|c: int| 0 <= c < 256 ==> (#[trigger] self.classes[c] as usize) < self.stride,
                forall|j: int| 0 <= j < s ==> #[trigger] self.run_wf(j),
            decreases n - s,
        {
            if !self.run_ok(s) {
                return false;
            }
            s += 1;
        }
        true
    }

    /// [`OnePass::kind_wf`], checked.
    #[cfg_attr(not(test), allow(dead_code))]
    fn kind_ok(&self, t: Trans) -> (r: bool)
        requires
            (t.state as int) < self.accept@.len(),
            self.runs@.len() == self.accept@.len(),
        ensures
            r ==> self.kind_wf(t),
    {
        let s = t.state as usize;
        let records = match self.accept[s] {
            Some(a) => a.looks & LOOK_END == 0,
            None => false,
        };
        (t.kind & HAS_ACCEPT != 0) == records && (t.kind & HAS_RUN != 0) == self.runs[s].is_some()
    }

    /// [`OnePass::run_wf`] for state `s`, checked.
    #[cfg_attr(not(test), allow(dead_code))]
    fn run_ok(&self, s: usize) -> (r: bool)
        requires
            s < self.accept@.len(),
            self.accept@.len() * self.stride <= usize::MAX,
            self.runs@.len() == self.accept@.len(),
            0 < self.stride <= 256,
            self.trans@.len() == self.accept@.len() * self.stride,
            forall|c: int| 0 <= c < 256 ==> (#[trigger] self.classes[c] as usize) < self.stride,
        ensures
            r ==> self.run_wf(s as int),
    {
        let r = match &self.runs[s] {
            Some(r) => r,
            None => return true,
        };
        if s == DEAD as usize || r.units != BitmapUnits::of(&r.exit) {
            return false;
        }
        if let Some(a) = self.accept[s] {
            if a.looks != 0 && a.looks & LOOK_END == 0 {
                return false;
            }
        }
        let mut b: u32 = 0;
        while b < 256
            invariant
                b <= 256,
                s < self.accept@.len(),
                self.accept@.len() * self.stride <= usize::MAX,
                self.runs@[s as int] == Some(*r),
                0 < self.stride <= 256,
                self.trans@.len() == self.accept@.len() * self.stride,
                forall|c: int| 0 <= c < 256 ==> (#[trigger] self.classes[c] as usize) < self.stride,
                forall|u: u8|
                    (u as u32) < b ==> (!exits(*r, u) ==> stays(#[trigger] self.trans@[s * self.stride + self.classes[u as int] as int], s as int)),
            decreases 256 - b,
        {
            let u = b as u8;
            let c = self.classes[u as usize] as usize;
            proof {
                lemma_row(s as int, c as int, self.stride as int, self.accept@.len() as int);
            }
            if !in_exit(r, u) {
                let t = self.trans[s * self.stride + c];
                if !(t.state as usize == s && t.slots == 0 && t.looks == 0 && !t.match_wins) {
                    return false;
                }
            }
            b += 1;
        }
        proof {
            assert forall|u: u8| !exits(*r, u) implies stays(#[trigger] self.trans@[s * self.stride + self.classes[u as int] as int], s as int) by {
                assert((u as u32) < b);
            }
        }
        true
    }

    /// [`OnePass::search`] with [`SLOTS`] slots, not generic: it is
    /// compiled once, in this crate, as the search was before the table
    /// had a width, so the code of the narrow search does not depend on
    /// where its callers are instantiated.
    pub(crate) fn search_narrow(&self, subject: &[u8], start: usize, slots: &mut [usize; SLOTS]) -> (r: Option<usize>)
        requires
            self.wf(),
            self.slots <= SLOTS,
            start <= subject@.len(),
            forall|k: int| 0 <= k < SLOTS ==> #[trigger] old(slots)[k] == UNSET,
        ensures
            r matches Some(e) ==> start <= e <= subject@.len(),
            forall|k: int| 0 <= k < SLOTS ==> #[trigger] final(slots)[k] == UNSET || final(slots)[k] <= subject@.len(),
            (r, final(slots)@) == self.steps(
                subject@,
                self.start.state as int,
                start as int,
                unset_slots(SLOTS as nat),
                None,
                old(slots)@,
            ),
            self.answers() ==> (r, final(slots)@) == super::onepass_walk::combine(
                super::onepass_walk::walk(
                    self.nfa@,
                    subject@,
                    self.newline,
                    self.nfa_start@,
                    start as int,
                    unset_slots(SLOTS as nat),
                    self.nfa@.len(),
                ),
                self.slots as int,
                None,
                old(slots)@,
            ),
    {
        self.search::<SLOTS>(subject, start, slots)
    }

    /// The leftmost-first match of the pattern anchored at `start` in
    /// `subject`: its end, with the explicit slots in `slots` (`UNSET` for
    /// a slot not set). It is the leftmost-first walk's of the NFA the
    /// table was built from ([`super::onepass_walk::walk`]), as
    /// [`OnePass::steps`] is, which is its answer.
    #[inline(always)]
    pub(crate) fn search<const N: usize>(&self, subject: &[u8], start: usize, slots: &mut [usize; N]) -> (r: Option<usize>)
        requires
            self.wf(),
            self.slots <= N <= WIDE,
            start <= subject@.len(),
            forall|k: int| 0 <= k < N ==> #[trigger] old(slots)[k] == UNSET,
        ensures
            r matches Some(e) ==> start <= e <= subject@.len(),
            forall|k: int| 0 <= k < N ==> #[trigger] final(slots)[k] == UNSET || final(slots)[k] <= subject@.len(),
            (r, final(slots)@) == self.steps(
                subject@,
                self.start.state as int,
                start as int,
                unset_slots(N as nat),
                None,
                old(slots)@,
            ),
            self.answers() ==> (r, final(slots)@) == super::onepass_walk::combine(
                super::onepass_walk::walk(
                    self.nfa@,
                    subject@,
                    self.newline,
                    self.nfa_start@,
                    start as int,
                    unset_slots(N as nat),
                    self.nfa@.len(),
                ),
                self.slots as int,
                None,
                old(slots)@,
            ),
    {
        let r = self.search_steps::<N>(subject, start, slots);
        proof {
            if self.answers() {
                super::onepass_walk::lemma_steps_walk(
                    self,
                    self.nfa@,
                    self.ids@,
                    self.nfa_start@,
                    subject@,
                    self.start.state as int,
                    start as int,
                    unset_slots(N as nat),
                    None,
                    old(slots)@,
                );
            }
        }
        r
    }

    /// The leftmost-first match of the pattern anchored at `start` in
    /// `subject`: its end, with the explicit slots in `slots` (`UNSET` for
    /// a slot not set). It is [`OnePass::steps`]'s answer, from the start
    /// state at `start` with no slots set: each `run` is the steps it
    /// stands for. Every position written is inside the subject. Out of
    /// line, so its code is the function's own, as it was before the table
    /// had a width, and not shaped by what it is inlined into.
    #[inline(never)]
    fn search_steps<const N: usize>(&self, subject: &[u8], start: usize, slots: &mut [usize; N]) -> (r: Option<usize>)
        requires
            self.wf(),
            self.slots <= N <= WIDE,
            start <= subject@.len(),
            forall|k: int| 0 <= k < N ==> #[trigger] old(slots)[k] == UNSET,
        ensures
            r matches Some(e) ==> start <= e <= subject@.len(),
            forall|k: int| 0 <= k < N ==> #[trigger] final(slots)[k] == UNSET || final(slots)[k] <= subject@.len(),
            (r, final(slots)@) == self.steps(
                subject@,
                self.start.state as int,
                start as int,
                unset_slots(N as nat),
                None,
                old(slots)@,
            ),
    {
        let len = subject.len();
        let n = self.slots;
        // The slots of the path so far; `slots` holds the last match's.
        let mut path = [UNSET; N];
        let mut found: Option<usize> = None;
        let mut s = self.start.state as usize;
        let mut row = self.start.row as usize;
        let mut kind = self.start.kind;
        let mut at = start;
        let ghost goal = self.steps(subject@, s as int, start as int, unset_slots(N as nat), None, slots@);
        proof {
            assert(path@ =~= unset_slots(N as nat));
        }
        while at < len
            invariant
                self.wf(),
                self.slots <= N <= WIDE,
                start <= at <= len,
                len == subject@.len(),
                n == self.slots,
                s < self.accept@.len(),
                row == s * self.stride,
                (kind & HAS_ACCEPT != 0) == self.records(s as int),
                (kind & HAS_RUN != 0) == self.runs@[s as int] is Some,
                found matches Some(e) ==> start <= e <= len,
                forall|j: int| 0 <= j < N ==> #[trigger] path[j] == UNSET || path[j] <= len,
                forall|j: int| 0 <= j < N ==> #[trigger] slots[j] == UNSET || slots[j] <= len,
                goal == self.steps(subject@, self.start.state as int, start as int, unset_slots(N as nat), None, old(slots)@),
                self.steps(subject@, s as int, at as int, path@, found, slots@) == goal,
            ensures
                at == len,
                self.steps(subject@, s as int, at as int, path@, found, slots@) == goal,
            decreases len - at,
        {
            // run(s)
            if kind & HAS_RUN != 0 {
                if let Some(run) = &self.runs[s] {
                    let ghost from = at;
                    proof {
                        assert(self.run_wf(s as int));
                    }
                    at = if N == SLOTS {
                        run_end(run, subject, at)
                    } else {
                        run_end_scan(run, subject, at)
                    };
                    proof {
                        lemma_run(self, subject@, s as int, from as int, at as int, path@, found, slots@);
                    }
                    if at >= len {
                        break;
                    }
                }
            }
            let ghost p0 = path@;
            let ghost f0 = found;
            let ghost o0 = slots@;
            // step(s)
            let c = self.classes[subject[at] as usize] as usize;
            proof {
                lemma_row(s as int, c as int, self.stride as int, self.accept@.len() as int);
                assert(row + c < self.trans@.len());
            }
            let t = self.trans[row + c];
            proof {
                assert(t == self.trans@[s as int * self.stride + self.classes[subject@[at as int] as int] as int]);
            }
            // record(s)
            if kind & HAS_ACCEPT != 0 {
                if let Some(a) = self.accept[s] {
                    if a.looks == 0 || looks_hold(a.looks, subject, at, self.newline) {
                        proof {
                            lemma_no_looks(subject@, at as int, self.newline);
                        }
                        record(&path, n, a.slots, at, slots);
                        found = Some(at);
                        if t.match_wins {
                            proof {
                                assert(self.steps(subject@, s as int, at as int, p0, f0, o0) == (found, slots@));
                            }
                            return found;
                        }
                    }
                }
            }
            // looks(t)
            if s == DEAD as usize || (t.looks != 0 && !looks_hold(t.looks, subject, at, self.newline)) {
                proof {
                    assert(self.steps(subject@, s as int, at as int, p0, f0, o0) == (found, slots@));
                }
                return found;
            }
            // save(t)
            if t.slots != 0 {
                save(&mut path, t.slots, at);
            }
            // advance(t)
            proof {
                assert(trans_wf(self.trans@[row + c], self.accept@.len() as int, self.stride as int));
                assert(self.kind_wf(self.trans@[row + c]));
            }
            s = t.state as usize;
            row = t.row as usize;
            kind = t.kind;
            at += 1;
        }
        // end
        let ghost p1 = path@;
        let ghost f1 = found;
        let ghost o1 = slots@;
        if let Some(a) = self.accept[s] {
            if looks_hold(a.looks, subject, len, self.newline) {
                record(&path, n, a.slots, len, slots);
                found = Some(len);
            }
        }
        proof {
            assert(self.steps(subject@, s as int, at as int, p1, f1, o1) == (found, slots@));
        }
        found
    }
}

/// Over a run, the steps change nothing but the position (and, in a state
/// that records, the last match, which the run's exit records again).
proof fn lemma_run(
    op: &OnePass,
    subject: Seq<u8>,
    s: int,
    at: int,
    e: int,
    path: Seq<usize>,
    found: Option<usize>,
    out: Seq<usize>,
)
    requires
        op.wf(),
        0 <= s < op.accept@.len(),
        op.runs@[s] is Some,
        op.run_wf(s),
        0 <= at <= e <= subject.len(),
        out.len() <= WIDE,
        forall|k: int| at <= k < e ==> !exits(op.runs@[s].unwrap(), #[trigger] subject[k]),
    ensures
        op.steps(subject, s, at, path, found, out) == op.steps(subject, s, e, path, found, out),
    decreases e - at,
{
    if at < e {
        let r = op.runs@[s].unwrap();
        let b = subject[at];
        assert(!exits(r, b));
        let c = op.classes[b as int] as int;
        assert(stays(op.trans@[s * op.stride + c], s));
        let rec = op.records(s) && match op.accept@[s] {
            Some(a) => looks_spec(a.looks, subject, at, op.newline),
            None => false,
        };
        let found1 = if rec {
            Some(at as usize)
        } else {
            found
        };
        let out1 = if rec {
            match op.accept@[s] {
                Some(a) => record_spec(path, op.slots as int, a.slots, at as usize, out),
                None => out,
            }
        } else {
            out
        };
        assert(op.steps(subject, s, at, path, found, out) == op.steps(subject, s, at + 1, path, found1, out1));
        lemma_run(op, subject, s, at + 1, e, path, found1, out1);
        if rec {
            lemma_overwrite(op, subject, s, e, path, found1, out1, found, out);
        }
    }
}

/// In a state that records a match with no looks, the next step or the
/// end records it, so what was recorded before does not matter (but the
/// slots past the pattern's, which no record writes).
proof fn lemma_overwrite(
    op: &OnePass,
    subject: Seq<u8>,
    s: int,
    e: int,
    path: Seq<usize>,
    f1: Option<usize>,
    o1: Seq<usize>,
    f2: Option<usize>,
    o2: Seq<usize>,
)
    requires
        op.wf(),
        0 <= s < op.accept@.len(),
        op.records(s),
        op.run_wf(s),
        op.runs@[s] is Some,
        0 <= e <= subject.len(),
        o1.len() == o2.len(),
        o2.len() <= WIDE,
        forall|k: int| op.slots <= k < o1.len() ==> o1[k] == o2[k],
    ensures
        op.steps(subject, s, e, path, f1, o1) == op.steps(subject, s, e, path, f2, o2),
{
    let a = op.accept@[s].unwrap();
    assert(a.looks == 0);
    lemma_no_looks(subject, e, op.newline);
    if e >= subject.len() {
        assert(record_spec(path, op.slots as int, a.slots, subject.len() as usize, o1) =~= record_spec(
            path,
            op.slots as int,
            a.slots,
            subject.len() as usize,
            o2,
        ));
    } else {
        assert(record_spec(path, op.slots as int, a.slots, e as usize, o1) =~= record_spec(
            path,
            op.slots as int,
            a.slots,
            e as usize,
            o2,
        ));
    }
}

/// No looks hold everywhere.
pub(crate) proof fn lemma_no_looks(subject: Seq<u8>, at: int, newline: u8)
    ensures
        looks_spec(0, subject, at, newline),
{
    assert(0u8 & LOOK_START == 0) by (bit_vector);
    assert(0u8 & LOOK_END == 0) by (bit_vector);
    assert(0u8 & LOOK_START_LINE == 0) by (bit_vector);
    assert(0u8 & LOOK_END_LINE == 0) by (bit_vector);
    assert(0u8 & (LOOK_WORD | LOOK_NOT_WORD) == 0) by (bit_vector);
}

/// The first position at or after `at` whose unit leaves the run (the end
/// when none does).
#[inline(always)]
fn run_end(run: &Run, subject: &[u8], at: usize) -> (r: usize)
    requires
        at <= subject@.len(),
        run.units == driver::units_of(run.exit),
    ensures
        at <= r <= subject@.len(),
        forall|k: int| at <= k < r ==> !exits(*run, #[trigger] subject@[k]),
{
    let hay = slice_from(subject, at);
    cg_pcre2_syntax::units::units_len(subject);
    proof {
        assert(hay@.len() == subject@.len() - at);
    }
    match first_exit(hay, run) {
        Some(i) => {
            proof {
                assert forall|k: int| at <= k < at + i implies !exits(*run, #[trigger] subject@[k]) by {
                    assert(subject@[k] == hay@[k - at]);
                }
            }
            at + i
        },
        None => {
            proof {
                assert forall|k: int| at <= k < subject@.len() implies !exits(*run, #[trigger] subject@[k]) by {
                    assert(subject@[k] == hay@[k - at]);
                }
            }
            subject.len()
        },
    }
}

/// [`run_end`] a unit at a time, for a search of [`WIDE`] slots: the
/// narrow search keeps the bitmap scan ([`first_exit`]) as its only other
/// caller with the driver's, so it stays inlined there.
fn run_end_scan(run: &Run, subject: &[u8], at: usize) -> (r: usize)
    requires
        at <= subject@.len(),
    ensures
        at <= r <= subject@.len(),
        forall|k: int| at <= k < r ==> !exits(*run, #[trigger] subject@[k]),
{
    let mut i = at;
    while i < subject.len()
        invariant
            at <= i <= subject@.len(),
            forall|k: int| at <= k < i ==> !exits(*run, #[trigger] subject@[k]),
        decreases subject@.len() - i,
    {
        if in_exit(run, subject[i]) {
            return i;
        }
        i += 1;
    }
    i
}

/// The first unit of `hay` that leaves the run, whose units are its exit
/// set's.
///
/// Trusted (OP1's seam S-op1-6): `driver::find_in_bitmap` finds the
/// first unit in the bitmap, which its `units` describe (`memchr`, word
/// at a time, or a unit at a time), as the driver's tests hold the
/// scanners to a unit-at-a-time loop. It holds only for units that are
/// `BitmapUnits::of` the exit set, which the `requires` states.
#[verifier::external_body]
#[inline(always)]
fn first_exit(hay: &[u8], run: &Run) -> (r: Option<usize>)
    requires
        run.units == driver::units_of(run.exit),
    ensures
        match r {
            Some(i) => i < hay@.len() && exits(*run, hay@[i as int]) && forall|k: int|
                0 <= k < i ==> !exits(*run, #[trigger] hay@[k]),
            None => forall|k: int| 0 <= k < hay@.len() ==> !exits(*run, #[trigger] hay@[k]),
        },
{
    driver::find_in_bitmap(hay, &run.exit, run.units)
}

/// [`exits`], computed.
#[inline(always)]
fn in_exit(run: &Run, b: u8) -> (r: bool)
    ensures
        r == exits(*run, b),
{
    proof {
        assert(b / 8 < 32) by (bit_vector);
        assert(b & 7 < 8) by (bit_vector);
    }
    run.exit[(b / 8) as usize] & (1u8 << (b & 7)) != 0
}

/// [`trans_wf`], checked.
#[cfg_attr(not(test), allow(dead_code))]
fn trans_ok(t: Trans, n: usize, stride: usize) -> (r: bool)
    ensures
        r ==> trans_wf(t, n as int, stride as int),
{
    if (t.state as usize) >= n {
        return false;
    }
    match (t.state as usize).checked_mul(stride) {
        Some(r) => r == t.row as usize,
        None => false,
    }
}

/// A row and a class index a transition inside the table.
pub(crate) proof fn lemma_row(s: int, c: int, stride: int, n: int)
    requires
        0 <= s < n,
        0 <= c < stride,
    ensures
        0 <= s * stride + c < n * stride,
{
    assert(s * stride + c < n * stride) by (nonlinear_arith)
        requires
            0 <= s < n,
            0 <= c < stride,
    ;
}

/// `subject[at..]`.
#[inline(always)]
fn slice_from(subject: &[u8], at: usize) -> (r: &[u8])
    requires
        at <= subject@.len(),
    ensures
        r@ == subject@.subrange(at as int, subject@.len() as int),
{
    vstd::slice::slice_subrange(subject, at, subject.len())
}

/// The slots `mask` names (those below its length) get `at`.
pub(crate) open spec fn save_spec(path: Seq<usize>, mask: u32, at: usize) -> Seq<usize> {
    Seq::new(path.len(), |j: int| if (mask >> (j as u32)) & 1u32 == 1u32 { at } else { path[j] })
}

/// The slots `mask` names get `at`, a set bit at a time.
#[inline(always)]
pub(crate) fn save<const N: usize>(path: &mut [usize; N], mask: u32, at: usize)
    requires
        N <= WIDE,
    ensures
        final(path)@ == save_spec(old(path)@, mask, at),
{
    broadcast use vstd::std_specs::bits::axiom_u32_trailing_zeros;

    let mut m = mask;
    proof {
        assert(mask & !mask == 0) by (bit_vector);
        assert forall|j: int| 0 <= j < N implies #[trigger] path[j] == (if ((mask & !m) >> (j as u32)) & 1u32 == 1u32 {
            at
        } else {
            old(path)[j]
        }) by {
            let jj = j as u32;
            assert(((mask & !mask) >> jj) & 1u32 == 0u32) by (bit_vector);
        }
    }
    // The bits already done.
    while m != 0
        invariant
            m & !mask == 0,
            N <= WIDE,
            forall|j: int|
                0 <= j < N ==> #[trigger] path[j] == if ((mask & !m) >> (j as u32)) & 1u32 == 1u32 {
                    at
                } else {
                    old(path)[j]
                },
        decreases m,
    {
        let k = m.trailing_zeros();
        proof {
            assert((m >> k) & 1u32 == 1u32);
            assert(m << sub(32, k) == 0);
            lemma_lowest_bit(m, k, mask);
        }
        if (k as usize) < N {
            path[k as usize] = at;
        }
        proof {
            assert(m & sub(m, 1) < m) by (bit_vector)
                requires
                    m != 0,
            ;
        }
        m = m & (m - 1);
    }
    proof {
        assert(mask & !0u32 == mask) by (bit_vector);
        assert(path@ =~= save_spec(old(path)@, mask, at));
    }
}

/// Clearing `m`'s lowest set bit `k` (`m & (m - 1)`) marks bit `k`, and
/// only it, as done in `mask`.
proof fn lemma_lowest_bit(m: u32, k: u32, mask: u32)
    requires
        m != 0,
        k < 32,
        (m >> k) & 1u32 == 1u32,
        m << sub(32, k) == 0,
        m & !mask == 0,
    ensures
        (m & sub(m, 1)) & !mask == 0,
        forall|j: u32|
            j < 32 ==> (#[trigger] ((mask & !(m & sub(m, 1))) >> j) & 1u32) == if j == k {
                1u32
            } else {
                ((mask & !m) >> j) & 1u32
            },
{
    assert(m & sub(m, 1) == m & !(1u32 << k)) by (bit_vector)
        requires
            k < 32,
            (m >> k) & 1u32 == 1u32,
            m << sub(32, k) == 0,
    ;
    assert((m & sub(m, 1)) & !mask == 0) by (bit_vector)
        requires
            m & !mask == 0,
    ;
    assert forall|j: u32| j < 32 implies (#[trigger] ((mask & !(m & sub(m, 1))) >> j) & 1u32) == if j == k {
        1u32
    } else {
        ((mask & !m) >> j) & 1u32
    } by {
        assert(((mask & !(m & !(1u32 << k))) >> j) & 1u32 == if j == k {
            1u32
        } else {
            ((mask & !m) >> j) & 1u32
        }) by (bit_vector)
            requires
                j < 32,
                k < 32,
                (m >> k) & 1u32 == 1u32,
                m & !mask == 0,
        ;
    }
}

/// The match's slots: the first `n` the path's, with the match's saves
/// (`mask`) at `at`; the others as they were.
pub(crate) open spec fn record_spec(path: Seq<usize>, n: int, mask: u32, at: usize, out: Seq<usize>) -> Seq<usize> {
    Seq::new(
        out.len(),
        |k: int|
            if k < n {
                if mask & (1u32 << (k as u32)) != 0 {
                    at
                } else {
                    path[k]
                }
            } else {
                out[k]
            },
    )
}

/// A match at `at`: the first `n` slots of `out` become the path's with the
/// match's saves (the slots past `n` are never set). Out of line: a match
/// state is rare among the states a search passes.
#[inline(never)]
pub(crate) fn record<const N: usize>(path: &[usize; N], n: usize, mask: u32, at: usize, out: &mut [usize; N])
    requires
        n <= N,
        N <= WIDE,
    ensures
        final(out)@ == record_spec(path@, n as int, mask, at, old(out)@),
{
    // Never taken (`n <= N`, the requires): the test, once a call, tells
    // the compiler what the requires says, so the loop below indexes `out`
    // and `path` with no bounds check a slot.
    if n > N {
        return;
    }
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n <= N <= WIDE,
            forall|j: int|
                0 <= j < N ==> #[trigger] out[j] == if j < k {
                    if mask & (1u32 << (j as u32)) != 0 {
                        at
                    } else {
                        path[j]
                    }
                } else {
                    old(out)[j]
                },
        decreases n - k,
    {
        out[k] = if mask & (1u32 << (k as u32)) != 0 {
            at
        } else {
            path[k]
        };
        k += 1;
    }
    proof {
        assert(out@ =~= record_spec(path@, n as int, mask, at, old(out)@));
    }
}

/// A word unit for `\b` (ASCII, as regex-automata's `is_word_byte`).
pub(crate) open spec fn is_word_spec(b: u8) -> bool {
    (b'0' <= b && b <= b'9') || (b'A' <= b && b <= b'Z') || (b'a' <= b && b <= b'z') || b == b'_'
}

/// [`is_word_spec`], computed.
pub(crate) fn is_word(b: u8) -> (r: bool)
    ensures
        r == is_word_spec(b),
{
    (b'0' <= b && b <= b'9') || (b'A' <= b && b <= b'Z') || (b'a' <= b && b <= b'z') || b == b'_'
}

/// Every look in `looks` holds at `at` (regex-automata's `LookMatcher`
/// with the line terminator `newline`).
pub(crate) open spec fn looks_spec(looks: u8, subject: Seq<u8>, at: int, newline: u8) -> bool {
    let len = subject.len() as int;
    let before = at > 0 && is_word_spec(subject[at - 1]);
    let after = at < len && is_word_spec(subject[at]);
    &&& (looks & LOOK_START != 0 ==> at == 0)
    &&& (looks & LOOK_END != 0 ==> at == len)
    &&& (looks & LOOK_START_LINE != 0 ==> (at == 0 || subject[at - 1] == newline))
    &&& (looks & LOOK_END_LINE != 0 ==> (at == len || subject[at] == newline))
    &&& (looks & (LOOK_WORD | LOOK_NOT_WORD) != 0 ==> {
        &&& (looks & LOOK_WORD != 0 ==> before != after)
        &&& (looks & LOOK_NOT_WORD != 0 ==> before == after)
    })
}

/// [`looks_spec`], computed.
pub(crate) fn looks_hold(looks: u8, subject: &[u8], at: usize, newline: u8) -> (r: bool)
    requires
        at <= subject@.len(),
    ensures
        r == looks_spec(looks, subject@, at as int, newline),
{
    let len = subject.len();
    if looks & LOOK_START != 0 && at != 0 {
        return false;
    }
    if looks & LOOK_END != 0 && at != len {
        return false;
    }
    if looks & LOOK_START_LINE != 0 && !(at == 0 || subject[at - 1] == newline) {
        return false;
    }
    if looks & LOOK_END_LINE != 0 && !(at == len || subject[at] == newline) {
        return false;
    }
    if looks & (LOOK_WORD | LOOK_NOT_WORD) != 0 {
        let before = at > 0 && is_word(subject[at - 1]);
        let after = at < len && is_word(subject[at]);
        if looks & LOOK_WORD != 0 && before == after {
            return false;
        }
        if looks & LOOK_NOT_WORD != 0 && before != after {
            return false;
        }
    }
    true
}

/// No slot set.
pub(crate) open spec fn unset_slots(n: nat) -> Seq<usize> {
    Seq::new(n, |k: int| UNSET)
}

} // verus!

verus! {

/// One NFA state, as the table's construction reads it: cg-pcre2's copy of
/// regex-automata's `thompson::State` ([`nfa_of`]).
pub(crate) enum Node {
    /// Unit ranges `lo..=hi`, each to a state.
    Ranges(Vec<(u8, u8, usize)>),
    /// A look (regex-automata's `Look::as_repr`) before a state.
    Look(u32, usize),
    /// States in priority order.
    Union(Vec<usize>),
    /// A slot save before a state: regex-automata's slot index (0 and 1 are
    /// group 0's, which the search knows; explicit slot `k` is `k + 2`).
    Capture(usize, usize),
    Fail,
    Match,
}

/// The NFA's states are in range: every target is a state.
pub(crate) open spec fn nodes_wf(nodes: Seq<Node>) -> bool {
    forall|i: int| 0 <= i < nodes.len() ==> #[trigger] node_wf(nodes[i], nodes.len())
}

pub(crate) open spec fn node_wf(node: Node, n: nat) -> bool {
    match node {
        Node::Ranges(list) => forall|j: int| 0 <= j < list@.len() ==> (#[trigger] list@[j]).2 < n,
        Node::Look(_, next) => next < n,
        Node::Union(alts) => forall|j: int| 0 <= j < alts@.len() ==> (#[trigger] alts@[j]) < n,
        Node::Capture(_, next) => next < n,
        Node::Fail | Node::Match => true,
    }
}

/// Checks [`nodes_wf`].
pub(crate) fn nodes_ok(nodes: &[Node]) -> (r: bool)
    ensures
        r ==> nodes_wf(nodes@),
{
    let n = nodes.len();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n == nodes@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] node_wf(nodes@[k], n as nat),
        decreases n - i,
    {
        let ok = match &nodes[i] {
            Node::Ranges(list) => {
                let mut j: usize = 0;
                let mut ok = true;
                while j < list.len()
                    invariant
                        j <= list@.len(),
                        ok ==> forall|m: int| 0 <= m < j ==> (#[trigger] list@[m]).2 < n,
                    decreases list@.len() - j,
                {
                    if list[j].2 >= n {
                        ok = false;
                    }
                    j += 1;
                }
                ok
            },
            Node::Look(_, next) => *next < n,
            Node::Union(alts) => {
                let mut j: usize = 0;
                let mut ok = true;
                while j < alts.len()
                    invariant
                        j <= alts@.len(),
                        ok ==> forall|m: int| 0 <= m < j ==> (#[trigger] alts@[m]) < n,
                    decreases alts@.len() - j,
                {
                    if alts[j] >= n {
                        ok = false;
                    }
                    j += 1;
                }
                ok
            },
            Node::Capture(_, next) => *next < n,
            Node::Fail | Node::Match => true,
        };
        if !ok {
            return false;
        }
        i += 1;
    }
    true
}

/// Unit `b` is in range `r` (`lo..=hi`).
pub(crate) open spec fn in_range(r: (u8, u8, usize), b: u8) -> bool {
    r.0 <= b && b <= r.1
}

/// Every range of every node is a union of classes: two units of one
/// class are both in it or both out of it. The table has a row entry per
/// class, so a range that split a class would give the class's units
/// one transition where the NFA gives them two.
pub(crate) open spec fn classes_fit(nodes: Seq<Node>, classes: [u8; 256]) -> bool {
    forall|i: int, x: u8, y: u8|
        0 <= i < nodes.len() && classes[x as int] == classes[y as int] ==> #[trigger] node_fits(nodes[i], x, y)
}

/// Units `x` and `y` are both in or both out of each of `node`'s ranges.
pub(crate) open spec fn node_fits(node: Node, x: u8, y: u8) -> bool {
    match node {
        Node::Ranges(list) => forall|j: int| 0 <= j < list@.len() ==> in_range(#[trigger] list@[j], x) == in_range(list@[j], y),
        _ => true,
    }
}

/// Each of `node`'s ranges starts and ends at class boundaries.
spec fn node_cut(node: Node, classes: [u8; 256]) -> bool {
    match node {
        Node::Ranges(list) => forall|j: int| 0 <= j < list@.len() ==> range_cut(#[trigger] list@[j], classes),
        _ => true,
    }
}

/// The classes never go down from one unit to the next.
spec fn monotone(classes: [u8; 256]) -> bool {
    forall|a: int, b: int| 0 <= a <= b < 256 ==> #[trigger] classes[a] <= #[trigger] classes[b]
}

/// Range `r` starts and ends at class boundaries.
spec fn range_cut(r: (u8, u8, usize), classes: [u8; 256]) -> bool {
    &&& (r.0 == 0 || classes[r.0 as int - 1] != classes[r.0 as int])
    &&& (r.1 == 255 || classes[r.1 as int] != classes[r.1 as int + 1])
}

/// In monotone classes, a range that starts and ends at class boundaries
/// is a union of classes.
proof fn lemma_cut_fits(r: (u8, u8, usize), classes: [u8; 256], x: u8, y: u8)
    requires
        monotone(classes),
        range_cut(r, classes),
        classes[x as int] == classes[y as int],
    ensures
        in_range(r, x) == in_range(r, y),
{
    let (lo, hi) = (r.0 as int, r.1 as int);
    let (a, b) = if x <= y { (x as int, y as int) } else { (y as int, x as int) };
    // Every unit between `a` and `b` is in their class.
    if a <= hi && hi < b {
        assert(classes[a] <= classes[hi] && classes[hi] <= classes[hi + 1] && classes[hi + 1] <= classes[b]);
    }
    if a < lo && lo <= b {
        assert(classes[a] <= classes[lo - 1] && classes[lo - 1] <= classes[lo] && classes[lo] <= classes[b]);
    }
}

/// Checks [`classes_fit`]: the classes never go down, and every range
/// starts and ends at a class boundary. The classes are the read's
/// (regex-automata's byte classes, or [`super::vm_nodes`]'s), which cut
/// at every range edge.
pub(crate) fn classes_ok(nodes: &[Node], classes: &[u8; 256]) -> (r: bool)
    ensures
        r ==> classes_fit(nodes@, *classes),
{
    let mut b: usize = 1;
    while b < 256
        invariant
            1 <= b <= 256,
            forall|x: int, y: int| 0 <= x <= y < b ==> #[trigger] classes[x] <= #[trigger] classes[y],
        decreases 256 - b,
    {
        if classes[b - 1] > classes[b] {
            return false;
        }
        b += 1;
    }
    let n = nodes.len();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n == nodes@.len(),
            monotone(*classes),
            forall|k: int| 0 <= k < i ==> #[trigger] node_cut(nodes@[k], *classes),
        decreases n - i,
    {
        if let Node::Ranges(list) = &nodes[i] {
            let mut j: usize = 0;
            while j < list.len()
                invariant
                    j <= list@.len(),
                    forall|m: int| 0 <= m < j ==> range_cut(#[trigger] list@[m], *classes),
                decreases list@.len() - j,
            {
                let (lo, hi, _) = list[j];
                if lo > 0 && classes[lo as usize - 1] == classes[lo as usize] {
                    return false;
                }
                if hi < 255 && classes[hi as usize] == classes[hi as usize + 1] {
                    return false;
                }
                j += 1;
            }
        }
        i += 1;
    }
    proof {
        assert forall|i: int, x: u8, y: u8|
            0 <= i < nodes@.len() && classes[x as int] == classes[y as int] implies #[trigger] node_fits(nodes@[i], x, y) by {
            assert(node_cut(nodes@[i], *classes));
            if let Node::Ranges(list) = nodes@[i] {
                assert forall|j: int| 0 <= j < list@.len() implies in_range(#[trigger] list@[j], x) == in_range(list@[j], y) by {
                    lemma_cut_fits(list@[j], *classes, x, y);
                }
            }
        }
    }
    true
}

/// The epsilon effects on a path through the NFA: slots and looks.
#[derive(Clone, Copy, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
struct Eps {
    slots: u32,
    looks: u8,
}

/// A transition while the table is built: the target state (0: none).
#[derive(Clone, Copy, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
struct Draft {
    next: u32,
    eps: Eps,
    match_wins: bool,
}

/// The table while it is built (regex-automata's `InternalBuilder`).
struct Builder {
    classes: [u8; 256],
    stride: usize,
    trans: Vec<Draft>,
    accept: Vec<Option<Accept>>,
    /// The table state of each NFA state that a transition reaches.
    dfa_of: Vec<u32>,
    uncompiled: Vec<usize>,
    stack: Vec<(usize, Eps)>,
    /// NFA states seen in the current state's closure (`seen ==
    /// generation`).
    seen: Vec<u32>,
    generation: u32,
    matched: bool,
}

impl Builder {
    spec fn inv(&self, n: nat) -> bool {
        &&& 0 < self.stride <= 256
        &&& forall|b: int| 0 <= b < 256 ==> (#[trigger] self.classes[b] as usize) < self.stride
        &&& self.trans@.len() == self.accept@.len() * self.stride
        &&& self.accept@.len() <= MAX_STATES
        &&& self.accept@.len() * self.stride <= MAX_STATES * 256
        &&& self.dfa_of@.len() == n
        &&& self.seen@.len() == n
        &&& forall|i: int| 0 <= i < n ==> #[trigger] self.dfa_of@[i] == DEAD || (self.dfa_of@[i] as int) < self.accept@.len()
        &&& forall|i: int, j: int|
            0 <= i < n && 0 <= j < n && #[trigger] self.dfa_of@[i] == #[trigger] self.dfa_of@[j] && self.dfa_of@[i] != DEAD ==> i == j
        &&& forall|i: int| 0 <= i < n ==> #[trigger] self.seen@[i] <= self.generation
        &&& forall|i: int| 0 <= i < self.uncompiled@.len() ==> (#[trigger] self.uncompiled@[i]) < n
        &&& forall|i: int| 0 <= i < self.stack@.len() ==> (#[trigger] self.stack@[i]).0 < n
    }

    /// The transition on unit `b` in table state `d`'s row.
    spec fn entry(&self, d: int, b: u8) -> Draft {
        self.trans@[d * self.stride + self.classes[b as int] as int]
    }

    fn add_state(&mut self, Ghost(n): Ghost<nat>) -> (r: Option<u32>)
        requires
            old(self).inv(n),
        ensures
            final(self).inv(n),
            r matches Some(id) ==> id as int == old(self).accept@.len() && final(self).accept@.len() == id + 1,
            r is None ==> final(self).accept@.len() == old(self).accept@.len(),
            final(self).accept@.len() >= old(self).accept@.len(),
            final(self).uncompiled@ == old(self).uncompiled@,
            final(self).stack@ == old(self).stack@,
            final(self).dfa_of@ == old(self).dfa_of@,
            final(self).seen@ == old(self).seen@,
            final(self).generation == old(self).generation,
            final(self).matched == old(self).matched,
            final(self).classes == old(self).classes,
            final(self).stride == old(self).stride,
            final(self).trans@.len() >= old(self).trans@.len(),
            forall|k: int| 0 <= k < old(self).trans@.len() ==> #[trigger] final(self).trans@[k] == old(self).trans@[k],
            forall|k: int| old(self).trans@.len() <= k < final(self).trans@.len() ==> (#[trigger] final(self).trans@[k]).next == DEAD,
            forall|s: int| 0 <= s < old(self).accept@.len() ==> #[trigger] final(self).accept@[s] == old(self).accept@[s],
            forall|s: int| old(self).accept@.len() <= s < final(self).accept@.len() ==> (#[trigger] final(self).accept@[s]) is None,
    {
        let states = self.accept.len();
        if states >= MAX_STATES {
            return None;
        }
        proof {
            assert((states + 1) * self.stride <= MAX_STATES * 256) by (nonlinear_arith)
                requires
                    states < MAX_STATES,
                    self.stride <= 256,
            ;
        }
        if (states + 1) * self.stride > MAX_TABLE_BYTES / 24 {
            return None;
        }
        let id = states as u32;
        let dead = Draft { next: DEAD, eps: Eps { slots: 0, looks: 0 }, match_wins: false };
        let mut k: usize = 0;
        while k < self.stride
            invariant
                k <= self.stride,
                self.trans@.len() == states * self.stride + k,
                self.accept@.len() == states,
                old(self).trans@.len() == states * self.stride,
                self.stride == old(self).stride,
                self.classes == old(self).classes,
                self.dfa_of@ == old(self).dfa_of@,
                self.seen@ == old(self).seen@,
                self.generation == old(self).generation,
                self.matched == old(self).matched,
                self.uncompiled@ == old(self).uncompiled@,
                self.stack@ == old(self).stack@,
                self.accept@ == old(self).accept@,
                forall|j: int| 0 <= j < old(self).trans@.len() ==> #[trigger] self.trans@[j] == old(self).trans@[j],
                forall|j: int| old(self).trans@.len() <= j < self.trans@.len() ==> #[trigger] self.trans@[j] == dead,
            decreases self.stride - k,
        {
            let ghost t0 = self.trans@;
            self.trans.push(dead);
            proof {
                assert forall|j: int| 0 <= j < old(self).trans@.len() implies #[trigger] self.trans@[j] == old(self).trans@[j] by {
                    assert(self.trans@[j] == t0[j]);
                }
                assert forall|j: int| old(self).trans@.len() <= j < self.trans@.len() implies #[trigger] self.trans@[j] == dead by {
                    if j < t0.len() {
                        assert(self.trans@[j] == t0[j]);
                    } else {
                        assert(self.trans@[j] == dead);
                    }
                }
            }
            k += 1;
        }
        self.accept.push(None);
        proof {
            assert((states + 1) * self.stride == states * self.stride + self.stride) by (nonlinear_arith);
        }
        Some(id)
    }

    /// The table state of NFA state `nfa_id`, added (and queued) if new.
    fn state_for(&mut self, nfa_id: usize, Ghost(n): Ghost<nat>) -> (r: Option<u32>)
        requires
            old(self).inv(n),
            old(self).accept@.len() > 0,
            nfa_id < n,
        ensures
            final(self).inv(n),
            r matches Some(id) ==> (id as int) < final(self).accept@.len(),
            r matches Some(id) ==> id != DEAD && final(self).dfa_of@[nfa_id as int] == id,
            final(self).accept@.len() >= old(self).accept@.len(),
            final(self).stack@ == old(self).stack@,
            final(self).seen@ == old(self).seen@,
            final(self).generation == old(self).generation,
            final(self).matched == old(self).matched,
            final(self).classes == old(self).classes,
            final(self).stride == old(self).stride,
            grows(*old(self), *final(self), n),
    {
        let existing = self.dfa_of[nfa_id];
        if existing != DEAD {
            return if (existing as usize) < self.accept.len() {
                Some(existing)
            } else {
                None
            };
        }
        let ghost before = *self;
        let id = self.add_state(Ghost(n))?;
        proof {
            // The dead state is the first: no NFA state's table state is the new one.
            assert(id != DEAD) by {
                if id == DEAD {
                    assert(old(self).accept@.len() == 0);
                }
            }
        }
        self.dfa_of.set(nfa_id, id);
        self.uncompiled.push(nfa_id);
        proof {
            assert forall|i: int, j: int|
                0 <= i < n && 0 <= j < n && #[trigger] self.dfa_of@[i] == #[trigger] self.dfa_of@[j] && self.dfa_of@[i] != DEAD implies i == j by {
                if i != nfa_id as int && j != nfa_id as int {
                    assert(old(self).dfa_of@[i] == self.dfa_of@[i]);
                    assert(old(self).dfa_of@[j] == self.dfa_of@[j]);
                }
            }
            assert(self.uncompiled@.drop_last() == old(self).uncompiled@);
            assert forall|k: int| 0 <= k < old(self).uncompiled@.len() implies #[trigger] self.uncompiled@[k] == old(self).uncompiled@[k] by {}
            assert forall|t: int| 0 <= t < n && old(self).dfa_of@[t] != DEAD implies #[trigger] self.dfa_of@[t] == old(self).dfa_of@[t] by {
                assert(t != nfa_id as int);
            }
            assert forall|k: int| 0 <= k < old(self).trans@.len() implies #[trigger] self.trans@[k] == old(self).trans@[k] by {
                assert(before.trans@[k] == old(self).trans@[k]);
            }
            let k0 = old(self).uncompiled@.len() as int;
            assert(self.uncompiled@[k0] == nfa_id);
            assert(new_queued(*old(self), *self, n, nfa_id));
            assert(owned(*old(self), *self, n, id as int)) by {
                assert(self.dfa_of@[nfa_id as int] == id);
            }
            assert forall|t: int| 0 <= t < n && old(self).dfa_of@[t] == DEAD && self.dfa_of@[t] != DEAD implies {
                &&& (#[trigger] self.dfa_of@[t] as int) >= old(self).accept@.len()
                &&& exists|k: int| old(self).uncompiled@.len() <= k < self.uncompiled@.len() && #[trigger] self.uncompiled@[k] == t
            } by {
                assert(t == nfa_id as int);
                assert(self.uncompiled@[k0] == t);
            }
        }
        Some(id)
    }

    /// `nfa_id` joins the closure, or `None`: a second path to it, which
    /// is not one-pass.
    fn push(&mut self, nfa_id: usize, eps: Eps, Ghost(n): Ghost<nat>) -> (r: Option<()>)
        requires
            old(self).inv(n),
            nfa_id < n,
        ensures
            final(self).inv(n),
            final(self).accept@.len() == old(self).accept@.len(),
            final(self).uncompiled@ == old(self).uncompiled@,
            r is Some ==> {
                &&& old(self).seen@[nfa_id as int] != old(self).generation
                &&& final(self).seen@ == old(self).seen@.update(nfa_id as int, old(self).generation)
                &&& final(self).stack@ == old(self).stack@.push((nfa_id, eps))
            },
            final(self).trans@ == old(self).trans@,
            final(self).accept@ == old(self).accept@,
            final(self).dfa_of@ == old(self).dfa_of@,
            final(self).generation == old(self).generation,
            final(self).matched == old(self).matched,
            final(self).classes == old(self).classes,
            final(self).stride == old(self).stride,
    {
        if self.seen[nfa_id] == self.generation {
            return None;
        }
        self.seen.set(nfa_id, self.generation);
        self.stack.push((nfa_id, eps));
        Some(())
    }

    /// The transitions on `lo..=hi` from table state `dfa_id` to the table
    /// state of `next`, or `None` where they conflict (not one-pass).
    fn transition(&mut self, dfa_id: u32, lo: u8, hi: u8, next: usize, eps: Eps, Ghost(n): Ghost<nat>) -> (r: Option<()>)
        requires
            old(self).inv(n),
            old(self).accept@.len() > 0,
            next < n,
            (dfa_id as int) < old(self).accept@.len(),
            forall|x: u8, y: u8| #![trigger in_range((lo, hi, next), x), in_range((lo, hi, next), y)] old(self).classes[x as int] == old(self).classes[y as int] ==>
                (in_range((lo, hi, next), x) == in_range((lo, hi, next), y)),
        ensures
            final(self).inv(n),
            r is Some ==> final(self).accept@.len() >= old(self).accept@.len(),
            r is Some ==> final(self).stack@ == old(self).stack@,
            r is Some ==> final(self).seen@ == old(self).seen@,
            r is Some ==> final(self).generation == old(self).generation,
            r is Some ==> final(self).matched == old(self).matched,
            r is Some ==> final(self).classes == old(self).classes,
            r is Some ==> final(self).stride == old(self).stride,
            r is Some ==> grows_but(*old(self), *final(self), n, dfa_id as int),
            r is Some ==> forall|s: int| 0 <= s < old(self).accept@.len() ==> #[trigger] final(self).accept@[s] == old(self).accept@[s],
            r is Some ==> final(self).dfa_of@[next as int] != DEAD,
            r is Some ==> forall|b: u8|
                #[trigger] tfact(
                    *final(self),
                    *old(self),
                    (lo, hi, next),
                    dfa_id as int,
                    Draft { next: final(self).dfa_of@[next as int], eps, match_wins: old(self).matched },
                    b,
                    256,
                ),
    {
        let ghost pre = *self;
        let to = self.state_for(next, Ghost(n))?;
        let ghost mid = *self;
        let new = Draft { next: to, eps, match_wins: self.matched };
        proof {
            assert(dfa_id * self.stride <= MAX_STATES * 256) by (nonlinear_arith)
                requires
                    dfa_id < self.accept@.len() <= MAX_STATES,
                    self.stride <= 256,
            ;
            assert forall|b: u8| #[trigger] tfact(*self, pre, (lo, hi, next), dfa_id as int, new, b, lo as int) by {
                lemma_row(dfa_id as int, pre.classes[b as int] as int, pre.stride as int, pre.accept@.len() as int);
                assert(self.entry(dfa_id as int, b) == pre.entry(dfa_id as int, b));
            }
        }
        let row = (dfa_id as usize) * self.stride;
        let mut b: u16 = lo as u16;
        while b <= hi as u16
            invariant
                self.inv(n),
                (dfa_id as int) < pre.accept@.len(),
                row == dfa_id * self.stride,
                self.accept@.len() == mid.accept@.len(),
                self.stack@ == pre.stack@,
                self.seen@ == pre.seen@,
                self.generation == pre.generation,
                self.matched == pre.matched,
                self.classes == pre.classes,
                self.stride == pre.stride,
                self.dfa_of@ == mid.dfa_of@,
                self.uncompiled@ == mid.uncompiled@,
                self.accept@ == mid.accept@,
                grows(pre, mid, n),
                to == mid.dfa_of@[next as int],
                new == (Draft { next: to, eps, match_wins: pre.matched }),
                lo <= b <= 256,
                forall|x: u8, y: u8| #![trigger in_range((lo, hi, next), x), in_range((lo, hi, next), y)] pre.classes[x as int] == pre.classes[y as int] ==>
                    (in_range((lo, hi, next), x) == in_range((lo, hi, next), y)),
                pre.trans@.len() == pre.accept@.len() * pre.stride,
                forall|k: int| 0 <= k < self.trans@.len() && (k < row || k >= row + self.stride) ==> #[trigger] self.trans@[k] == mid.trans@[k],
                self.trans@.len() == mid.trans@.len(),
                forall|x: u8| #[trigger] tfact(*self, pre, (lo, hi, next), dfa_id as int, new, x, b as int),
            decreases 256 - b,
        {
            let ghost u = b as u8;
            let c = self.classes[b as usize] as usize;
            proof {
                lemma_row(dfa_id as int, c as int, self.stride as int, self.accept@.len() as int);
                assert(in_range((lo, hi, next), u));
            }
            let at = row + c;
            let old_t = self.trans[at];
            let ghost before = *self;
            proof {
                assert(tfact(before, pre, (lo, hi, next), dfa_id as int, new, u, b as int));
                assert(before.entry(dfa_id as int, u) == old_t);
            }
            if old_t.next == DEAD {
                self.trans.set(at, new);
            } else if !(old_t.next == new.next && old_t.eps.slots == new.eps.slots && old_t.eps.looks == new.eps.looks
                && old_t.match_wins == new.match_wins) {
                return None;
            }
            proof {
                assert(self.entry(dfa_id as int, u) == new);
                assert(pre.entry(dfa_id as int, u).next != DEAD ==> pre.entry(dfa_id as int, u) == new);
                assert forall|k: int| 0 <= k < self.trans@.len() && (k < row || k >= row + self.stride) implies #[trigger] self.trans@[k] == mid.trans@[k] by {
                    assert(k != at);
                    assert(self.trans@[k] == before.trans@[k]);
                }
                assert forall|x: u8| #[trigger] tfact(*self, pre, (lo, hi, next), dfa_id as int, new, x, b as int + 1) by {
                    let cx = self.classes[x as int] as int;
                    lemma_row(dfa_id as int, cx, self.stride as int, self.accept@.len() as int);
                    assert(tfact(before, pre, (lo, hi, next), dfa_id as int, new, x, b as int));
                    if cx == c as int {
                        assert(in_range((lo, hi, next), x));
                        assert(self.entry(dfa_id as int, x) == self.entry(dfa_id as int, u));
                        assert(pre.entry(dfa_id as int, x) == pre.entry(dfa_id as int, u));
                    } else {
                        assert(self.trans@[row + cx] == before.trans@[row + cx]);
                        assert(self.entry(dfa_id as int, x) == before.entry(dfa_id as int, x));
                    }
                }
            }
            b += 1;
        }
        proof {
            assert(row + self.stride <= pre.trans@.len()) by (nonlinear_arith)
                requires
                    row == dfa_id * self.stride,
                    dfa_id < pre.accept@.len(),
                    pre.trans@.len() == pre.accept@.len() * self.stride,
            ;
            assert forall|k: int| 0 <= k < pre.trans@.len() && (k < dfa_id * pre.stride || k >= dfa_id * pre.stride + pre.stride) implies #[trigger] self.trans@[k] == pre.trans@[k] by {
                assert(mid.trans@[k] == pre.trans@[k]);
            }
            assert forall|k: int| pre.trans@.len() <= k < self.trans@.len() implies (#[trigger] self.trans@[k]).next == DEAD by {
                assert(self.trans@[k] == mid.trans@[k]);
            }
            assert forall|s: int| 0 <= s < pre.accept@.len() implies #[trigger] self.accept@[s] == pre.accept@[s] by {
                assert(mid.accept@[s] == pre.accept@[s]);
            }
            assert forall|k: int| pre.uncompiled@.len() <= k < self.uncompiled@.len() implies new_queued(pre, *self, n, #[trigger] self.uncompiled@[k]) by {
                assert(new_queued(pre, mid, n, mid.uncompiled@[k]));
            }
            assert forall|k: int, m: int| pre.uncompiled@.len() <= k < m < self.uncompiled@.len() implies #[trigger] self.uncompiled@[k] != #[trigger] self.uncompiled@[m] by {
                assert(mid.uncompiled@[k] != mid.uncompiled@[m]);
            }
            assert forall|t: int| 0 <= t < n && pre.dfa_of@[t] == DEAD && self.dfa_of@[t] != DEAD implies {
                &&& (#[trigger] self.dfa_of@[t] as int) >= pre.accept@.len()
                &&& exists|k: int| pre.uncompiled@.len() <= k < self.uncompiled@.len() && #[trigger] self.uncompiled@[k] == t
            } by {
                assert(mid.dfa_of@[t] == self.dfa_of@[t]);
                let k = choose|k: int| pre.uncompiled@.len() <= k < mid.uncompiled@.len() && #[trigger] mid.uncompiled@[k] == t;
                assert(self.uncompiled@[k] == t);
            }
            assert forall|s: int| pre.accept@.len() <= s < self.accept@.len() implies #[trigger] owned(pre, *self, n, s) by {
                assert(owned(pre, mid, n, s));
                let t = choose|t: int| 0 <= t < n && pre.dfa_of@[t] == DEAD && #[trigger] mid.dfa_of@[t] == s;
                assert(self.dfa_of@[t] == s);
            }
            assert forall|x: u8| #[trigger] tfact(*self, pre, (lo, hi, next), dfa_id as int, new, x, 256) by {
                assert(tfact(*self, pre, (lo, hi, next), dfa_id as int, new, x, b as int));
            }
        }
        Some(())
    }
}

/// Unit `b`'s transition in table state `d`'s row after the units of
/// range `r` below `upto` were written with `new`: it is `new` (and was
/// `new` or none before) for a unit of the range below `upto`, either
/// for one above, and unchanged outside the range.
spec fn tfact(now: Builder, pre: Builder, r: (u8, u8, usize), d: int, new: Draft, b: u8, upto: int) -> bool {
    let written = now.entry(d, b) == new && (pre.entry(d, b).next != DEAD ==> pre.entry(d, b) == new);
    if in_range(r, b) {
        if (b as int) < upto {
            written
        } else {
            now.entry(d, b) == pre.entry(d, b) || written
        }
    } else {
        now.entry(d, b) == pre.entry(d, b)
    }
}

/// Between two builder states: the rows but `d`'s and the matches but
/// `d`'s are kept, new rows and matches are empty, every NFA state's
/// table state, once set, is kept, and the queue only grows.
spec fn grows_but(a: Builder, b: Builder, n: nat, d: int) -> bool {
    &&& b.accept@.len() >= a.accept@.len()
    &&& b.trans@.len() >= a.trans@.len()
    &&& forall|k: int| 0 <= k < a.trans@.len() && (k < d * a.stride || k >= d * a.stride + a.stride) ==> #[trigger] b.trans@[k] == a.trans@[k]
    &&& forall|k: int| a.trans@.len() <= k < b.trans@.len() ==> (#[trigger] b.trans@[k]).next == DEAD
    &&& forall|s: int| 0 <= s < a.accept@.len() && s != d ==> #[trigger] b.accept@[s] == a.accept@[s]
    &&& forall|s: int| a.accept@.len() <= s < b.accept@.len() ==> (#[trigger] b.accept@[s]) is None
    &&& forall|t: int| 0 <= t < n && a.dfa_of@[t] != DEAD ==> #[trigger] b.dfa_of@[t] == a.dfa_of@[t]
    &&& b.uncompiled@.len() >= a.uncompiled@.len()
    &&& forall|k: int| 0 <= k < a.uncompiled@.len() ==> #[trigger] b.uncompiled@[k] == a.uncompiled@[k]
    &&& forall|k: int| a.uncompiled@.len() <= k < b.uncompiled@.len() ==> new_queued(a, b, n, #[trigger] b.uncompiled@[k])
    &&& forall|k: int, m: int|
        a.uncompiled@.len() <= k < m < b.uncompiled@.len() ==> #[trigger] b.uncompiled@[k] != #[trigger] b.uncompiled@[m]
    &&& forall|t: int| 0 <= t < n && a.dfa_of@[t] == DEAD && b.dfa_of@[t] != DEAD ==> {
        &&& (#[trigger] b.dfa_of@[t] as int) >= a.accept@.len()
        &&& exists|k: int| a.uncompiled@.len() <= k < b.uncompiled@.len() && #[trigger] b.uncompiled@[k] == t
    }
    &&& forall|s: int| a.accept@.len() <= s < b.accept@.len() ==> #[trigger] owned(a, b, n, s)
}

/// [`grows_but`] holds on to a builder state that differs only in its
/// closure walk and its match `d`.
proof fn lemma_grows_but_same(a: Builder, b: Builder, c: Builder, n: nat, d: int)
    requires
        grows_but(a, b, n, d),
        d < a.accept@.len(),
        c.trans@ == b.trans@,
        c.dfa_of@ == b.dfa_of@,
        c.uncompiled@ == b.uncompiled@,
        c.accept@.len() == b.accept@.len(),
        forall|s: int| 0 <= s < b.accept@.len() && s != d ==> #[trigger] c.accept@[s] == b.accept@[s],
    ensures
        grows_but(a, c, n, d),
{
    assert forall|s: int| a.accept@.len() <= s < c.accept@.len() implies #[trigger] owned(a, c, n, s) by {
        assert(owned(a, b, n, s));
        let t = choose|t: int| 0 <= t < n && a.dfa_of@[t] == DEAD && #[trigger] b.dfa_of@[t] == s;
        assert(c.dfa_of@[t] == s);
    }
    assert forall|k: int| a.uncompiled@.len() <= k < c.uncompiled@.len() implies new_queued(a, c, n, #[trigger] c.uncompiled@[k]) by {
        assert(new_queued(a, b, n, b.uncompiled@[k]));
    }
    assert forall|t: int| 0 <= t < n && a.dfa_of@[t] == DEAD && c.dfa_of@[t] != DEAD implies {
        &&& (#[trigger] c.dfa_of@[t] as int) >= a.accept@.len()
        &&& exists|k: int| a.uncompiled@.len() <= k < c.uncompiled@.len() && #[trigger] c.uncompiled@[k] == t
    } by {
        assert(c.dfa_of@[t] == b.dfa_of@[t]);
        let k = choose|k: int| a.uncompiled@.len() <= k < b.uncompiled@.len() && #[trigger] b.uncompiled@[k] == t;
        assert(c.uncompiled@[k] == t);
    }
}

/// NFA state `t`, queued between `a` and `b`, got its table state then.
spec fn new_queued(a: Builder, b: Builder, n: nat, t: usize) -> bool {
    &&& t < n
    &&& a.dfa_of@[t as int] == DEAD
    &&& b.dfa_of@[t as int] != DEAD
}

/// Table state `s`, added between `a` and `b`, is some NFA state's.
spec fn owned(a: Builder, b: Builder, n: nat, s: int) -> bool {
    exists|t: int| 0 <= t < n && a.dfa_of@[t] == DEAD && #[trigger] b.dfa_of@[t] == s
}

/// [`grows_but`] with every row and match kept.
spec fn grows(a: Builder, b: Builder, n: nat) -> bool {
    &&& grows_but(a, b, n, -1)
    &&& forall|k: int| 0 <= k < a.trans@.len() ==> #[trigger] b.trans@[k] == a.trans@[k]
    &&& forall|s: int| 0 <= s < a.accept@.len() ==> #[trigger] b.accept@[s] == a.accept@[s]
}

proof fn lemma_grows_but_trans(a: Builder, b: Builder, c: Builder, n: nat, d: int)
    requires
        a.accept@.len() > 0,
        grows_but(a, b, n, d),
        grows_but(b, c, n, d),
        a.stride == b.stride,
        a.trans@.len() == a.accept@.len() * a.stride,
        d < a.accept@.len(),
        0 < a.stride,
    ensures
        grows_but(a, c, n, d),
{
    assert forall|k: int| a.uncompiled@.len() <= k < c.uncompiled@.len() implies new_queued(a, c, n, #[trigger] c.uncompiled@[k]) by {
        if k < b.uncompiled@.len() {
            assert(c.uncompiled@[k] == b.uncompiled@[k]);
            assert(new_queued(a, b, n, b.uncompiled@[k]));
        } else {
            assert(new_queued(b, c, n, c.uncompiled@[k]));
        }
    }
    assert forall|k: int, m: int| a.uncompiled@.len() <= k < m < c.uncompiled@.len() implies #[trigger] c.uncompiled@[k] != #[trigger] c.uncompiled@[m] by {
        if m < b.uncompiled@.len() {
            assert(c.uncompiled@[k] == b.uncompiled@[k]);
            assert(c.uncompiled@[m] == b.uncompiled@[m]);
        } else if k < b.uncompiled@.len() {
            assert(c.uncompiled@[k] == b.uncompiled@[k]);
            assert(new_queued(a, b, n, b.uncompiled@[k]));
            assert(new_queued(b, c, n, c.uncompiled@[m]));
        }
    }
    assert forall|t: int| 0 <= t < n && a.dfa_of@[t] == DEAD && c.dfa_of@[t] != DEAD implies {
        &&& (#[trigger] c.dfa_of@[t] as int) >= a.accept@.len()
        &&& exists|k: int| a.uncompiled@.len() <= k < c.uncompiled@.len() && #[trigger] c.uncompiled@[k] == t
    } by {
        if b.dfa_of@[t] != DEAD {
            assert(c.dfa_of@[t] == b.dfa_of@[t]);
            let k = choose|k: int| a.uncompiled@.len() <= k < b.uncompiled@.len() && #[trigger] b.uncompiled@[k] == t;
            assert(c.uncompiled@[k] == t);
        } else {
            let k = choose|k: int| b.uncompiled@.len() <= k < c.uncompiled@.len() && #[trigger] c.uncompiled@[k] == t;
            assert(c.uncompiled@[k] == t);
        }
    }
    assert forall|s: int| a.accept@.len() <= s < c.accept@.len() implies #[trigger] owned(a, c, n, s) by {
        if s < b.accept@.len() {
            assert(owned(a, b, n, s));
            let t = choose|t: int| 0 <= t < n && a.dfa_of@[t] == DEAD && #[trigger] b.dfa_of@[t] == s;
            assert(c.dfa_of@[t] == b.dfa_of@[t]);
        } else {
            assert(owned(b, c, n, s));
            let t = choose|t: int| 0 <= t < n && b.dfa_of@[t] == DEAD && #[trigger] c.dfa_of@[t] == s;
            if a.dfa_of@[t] != DEAD {
                assert(b.dfa_of@[t] == a.dfa_of@[t]);
            }
        }
    }
    assert forall|k: int| 0 <= k < a.uncompiled@.len() implies #[trigger] c.uncompiled@[k] == a.uncompiled@[k] by {
        assert(c.uncompiled@[k] == b.uncompiled@[k]);
    }
    assert forall|t: int| 0 <= t < n && a.dfa_of@[t] != DEAD implies #[trigger] c.dfa_of@[t] == a.dfa_of@[t] by {
        assert(b.dfa_of@[t] == a.dfa_of@[t]);
    }
    assert forall|k: int| 0 <= k < a.trans@.len() && (k < d * a.stride || k >= d * a.stride + a.stride) implies #[trigger] c.trans@[k] == a.trans@[k] by {
        assert(b.trans@[k] == a.trans@[k]);
    }
    assert forall|k: int| a.trans@.len() <= k < c.trans@.len() implies (#[trigger] c.trans@[k]).next == DEAD by {
        if k < b.trans@.len() {
            assert(b.trans@[k].next == DEAD);
            assert(k >= d * a.stride + a.stride) by (nonlinear_arith)
                requires
                    k >= a.trans@.len(),
                    a.trans@.len() == a.accept@.len() * a.stride,
                    d < a.accept@.len(),
                    0 < a.stride,
            ;
            assert(c.trans@[k] == b.trans@[k]);
        }
    }
    assert forall|s: int| 0 <= s < a.accept@.len() && s != d implies #[trigger] c.accept@[s] == a.accept@[s] by {
        assert(b.accept@[s] == a.accept@[s]);
    }
    assert forall|s: int| a.accept@.len() <= s < c.accept@.len() implies (#[trigger] c.accept@[s]) is None by {
        if s < b.accept@.len() {
            assert(b.accept@[s] is None);
            assert(c.accept@[s] == b.accept@[s]);
        }
    }
}

/// The table state of NFA state `x`, where `x` is one.
spec fn dfa_target(dfa_of: Seq<u32>, x: Option<usize>) -> Option<u32> {
    match x {
        Some(x) => if x < dfa_of.len() {
            Some(dfa_of[x as int])
        } else {
            None
        },
        None => None,
    }
}

/// [`super::onepass_walk::first_consumer_ok`] over the drafts, with the
/// table state of each NFA state from `dfa_of`.
spec fn draft_first_ok(nodes: Seq<Node>, dfa_of: Seq<u32>, list: Seq<super::onepass_walk::Item>, t: Draft, b: u8, i: int) -> bool {
    match list[i] {
        super::onepass_walk::Item::Consume(id, slots, looks) => {
            &&& t.next != DEAD
            &&& dfa_target(dfa_of, super::onepass_walk::covers(nodes, id, b)) == Some(t.next)
            &&& t.eps.slots == slots
            &&& t.eps.looks == looks
            &&& t.match_wins == (exists|a: int| 0 <= a < i && super::onepass_walk::is_accept(list, a))
            &&& forall|j: int|
                i < j < list.len() && super::onepass_walk::consumes(nodes, list, j, b) ==> match #[trigger] list[j] {
                    super::onepass_walk::Item::Consume(id2, slots2, looks2) => super::onepass_walk::covers(nodes, id2, b) == super::onepass_walk::covers(nodes, id, b) && slots2 == slots
                        && looks2 == looks,
                    super::onepass_walk::Item::Accept(..) => false,
                }
        },
        super::onepass_walk::Item::Accept(..) => false,
    }
}

/// [`super::onepass_walk::row_ok`] over the drafts.
spec fn draft_row_ok(nodes: Seq<Node>, dfa_of: Seq<u32>, list: Seq<super::onepass_walk::Item>, t: Draft, b: u8) -> bool {
    match super::onepass_walk::first_consumer(nodes, list, b, 0) {
        Some(i) => draft_first_ok(nodes, dfa_of, list, t, b, i),
        None => t.next == DEAD,
    }
}

/// [`super::onepass_walk::accept_ok`] over the builder's match, with
/// `matched` whether the closure has one.
spec fn draft_accept_ok(acc: Option<Accept>, list: Seq<super::onepass_walk::Item>, matched: bool) -> bool {
    &&& forall|a: int, c: int| 0 <= a < c < list.len() && super::onepass_walk::is_accept(list, a) ==> !super::onepass_walk::is_accept(list, c)
    &&& matched == (exists|a: int| 0 <= a < list.len() && super::onepass_walk::is_accept(list, a))
    &&& match acc {
        Some(x) => exists|a: int| 0 <= a < list.len() && #[trigger] list[a] == super::onepass_walk::Item::Accept(x.slots, x.looks),
        None => forall|a: int| 0 <= a < list.len() ==> !super::onepass_walk::is_accept(list, a),
    }
}

/// The closure of NFA state `id` (empty where [`items`] refuses).
spec fn closure_of(nodes: Seq<Node>, id: int) -> Seq<super::onepass_walk::Item> {
    match super::onepass_walk::items(nodes, id, 0, 0, nodes.len()) {
        Some(l) => l,
        None => seq![],
    }
}

/// Table state `d`'s row and match are its closure's, as
/// [`super::onepass_walk::state_ok`] states over the drafts.
spec fn compiled(bld: Builder, nodes: Seq<Node>, d: int, id: int) -> bool {
    &&& super::onepass_walk::items(nodes, id, 0, 0, nodes.len()) is Some
    &&& forall|b: u8| draft_row_ok(nodes, bld.dfa_of@, closure_of(nodes, id), #[trigger] bld.entry(d, b), b)
    &&& draft_accept_ok(bld.accept@[d], closure_of(nodes, id), false) || draft_accept_ok(bld.accept@[d], closure_of(nodes, id), true)
}

/// Table state `d` has nothing in it yet: a dead row and no match.
spec fn fresh(bld: Builder, d: int) -> bool {
    &&& forall|c: int| 0 <= c < bld.stride ==> (#[trigger] bld.trans@[d * bld.stride + c]).next == DEAD
    &&& bld.accept@[d] is None
}

/// The first of `ranges[k..j]` that holds `b`.
spec fn cover_to(ranges: Seq<(u8, u8, usize)>, b: u8, j: int, k: int) -> Option<usize>
    decreases j - k,
{
    if k < 0 || k >= j || k >= ranges.len() {
        None
    } else if in_range(ranges[k], b) {
        Some(ranges[k].2)
    } else {
        cover_to(ranges, b, j, k + 1)
    }
}

proof fn lemma_cover_to_step(ranges: Seq<(u8, u8, usize)>, b: u8, j: int, k: int)
    requires
        0 <= k <= j < ranges.len(),
    ensures
        cover_to(ranges, b, j + 1, k) == match cover_to(ranges, b, j, k) {
            Some(x) => Some(x),
            None => if in_range(ranges[j], b) {
                Some(ranges[j].2)
            } else {
                None
            },
        },
    decreases j - k,
{
    if k < j {
        lemma_cover_to_step(ranges, b, j, k + 1);
    } else {
        assert(cover_to(ranges, b, j + 1, j + 1) == None::<usize>);
    }
}

proof fn lemma_cover_to_all(ranges: Seq<(u8, u8, usize)>, b: u8, k: int)
    requires
        0 <= k <= ranges.len(),
    ensures
        cover_to(ranges, b, ranges.len() as int, k) == super::onepass_walk::cover(ranges, b, k),
    decreases ranges.len() - k,
{
    if k < ranges.len() {
        lemma_cover_to_all(ranges, b, k + 1);
    }
}

/// [`first_consumer`] of a list with one more item.
proof fn lemma_first_consumer_push(nodes: Seq<Node>, list: Seq<super::onepass_walk::Item>, it: super::onepass_walk::Item, b: u8, k: int)
    requires
        0 <= k <= list.len(),
    ensures
        super::onepass_walk::first_consumer(nodes, list.push(it), b, k) == match super::onepass_walk::first_consumer(nodes, list, b, k) {
            Some(i) => Some(i),
            None => if super::onepass_walk::consumes(nodes, list.push(it), list.len() as int, b) {
                Some(list.len() as int)
            } else {
                None
            },
        },
    decreases list.len() - k,
{
    let l2 = list.push(it);
    if k < list.len() {
        assert(l2[k] == list[k]);
        lemma_first_consumer_push(nodes, list, it, b, k + 1);
    } else {
        assert(super::onepass_walk::first_consumer(nodes, l2, b, k + 1) == None::<int>);
    }
}

/// The row stays right for the closure with a consuming item more:
/// the transitions on the units item `it` consumes are where its node
/// goes, written where the row had none and the same where it had one.
proof fn lemma_row_consume(
    nodes: Seq<Node>,
    dfa0: Seq<u32>,
    dfa1: Seq<u32>,
    done: Seq<super::onepass_walk::Item>,
    id: int,
    eps: Eps,
    matched: bool,
    e0: Draft,
    e1: Draft,
    b: u8,
)
    requires
        0 <= id < nodes.len(),
        nodes[id] is Ranges,
        draft_row_ok(nodes, dfa0, done, e0, b),
        dfa0.len() == dfa1.len(),
        forall|t: int| 0 <= t < dfa0.len() && dfa0[t] != DEAD ==> #[trigger] dfa1[t] == dfa0[t],
        forall|i: int, j: int|
            0 <= i < dfa1.len() && 0 <= j < dfa1.len() && #[trigger] dfa1[i] == #[trigger] dfa1[j] && dfa1[i] != DEAD ==> i == j,
        matched == (exists|a: int| 0 <= a < done.len() && super::onepass_walk::is_accept(done, a)),
        match super::onepass_walk::covers(nodes, id, b) {
            Some(x) => {
                &&& x < dfa1.len()
                &&& e1 == (Draft { next: dfa1[x as int], eps, match_wins: matched })
                &&& dfa1[x as int] != DEAD
                &&& (e0.next != DEAD ==> e0 == e1)
            },
            None => e1 == e0,
        },
    ensures
        draft_row_ok(nodes, dfa1, done.push(super::onepass_walk::Item::Consume(id, eps.slots, eps.looks)), e1, b),
{
    let it = super::onepass_walk::Item::Consume(id, eps.slots, eps.looks);
    let l2 = done.push(it);
    lemma_first_consumer_push(nodes, done, it, b, 0);
    assert(l2[done.len() as int] == it);
    match super::onepass_walk::first_consumer(nodes, done, b, 0) {
        Some(i) => {
            super::onepass_walk::lemma_first_consumer(nodes, done, b, 0);
            assert(0 <= i < done.len());
            assert(l2[i] == done[i]);
            if let super::onepass_walk::Item::Consume(fid, fs, fl) = done[i] {
                // The first consumer's target, read through either map.
                let fx = super::onepass_walk::covers(nodes, fid, b);
                assert(dfa_target(dfa0, fx) == Some(e0.next));
                assert(dfa_target(dfa1, fx) == Some(e0.next));
                assert forall|a: int| 0 <= a < i implies #[trigger] super::onepass_walk::is_accept(l2, a) == super::onepass_walk::is_accept(done, a) by {
                    assert(l2[a] == done[a]);
                }
                assert forall|j: int| i < j < l2.len() && super::onepass_walk::consumes(nodes, l2, j, b) implies match #[trigger] l2[j] {
                    super::onepass_walk::Item::Consume(id2, slots2, looks2) => super::onepass_walk::covers(nodes, id2, b) == super::onepass_walk::covers(nodes, fid, b) && slots2 == fs
                        && looks2 == fl,
                    super::onepass_walk::Item::Accept(..) => false,
                } by {
                    if j < done.len() {
                        assert(l2[j] == done[j]);
                    } else {
                        // The new item consumes `b`: the row had the first
                        // consumer's transition, which is the new one.
                        assert(e0.next != DEAD);
                        if let (Some(xv), Some(fv)) = (super::onepass_walk::covers(nodes, id, b), fx) {
                            assert(dfa1[xv as int] == e0.next);
                            assert(dfa1[fv as int] == e0.next);
                        }
                    }
                }
                if exists|a: int| 0 <= a < i && super::onepass_walk::is_accept(l2, a) {
                    let a = choose|a: int| 0 <= a < i && super::onepass_walk::is_accept(l2, a);
                    assert(super::onepass_walk::is_accept(done, a));
                }
                if exists|a: int| 0 <= a < i && super::onepass_walk::is_accept(done, a) {
                    let a = choose|a: int| 0 <= a < i && super::onepass_walk::is_accept(done, a);
                    assert(super::onepass_walk::is_accept(l2, a));
                }
            }
        },
        None => {
            if super::onepass_walk::consumes(nodes, l2, done.len() as int, b) {
                let i = done.len() as int;
                assert(super::onepass_walk::covers(nodes, id, b) is Some);
                assert(e0.next == DEAD);
                assert forall|a: int| 0 <= a < i implies #[trigger] super::onepass_walk::is_accept(l2, a) == super::onepass_walk::is_accept(done, a) by {
                    assert(l2[a] == done[a]);
                }
                if exists|a: int| 0 <= a < i && super::onepass_walk::is_accept(l2, a) {
                    let a = choose|a: int| 0 <= a < i && super::onepass_walk::is_accept(l2, a);
                    assert(super::onepass_walk::is_accept(done, a));
                }
                if exists|a: int| 0 <= a < i && super::onepass_walk::is_accept(done, a) {
                    let a = choose|a: int| 0 <= a < i && super::onepass_walk::is_accept(done, a);
                    assert(super::onepass_walk::is_accept(l2, a));
                }
            }
        },
    }
}

/// The row stays right for the closure with a match or a non-consuming
/// item more, and the table states only grow.
proof fn lemma_row_other(nodes: Seq<Node>, dfa0: Seq<u32>, dfa1: Seq<u32>, done: Seq<super::onepass_walk::Item>, it: super::onepass_walk::Item, e: Draft, b: u8)
    requires
        draft_row_ok(nodes, dfa0, done, e, b),
        dfa0.len() == dfa1.len(),
        forall|t: int| 0 <= t < dfa0.len() && dfa0[t] != DEAD ==> #[trigger] dfa1[t] == dfa0[t],
        it is Accept,
    ensures
        draft_row_ok(nodes, dfa1, done.push(it), e, b),
{
    let l2 = done.push(it);
    lemma_first_consumer_push(nodes, done, it, b, 0);
    if let Some(i) = super::onepass_walk::first_consumer(nodes, done, b, 0) {
        super::onepass_walk::lemma_first_consumer(nodes, done, b, 0);
        assert(l2[i] == done[i]);
        if let super::onepass_walk::Item::Consume(fid, fs, fl) = done[i] {
            assert(dfa_target(dfa1, super::onepass_walk::covers(nodes, fid, b)) == Some(e.next));
            assert forall|a: int| 0 <= a < i implies #[trigger] super::onepass_walk::is_accept(l2, a) == super::onepass_walk::is_accept(done, a) by {
                assert(l2[a] == done[a]);
            }
            assert forall|j: int| i < j < l2.len() && super::onepass_walk::consumes(nodes, l2, j, b) implies match #[trigger] l2[j] {
                super::onepass_walk::Item::Consume(id2, slots2, looks2) => super::onepass_walk::covers(nodes, id2, b) == super::onepass_walk::covers(nodes, fid, b) && slots2 == fs
                    && looks2 == fl,
                super::onepass_walk::Item::Accept(..) => false,
            } by {
                if j < done.len() {
                    assert(l2[j] == done[j]);
                }
            }
            if exists|a: int| 0 <= a < i && super::onepass_walk::is_accept(l2, a) {
                let a = choose|a: int| 0 <= a < i && super::onepass_walk::is_accept(l2, a);
                assert(super::onepass_walk::is_accept(done, a));
            }
            if exists|a: int| 0 <= a < i && super::onepass_walk::is_accept(done, a) {
                let a = choose|a: int| 0 <= a < i && super::onepass_walk::is_accept(done, a);
                assert(super::onepass_walk::is_accept(l2, a));
            }
        }
    }
}

/// The row stays right as the table states grow.
proof fn lemma_row_dfa(nodes: Seq<Node>, dfa0: Seq<u32>, dfa1: Seq<u32>, done: Seq<super::onepass_walk::Item>, e: Draft, b: u8)
    requires
        draft_row_ok(nodes, dfa0, done, e, b),
        dfa0.len() == dfa1.len(),
        forall|t: int| 0 <= t < dfa0.len() && dfa0[t] != DEAD ==> #[trigger] dfa1[t] == dfa0[t],
    ensures
        draft_row_ok(nodes, dfa1, done, e, b),
{
    if let Some(i) = super::onepass_walk::first_consumer(nodes, done, b, 0) {
        super::onepass_walk::lemma_first_consumer(nodes, done, b, 0);
        if let super::onepass_walk::Item::Consume(fid, _, _) = done[i] {
            assert(dfa_target(dfa1, super::onepass_walk::covers(nodes, fid, b)) == Some(e.next));
        }
    }
}

/// The transitions of item `Consume(id, ...)` with `eps`: for each
/// Unit `b`'s transition in table state `d`'s row, now and before an
/// item's ranges were added: where `c` (the target of the first range
/// that holds `b`) is one, the transition goes to its table state with
/// `eps`, and was that or none before; else it is unchanged.
spec fn range_facts(now: Builder, pre: Builder, c: Option<usize>, d: int, eps: Eps, n: nat, b: u8) -> bool {
    match c {
        Some(x) => {
            &&& x < n
            &&& now.entry(d, b) == (Draft { next: now.dfa_of@[x as int], eps, match_wins: pre.matched })
            &&& now.dfa_of@[x as int] != DEAD
            &&& (pre.entry(d, b).next != DEAD ==> pre.entry(d, b) == now.entry(d, b))
        },
        None => now.entry(d, b) == pre.entry(d, b),
    }
}

/// The transitions of item `Consume(id, ...)` with `eps`: for each
/// range of NFA state `id` in order, the units it holds go to its
/// target, or `None` where that conflicts with the row (not one-pass).
fn consume(bld: &mut Builder, nodes: &[Node], dfa_id: u32, id: usize, eps: Eps, Ghost(gn): Ghost<nat>) -> (r: Option<()>)
    requires
        old(bld).inv(gn),
        nodes_wf(nodes@),
        gn == nodes@.len(),
        classes_fit(nodes@, old(bld).classes),
        id < nodes@.len(),
        nodes@[id as int] is Ranges,
        (dfa_id as int) < old(bld).accept@.len(),
    ensures
        final(bld).inv(gn),
        r is Some ==> final(bld).stack@ == old(bld).stack@,
        r is Some ==> final(bld).seen@ == old(bld).seen@,
        r is Some ==> final(bld).generation == old(bld).generation,
        r is Some ==> final(bld).matched == old(bld).matched,
        r is Some ==> final(bld).classes == old(bld).classes,
        r is Some ==> final(bld).stride == old(bld).stride,
        r is Some ==> grows_but(*old(bld), *final(bld), gn, dfa_id as int),
        r is Some ==> forall|s: int| 0 <= s < old(bld).accept@.len() ==> #[trigger] final(bld).accept@[s] == old(bld).accept@[s],
        r is Some ==> forall|b: u8|
            #[trigger] range_facts(*final(bld), *old(bld), super::onepass_walk::covers(nodes@, id as int, b), dfa_id as int, eps, gn, b),
{
    let ghost pre = *bld;
    let list = match &nodes[id] {
        Node::Ranges(list) => list,
        _ => return None,
    };
    proof {
        assert(node_wf(nodes@[id as int], gn));
        assert forall|b: u8| #[trigger] range_facts(pre, pre, cover_to(list@, b, 0, 0), dfa_id as int, eps, gn, b) by {}
    }
    let mut j: usize = 0;
    while j < list.len()
        invariant
            bld.inv(gn),
            j <= list@.len(),
            nodes@[id as int] == Node::Ranges(*list),
            forall|m: int| 0 <= m < list@.len() ==> (#[trigger] list@[m]).2 < gn,
            classes_fit(nodes@, pre.classes),
            id < nodes@.len(),
            gn == nodes@.len(),
            (dfa_id as int) < pre.accept@.len(),
            bld.stack@ == pre.stack@,
            bld.seen@ == pre.seen@,
            bld.generation == pre.generation,
            bld.matched == pre.matched,
            bld.classes == pre.classes,
            bld.stride == pre.stride,
            pre.trans@.len() == pre.accept@.len() * pre.stride,
            0 < pre.stride,
            forall|s: int| 0 <= s < pre.accept@.len() ==> #[trigger] bld.accept@[s] == pre.accept@[s],
            grows_but(pre, *bld, gn, dfa_id as int),
            forall|b: u8| #[trigger] range_facts(*bld, pre, cover_to(list@, b, j as int, 0), dfa_id as int, eps, gn, b),
        decreases list@.len() - j,
    {
        let (lo, hi, next) = list[j];
        proof {
            assert forall|x: u8, y: u8| #![trigger in_range((lo, hi, next), x), in_range((lo, hi, next), y)] bld.classes[x as int] == bld.classes[y as int] implies
                (in_range((lo, hi, next), x) == in_range((lo, hi, next), y)) by {
                assert(node_fits(nodes@[id as int], x, y));
                assert(list@[j as int] == (lo, hi, next));
            }
        }
        let ghost mid = *bld;
        bld.transition(dfa_id, lo, hi, next, eps, Ghost(gn))?;
        proof {
            lemma_grows_but_trans(pre, mid, *bld, gn, dfa_id as int);
            assert forall|b: u8| #[trigger] range_facts(*bld, pre, cover_to(list@, b, j + 1, 0), dfa_id as int, eps, gn, b) by {
                lemma_cover_to_step(list@, b, j as int, 0);
                assert(tfact(*bld, mid, (lo, hi, next), dfa_id as int, Draft { next: bld.dfa_of@[next as int], eps, match_wins: mid.matched }, b, 256));
                assert(list@[j as int] == (lo, hi, next));
                assert(range_facts(mid, pre, cover_to(list@, b, j as int, 0), dfa_id as int, eps, gn, b));
                assert(bld.entry(dfa_id as int, b) == bld.entry(dfa_id as int, b));
                if let Some(x) = cover_to(list@, b, j as int, 0) {
                    assert(bld.dfa_of@[x as int] == mid.dfa_of@[x as int]);
                }
            }
        }
        j += 1;
    }
    proof {
        assert forall|b: u8| #[trigger] range_facts(*bld, pre, super::onepass_walk::covers(nodes@, id as int, b), dfa_id as int, eps, gn, b) by {
            lemma_cover_to_all(list@, b, 0);
            assert(range_facts(*bld, pre, cover_to(list@, b, list@.len() as int, 0), dfa_id as int, eps, gn, b));
        }
    }
    Some(())
}

/// Table state `dfa_id`'s row and match from the closure of NFA state
/// `nfa_id`, in priority order (each NFA state's, on a stack), or `None`
/// where it is not one-pass: a second path to a state, a second match, a
/// look the matcher does not know, a slot past 32, or a conflicting
/// transition. Where the state was [`fresh`], it is then [`compiled`].
fn close(bld: &mut Builder, nodes: &[Node], nfa_id: usize, dfa_id: u32, Ghost(gn): Ghost<nat>) -> (r: Option<()>)
    requires
        old(bld).inv(gn),
        nodes_wf(nodes@),
        gn == nodes@.len(),
        nodes@.len() <= 64 * MAX_STATES,
        classes_fit(nodes@, old(bld).classes),
        nfa_id < nodes@.len(),
        (dfa_id as int) < old(bld).accept@.len(),
    ensures
        final(bld).inv(gn),
        r is Some ==> final(bld).classes == old(bld).classes,
        r is Some ==> final(bld).stride == old(bld).stride,
        r is Some ==> grows_but(*old(bld), *final(bld), gn, dfa_id as int),
        r is Some && fresh(*old(bld), dfa_id as int) ==> compiled(*final(bld), nodes@, dfa_id as int, nfa_id as int),
{
    let n = nodes.len();
    let ghost pre = *bld;
    let ghost d = dfa_id as int;
    bld.matched = false;
    bld.generation = bld.generation.checked_add(1)?;
    bld.stack.clear();
    let ghost mut sset: Set<int> = Set::empty();
    let ghost mut done: Seq<super::onepass_walk::Item> = seq![];
    let ghost mut gs: Seq<(usize, u32, u8, usize)> = seq![];
    proof {
        assert forall|i: int| 0 <= i < n implies (bld.seen@[i] == bld.generation) == sset.contains(i) by {
            assert(bld.seen@[i] <= pre.generation);
        }
        if fresh(pre, d) {
            assert forall|b: u8| draft_row_ok(nodes@, bld.dfa_of@, done, #[trigger] bld.entry(d, b), b) by {
                lemma_row(d, bld.classes[b as int] as int, bld.stride as int, bld.accept@.len() as int);
                assert(super::onepass_walk::first_consumer(nodes@, done, b, 0) == None::<int>);
            }
        }
    }
    let ghost at_push = *bld;
    bld.push(nfa_id, Eps { slots: 0, looks: 0 }, Ghost(gn))?;
    proof {
        sset = sset.insert(nfa_id as int);
        gs = gs.push((nfa_id, 0u32, 0u8, n));
        assert(gs.drop_last() =~= Seq::<(usize, u32, u8, usize)>::empty());
        assert(super::onepass_walk::stack_items(nodes@, gs.drop_last()) == Some(Seq::<super::onepass_walk::Item>::empty()));
        let a = super::onepass_walk::items(nodes@, nfa_id as int, 0, 0, n as nat);
        if let Some(x) = a {
            assert(x + Seq::<super::onepass_walk::Item>::empty() =~= x);
            assert(Seq::<super::onepass_walk::Item>::empty() + x =~= x);
        }
        assert forall|i: int| 0 <= i < n implies (bld.seen@[i] == bld.generation) == sset.contains(i) by {
            if i != nfa_id as int {
                assert(bld.seen@[i] == at_push.seen@[i]);
            }
        }
        assert(sset.len() == 1) by {
            assert(Set::<int>::empty().insert(nfa_id as int).len() == 1);
        }
    }
    let mut steps: usize = 0;
    while steps <= n
        invariant
            bld.inv(gn),
            nodes_wf(nodes@),
            n == nodes@.len(),
            gn == n as nat,
            classes_fit(nodes@, bld.classes),
            nfa_id < n,
            d == dfa_id as int,
            0 <= d < pre.accept@.len(),
            bld.classes == pre.classes,
            bld.stride == pre.stride,
            pre.trans@.len() == pre.accept@.len() * pre.stride,
            0 < pre.stride,
            n <= 64 * MAX_STATES,
            grows_but(pre, *bld, gn, d),
            super::onepass_walk::items(nodes@, nfa_id as int, 0, 0, n as nat) == super::onepass_walk::then(done, super::onepass_walk::stack_items(nodes@, gs)),
            gs.len() == bld.stack@.len(),
            forall|k: int| 0 <= k < gs.len() ==> {
                &&& (#[trigger] gs[k]).0 == bld.stack@[k].0
                &&& gs[k].1 == bld.stack@[k].1.slots
                &&& gs[k].2 == bld.stack@[k].1.looks
                &&& gs[k].3 as int + sset.len() >= n + 1
            },
            sset.finite(),
            sset.subset_of(vstd::set_lib::set_int_range(0, n as int)),
            forall|i: int| 0 <= i < n ==> (#[trigger] bld.seen@[i] == bld.generation) == sset.contains(i),
            bld.matched == (exists|a: int| 0 <= a < done.len() && super::onepass_walk::is_accept(done, a)),
            fresh(pre, d) ==> forall|b: u8| draft_row_ok(nodes@, bld.dfa_of@, done, #[trigger] bld.entry(d, b), b),
            fresh(pre, d) ==> draft_accept_ok(bld.accept@[d], done, bld.matched),
        decreases n + 1 - steps,
    {
        let ghost before = gs;
        let ghost prepop = *bld;
        let (id, eps) = match bld.stack.pop() {
            Some(e) => e,
            None => {
                proof {
                    lemma_rows_kept(nodes@, prepop, *bld, done, d, fresh(pre, d));
                    lemma_grows_but_same(pre, prepop, *bld, gn, d);
                }
                break;
            },
        };
        let ghost fuel: usize = before.last().3;
        proof {
            gs = before.drop_last();
            lemma_rows_kept(nodes@, prepop, *bld, done, d, fresh(pre, d));
            lemma_grows_but_same(pre, prepop, *bld, gn, d);
            assert(before.last().0 == id);
            vstd::set_lib::lemma_int_range(0, n as int);
            vstd::set_lib::lemma_len_subset(sset, vstd::set_lib::set_int_range(0, n as int));
            assert(fuel >= 1);
            assert forall|k: int| 0 <= k < gs.len() implies {
                &&& (#[trigger] gs[k]).0 == bld.stack@[k].0
                &&& gs[k].1 == bld.stack@[k].1.slots
                &&& gs[k].2 == bld.stack@[k].1.looks
                &&& gs[k].3 as int + sset.len() >= n + 1
            } by {
                assert(gs[k] == before[k]);
            }
            assert(node_wf(nodes@[id as int], gn));
        }
        let ghost rest = super::onepass_walk::stack_items(nodes@, gs);
        let ghost row0 = *bld;
        match &nodes[id] {
            Node::Ranges(_) => {
                consume(bld, nodes, dfa_id, id, eps, Ghost(gn))?;
                proof {
                    let it = super::onepass_walk::Item::Consume(id as int, eps.slots, eps.looks);
                    lemma_grows_but_trans(pre, row0, *bld, gn, d);
                    if fresh(pre, d) {
                        assert forall|b: u8| draft_row_ok(nodes@, bld.dfa_of@, done.push(it), #[trigger] bld.entry(d, b), b) by {
                            assert(draft_row_ok(nodes@, row0.dfa_of@, done, row0.entry(d, b), b));
                            assert(bld.entry(d, b) == bld.entry(d, b));
                            assert(range_facts(*bld, row0, super::onepass_walk::covers(nodes@, id as int, b), d, eps, gn, b));
                            lemma_row_consume(nodes@, row0.dfa_of@, bld.dfa_of@, done, id as int, eps, bld.matched, row0.entry(d, b), bld.entry(d, b), b);
                        }
                        assert(bld.accept@[d] == row0.accept@[d]);
                        lemma_accept_consume(row0.accept@[d], done, it, bld.matched);
                    }
                    lemma_matched_push(done, it, bld.matched);
                    if let Some(r) = rest {
                        assert(done + (seq![it] + r) =~= done.push(it) + r);
                    }
                    done = done.push(it);
                }
            },
            Node::Look(repr, next) => {
                let bit = look_bit(*repr)?;
                let ghost at = *bld;
                bld.push(*next, Eps { slots: eps.slots, looks: eps.looks | bit }, Ghost(gn))?;
                proof {
                    lemma_push_frame(nodes@, at, *bld, gs, sset, *next, eps.slots, eps.looks | bit, (fuel - 1) as usize, n as int);
                    gs = gs.push((*next, eps.slots, eps.looks | bit, (fuel - 1) as usize));
                    sset = sset.insert(*next as int);
                    assert(gs.drop_last() == before.drop_last());
                    lemma_rows_kept(nodes@, at, *bld, done, d, fresh(pre, d));
                    lemma_grows_but_same(pre, row0, *bld, gn, d);
                }
            },
            Node::Capture(slot, next) => {
                let e = if *slot < 2 {
                    eps
                } else if *slot - 2 < 32 {
                    Eps { slots: eps.slots | (1u32 << ((*slot - 2) as u32)), looks: eps.looks }
                } else {
                    return None;
                };
                let ghost at = *bld;
                bld.push(*next, e, Ghost(gn))?;
                proof {
                    lemma_push_frame(nodes@, at, *bld, gs, sset, *next, e.slots, e.looks, (fuel - 1) as usize, n as int);
                    gs = gs.push((*next, e.slots, e.looks, (fuel - 1) as usize));
                    sset = sset.insert(*next as int);
                    assert(gs.drop_last() == before.drop_last());
                    lemma_rows_kept(nodes@, at, *bld, done, d, fresh(pre, d));
                    lemma_grows_but_same(pre, row0, *bld, gn, d);
                }
            },
            Node::Union(alts) => {
                let ghost base = gs;
                let ghost s0 = sset.len();
                let mut j = alts.len();
                proof {
                    if let Some(r) = rest {
                        assert(Seq::<super::onepass_walk::Item>::empty() + r =~= r);
                    }
                }
                while j > 0
                    invariant
                        bld.inv(gn),
                        j <= alts@.len(),
                        forall|m: int| 0 <= m < alts@.len() ==> (#[trigger] alts@[m]) < n,
                        nodes@[id as int] == Node::Union(*alts),
                        n == nodes@.len(),
                        gn == n as nat,
                        fuel >= 1,
                        fuel as int + s0 >= n + 1,
                        sset.len() >= s0,
                        super::onepass_walk::stack_items(nodes@, base) == rest,
                        super::onepass_walk::stack_items(nodes@, gs) == match super::onepass_walk::items_alts(nodes@, alts@, j as int, eps.slots, eps.looks, fuel as nat) {
                            Some(a) => super::onepass_walk::then(a, rest),
                            None => None,
                        },
                        gs.len() == bld.stack@.len(),
                        forall|k: int| 0 <= k < gs.len() ==> {
                            &&& (#[trigger] gs[k]).0 == bld.stack@[k].0
                            &&& gs[k].1 == bld.stack@[k].1.slots
                            &&& gs[k].2 == bld.stack@[k].1.looks
                            &&& gs[k].3 as int + sset.len() >= n + 1
                        },
                        sset.finite(),
                        sset.subset_of(vstd::set_lib::set_int_range(0, n as int)),
                        forall|i: int| 0 <= i < n ==> (#[trigger] bld.seen@[i] == bld.generation) == sset.contains(i),
                        bld.trans@ == row0.trans@,
                        bld.accept@ == row0.accept@,
                        bld.dfa_of@ == row0.dfa_of@,
                        bld.uncompiled@ == row0.uncompiled@,
                        bld.matched == row0.matched,
                        bld.classes == row0.classes,
                        bld.stride == row0.stride,
                        bld.generation == row0.generation,
                    decreases j,
                {
                    let ghost old_gs = gs;
                    j -= 1;
                    let ghost at = *bld;
                    bld.push(alts[j], eps, Ghost(gn))?;
                    proof {
                        lemma_push_frame(nodes@, at, *bld, gs, sset, alts@[j as int], eps.slots, eps.looks, (fuel - 1) as usize, n as int);
                        gs = gs.push((alts@[j as int], eps.slots, eps.looks, (fuel - 1) as usize));
                        sset = sset.insert(alts@[j as int] as int);
                        assert(gs.drop_last() == old_gs);
                        let x = super::onepass_walk::items(nodes@, alts@[j as int] as int, eps.slots, eps.looks, (fuel - 1) as nat);
                        let z = super::onepass_walk::items_alts(nodes@, alts@, j + 1, eps.slots, eps.looks, fuel as nat);
                        if let (Some(xx), Some(zz), Some(rr)) = (x, z, rest) {
                            assert(xx + (zz + rr) =~= (xx + zz) + rr);
                        }
                    }
                }
                proof {
                    lemma_rows_kept(nodes@, row0, *bld, done, d, fresh(pre, d));
                    lemma_grows_but_same(pre, row0, *bld, gn, d);
                }
            },
            Node::Fail => {
                proof {
                    if let Some(r) = rest {
                        assert(seq![] + r =~= r);
                    }
                }
            },
            Node::Match => {
                if bld.matched {
                    return None;
                }
                bld.matched = true;
                bld.accept.set(dfa_id as usize, Some(Accept { slots: eps.slots, looks: eps.looks }));
                proof {
                    lemma_grows_but_same(pre, row0, *bld, gn, d);
                    let it = super::onepass_walk::Item::Accept(eps.slots, eps.looks);
                    if fresh(pre, d) {
                        assert forall|b: u8| draft_row_ok(nodes@, bld.dfa_of@, done.push(it), #[trigger] bld.entry(d, b), b) by {
                            assert(draft_row_ok(nodes@, row0.dfa_of@, done, row0.entry(d, b), b));
                            assert(bld.entry(d, b) == row0.entry(d, b));
                            lemma_row_other(nodes@, row0.dfa_of@, bld.dfa_of@, done, it, bld.entry(d, b), b);
                        }
                        lemma_accept_match(row0.accept@[d], done, eps.slots, eps.looks);
                    }
                    lemma_matched_push(done, it, true);
                    if let Some(r) = rest {
                        assert(done + (seq![it] + r) =~= done.push(it) + r);
                    }
                    done = done.push(it);
                }
            },
        }
        steps += 1;
    }
    if !bld.stack.is_empty() {
        return None;
    }
    proof {
        assert(gs.len() == 0);
        assert(gs =~= Seq::<(usize, u32, u8, usize)>::empty());
        assert(done + seq![] =~= done);
        assert(closure_of(nodes@, nfa_id as int) == done);
        if fresh(pre, d) {
            assert(draft_accept_ok(bld.accept@[d], done, bld.matched));
        }
    }
    Some(())
}

/// A frame pushed for NFA state `next` keeps the frames' fuel bound and
/// the closure's seen set.
proof fn lemma_push_frame(
    nodes: Seq<Node>,
    at: Builder,
    now: Builder,
    gs: Seq<(usize, u32, u8, usize)>,
    sset: Set<int>,
    next: usize,
    slots: u32,
    looks: u8,
    fuel: usize,
    n: int,
)
    requires
        0 <= next < n,
        n == at.seen@.len(),
        at.seen@[next as int] != at.generation,
        now.seen@ == at.seen@.update(next as int, at.generation),
        now.generation == at.generation,
        now.stack@ == at.stack@.push((next, Eps { slots, looks })),
        gs.len() == at.stack@.len(),
        sset.finite(),
        sset.subset_of(vstd::set_lib::set_int_range(0, n)),
        forall|i: int| 0 <= i < n ==> (#[trigger] at.seen@[i] == at.generation) == sset.contains(i),
        forall|k: int| 0 <= k < gs.len() ==> {
            &&& (#[trigger] gs[k]).0 == at.stack@[k].0
            &&& gs[k].1 == at.stack@[k].1.slots
            &&& gs[k].2 == at.stack@[k].1.looks
            &&& gs[k].3 as int + sset.len() >= n + 1
        },
        fuel as int + sset.len() + 1 >= n + 1,
    ensures
        ({
            let gs2 = gs.push((next, slots, looks, fuel));
            let s2 = sset.insert(next as int);
            &&& s2.finite()
            &&& s2.len() == sset.len() + 1
            &&& s2.subset_of(vstd::set_lib::set_int_range(0, n))
            &&& gs2.len() == now.stack@.len()
            &&& forall|i: int| 0 <= i < n ==> (#[trigger] now.seen@[i] == now.generation) == s2.contains(i)
            &&& forall|k: int| 0 <= k < gs2.len() ==> {
                &&& (#[trigger] gs2[k]).0 == now.stack@[k].0
                &&& gs2[k].1 == now.stack@[k].1.slots
                &&& gs2[k].2 == now.stack@[k].1.looks
                &&& gs2[k].3 as int + s2.len() >= n + 1
            }
        }),
{
    let gs2 = gs.push((next, slots, looks, fuel));
    let s2 = sset.insert(next as int);
    assert(!sset.contains(next as int));
    assert forall|k: int| 0 <= k < gs2.len() implies {
        &&& (#[trigger] gs2[k]).0 == now.stack@[k].0
        &&& gs2[k].1 == now.stack@[k].1.slots
        &&& gs2[k].2 == now.stack@[k].1.looks
        &&& gs2[k].3 as int + s2.len() >= n + 1
    } by {
        if k < gs.len() {
            assert(gs2[k] == gs[k]);
            assert(now.stack@[k] == at.stack@[k]);
        }
    }
    assert forall|i: int| 0 <= i < n implies (#[trigger] now.seen@[i] == now.generation) == s2.contains(i) by {
        if i != next as int {
            assert(now.seen@[i] == at.seen@[i]);
        }
    }
}

/// A push keeps the row and the match.
proof fn lemma_rows_kept(nodes: Seq<Node>, a: Builder, b: Builder, done: Seq<super::onepass_walk::Item>, d: int, f: bool)
    requires
        b.trans@ == a.trans@,
        b.accept@ == a.accept@,
        b.dfa_of@ == a.dfa_of@,
        b.classes == a.classes,
        b.stride == a.stride,
        b.matched == a.matched,
        f ==> forall|x: u8| draft_row_ok(nodes, a.dfa_of@, done, #[trigger] a.entry(d, x), x),
        f ==> draft_accept_ok(a.accept@[d], done, a.matched),
    ensures
        f ==> forall|x: u8| draft_row_ok(nodes, b.dfa_of@, done, #[trigger] b.entry(d, x), x),
        f ==> draft_accept_ok(b.accept@[d], done, b.matched),
{
    assert forall|x: u8| f implies draft_row_ok(nodes, b.dfa_of@, done, #[trigger] b.entry(d, x), x) by {
        assert(b.entry(d, x) == a.entry(d, x));
    }
}

/// Item `a` of a list with one more item is the list's, or the new one.
proof fn lemma_push_accept(done: Seq<super::onepass_walk::Item>, it: super::onepass_walk::Item)
    ensures
        forall|a: int| 0 <= a < done.len() ==> #[trigger] super::onepass_walk::is_accept(done.push(it), a) == super::onepass_walk::is_accept(done, a),
        super::onepass_walk::is_accept(done.push(it), done.len() as int) == it is Accept,
{
    assert forall|a: int| 0 <= a < done.len() implies #[trigger] super::onepass_walk::is_accept(done.push(it), a) == super::onepass_walk::is_accept(done, a) by {
        assert(done.push(it)[a] == done[a]);
    }
    assert(done.push(it)[done.len() as int] == it);
}

/// `matched` with one more item: a match exactly when the item is one.
proof fn lemma_matched_push(done: Seq<super::onepass_walk::Item>, it: super::onepass_walk::Item, matched: bool)
    requires
        matched == ((exists|a: int| 0 <= a < done.len() && super::onepass_walk::is_accept(done, a)) || it is Accept),
    ensures
        matched == (exists|a: int| 0 <= a < done.push(it).len() && super::onepass_walk::is_accept(done.push(it), a)),
{
    let l2 = done.push(it);
    lemma_push_accept(done, it);
    if exists|a: int| 0 <= a < done.len() && super::onepass_walk::is_accept(done, a) {
        let a = choose|a: int| 0 <= a < done.len() && super::onepass_walk::is_accept(done, a);
        assert(super::onepass_walk::is_accept(l2, a));
    }
    if it is Accept {
        assert(super::onepass_walk::is_accept(l2, done.len() as int));
    }
    if exists|a: int| 0 <= a < l2.len() && super::onepass_walk::is_accept(l2, a) {
        let a = choose|a: int| 0 <= a < l2.len() && super::onepass_walk::is_accept(l2, a);
        if a < done.len() {
            assert(super::onepass_walk::is_accept(done, a));
        }
    }
}

/// The match stays the closure's with a consuming item more.
proof fn lemma_accept_consume(acc: Option<Accept>, done: Seq<super::onepass_walk::Item>, it: super::onepass_walk::Item, matched: bool)
    requires
        draft_accept_ok(acc, done, matched),
        it is Consume,
    ensures
        draft_accept_ok(acc, done.push(it), matched),
{
    let l2 = done.push(it);
    lemma_push_accept(done, it);
    lemma_matched_push(done, it, matched);
    if let Some(x) = acc {
        let a = choose|a: int| 0 <= a < done.len() && #[trigger] done[a] == super::onepass_walk::Item::Accept(x.slots, x.looks);
        assert(l2[a] == done[a]);
    } else {
        assert forall|a: int| 0 <= a < l2.len() implies !super::onepass_walk::is_accept(l2, a) by {
            if a < done.len() {
                assert(!super::onepass_walk::is_accept(done, a));
            }
        }
    }
    assert forall|a: int, c: int| 0 <= a < c < l2.len() && super::onepass_walk::is_accept(l2, a) implies !super::onepass_walk::is_accept(l2, c) by {
        if c < done.len() {
            assert(super::onepass_walk::is_accept(done, a));
        }
    }
}

/// The closure's first match is the state's.
proof fn lemma_accept_match(acc: Option<Accept>, done: Seq<super::onepass_walk::Item>, slots: u32, looks: u8)
    requires
        draft_accept_ok(acc, done, false),
    ensures
        draft_accept_ok(Some(Accept { slots, looks }), done.push(super::onepass_walk::Item::Accept(slots, looks)), true),
{
    let it = super::onepass_walk::Item::Accept(slots, looks);
    let l2 = done.push(it);
    lemma_push_accept(done, it);
    lemma_matched_push(done, it, true);
    assert(l2[done.len() as int] == it);
    assert forall|a: int| 0 <= a < done.len() implies !super::onepass_walk::is_accept(done, a) by {}
    assert forall|a: int, c: int| 0 <= a < c < l2.len() && super::onepass_walk::is_accept(l2, a) implies !super::onepass_walk::is_accept(l2, c) by {
        assert(a < done.len());
        assert(!super::onepass_walk::is_accept(done, a));
    }
}

/// NFA state `t`'s table state is queued with an empty row, or compiled
/// and not queued.
spec fn placed(bld: Builder, nodes: Seq<Node>, t: int) -> bool {
    let s = bld.dfa_of@[t] as int;
    ||| (bld.uncompiled@.contains(t as usize) && fresh(bld, s))
    ||| (!bld.uncompiled@.contains(t as usize) && compiled(bld, nodes, s, t))
}

/// Table state `s` stands for some NFA state.
spec fn has_owner(bld: Builder, n: nat, s: int) -> bool {
    exists|t: int| 0 <= t < n && #[trigger] bld.dfa_of@[t] == s
}

/// The worklist's invariant: every NFA state with a table state is
/// [`placed`] (but those whose table state is `d`), every table state but
/// the dead one stands for an NFA state, the queue holds NFA states with
/// table states, each once, and the dead state has no match.
spec fn worklist(bld: Builder, nodes: Seq<Node>, n: nat, d: int) -> bool {
    &&& forall|t: int| 0 <= t < n && bld.dfa_of@[t] != DEAD && bld.dfa_of@[t] as int != d ==> #[trigger] placed(bld, nodes, t)
    &&& forall|s: int| 0 < s < bld.accept@.len() ==> #[trigger] has_owner(bld, n, s)
    &&& forall|k: int| 0 <= k < bld.uncompiled@.len() ==> bld.dfa_of@[#[trigger] bld.uncompiled@[k] as int] != DEAD
    &&& forall|k: int, m: int| 0 <= k < m < bld.uncompiled@.len() ==> #[trigger] bld.uncompiled@[k] != #[trigger] bld.uncompiled@[m]
    &&& bld.accept@[DEAD as int] is None
}

/// A row and a match outside the rows a step writes are kept.
proof fn lemma_compiled_kept(a: Builder, b: Builder, nodes: Seq<Node>, n: nat, d: int, s: int, t: int)
    requires
        a.inv(n),
        grows_but(a, b, n, d),
        b.classes == a.classes,
        b.stride == a.stride,
        b.dfa_of@.len() == a.dfa_of@.len(),
        d < a.accept@.len(),
        0 <= s < a.accept@.len(),
        s != d,
    ensures
        compiled(a, nodes, s, t) ==> compiled(b, nodes, s, t),
        fresh(a, s) ==> fresh(b, s),
{
    assert forall|c: int| 0 <= c < a.stride implies #[trigger] b.trans@[s * a.stride + c] == a.trans@[s * a.stride + c] by {
        lemma_row(s, c, a.stride as int, a.accept@.len() as int);
        if s < d {
            assert(s * a.stride + c < d * a.stride) by (nonlinear_arith)
                requires
                    s < d,
                    0 <= c < a.stride,
            ;
        } else {
            assert(s * a.stride + c >= d * a.stride + a.stride) by (nonlinear_arith)
                requires
                    s > d,
                    0 <= c,
                    0 < a.stride,
            ;
        }
    }
    assert(b.accept@[s] == a.accept@[s]);
    if compiled(a, nodes, s, t) {
        assert forall|u: u8| super::onepass_walk::items(nodes, t, 0, 0, nodes.len()) is Some implies draft_row_ok(
            nodes,
            b.dfa_of@,
            closure_of(nodes, t),
            #[trigger] b.entry(s, u),
            u,
        ) by {
            assert(b.entry(s, u) == a.entry(s, u));
            assert(draft_row_ok(nodes, a.dfa_of@, closure_of(nodes, t), a.entry(s, u), u));
            lemma_row_dfa(nodes, a.dfa_of@, b.dfa_of@, closure_of(nodes, t), a.entry(s, u), u);
        }
    }
}

/// A builder step from `a` to `b` that compiled table state `d` (when
/// `d >= 0`, the table state of the unqueued NFA state `t0`) keeps the
/// worklist invariant.
proof fn lemma_worklist_step(a: Builder, b: Builder, nodes: Seq<Node>, n: nat, d: int, t0: int)
    requires
        n <= usize::MAX,
        a.inv(n),
        b.inv(n),
        worklist(a, nodes, n, d),
        grows_but(a, b, n, d),
        b.classes == a.classes,
        b.stride == a.stride,
        a.accept@.len() > 0,
        d < a.accept@.len(),
        d != DEAD as int,
        d >= 0 ==> {
            &&& 0 <= t0 < n
            &&& a.dfa_of@[t0] as int == d
            &&& !a.uncompiled@.contains(t0 as usize)
            &&& compiled(b, nodes, d, t0)
        },
    ensures
        worklist(b, nodes, n, -1),
{
    assert forall|k: int| 0 <= k < a.uncompiled@.len() implies b.uncompiled@[k] == #[trigger] a.uncompiled@[k] by {}
    assert forall|t: int| 0 <= t < n && b.dfa_of@[t] != DEAD implies #[trigger] placed(b, nodes, t) by {
        let s = b.dfa_of@[t] as int;
        if a.dfa_of@[t] == DEAD {
            // Queued in this step, with a new, empty state.
            let k = choose|k: int| a.uncompiled@.len() <= k < b.uncompiled@.len() && #[trigger] b.uncompiled@[k] == t;
            assert(b.uncompiled@.contains(t as usize));
            assert(s >= a.accept@.len());
            assert(s < b.accept@.len());
            assert forall|c: int| 0 <= c < b.stride implies (#[trigger] b.trans@[s * b.stride + c]).next == DEAD by {
                assert(s * b.stride + c >= a.trans@.len()) by (nonlinear_arith)
                    requires
                        s >= a.accept@.len(),
                        a.trans@.len() == a.accept@.len() * b.stride,
                        0 <= c,
                ;
                lemma_row(s, c, b.stride as int, b.accept@.len() as int);
            }
        } else {
            assert(b.dfa_of@[t] == a.dfa_of@[t]);
            let ina = a.uncompiled@.contains(t as usize);
            // Not queued in this step: its table state was set before.
            assert(ina == b.uncompiled@.contains(t as usize)) by {
                if ina {
                    let k = choose|k: int| 0 <= k < a.uncompiled@.len() && a.uncompiled@[k] == t as usize;
                    assert(b.uncompiled@[k] == t as usize);
                    assert(b.uncompiled@.contains(t as usize));
                }
                if b.uncompiled@.contains(t as usize) {
                    let k = choose|k: int| 0 <= k < b.uncompiled@.len() && b.uncompiled@[k] == t as usize;
                    if k >= a.uncompiled@.len() {
                        assert(new_queued(a, b, n, b.uncompiled@[k]));
                        assert(b.uncompiled@[k] as int == t);
                        assert(false);
                    } else {
                        assert(a.uncompiled@[k] == t as usize);
                        assert(a.uncompiled@.contains(t as usize));
                    }
                }
            }
            if s == d {
                assert(t == t0);
            } else {
                assert(placed(a, nodes, t));
                lemma_compiled_kept(a, b, nodes, n, d, s, t);
            }
        }
    }
    assert forall|s: int| 0 < s < b.accept@.len() implies #[trigger] has_owner(b, n, s) by {
        if s < a.accept@.len() {
            assert(has_owner(a, n, s));
            let t = choose|t: int| 0 <= t < n && #[trigger] a.dfa_of@[t] == s;
            assert(b.dfa_of@[t] == a.dfa_of@[t]);
        } else {
            assert(owned(a, b, n, s));
            let t = choose|t: int| 0 <= t < n && a.dfa_of@[t] == DEAD && #[trigger] b.dfa_of@[t] == s;
        }
    }
    assert forall|k: int| 0 <= k < b.uncompiled@.len() implies b.dfa_of@[#[trigger] b.uncompiled@[k] as int] != DEAD by {
        if k < a.uncompiled@.len() {
            assert(a.dfa_of@[a.uncompiled@[k] as int] != DEAD);
        } else {
            assert(new_queued(a, b, n, b.uncompiled@[k]));
        }
    }
    assert forall|k: int, m: int| 0 <= k < m < b.uncompiled@.len() implies #[trigger] b.uncompiled@[k] != #[trigger] b.uncompiled@[m] by {
        if m < a.uncompiled@.len() {
            assert(a.uncompiled@[k] != a.uncompiled@[m]);
        } else if k < a.uncompiled@.len() {
            assert(a.dfa_of@[a.uncompiled@[k] as int] != DEAD);
            assert(new_queued(a, b, n, b.uncompiled@[m]));
        }
    }
    assert(b.accept@[DEAD as int] == a.accept@[DEAD as int]);
}

/// Two builder states with the same rows, matches and table states have
/// the same compiled and empty states.
proof fn lemma_same_rows(a: Builder, b: Builder, nodes: Seq<Node>, s: int, t: int)
    requires
        b.trans@ == a.trans@,
        b.accept@ == a.accept@,
        b.dfa_of@ == a.dfa_of@,
        b.classes == a.classes,
        b.stride == a.stride,
    ensures
        compiled(a, nodes, s, t) == compiled(b, nodes, s, t),
        fresh(a, s) == fresh(b, s),
{
    assert forall|u: u8| #[trigger] b.entry(s, u) == a.entry(s, u) by {}
    if compiled(a, nodes, s, t) {
        assert forall|u: u8| draft_row_ok(nodes, b.dfa_of@, closure_of(nodes, t), #[trigger] b.entry(s, u), u) by {
            assert(draft_row_ok(nodes, a.dfa_of@, closure_of(nodes, t), a.entry(s, u), u));
        }
    }
    if compiled(b, nodes, s, t) {
        assert forall|u: u8| draft_row_ok(nodes, a.dfa_of@, closure_of(nodes, t), #[trigger] a.entry(s, u), u) by {
            assert(draft_row_ok(nodes, b.dfa_of@, closure_of(nodes, t), b.entry(s, u), u));
        }
    }
}

/// Popping the queue's last NFA state `t0` leaves its table state `d`
/// queued for nothing but empty, and every other NFA state placed.
proof fn lemma_worklist_pop(w: Builder, a: Builder, nodes: Seq<Node>, n: nat, t0: usize)
    requires
        n <= usize::MAX,
        w.inv(n),
        worklist(w, nodes, n, -1),
        w.uncompiled@.len() > 0,
        t0 == w.uncompiled@.last(),
        a.uncompiled@ == w.uncompiled@.drop_last(),
        a.trans@ == w.trans@,
        a.accept@ == w.accept@,
        a.dfa_of@ == w.dfa_of@,
        a.classes == w.classes,
        a.stride == w.stride,
    ensures
        worklist(a, nodes, n, a.dfa_of@[t0 as int] as int),
        !a.uncompiled@.contains(t0),
        fresh(a, a.dfa_of@[t0 as int] as int),
        a.dfa_of@[t0 as int] != DEAD,
{
    let last = w.uncompiled@.len() - 1;
    assert(w.uncompiled@[last] == t0);
    assert(w.dfa_of@[t0 as int] != DEAD);
    assert(t0 < n);
    let d = w.dfa_of@[t0 as int] as int;
    assert(placed(w, nodes, t0 as int));
    lemma_same_rows(w, a, nodes, d, t0 as int);
    assert(w.uncompiled@.contains(t0));
    assert(!a.uncompiled@.contains(t0)) by {
        if a.uncompiled@.contains(t0) {
            let k = choose|k: int| 0 <= k < a.uncompiled@.len() && a.uncompiled@[k] == t0;
            assert(w.uncompiled@[k] == t0);
            assert(w.uncompiled@[k] != w.uncompiled@[last]);
        }
    }
    assert forall|t: int| 0 <= t < n && a.dfa_of@[t] != DEAD && a.dfa_of@[t] as int != d implies #[trigger] placed(a, nodes, t) by {
        assert(placed(w, nodes, t));
        assert(t != t0 as int);
        lemma_same_rows(w, a, nodes, a.dfa_of@[t] as int, t);
        if w.uncompiled@.contains(t as usize) {
            let k = choose|k: int| 0 <= k < w.uncompiled@.len() && w.uncompiled@[k] == t as usize;
            assert(w.uncompiled@[k] == t as usize);
            assert(t as usize != t0);
            assert(k != last);
            assert(a.uncompiled@[k] == t as usize);
        } else if a.uncompiled@.contains(t as usize) {
            let k = choose|k: int| 0 <= k < a.uncompiled@.len() && a.uncompiled@[k] == t as usize;
            assert(w.uncompiled@[k] == t as usize);
        }
    }
    assert forall|s: int| 0 < s < a.accept@.len() implies #[trigger] has_owner(a, n, s) by {
        assert(has_owner(w, n, s));
        let t = choose|t: int| 0 <= t < n && #[trigger] w.dfa_of@[t] == s;
        assert(a.dfa_of@[t] == s);
    }
    assert forall|k: int| 0 <= k < a.uncompiled@.len() implies a.dfa_of@[#[trigger] a.uncompiled@[k] as int] != DEAD by {
        assert(a.uncompiled@[k] == w.uncompiled@[k]);
    }
    assert forall|k: int, m: int| 0 <= k < m < a.uncompiled@.len() implies #[trigger] a.uncompiled@[k] != #[trigger] a.uncompiled@[m] by {
        assert(a.uncompiled@[k] == w.uncompiled@[k]);
        assert(a.uncompiled@[m] == w.uncompiled@[m]);
    }
}

/// Transition `t` is draft `d`'s: its target, slots, looks and win.
spec fn same_trans(t: Trans, d: Draft) -> bool {
    &&& t.state == d.next
    &&& t.slots == d.eps.slots
    &&& t.looks == d.eps.looks
    &&& t.match_wins == d.match_wins
}

/// Table state `s`'s NFA state is `ids[s]`, once some NFA state below `i`
/// stands for it.
spec fn id_ok(dfa_of: Seq<u32>, ids: Seq<usize>, s: int, i: int) -> bool {
    ||| ((ids[s] as int) < i && dfa_of[ids[s] as int] == s)
    ||| (forall|j: int| 0 <= j < i ==> #[trigger] dfa_of[j] != s)
}

/// The finished table answers as the NFA: each of its states is
/// compiled, and `ids` names the NFA state each stands for.
proof fn lemma_validated(bld: Builder, op: &OnePass, nodes: Seq<Node>, ids: Seq<usize>, start: int)
    requires
        bld.inv(nodes.len()),
        op.wf(),
        op.classes == bld.classes,
        op.stride == bld.stride,
        op.accept@ == bld.accept@,
        op.trans@.len() == bld.trans@.len(),
        forall|j: int| 0 <= j < bld.trans@.len() ==> #[trigger] same_trans(op.trans@[j], bld.trans@[j]),
        ids.len() == bld.accept@.len(),
        forall|s: int| 0 < s < ids.len() ==> (#[trigger] ids[s] as int) < nodes.len() && bld.dfa_of@[ids[s] as int] == s,
        forall|t: int| 0 <= t < nodes.len() && bld.dfa_of@[t] != DEAD ==> #[trigger] compiled(bld, nodes, bld.dfa_of@[t] as int, t),
        op.start.state != DEAD,
        0 <= start < nodes.len(),
        bld.dfa_of@[start] == op.start.state,
        bld.accept@[DEAD as int] is None,
    ensures
        super::onepass_walk::validated(op, nodes, ids, start),
{
    let n = nodes.len();
    assert(ids[op.start.state as int] as int == start) by {
        let x = ids[op.start.state as int] as int;
        assert(bld.dfa_of@[x] == op.start.state);
    }
    assert forall|d: int| 0 < d < op.accept@.len() implies #[trigger] super::onepass_walk::state_ok(op, nodes, ids, d) by {
        let t = ids[d] as int;
        assert(bld.dfa_of@[t] == d);
        assert(compiled(bld, nodes, d, t));
        let list = closure_of(nodes, t);
        assert(super::onepass_walk::items(nodes, t, 0, 0, n) == Some(list));
        assert forall|b: u8| super::onepass_walk::row_ok(nodes, ids, list, #[trigger] op.trans@[d * op.stride + op.classes[b as int] as int], b) by {
            let c = op.classes[b as int] as int;
            lemma_row(d, c, op.stride as int, op.accept@.len() as int);
            let e = bld.entry(d, b);
            assert(draft_row_ok(nodes, bld.dfa_of@, list, e, b));
            let tr = op.trans@[d * op.stride + c];
            assert(same_trans(tr, e));
            if let Some(i) = super::onepass_walk::first_consumer(nodes, list, b, 0) {
                if let super::onepass_walk::Item::Consume(id, _, _) = list[i] {
                    if let Some(x) = super::onepass_walk::covers(nodes, id, b) {
                        // `e.next`'s NFA state is `x`, and `ids` names it.
                        assert(bld.dfa_of@[x as int] == e.next);
                        assert(trans_wf(tr, op.accept@.len() as int, op.stride as int));
                        assert((e.next as int) < op.accept@.len());
                        let y = ids[e.next as int] as int;
                        assert(bld.dfa_of@[y] == e.next);
                    }
                }
            }
        }
    }
}

/// The one-pass table of the NFA `nodes` (from `start`, with byte
/// classes `classes` and `slots` explicit slots), or `None` when it is not
/// one-pass or too large: regex-automata's one-pass construction
/// (`dfa::onepass::InternalBuilder::build`), step for step, then the runs.
/// Every table it returns is well formed and answers as `nodes` from
/// `start` ([`super::onepass_walk::validated`]): [`close`] compiles each
/// state from its closure, and the worklist ([`worklist`]) compiles every
/// state it makes.
pub(crate) fn build_table(nodes: &[Node], start: usize, classes: [u8; 256], slots: usize, newline: u8) -> (r: Option<
    (OnePass, Vec<usize>),
>)
    ensures
        r matches Some((op, ids)) ==> op.nfa@ == nodes@ && op.ids@ == ids@ && op.nfa_start@ == start as int,
        r matches Some((op, _)) ==> op.wf(),
        r matches Some((op, ids)) ==> super::onepass_walk::validated(&op, nodes@, ids@, start as int),
{
    let n = nodes.len();
    if start >= n || n > 64 * MAX_STATES || slots > WIDE || !nodes_ok(nodes) || !classes_ok(nodes, &classes) {
        return None;
    }
    // The classes of the 256 units: their largest, plus one.
    let mut top: u8 = 0;
    let mut b: usize = 0;
    while b < 256
        invariant
            b <= 256,
            forall|c: int| 0 <= c < b ==> classes[c] <= top,
        decreases 256 - b,
    {
        if classes[b] > top {
            top = classes[b];
        }
        b += 1;
    }
    let stride = top as usize + 1;
    let mut dfa_of: Vec<u32> = Vec::with_capacity(n);
    let mut seen: Vec<u32> = Vec::with_capacity(n);
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            dfa_of@.len() == k,
            seen@.len() == k,
            forall|i: int| 0 <= i < k ==> #[trigger] dfa_of@[i] == DEAD,
            forall|i: int| 0 <= i < k ==> #[trigger] seen@[i] == 0,
        decreases n - k,
    {
        dfa_of.push(DEAD);
        seen.push(0);
        k += 1;
    }
    // Room for the table's first states (at most one per NFA state, and the
    // dead state), so a small table does not grow.
    let rows: usize = if n < 64 { n + 1 } else { 64 };
    assert(rows * stride <= 64 * 256) by (nonlinear_arith)
        requires
            rows <= 64,
            stride <= 256,
    ;
    let mut bld = Builder {
        classes,
        stride,
        trans: Vec::with_capacity(rows * stride),
        accept: Vec::with_capacity(rows),
        dfa_of,
        uncompiled: Vec::new(),
        stack: Vec::new(),
        seen,
        generation: 0,
        matched: false,
    };
    let ghost gn = n as nat;
    // State 0 is the dead state.
    bld.add_state(Ghost(gn))?;
    proof {
        assert(bld.uncompiled@.len() == 0);
        assert forall|t: int| 0 <= t < n && bld.dfa_of@[t] != DEAD implies #[trigger] placed(bld, nodes@, t) by {}
        assert forall|s: int| 0 < s < bld.accept@.len() implies #[trigger] has_owner(bld, gn, s) by {}
    }
    let ghost b1 = bld;
    let start_state = bld.state_for(start, Ghost(gn))?;
    proof {
        lemma_worklist_step(b1, bld, nodes@, gn, -1, 0);
    }
    let mut rounds: usize = 0;
    while rounds <= MAX_STATES
        invariant
            bld.inv(gn),
            nodes_wf(nodes@),
            n == nodes@.len(),
            gn == n as nat,
            worklist(bld, nodes@, gn, -1),
            bld.accept@.len() > 0,
            start < n,
            start_state != DEAD,
            bld.dfa_of@[start as int] == start_state,
            classes_fit(nodes@, bld.classes),
            n <= 64 * MAX_STATES,
            (start_state as int) < bld.accept@.len(),
        decreases MAX_STATES + 1 - rounds,
    {
        let ghost w = bld;
        let nfa_id = match bld.uncompiled.pop() {
            Some(id) => id,
            None => {
                proof {
                    lemma_worklist_step(w, bld, nodes@, gn, -1, 0);
                }
                break;
            },
        };
        proof {
            lemma_worklist_pop(w, bld, nodes@, gn, nfa_id);
        }
        let dfa_id = bld.dfa_of[nfa_id];
        if (dfa_id as usize) >= bld.accept.len() {
            return None;
        }
        let ghost a = bld;
        close(&mut bld, nodes, nfa_id, dfa_id, Ghost(gn))?;
        proof {
            lemma_worklist_step(a, bld, nodes@, gn, dfa_id as int, nfa_id as int);
        }
        rounds += 1;
    }
    if !bld.uncompiled.is_empty() {
        return None;
    }
    // The NFA state each table state stands for.
    let states = bld.accept.len();
    proof {
        assert forall|t: int| 0 <= t < n && bld.dfa_of@[t] != DEAD implies #[trigger] compiled(bld, nodes@, bld.dfa_of@[t] as int, t) by {
            assert(placed(bld, nodes@, t));
        }
    }
    let mut ids: Vec<usize> = Vec::with_capacity(states);
    let mut k: usize = 0;
    while k < states
        invariant
            k <= states,
            ids@.len() == k,
        decreases states - k,
    {
        ids.push(0);
        k += 1;
    }
    let mut i: usize = 0;
    while i < bld.dfa_of.len()
        invariant
            i <= bld.dfa_of@.len(),
            bld.dfa_of@.len() == n,
            states == bld.accept@.len(),
            ids@.len() == states,
            forall|s: int| 0 < s < states ==> #[trigger] id_ok(bld.dfa_of@, ids@, s, i as int),
        decreases bld.dfa_of@.len() - i,
    {
        let d = bld.dfa_of[i] as usize;
        let ghost before = ids@;
        if d != DEAD as usize && d < states {
            ids.set(d, i);
        }
        proof {
            assert forall|s: int| 0 < s < states implies #[trigger] id_ok(bld.dfa_of@, ids@, s, i + 1) by {
                assert(id_ok(bld.dfa_of@, before, s, i as int));
                if s != d as int {
                    assert(ids@[s] == before[s]);
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|s: int| 0 < s < ids@.len() implies (#[trigger] ids@[s] as int) < n && bld.dfa_of@[ids@[s] as int] == s by {
            assert(id_ok(bld.dfa_of@, ids@, s, n as int));
            assert(has_owner(bld, gn, s));
            let t = choose|t: int| 0 <= t < gn && #[trigger] bld.dfa_of@[t] == s;
        }
    }
    let ghost fb = bld;
    let op = finish(bld, start_state, slots, newline, Ghost(nodes@), Ghost(ids@), Ghost(start as int))?;
    proof {
        lemma_validated(fb, &op, nodes@, ids@, start as int);
    }
    Some((op, ids))
}

/// A draft that stays in state `s` and does nothing else ([`stays`]
/// once it is a transition).
spec fn draft_stays(d: Draft, s: int) -> bool {
    &&& d.next as int == s
    &&& d.eps.slots == 0
    &&& d.eps.looks == 0
    &&& !d.match_wins
}

/// [`OnePass::run_wf`] for state `s`'s run `run`, over the drafts.
spec fn run_draft_wf(bld: &Builder, run: Option<Run>, s: int) -> bool {
    match run {
        Some(r) => {
            &&& s != DEAD as int
            &&& r.units == driver::units_of(r.exit)
            &&& forall|b: u8| !exits(r, b) ==> draft_stays(#[trigger] bld.trans@[s * bld.stride + bld.classes[b as int] as int], s)
            &&& match bld.accept@[s] {
                Some(a) => a.looks == 0 || a.looks & LOOK_END != 0,
                None => true,
            }
        },
        None => true,
    }
}

/// The transition a draft becomes, with its target's kind from `kinds`.
spec fn trans_of(d: Draft, stride: int, kinds: Seq<u8>) -> Trans {
    Trans {
        state: d.next,
        row: (d.next as int * stride) as u32,
        slots: d.eps.slots,
        looks: d.eps.looks,
        kind: kinds[d.next as int],
        match_wins: d.match_wins,
    }
}

/// A transition's kind: [`HAS_ACCEPT`] when its state records its match,
/// [`HAS_RUN`] when it has a run.
fn kind_of(records: bool, run: bool) -> (r: u8)
    ensures
        (r & HAS_ACCEPT != 0) == records,
        (r & HAS_RUN != 0) == run,
{
    let r: u8 = match (records, run) {
        (false, false) => 0,
        (true, false) => HAS_ACCEPT,
        (false, true) => HAS_RUN,
        (true, true) => HAS_ACCEPT | HAS_RUN,
    };
    proof {
        assert(0u8 & 1u8 == 0u8 && 0u8 & 2u8 == 0u8) by (bit_vector);
        assert(1u8 & 1u8 != 0u8 && 1u8 & 2u8 == 0u8) by (bit_vector);
        assert(2u8 & 1u8 == 0u8 && 2u8 & 2u8 != 0u8) by (bit_vector);
        assert((1u8 | 2u8) & 1u8 != 0u8 && (1u8 | 2u8) & 2u8 != 0u8) by (bit_vector);
    }
    r
}

/// The table from the built transitions: each transition with its
/// target's row and kind, the runs found.
fn finish(
    bld: Builder,
    start_state: u32,
    slots: usize,
    newline: u8,
    Ghost(nfa): Ghost<Seq<Node>>,
    Ghost(ids): Ghost<Seq<usize>>,
    Ghost(nfa_start): Ghost<int>,
) -> (r: Option<OnePass>)
    requires
        bld.inv(bld.dfa_of@.len()),
        (start_state as int) < bld.accept@.len(),
        slots <= WIDE,
    ensures
        r matches Some(op) ==> op.nfa@ == nfa && op.ids@ == ids && op.nfa_start@ == nfa_start,
        r matches Some(op) ==> op.wf(),
        r matches Some(op) ==> op.classes == bld.classes && op.stride == bld.stride && op.accept@ == bld.accept@,
        r matches Some(op) ==> op.trans@.len() == bld.trans@.len() && op.start.state == start_state,
        r matches Some(op) ==> forall|j: int| 0 <= j < bld.trans@.len() ==> #[trigger] same_trans(op.trans@[j], bld.trans@[j]),
{
    let states = bld.accept.len();
    let stride = bld.stride;
    let runs = find_runs(&bld);
    let mut kinds: Vec<u8> = Vec::with_capacity(states);
    let mut s: usize = 0;
    while s < states
        invariant
            s <= states == bld.accept@.len(),
            kinds@.len() == s,
            runs@.len() == states,
            forall|j: int| 0 <= j < s ==> {
                &&& (#[trigger] kinds@[j] & HAS_ACCEPT != 0) == match bld.accept@[j] {
                    Some(a) => a.looks & LOOK_END == 0,
                    None => false,
                }
                &&& (kinds@[j] & HAS_RUN != 0) == runs@[j] is Some
            },
        decreases states - s,
    {
        let records = match bld.accept[s] {
            Some(a) => a.looks & LOOK_END == 0,
            None => false,
        };
        kinds.push(kind_of(records, runs[s].is_some()));
        s += 1;
    }
    let mut trans: Vec<Trans> = Vec::with_capacity(bld.trans.len());
    let mut i: usize = 0;
    while i < bld.trans.len()
        invariant
            i <= bld.trans@.len(),
            trans@.len() == i,
            kinds@.len() == states,
            states == bld.accept@.len(),
            0 < stride <= 256,
            stride == bld.stride,
            states <= MAX_STATES,
            forall|j: int| 0 <= j < i ==> (#[trigger] bld.trans@[j]).next < states,
            forall|j: int| 0 <= j < i ==> #[trigger] trans@[j] == trans_of(bld.trans@[j], stride as int, kinds@),
        decreases bld.trans@.len() - i,
    {
        let d = bld.trans[i];
        if (d.next as usize) >= states {
            return None;
        }
        proof {
            assert(d.next * stride <= MAX_STATES * 256) by (nonlinear_arith)
                requires
                    d.next < states <= MAX_STATES,
                    stride <= 256,
            ;
        }
        trans.push(Trans {
            state: d.next,
            row: d.next * (stride as u32),
            slots: d.eps.slots,
            looks: d.eps.looks,
            kind: kinds[d.next as usize],
            match_wins: d.match_wins,
        });
        i += 1;
    }
    proof {
        assert(start_state * stride <= MAX_STATES * 256) by (nonlinear_arith)
            requires
                start_state < states <= MAX_STATES,
                stride <= 256,
        ;
    }
    let start = Trans {
        state: start_state,
        row: start_state * (stride as u32),
        slots: 0,
        looks: 0,
        kind: kinds[start_state as usize],
        match_wins: false,
    };
    let op = OnePass {
        classes: bld.classes,
        stride,
        start,
        trans,
        accept: bld.accept,
        runs,
        slots,
        newline,
        nfa: Ghost(nfa),
        ids: Ghost(ids),
        nfa_start: Ghost(nfa_start),
    };
    proof {
        lemma_finish_wf(&bld, &op, kinds@);
    }
    Some(op)
}

/// `finish`'s table is well formed: its transitions are the drafts', each
/// with its target's kind, and its runs are [`find_runs`]'s.
proof fn lemma_finish_wf(bld: &Builder, op: &OnePass, kinds: Seq<u8>)
    requires
        bld.inv(bld.dfa_of@.len()),
        op.classes == bld.classes,
        op.stride == bld.stride,
        op.accept@ == bld.accept@,
        op.runs@.len() == bld.accept@.len(),
        op.slots <= WIDE,
        (op.start.state as int) < bld.accept@.len(),
        op.start == trans_of(Draft { next: op.start.state, eps: Eps { slots: 0, looks: 0 }, match_wins: false }, op.stride as int, kinds),
        kinds.len() == bld.accept@.len(),
        forall|j: int| 0 <= j < bld.accept@.len() ==> {
            &&& (#[trigger] kinds[j] & HAS_ACCEPT != 0) == op.records(j)
            &&& (kinds[j] & HAS_RUN != 0) == op.runs@[j] is Some
        },
        op.trans@.len() == bld.trans@.len(),
        forall|j: int| 0 <= j < bld.trans@.len() ==> ((#[trigger] bld.trans@[j]).next as int) < bld.accept@.len(),
        forall|j: int| 0 <= j < bld.trans@.len() ==> #[trigger] op.trans@[j] == trans_of(bld.trans@[j], op.stride as int, kinds),
        forall|s: int| 0 <= s < bld.accept@.len() ==> #[trigger] run_draft_wf(bld, op.runs@[s], s),
    ensures
        op.wf(),
{
    let n = op.accept@.len() as int;
    let stride = op.stride as int;
    assert(n * stride <= MAX_STATES * 256);
    assert forall|i: int| 0 <= i < op.trans@.len() implies trans_wf(#[trigger] op.trans@[i], n, stride) && op.kind_wf(op.trans@[i]) by {
        let t = bld.trans@[i];
        assert(op.trans@[i] == trans_of(t, stride, kinds));
        assert(t.next < n);
        assert(t.next * stride <= MAX_STATES * 256) by (nonlinear_arith)
            requires
                t.next < n <= MAX_STATES,
                stride <= 256,
        ;
        assert(kinds[bld.trans@[i].next as int] & HAS_ACCEPT != 0 == op.records(bld.trans@[i].next as int));
    }
    assert(kinds[op.start.state as int] & HAS_ACCEPT != 0 == op.records(op.start.state as int));
    assert(op.start.state * stride <= MAX_STATES * 256) by (nonlinear_arith)
        requires
            op.start.state < n <= MAX_STATES,
            stride <= 256,
    ;
    assert forall|s: int| 0 <= s < n implies #[trigger] op.run_wf(s) by {
        assert(run_draft_wf(bld, op.runs@[s], s));
        if let Some(r) = op.runs@[s] {
            assert forall|b: u8| !exits(r, b) implies stays(#[trigger] op.trans@[s * stride + op.classes[b as int] as int], s) by {
                let c = op.classes[b as int] as int;
                lemma_row(s, c, stride, n);
                assert(draft_stays(bld.trans@[s * bld.stride + bld.classes[b as int] as int], s));
                assert(op.trans@[s * stride + c] == trans_of(bld.trans@[s * stride + c], stride, kinds));
            }
        }
    }
}

/// Unit `b`'s bit in an exit set.
spec fn exit_bit(exit: [u8; 32], b: int) -> bool {
    exit[b / 8] & (1u8 << ((b % 8) as u8)) != 0
}

/// Setting unit `b`'s bit in an exit set keeps every bit set, and sets
/// `b`'s.
proof fn lemma_exit_set(old: [u8; 32], new: [u8; 32], b: int)
    requires
        0 <= b < 256,
        new[b / 8] == old[b / 8] | (1u8 << ((b % 8) as u8)),
        forall|k: int| 0 <= k < 32 && k != b / 8 ==> new[k] == old[k],
    ensures
        exit_bit(new, b),
        forall|u: int| 0 <= u < 256 && #[trigger] exit_bit(old, u) ==> exit_bit(new, u),
{
    let x = old[b / 8];
    let i = (b % 8) as u8;
    assert((x | (1u8 << i)) & (1u8 << i) != 0) by (bit_vector)
        requires
            i < 8,
    ;
    assert forall|u: int| 0 <= u < 256 && #[trigger] exit_bit(old, u) implies exit_bit(new, u) by {
        if u / 8 == b / 8 {
            let j = (u % 8) as u8;
            assert(x & (1u8 << j) != 0 ==> (x | (1u8 << i)) & (1u8 << j) != 0) by (bit_vector);
        }
    }
}

/// [`exits`] is the unit's bit.
proof fn lemma_exits_bit(r: Run, b: u8)
    ensures
        exits(r, b) == exit_bit(r.exit, b as int),
{
    assert(b & 7 == b % 8) by (bit_vector);
}

/// Each state's run: a state whose transitions on some classes come back
/// to it with no saves, looks or win runs over those units; a match state
/// only when its match has no looks (each position of the run would
/// record the same match, and the exit records it last) or needs `\z`
/// (it holds at no position of the run before the end).
fn find_runs(bld: &Builder) -> (r: Vec<Option<Run>>)
    requires
        bld.inv(bld.dfa_of@.len()),
    ensures
        r@.len() == bld.accept@.len(),
        forall|s: int| 0 <= s < r@.len() ==> #[trigger] run_draft_wf(bld, r@[s], s),
{
    let states = bld.accept.len();
    let stride = bld.stride;
    let mut runs: Vec<Option<Run>> = Vec::with_capacity(states + 1);
    runs.push(None);
    let mut s: usize = 1;
    while s < states
        invariant
            1 <= s <= states || states == 0,
            states == bld.accept@.len(),
            runs@.len() == if states == 0 { 1 } else { s },
            bld.inv(bld.dfa_of@.len()),
            stride == bld.stride,
            forall|j: int| 0 <= j < runs@.len() ==> #[trigger] run_draft_wf(bld, runs@[j], j),
        decreases states - s,
    {
        let me = s as u32;
        let has_looks = match bld.accept[s] {
            Some(a) => a.looks != 0 && a.looks & LOOK_END == 0,
            None => false,
        };
        let mut exit = [0u8; 32];
        let mut any = false;
        // Which classes loop back: a state with none has no run, and its
        // units are not walked.
        let mut loops = [false; 256];
        let mut some = false;
        if !has_looks {
            let mut c: usize = 0;
            while c < stride
                invariant
                    c <= stride,
                    s < states == bld.accept@.len(),
                    me == s,
                    bld.inv(bld.dfa_of@.len()),
                    stride == bld.stride,
                    !has_looks,
                    forall|k: int| 0 <= k < 256 && #[trigger] loops[k] ==> k < stride && draft_stays(bld.trans@[s * stride + k], s as int),
                decreases stride - c,
            {
                proof {
                    lemma_row(s as int, c as int, stride as int, states as int);
                    assert(s * stride <= MAX_STATES * 256) by (nonlinear_arith)
                        requires
                            s < states <= MAX_STATES,
                            stride <= 256,
                    ;
                }
                let t = bld.trans[s * stride + c];
                if t.next == me && t.eps.slots == 0 && t.eps.looks == 0 && !t.match_wins {
                    loops[c] = true;
                    some = true;
                }
                c += 1;
            }
        }
        proof {
            assert(forall|k: int| 0 <= k < 32 ==> exit[k] == 0u8);
            assert forall|u: int| 0 <= u < 256 implies !#[trigger] exit_bit(exit, u) by {
                let j = (u % 8) as u8;
                assert(0u8 & (1u8 << j) == 0) by (bit_vector);
            }
        }
        if some {
            let mut b: usize = 0;
            while b < 256
                invariant
                    b <= 256,
                    s < states == bld.accept@.len(),
                    bld.inv(bld.dfa_of@.len()),
                    stride == bld.stride,
                    forall|k: int| 0 <= k < 256 && #[trigger] loops[k] ==> k < stride && draft_stays(bld.trans@[s * stride + k], s as int),
                    forall|u: int| 0 <= u < b && !#[trigger] exit_bit(exit, u) ==> loops[bld.classes[u] as int],
                decreases 256 - b,
            {
                let ghost old = exit;
                if loops[bld.classes[b] as usize] {
                    any = true;
                } else {
                    exit[b / 8] |= 1u8 << ((b % 8) as u8);
                    proof {
                        lemma_exit_set(old, exit, b as int);
                    }
                }
                proof {
                    assert forall|u: int| 0 <= u < b + 1 && !#[trigger] exit_bit(exit, u) implies loops[bld.classes[u] as int] by {
                        if u < b {
                            if exit_bit(old, u) {
                                assert(exit_bit(exit, u));
                            }
                        }
                    }
                }
                b += 1;
            }
        }
        let run = if any {
            Some(Run { exit, units: BitmapUnits::of(&exit) })
        } else {
            None
        };
        proof {
            if let Some(r) = run {
                assert forall|b: u8| !exits(r, b) implies draft_stays(#[trigger] bld.trans@[s * bld.stride + bld.classes[b as int] as int], s as int) by {
                    lemma_exits_bit(r, b);
                    lemma_row(s as int, bld.classes[b as int] as int, stride as int, states as int);
                    assert(exit_bit(r.exit, b as int) || loops[bld.classes[b as int] as int]);
                    assert(loops[bld.classes[b as int] as int]);
                }
            }
        }
        runs.push(run);
        s += 1;
    }
    if states == 0 {
        return Vec::new();
    }
    runs
}

/// An NFA as the construction reads it: its nodes, start state, unit
/// classes and explicit slots.
pub(crate) type Read = (Vec<Node>, usize, [u8; 256], usize);

/// The one-pass table of `hir` (lowered for the linear engine), or `None`
/// when it has no explicit group or more than `WIDE / 2`, is not
/// one-pass, has a look the matcher does not know, or is too large. The
/// NFA is the VM program's (`vm`, [`super::vm_nodes::nodes_of`]) where it
/// was read, else the meta engine's ([`nfa_of`]); the construction is
/// regex-automata's ([`build_table`], which proves the table well formed
/// and that it answers as the NFA).
pub(crate) fn build(hir: &Hir, newline: u8, vm: &Option<Read>) -> (r: Option<OnePass>)
    ensures
        r matches Some(op) ==> op.wf() && op.answers(),
{
    if hir.properties().explicit_captures_len() == 0 {
        return None;
    }
    if let Some((nodes, start, classes, slots)) = vm {
        if let Some(op) = build_from(nodes, *start, *classes, *slots, newline) {
            return Some(op);
        }
    }
    let (nodes, start, classes, slots) = nfa_of(hir, newline)?;
    build_from(&nodes, start, classes, slots, newline)
}

/// The one-pass table of the NFA `nodes`.
pub(crate) fn build_from(nodes: &[Node], start: usize, classes: [u8; 256], slots: usize, newline: u8) -> (r: Option<OnePass>)
    ensures
        r matches Some(op) ==> op.wf() && op.answers(),
{
    let (op, _) = build_table(nodes, start, classes, slots, newline)?;
    Some(op)
}


/// The matcher's bit for regex-automata's look `repr` (`Look::as_repr`),
/// or `None` for one it does not know.
pub(crate) fn look_bit(repr: u32) -> (r: Option<u8>)
    ensures
        r == super::onepass_walk::look_bit_spec(repr),
{
    match repr {
        1 => Some(LOOK_START),
        2 => Some(LOOK_END),
        4 => Some(LOOK_START_LINE),
        8 => Some(LOOK_END_LINE),
        64 => Some(LOOK_WORD),
        128 => Some(LOOK_NOT_WORD),
        _ => None,
    }
}

/// The NFA the meta engine builds from `hir` (the same configuration),
/// as [`Node`]s, with its start state, unit classes and explicit slots;
/// `None` for a look the matcher does not know, or past the limits.
/// Trusted (S-op1-1): regex-automata's NFA compiler, read state by
/// state; [`build_table`] checks what it reads.
#[verifier::external_body]
fn nfa_of(hir: &Hir, newline: u8) -> Option<(Vec<Node>, usize, [u8; 256], usize)> {
    let mut look = LookMatcher::new();
    look.set_line_terminator(newline);
    let nfa: NFA = thompson::Compiler::new()
        .configure(
            thompson::Config::new()
                .utf8(false)
                .nfa_size_limit(Some(NFA_LIMIT))
                .shrink(false)
                .which_captures(WhichCaptures::All)
                .look_matcher(look),
        )
        .build_from_hir(hir)
        .ok()?;
    if nfa.pattern_len() != 1 {
        return None;
    }
    let mut nodes = Vec::with_capacity(nfa.states().len());
    for state in nfa.states() {
        nodes.push(match state {
            thompson::State::ByteRange { trans } => Node::Ranges(vec![(trans.start, trans.end, trans.next.as_usize())]),
            thompson::State::Sparse(sparse) => {
                Node::Ranges(sparse.transitions.iter().map(|t| (t.start, t.end, t.next.as_usize())).collect())
            },
            // The NFA compiler makes no dense state from an `Hir`.
            thompson::State::Dense(_) => return None,
            thompson::State::Look { look, next } => Node::Look(look.as_repr(), next.as_usize()),
            thompson::State::Union { alternates } => Node::Union(alternates.iter().map(|s| s.as_usize()).collect()),
            thompson::State::BinaryUnion { alt1, alt2 } => Node::Union(vec![alt1.as_usize(), alt2.as_usize()]),
            thompson::State::Capture { next, slot, .. } => Node::Capture(slot.as_usize(), next.as_usize()),
            thompson::State::Fail => Node::Fail,
            thompson::State::Match { .. } => Node::Match,
        });
    }
    let bc = nfa.byte_classes();
    let mut classes = [0u8; 256];
    for b in 0..=255u8 {
        classes[usize::from(b)] = bc.get(b);
    }
    Some((nodes, nfa.start_anchored().as_usize(), classes, nfa.group_info().explicit_slot_len()))
}

} // verus!

impl std::fmt::Debug for OnePass {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("OnePass")
            .field("states", &self.accept.len())
            .field("stride", &self.stride)
            .field("slots", &self.slots)
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests;
