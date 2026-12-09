//! The linear engine's dense DFA for match-only searches (DN1, design 4.4
//! "Dense DFA").
//!
//! A match-only search on the meta engine runs its lazy DFA, forward to
//! the match's end and then in reverse to its start, with a cache that a
//! call borrows (a thread's or the pattern's pool) and that the heap check
//! measures after it. A small pattern's DFA fits in a table built once,
//! with the automaton: [`build_for`] determinizes the NFAs the meta engine
//! builds from the same `Hir` (forward, and reverse for the start) as
//! regex-automata's determinizer (`util::determinize`) does, and the
//! search ([`Dense::find`], verified) walks the two tables with no cache,
//! no allocation and nothing to measure.
//!
//! - The tables are cg-pcre2's own. Each entry is the target state's row
//!   (`state * stride`) with its flags in the top bits ([`F_DEAD`],
//!   [`F_MATCH`], [`F_RUN`]), so the walk tests one comparison per unit
//!   (any flag), and a state's row ends with two more columns: the end of
//!   the subject (regex-automata's EOI class) and its run's index.
//! - A match is reported one unit late, as regex-automata's DFAs report
//!   it: entering a match state on the unit at `at` means a match ends at
//!   `at`, and the end column says whether one ends at the subject's end.
//! - A state that comes back to itself on all but at most three units, or
//!   on every ASCII unit, is a run: the walk finds the next of the other
//!   units (with `memchr`, or [`find_high`]) and skips to it.
//!   [`lemma_run`] shows the skip is the walk's own steps.
//! - The construction is total and bounded: at most [`MAX_STATES`]
//!   states, [`MAX_ENTRIES`] entries, and [`FUEL`] steps of work in all,
//!   past which the pattern keeps the meta engine. Its output is well
//!   formed by construction ([`finish`] ensures [`Table::wf`]); debug
//!   builds still run [`Table::check`], the proof's oracle.
//!
//! What is proved (verus/theorems/DN1.md): the walk is total, every table
//! access is in range, a match lies inside the search's span, and the
//! answer is the tables' own semantics ([`Table::fwd`], [`Table::rev`]).
//! That the tables answer as the meta engine does is the construction's
//! claim (S-dn1-1, S-dn1-3), held by differential tests; it covers the
//! reverse NFA, which [`nfa_read`] builds shrunk where the meta engine
//! does not, matching the same reversed language. Each table entry of a
//! state with no looks to resolve is proved to be the determinizer's
//! successor ([`row`]), whether the successor memo gave it or
//! [`next_key`] did.

// Every `as` cast below is of a value Verus proves in range.
#![allow(clippy::cast_possible_truncation)]
// Comparisons, not `RangeInclusive::contains`: vstd states it only through `contains_spec`.
#![allow(clippy::manual_range_contains)]

use regex_automata::nfa::thompson::{self, NFA, WhichCaptures};
use regex_automata::util::look::LookMatcher;
use regex_syntax::hir::Hir;
use vstd::prelude::*;

use super::onepass::{
    LOOK_END, LOOK_END_LINE, LOOK_NOT_WORD, LOOK_START, LOOK_START_LINE, LOOK_WORD, Node, look_bit,
};
use crate::budget;
use crate::driver;

/// regex-automata's limit on the NFA, as the meta engine's (`NFA_SIZE_LIMIT`).
const NFA_LIMIT: usize = 10 << 20;

verus! {

/// The most DFA states, the dead state included.
pub(crate) const MAX_STATES: usize = 512;
/// The most table entries (`states * stride`), 256 KiB.
pub(crate) const MAX_ENTRIES: usize = 65536;
/// The most NFA states a pattern may have.
pub(crate) const MAX_NODES: usize = 4096;
/// The construction's work, in closure steps and NFA states visited. A
/// build past it costs more than its walk saves the meta engine: CRS's
/// larger rules spent up to 20 ms each, most of them past `MAX_STATES` (#1325).
pub(crate) const FUEL: u64 = 1 << 17;

/// An entry's row bits.
pub(crate) const ROW_MASK: u32 = 0x00ff_ffff;
/// The target is the dead state: the search ends with the last match.
pub(crate) const F_DEAD: u32 = 0x2000_0000;
/// The target has a run ([`Exit`]).
pub(crate) const F_RUN: u32 = 0x4000_0000;
/// The target is a match state: a match ends where it is entered.
pub(crate) const F_MATCH: u32 = 0x8000_0000;
/// With [`F_MATCH`]: the match consumed the subject's final newline for a
/// tail `$` or `\Z` (the synthetic group, lower.rs), and the VM's match ends
/// before it.
pub(crate) const F_TAIL: u32 = 0x1000_0000;
/// The target is an unanchored start state: a search that comes back to it
/// with no match yet is a fresh search from there, which a prefilter can
/// move on ([`Restart`]).
pub(crate) const F_START: u32 = 0x0800_0000;
/// An entry at or above this has a flag.
pub(crate) const SPECIAL: u32 = F_START;

/// The start kinds: regex-automata's `Start`, the unit before a forward
/// search (after a reverse one), or none.
pub(crate) const K_TEXT: usize = 0;
pub(crate) const K_LF: usize = 1;
pub(crate) const K_CR: usize = 2;
pub(crate) const K_CUSTOM: usize = 3;
pub(crate) const K_WORD: usize = 4;
pub(crate) const K_NONWORD: usize = 5;
pub(crate) const KINDS: usize = 6;

/// The units that leave a run: the walk skips every other unit.
#[derive(Clone, Copy, Debug)]
#[verifier::allow(autoderive_clone_without_spec)]
pub(crate) enum Exit {
    /// None: the run goes to the end of the subject.
    Zero,
    One(u8),
    Two(u8, u8),
    Three(u8, u8, u8),
    /// Every unit at or above 0x80: the run is all of ASCII
    /// (`[^\x00-\x7f]+`'s start, #1279).
    High,
}

/// `b` leaves a run with exit `x`.
pub(crate) open spec fn exits(x: Exit, b: u8) -> bool {
    match x {
        Exit::Zero => false,
        Exit::One(a) => b == a,
        Exit::Two(a, c) => b == a || b == c,
        Exit::Three(a, c, d) => b == a || b == c || b == d,
        Exit::High => b >= 0x80,
    }
}

/// One direction's DFA.
#[derive(Debug)]
pub(crate) struct Table {
    /// The class of each unit.
    pub(crate) classes: [u8; 256],
    /// A row's length: the classes, the end column (`stride - 2`) and the
    /// run column (`stride - 1`).
    pub(crate) stride: usize,
    /// The entries, row by row.
    pub(crate) trans: Vec<u32>,
    /// The runs the run columns name.
    pub(crate) runs: Vec<Exit>,
    /// The start entries: the unanchored search's by kind, then the
    /// anchored search's.
    pub(crate) starts: [u32; 12],
}

/// An entry's row.
pub(crate) open spec fn row_of(e: u32) -> int {
    (e & ROW_MASK) as int
}

impl Table {
    /// The run column of the row `r`.
    pub(crate) open spec fn run_index(&self, r: int) -> int {
        self.trans@[r + self.stride - 1] as int
    }

    /// An entry with [`F_RUN`] is not a dead or match state's and names a run
    /// whose units, but the exits, come back to the same entry.
    pub(crate) open spec fn run_ok(&self, e: u32) -> bool {
        let r = row_of(e);
        &&& e & (F_DEAD | F_MATCH) == 0
        &&& 0 <= self.run_index(r) < self.runs@.len()
        &&& forall|b: u8| !exits(self.runs@[self.run_index(r)], b) ==> self.trans@[r + self.classes[b as int] as int] == e
    }

    /// An entry's row is inside the table, and its run is well formed.
    pub(crate) open spec fn entry_ok(&self, e: u32) -> bool {
        &&& row_of(e) + self.stride <= self.trans@.len()
        &&& e & F_RUN != 0 ==> self.run_ok(e)
    }

    /// The table is well formed.
    pub(crate) open spec fn wf(&self) -> bool {
        &&& 2 <= self.stride <= 258
        &&& self.trans@.len() <= MAX_ENTRIES
        &&& forall|b: int| 0 <= b < 256 ==> (#[trigger] self.classes[b] as int) < self.stride - 2
        &&& forall|i: int| 0 <= i < self.trans@.len() ==> self.entry_ok(#[trigger] self.trans@[i])
        &&& forall|k: int| 0 <= k < 12 ==> self.entry_ok(#[trigger] self.starts[k])
    }

    /// The entry after `e` on column `c`.
    pub(crate) open spec fn next(&self, e: u32, c: int) -> u32 {
        self.trans@[row_of(e) + c]
    }

    /// The forward walk from `at` in entry `e`, with `mat` the last match
    /// so far: the end of the match it reports (regex-automata's
    /// `find_fwd` over a search that ends at the subject's end), and
    /// whether that match took the final newline for a tail `$`
    /// ([`F_TAIL`]).
    pub(crate) open spec fn fwd(&self, s: Seq<u8>, at: int, e: u32, mat: Option<(int, bool)>) -> Option<(int, bool)>
        decreases s.len() - at,
    {
        if at >= s.len() {
            let n = self.next(e, self.stride - 2);
            if n & F_MATCH != 0 {
                Some((s.len() as int, n & F_TAIL != 0))
            } else {
                mat
            }
        } else {
            let n = self.next(e, self.classes[s[at] as int] as int);
            if n & F_DEAD != 0 {
                mat
            } else {
                self.fwd(s, at + 1, n, if n & F_MATCH != 0 { Some((at, n & F_TAIL != 0)) } else { mat })
            }
        }
    }

    /// The reverse walk down from `at` to `lo`, in entry `e`: the start of
    /// the match it reports (regex-automata's `find_rev`). Below `lo` it
    /// reads the unit before `lo`, or the end column at 0.
    pub(crate) open spec fn rev(&self, s: Seq<u8>, lo: int, at: int, e: u32, mat: Option<int>) -> Option<int>
        decreases at - lo,
    {
        if at <= lo {
            let c = if lo > 0 { self.classes[s[lo - 1] as int] as int } else { self.stride - 2 };
            if self.next(e, c) & F_MATCH != 0 {
                Some(lo)
            } else {
                mat
            }
        } else {
            let n = self.next(e, self.classes[s[at - 1] as int] as int);
            if n & F_DEAD != 0 {
                mat
            } else {
                self.rev(s, lo, at - 1, n, if n & F_MATCH != 0 { Some(at) } else { mat })
            }
        }
    }

    /// Checks [`Table::wf`], which `build_table` ensures of each table it
    /// returns; a debug build runs it as the oracle of that proof.
    pub(crate) fn check(&self) -> (r: bool)
        ensures
            r ==> self.wf(),
    {
        let len = self.trans.len();
        if self.stride < 2 || self.stride > 258 || len > MAX_ENTRIES {
            return false;
        }
        let mut b: usize = 0;
        while b < 256
            invariant
                b <= 256,
                2 <= self.stride,
                forall|c: int| 0 <= c < b ==> (#[trigger] self.classes[c] as int) < self.stride - 2,
            decreases 256 - b,
        {
            if (self.classes[b] as usize) >= self.stride - 2 {
                return false;
            }
            b += 1;
        }
        // The rows whose run has been checked.
        let mut ok: Vec<u32> = Vec::new();
        if budget::try_reserve_exact(&mut ok, len).is_err() {
            return false;
        }
        let mut k: usize = 0;
        while k < len
            invariant
                k <= len == self.trans@.len(),
                ok@.len() == k,
                forall|j: int| 0 <= j < k ==> #[trigger] ok@[j] == 0,
            decreases len - k,
        {
            ok.push(0);
            k += 1;
        }
        let mut i: usize = 0;
        while i < len
            invariant
                i <= len == self.trans@.len() <= MAX_ENTRIES,
                ok@.len() == len,
                2 <= self.stride <= 258,
                forall|c: int| 0 <= c < 256 ==> (#[trigger] self.classes[c] as int) < self.stride - 2,
                forall|r: int| 0 <= r < len && #[trigger] ok@[r] != 0 ==> self.run_ok(ok@[r]),
                forall|j: int| 0 <= j < i ==> self.entry_ok(#[trigger] self.trans@[j]),
            decreases len - i,
        {
            if !self.entry_check(self.trans[i], &mut ok) {
                return false;
            }
            i += 1;
        }
        let mut k: usize = 0;
        while k < 12
            invariant
                k <= 12,
                len == self.trans@.len() <= MAX_ENTRIES,
                ok@.len() == len,
                2 <= self.stride <= 258,
                forall|c: int| 0 <= c < 256 ==> (#[trigger] self.classes[c] as int) < self.stride - 2,
                forall|r: int| 0 <= r < len && #[trigger] ok@[r] != 0 ==> self.run_ok(ok@[r]),
                forall|j: int| 0 <= j < k ==> self.entry_ok(#[trigger] self.starts[j]),
            decreases 12 - k,
        {
            if !self.entry_check(self.starts[k], &mut ok) {
                return false;
            }
            k += 1;
        }
        true
    }

    /// Checks [`Table::entry_ok`] for `e`, with `ok` the rows whose run is
    /// known good.
    fn entry_check(&self, e: u32, ok: &mut Vec<u32>) -> (r: bool)
        requires
            old(ok)@.len() == self.trans@.len() <= MAX_ENTRIES,
            2 <= self.stride <= 258,
            forall|c: int| 0 <= c < 256 ==> (#[trigger] self.classes[c] as int) < self.stride - 2,
            forall|r: int| 0 <= r < self.trans@.len() && #[trigger] old(ok)@[r] != 0 ==> self.run_ok(old(ok)@[r]),
        ensures
            final(ok)@.len() == self.trans@.len(),
            forall|r: int| 0 <= r < self.trans@.len() && #[trigger] final(ok)@[r] != 0 ==> self.run_ok(final(ok)@[r]),
            r ==> self.entry_ok(e),
    {
        let len = self.trans.len();
        let row = (e & ROW_MASK) as usize;
        if row >= len || len - row < self.stride {
            return false;
        }
        if e & F_RUN == 0 {
            return true;
        }
        if e & (F_DEAD | F_MATCH) != 0 {
            return false;
        }
        if e != 0 && ok[row] == e {
            proof {
                assert(ok@[row as int] != 0);
            }
            return true;
        }
        let x = self.trans[row + self.stride - 1] as usize;
        if x >= self.runs.len() {
            return false;
        }
        let exit = self.runs[x];
        let mut b: usize = 0;
        while b < 256
            invariant
                b <= 256,
                row + self.stride <= len == self.trans@.len(),
                e & (F_DEAD | F_MATCH) == 0,
                row == row_of(e),
                x == self.run_index(row as int),
                ok@ == old(ok)@,
                ok@.len() == len,
                forall|r: int| 0 <= r < len && #[trigger] ok@[r] != 0 ==> self.run_ok(ok@[r]),
                exit == self.runs@[x as int],
                forall|c: int| 0 <= c < 256 ==> (#[trigger] self.classes[c] as int) < self.stride - 2,
                forall|u: u8| (u as int) < b && !exits(exit, u) ==> self.trans@[row + self.classes[u as int] as int] == e,
            decreases 256 - b,
        {
            let u = b as u8;
            if !exit_has(exit, u) && self.trans[row + self.classes[b] as usize] != e {
                return false;
            }
            b += 1;
        }
        ok.set(row, e);
        true
    }

    /// The first position at or after `at` whose unit leaves the run of
    /// `e` (the end when none does).
    #[inline(always)]
    fn run_end(&self, e: u32, subject: &[u8], at: usize) -> (r: usize)
        requires
            self.wf(),
            self.entry_ok(e),
            e & F_RUN != 0,
            at <= subject@.len(),
        ensures
            at <= r <= subject@.len(),
            forall|p: int| at <= p < r ==> !exits(self.runs@[self.run_index(row_of(e))], #[trigger] subject@[p]),
    {
        let row = (e & ROW_MASK) as usize;
        let exit = self.runs[self.trans[row + self.stride - 1] as usize];
        let hay = vstd::slice::slice_subrange(subject, at, subject.len());
        let found = match exit {
            Exit::Zero => None,
            Exit::One(a) => driver::memchr1(a, hay),
            Exit::Two(a, b) => driver::memchr2(a, b, hay),
            Exit::Three(a, b, c) => driver::memchr3(a, b, c, hay),
            Exit::High => find_high(hay),
        };
        let r = match found {
            Some(i) => at + i,
            None => subject.len(),
        };
        proof {
            assert forall|p: int| at <= p < r implies !exits(exit, #[trigger] subject@[p]) by {
                assert(hay@[p - at] == subject@[p]);
            }
        }
        r
    }

    /// The first position at or after `at` whose unit takes `e` to another
    /// entry (the end when none does). The row is read once, so each
    /// unit's read does not wait on the one before.
    #[inline(always)]
    fn skip_self(&self, e: u32, subject: &[u8], at: usize) -> (r: usize)
        requires
            self.wf(),
            self.entry_ok(e),
            at <= subject@.len(),
        ensures
            at <= r <= subject@.len(),
            forall|p: int| at <= p < r ==> self.next(e, self.classes[#[trigger] subject@[p] as int] as int) == e,
    {
        let row = (e & ROW_MASK) as usize;
        let len = subject.len();
        let mut p = at;
        while p < len
            invariant
                self.wf(),
                self.entry_ok(e),
                row == row_of(e),
                at <= p <= len == subject@.len(),
                forall|q: int| at <= q < p ==> self.next(e, self.classes[#[trigger] subject@[q] as int] as int) == e,
            decreases len - p,
        {
            let c = self.classes[subject[p] as usize] as usize;
            if self.trans[row + c] != e {
                break;
            }
            p += 1;
        }
        p
    }

    /// The forward walk from `at` in entry `e`: [`Table::fwd`] with no
    /// match yet.
    ///
    /// At a position from `restart_from` on (`usize::MAX`: none), it stops
    /// where it comes back to the unanchored start state of the position's
    /// kind with no match yet ([`Walk::Restart`]): from there on it is a
    /// fresh search, which a prefilter can move.
    /// `stop` is where it stopped: the units it read are `at..stop`.
    #[inline(always)]
    pub(crate) fn search_fwd(
        &self,
        subject: &[u8],
        at: usize,
        e: u32,
        restart_from: usize,
        newline: u8,
        stop: &mut usize,
    ) -> (r: Walk)
        requires
            self.wf(),
            self.entry_ok(e),
            at <= subject@.len(),
        ensures
            at <= *final(stop) <= subject@.len(),
            r matches Walk::End(m) ==> (m matches Some((end, _)) ==> at <= end <= subject@.len()),
            r matches Walk::End(m) ==> self.fwd(subject@, at as int, e, None) == opt(m),
            r matches Walk::Restart(p) ==> restart_from <= p && at < p <= subject@.len() && self.fwd(subject@, at as int, e, None)
                == self.fwd(subject@, p as int, self.starts[kind_spec(subject@[p - 1], newline)], None),
    {
        let ghost s = subject@;
        let ghost at0 = at as int;
        let ghost e0 = e;
        let len = subject.len();
        let mut mat: Option<(usize, bool)> = None;
        let mut cur = e;
        let mut pos = at;
        // With no restart, an unanchored start that comes back to itself is
        // skipped by a loop whose reads do not wait on the entry it reads.
        let skips = restart_from > len;
        if cur & F_RUN != 0 {
            let to = self.run_end(cur, subject, pos);
            proof {
                lemma_run(self, s, pos as int, to as int, cur, None);
            }
            pos = to;
        } else if skips && cur & F_START != 0 && cur & (F_DEAD | F_MATCH) == 0 {
            let to = self.skip_self(cur, subject, pos);
            proof {
                lemma_skip(self, s, pos as int, to as int, cur, None);
            }
            pos = to;
        }
        while pos < len
            invariant
                self.wf(),
                self.entry_ok(cur),
                at0 <= pos <= len == s.len(),
                at0 == at as int,
                e0 == e,
                s == subject@,
                mat matches Some((m, _)) ==> at0 <= m <= pos,
                self.fwd(s, at0, e0, None) == self.fwd(s, pos as int, cur, opt(mat)),
            decreases len - pos,
        {
            let row = (cur & ROW_MASK) as usize;
            let c = self.classes[subject[pos] as usize] as usize;
            let n = self.trans[row + c];
            proof {
                assert(self.entry_ok(self.trans@[row + c]));
            }
            if n >= SPECIAL {
                if n & F_DEAD != 0 {
                    *stop = pos + 1;
                    return Walk::End(mat);
                }
                if n & F_MATCH != 0 {
                    mat = Some((pos, n & F_TAIL != 0));
                }
                cur = n;
                pos += 1;
                if pos >= restart_from && n & F_START != 0 && mat.is_none() {
                    let k = kind_of(subject[pos - 1], newline);
                    if n == self.starts[k] {
                        *stop = pos;
                        return Walk::Restart(pos);
                    }
                }
                if n & F_RUN != 0 {
                    let to = self.run_end(cur, subject, pos);
                    proof {
                        lemma_run(self, s, pos as int, to as int, cur, opt(mat));
                    }
                    pos = to;
                } else if skips && n & F_START != 0 && n & (F_DEAD | F_MATCH) == 0 {
                    let to = self.skip_self(cur, subject, pos);
                    proof {
                        lemma_skip(self, s, pos as int, to as int, cur, opt(mat));
                    }
                    pos = to;
                }
            } else {
                proof {
                    lemma_plain(n);
                }
                cur = n;
                pos += 1;
            }
        }
        *stop = len;
        let row = (cur & ROW_MASK) as usize;
        let n = self.trans[row + self.stride - 2];
        if n & F_MATCH != 0 {
            Walk::End(Some((len, n & F_TAIL != 0)))
        } else {
            Walk::End(mat)
        }
    }

    /// The reverse walk from `hi` down to `lo` in entry `e`: [`Table::rev`]
    /// with no match yet.
    #[inline(always)]
    pub(crate) fn search_rev(&self, subject: &[u8], lo: usize, hi: usize, e: u32) -> (r: Option<usize>)
        requires
            self.wf(),
            self.entry_ok(e),
            lo <= hi <= subject@.len(),
        ensures
            r matches Some(b) ==> lo <= b <= hi,
            r matches Some(b) ==> self.rev(subject@, lo as int, hi as int, e, None) == Some(b as int),
            r is None ==> self.rev(subject@, lo as int, hi as int, e, None) is None,
    {
        let ghost s = subject@;
        let ghost e0 = e;
        let mut mat: Option<usize> = None;
        let mut cur = e;
        let mut pos = hi;
        while pos > lo
            invariant
                self.wf(),
                self.entry_ok(cur),
                lo <= pos <= hi <= s.len(),
                e0 == e,
                s == subject@,
                mat matches Some(m) ==> pos <= m <= hi,
                self.rev(s, lo as int, hi as int, e0, None) == self.rev(s, lo as int, pos as int, cur, opt1(mat)),
            decreases pos - lo,
        {
            let row = (cur & ROW_MASK) as usize;
            let c = self.classes[subject[pos - 1] as usize] as usize;
            let n = self.trans[row + c];
            proof {
                assert(self.entry_ok(self.trans@[row + c]));
            }
            if n & F_DEAD != 0 {
                return mat;
            }
            if n & F_MATCH != 0 {
                mat = Some(pos);
            }
            cur = n;
            pos -= 1;
        }
        let row = (cur & ROW_MASK) as usize;
        let c = if lo > 0 {
            self.classes[subject[lo - 1] as usize] as usize
        } else {
            self.stride - 2
        };
        if self.trans[row + c] & F_MATCH != 0 {
            Some(lo)
        } else {
            mat
        }
    }
}

/// Where [`Table::search_fwd`] stopped.
#[derive(Clone, Copy, Debug)]
#[verifier::allow(autoderive_clone_without_spec)]
pub(crate) enum Walk {
    /// The walk's answer: the match's end and tail flag, or none.
    End(Option<(usize, bool)>),
    /// Back in the unanchored start state at this position, with no match.
    Restart(usize),
}

impl Walk {
    /// The walk answer for native code that returned `end` with `slot0` its
    /// slot 0, which a match that took the final newline sets.
    pub(crate) fn of_native(end: Option<usize>, slot0: usize) -> Walk {
        match end {
            Some(e) => Walk::End(Some((e, slot0 != crate::options::UNSET))),
            None => Walk::End(None),
        }
    }
}

/// `m` as a ghost position.
pub(crate) open spec fn opt(m: Option<(usize, bool)>) -> Option<(int, bool)> {
    match m {
        Some((v, t)) => Some((v as int, t)),
        None => None,
    }
}

/// `m` as a ghost position.
pub(crate) open spec fn opt1(m: Option<usize>) -> Option<int> {
    match m {
        Some(v) => Some(v as int),
        None => None,
    }
}

/// An entry below [`SPECIAL`] has no flag.
proof fn lemma_plain(n: u32)
    requires
        n < SPECIAL,
    ensures
        n & F_DEAD == 0,
        n & F_MATCH == 0,
        n & F_RUN == 0,
        n & F_START == 0,
{
    assert(n & F_DEAD == 0 && n & F_MATCH == 0 && n & F_RUN == 0 && n & F_START == 0) by (bit_vector)
        requires
            n < 0x0800_0000u32,
    ;
}

/// A run's entry has neither [`F_DEAD`] nor [`F_MATCH`].
proof fn lemma_run_flags(e: u32)
    requires
        e & (F_DEAD | F_MATCH) == 0,
    ensures
        e & F_DEAD == 0,
        e & F_MATCH == 0,
{
    assert(e & F_DEAD == 0 && e & F_MATCH == 0) by (bit_vector)
        requires
            e & (0x2000_0000u32 | 0x8000_0000u32) == 0,
    ;
}

/// The walk over a run's units, none of them an exit, comes back to the
/// same entry with no match at each: skipping them is the same walk.
proof fn lemma_run(t: &Table, s: Seq<u8>, from: int, to: int, e: u32, mat: Option<(int, bool)>)
    requires
        t.wf(),
        t.entry_ok(e),
        e & F_RUN != 0,
        0 <= from <= to <= s.len(),
        forall|p: int| from <= p < to ==> !exits(t.runs@[t.run_index(row_of(e))], #[trigger] s[p]),
    ensures
        t.fwd(s, from, e, mat) == t.fwd(s, to, e, mat),
    decreases to - from,
{
    if from < to {
        assert(t.run_ok(e));
        lemma_run_flags(e);
        let b = s[from];
        assert(!exits(t.runs@[t.run_index(row_of(e))], b));
        assert(t.next(e, t.classes[b as int] as int) == e);
        lemma_run(t, s, from + 1, to, e, mat);
    }
}

/// The walk over units that each take `e`, neither dead nor a match, back
/// to itself is the same walk from after them.
proof fn lemma_skip(t: &Table, s: Seq<u8>, from: int, to: int, e: u32, mat: Option<(int, bool)>)
    requires
        e & (F_DEAD | F_MATCH) == 0,
        0 <= from <= to <= s.len(),
        forall|p: int| from <= p < to ==> t.next(e, t.classes[#[trigger] s[p] as int] as int) == e,
    ensures
        t.fwd(s, from, e, mat) == t.fwd(s, to, e, mat),
    decreases to - from,
{
    if from < to {
        lemma_run_flags(e);
        assert(t.next(e, t.classes[s[from] as int] as int) == e);
        lemma_skip(t, s, from + 1, to, e, mat);
    }
}

/// [`exits`], computed.
fn exit_has(x: Exit, b: u8) -> (r: bool)
    ensures
        r == exits(x, b),
{
    match x {
        Exit::Zero => false,
        Exit::One(a) => b == a,
        Exit::Two(a, c) => b == a || b == c,
        Exit::Three(a, c, d) => b == a || b == c || b == d,
        Exit::High => b >= 0x80,
    }
}

/// The first unit at or above 0x80 in `hay`, 32 units at a time: their OR
/// has bit 7 clear when none of them is.
#[inline(always)]
fn find_high(hay: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i < hay@.len() && hay@[i as int] >= 0x80,
        forall|p: int| 0 <= p < (match r { Some(i) => i as int, None => hay@.len() as int }) ==> #[trigger] hay@[p] < 0x80,
{
    let len = hay.len();
    let mut at: usize = 0;
    while len - at >= 32
        invariant
            at <= len == hay@.len(),
            forall|p: int| 0 <= p < at ==> #[trigger] hay@[p] < 0x80,
        decreases len - at,
    {
        let block = vstd::slice::slice_subrange(hay, at, at + 32);
        let mut acc: u8 = 0;
        let mut j: usize = 0;
        while j < 32
            invariant
                j <= 32,
                block@.len() == 32,
                acc < 0x80 ==> forall|p: int| 0 <= p < j ==> #[trigger] block@[p] < 0x80,
            decreases 32 - j,
        {
            let u = block[j];
            proof {
                lemma_or_low(acc, u);
            }
            acc |= u;
            j += 1;
        }
        if acc >= 0x80 {
            break;
        }
        proof {
            assert forall|p: int| 0 <= p < at + 32 implies #[trigger] hay@[p] < 0x80 by {
                if p >= at {
                    assert(hay@[p] == block@[p - at]);
                }
            }
        }
        at += 32;
    }
    while at < len
        invariant
            at <= len == hay@.len(),
            forall|p: int| 0 <= p < at ==> #[trigger] hay@[p] < 0x80,
        decreases len - at,
    {
        if hay[at] >= 0x80 {
            return Some(at);
        }
        at += 1;
    }
    None
}

/// An OR with bit 7 clear has it clear in both.
proof fn lemma_or_low(a: u8, b: u8)
    ensures
        (a | b) < 0x80 ==> a < 0x80 && b < 0x80,
{
    assert((a | b) < 0x80 ==> a < 0x80 && b < 0x80) by (bit_vector);
}

/// A word unit for `\b` (ASCII, as regex-automata's `is_word_byte`).
pub(crate) open spec fn word_spec(b: u8) -> bool {
    (b'0' <= b && b <= b'9') || (b'A' <= b && b <= b'Z') || (b'a' <= b && b <= b'z') || b == b'_'
}

/// [`word_spec`], computed.
fn is_word(b: u8) -> (r: bool)
    ensures
        r == word_spec(b),
{
    (b'0' <= b && b <= b'9') || (b'A' <= b && b <= b'Z') || (b'a' <= b && b <= b'z') || b == b'_'
}

/// The start kind for the unit `b` next to a search (regex-automata's
/// `StartByteMap` with the line terminator `newline`).
/// [`kind_of`]'s kind.
pub(crate) open spec fn kind_spec(b: u8, newline: u8) -> int {
    if b == 10 {
        K_LF as int
    } else if b == 13 {
        K_CR as int
    } else if word_spec(b) {
        K_WORD as int
    } else if b == newline {
        K_CUSTOM as int
    } else {
        K_NONWORD as int
    }
}

pub(crate) fn kind_of(b: u8, newline: u8) -> (r: usize)
    ensures
        r < KINDS,
        r as int == kind_spec(b, newline),
{
    if b == b'\n' {
        K_LF
    } else if b == b'\r' {
        K_CR
    } else if is_word(b) {
        K_WORD
    } else if b == newline {
        K_CUSTOM
    } else {
        K_NONWORD
    }
}

/// A match-only search's DFAs: forward for the end, reverse for the start.
#[derive(Debug)]
pub(crate) struct Dense {
    pub(crate) fwd: Table,
    pub(crate) rev: Table,
    /// Every match starts at the search's start (regex-automata's
    /// `is_always_start_anchored`): the reverse walk is not needed.
    pub(crate) always_anchored: bool,
    /// The line terminator, for the start kinds.
    pub(crate) newline: u8,
    /// The forward table's unanchored starts are one entry, and the reverse
    /// table's anchored starts are one entry: a search needs no start kind.
    pub(crate) fwd_one_start: bool,
    pub(crate) rev_one_start: bool,
}

/// The start entry [`Dense::lowered`] lowers the forward table from: a
/// search from 0's, unanchored or `anchored`.
pub(crate) open spec fn lowered_start_spec(anchored: bool) -> int {
    if anchored {
        KINDS + K_TEXT
    } else {
        K_TEXT as int
    }
}

/// [`lowered_start_spec`], computed.
#[inline(always)]
pub(crate) fn lowered_start(anchored: bool) -> (r: usize)
    ensures
        r < 12,
        r == lowered_start_spec(anchored),
{
    if anchored {
        KINDS + K_TEXT
    } else {
        K_TEXT
    }
}

/// What [`Dense::find`] found.
#[derive(Clone, Copy, Debug)]
#[verifier::allow(autoderive_clone_without_spec)]
pub(crate) enum Found {
    /// The match `start..end`, and whether it took the subject's final
    /// newline for a tail `$` ([`F_TAIL`]).
    Match(usize, usize, bool),
    NoMatch,
    /// The reverse walk found no start (never, for tables [`build_for`]
    /// made): the meta engine answers.
    Unknown,
    /// No match starts before this position, where the walk is a fresh
    /// unanchored search again.
    Restart(usize),
}

impl Dense {
    pub(crate) open spec fn wf(&self) -> bool {
        &&& self.fwd.wf()
        &&& self.rev.wf()
        &&& self.fwd_one_start ==> one_start(&self.fwd, 0)
        &&& self.rev_one_start ==> one_start(&self.rev, KINDS as int)
    }

    /// An unanchored search starts in a run in every start kind: the walk
    /// skips to the next unit that can start a match with `memchr`, as fast
    /// as the meta engine's prefilter or faster. A start that is not a run
    /// is walked a unit at a time, where the meta engine's prefilter skips
    /// (`(?i)(bot|crawler|spider)`), so such a search keeps the meta engine.
    pub(crate) fn scans_fast(&self) -> bool {
        let mut k: usize = 0;
        while k < KINDS
            decreases KINDS - k,
        {
            if self.fwd.starts[k] & F_RUN == 0 {
                return false;
            }
            k += 1;
        }
        true
    }

    /// The leftmost-first match from `from` (only there when `anchored`),
    /// as regex-automata's DFA regex finds it: the forward walk's end,
    /// then, unless the search is anchored or the match empty at `from`,
    /// the reverse walk's start from that end, anchored. Unanchored, a walk
    /// back in the start state with no match at a position from
    /// `restart_from` on (`usize::MAX`: none) stops there
    /// ([`Found::Restart`]), for a prefilter to move the search on. The
    /// forward walk read the units `from..stop`.
    #[inline(always)]
    pub(crate) fn find(&self, subject: &[u8], from: usize, anchored: bool, restart_from: usize, stop: &mut usize) -> (r: Found)
        requires
            self.wf(),
            from <= subject@.len(),
            subject@.len() < usize::MAX,
        ensures
            from <= *final(stop) <= subject@.len(),
            r matches Found::Match(b, e, _) ==> from <= b <= e <= subject@.len(),
            r matches Found::Match(b, _, _) ==> (anchored || self.always_anchored) ==> b == from,
            r matches Found::Restart(p) ==> restart_from <= p && !anchored && from < p <= subject@.len(),
    {
        let k = self.start_index(subject, from, anchored);
        let w = self.fwd.search_fwd(subject, from, self.fwd.starts[k], if anchored { usize::MAX } else { restart_from }, self.newline, stop);
        self.finish(subject, from, anchored, w)
    }

    /// The forward table lowered to JIT1's program for a search from 0,
    /// unanchored or `anchored` (start [`lowered_start`]), when its start
    /// state is not a run (a run's `memchr` beats the encoder's scan) and it
    /// lowers. Its search from any start answers as the walk from there in
    /// that start entry ([`super::native::lower_dense`]).
    pub(crate) fn lowered(&self, anchored: bool) -> (r: Option<super::native::Program>)
        ensures
            r matches Some(p) ==> p.wf(),
    {
        let k = lowered_start(anchored);
        if self.fwd.starts[k] & F_RUN != 0 {
            return None;
        }
        super::native::lower_dense(&self.fwd, k, self.newline)
    }

    /// The walk of a search from `from`, unanchored or `anchored`, starts in
    /// the entry [`Dense::lowered`] lowers the forward table from, so the
    /// table's native code answers as the walk there (`lower_dense`'s JS4
    /// holds for every start): every search from 0, and every unanchored
    /// search of a table whose unanchored starts are one entry (#1337).
    #[inline(always)]
    pub(crate) fn native_start(&self, subject: &[u8], from: usize, anchored: bool) -> (r: bool)
        requires
            self.wf(),
            from <= subject@.len(),
        ensures
            r ==> self.fwd.starts[(if anchored { KINDS as int } else { 0 }) + (if from == 0 {
                K_TEXT as int
            } else {
                kind_spec(subject@[from - 1], self.newline)
            })] == self.fwd.starts[lowered_start_spec(anchored)],
    {
        // A table whose unanchored starts are one entry needs no start kind.
        if !anchored && self.fwd_one_start {
            proof {
                if from > 0 {
                    let k = kind_spec(subject@[from - 1], self.newline);
                    assert(0 <= k < KINDS);
                    assert(self.fwd.starts[0 + k] == self.fwd.starts[0]);
                }
            }
            return true;
        }
        let k = self.start_index(subject, from, anchored);
        self.fwd.starts[k] == self.fwd.starts[lowered_start(anchored)]
    }

    /// The start entry of a search from `from` (`Table::starts`): the start
    /// kind of the unit before it, unanchored or anchored.
    #[inline(always)]
    pub(crate) fn start_index(&self, subject: &[u8], from: usize, anchored: bool) -> (r: usize)
        requires
            self.wf(),
            from <= subject@.len(),
        ensures
            r < 12,
            anchored ==> r >= KINDS,
            !anchored ==> r < KINDS,
            self.fwd.starts[r as int] == self.fwd.starts[(if anchored { KINDS as int } else { 0 }) + (if from == 0 {
                K_TEXT as int
            } else {
                kind_spec(subject@[from - 1], self.newline)
            })],
    {
        let kind = if from == 0 || !anchored && self.fwd_one_start {
            K_TEXT
        } else {
            kind_of(subject[from - 1], self.newline)
        };
        proof {
            if from > 0 && !anchored && self.fwd_one_start {
                let k = kind_spec(subject@[from - 1], self.newline);
                assert(0 <= k < KINDS);
                assert(self.fwd.starts[0 + k] == self.fwd.starts[0]);
            }
        }
        if anchored {
            kind + KINDS
        } else {
            kind
        }
    }

    /// [`Dense::find`] after its forward walk, which answered `w`: the
    /// match from the walk's end and, unless the search is anchored or the
    /// match empty at `from`, the reverse walk's start.
    #[inline(always)]
    pub(crate) fn finish(&self, subject: &[u8], from: usize, anchored: bool, w: Walk) -> (r: Found)
        requires
            self.wf(),
            from <= subject@.len(),
            w matches Walk::End(m) ==> (m matches Some((end, _)) ==> from <= end <= subject@.len()),
            w matches Walk::Restart(p) ==> from < p <= subject@.len(),
        ensures
            r matches Found::Match(b, e, _) ==> from <= b <= e <= subject@.len(),
            r matches Found::Match(b, _, _) ==> (anchored || self.always_anchored) ==> b == from,
            r matches Found::Restart(p) ==> w == Walk::Restart(p),
    {
        let len = subject.len();
        let (end, tail) = match w {
            Walk::End(Some(m)) => m,
            Walk::End(None) => return Found::NoMatch,
            Walk::Restart(p) => return Found::Restart(p),
        };
        if end == from || anchored || self.always_anchored {
            return Found::Match(from, end, tail);
        }
        let kind = if end < len && !self.rev_one_start {
            kind_of(subject[end], self.newline)
        } else {
            K_TEXT
        };
        match self.rev.search_rev(subject, from, end, self.rev.starts[kind + KINDS]) {
            Some(b) => Found::Match(b, end, tail),
            None => Found::Unknown,
        }
    }
}

// ---- Construction ----

/// A DFA state while the tables are built: regex-automata's
/// `determinize::State`, the NFA states in priority order with the looks
/// known to hold (`have`, only when some are needed), the looks the NFA
/// states wait on (`need`), whether the unit before was a word unit, and
/// whether the state is a match state.
#[derive(Debug)]
struct Key {
    ids: Vec<u32>,
    have: u8,
    need: u8,
    word: bool,
    is_match: bool,
    /// The match took the final newline for a tail `$` ([`F_TAIL`]).
    tail: bool,
}

/// The NFA's look facts that decide which start facts are set.
#[derive(Clone, Copy)]
#[verifier::allow(autoderive_clone_without_spec)]
struct Looks {
    /// `\A` or `\z` (`contains_anchor_haystack`).
    haystack: bool,
    /// A line anchor (`contains_anchor_line`).
    line: bool,
    /// A word boundary (`contains_word`).
    word: bool,
}

/// The construction's scratch state: the closure's stack, the set being
/// filled (the generation stamps of the NFA states in it), and the work
/// left.
struct Scratch {
    stack: Vec<u32>,
    seen: Vec<u32>,
    generation: u32,
    fuel: u64,
}

/// The NFA's states are in range and every id fits in a `u32`.
pub(crate) open spec fn nfa_ok(nodes: Seq<Node>) -> bool {
    &&& super::onepass::nodes_wf(nodes)
    &&& nodes.len() <= MAX_NODES
}

/// The threads of an NFA: each state, tagged or not.
pub(crate) open spec fn threads(nodes: Seq<Node>) -> int {
    2 * (nodes.len() as int)
}

/// Every id of `ids` is below `n`: a thread, when `n` is [`threads`].
spec fn ids_ok(ids: Seq<u32>, n: int) -> bool {
    forall|i: int| 0 <= i < ids.len() ==> (#[trigger] ids[i] as int) < n
}

spec fn keys_ok(keys: Seq<Key>, n: int) -> bool {
    forall|k: int| 0 <= k < keys.len() ==> ids_ok((#[trigger] keys[k]).ids@, n)
}

/// A list of distinct threads below `n` is no longer than `n`.
proof fn lemma_distinct_len(s: Seq<u32>, n: int)
    requires
        0 <= n,
        s.no_duplicates(),
        ids_ok(s, n),
    ensures
        s.len() <= n,
{
    let m = s.map_values(|x: u32| x as int);
    assert(m.no_duplicates()) by {
        assert forall|x: int, y: int| 0 <= x < m.len() && 0 <= y < m.len() && x != y implies m[x] != m[y] by {
            assert(s[x] != s[y]);
        }
    }
    m.unique_seq_to_set();
    let r = vstd::set_lib::set_int_range(0, n);
    vstd::set_lib::lemma_int_range(0, n);
    assert(m.to_set().subset_of(r)) by {
        assert forall|v: int| #[trigger] m.to_set().contains(v) implies r.contains(v) by {
            let k = choose|k: int| 0 <= k < m.len() && m[k] == v;
            assert(s[k] < n);
        }
    }
    vstd::set_lib::lemma_len_subset(m.to_set(), r);
}

/// The thread of NFA state `state` with tag `tag`.
spec fn thread(state: usize, tag: int) -> u32 {
    (2 * (state as int) + tag) as u32
}

/// The look bit a `Look` state waits on ([`need_of`]).
spec fn bit_of(repr: u32) -> u8 {
    match super::onepass_walk::look_bit_spec(repr) {
        Some(x) => x,
        None => 0,
    }
}

/// The threads a `Union` pushes after its first alternate, the last first.
spec fn pushed(alts: Seq<usize>, tag: int) -> Seq<u32> {
    Seq::new((alts.len() - 1) as nat, |m: int| thread(alts[alts.len() - 1 - m], tag))
}

/// [`Scratch::closure`]'s walk from the thread `cur` (or the top of
/// `stack`) under the looks `have`, adding to `set` the threads it reaches
/// that `set` does not hold, in the order it reaches them.
spec fn walk(nodes: Seq<Node>, tail: Option<usize>, have: u8, cur: Option<u32>, stack: Seq<u32>, set: Seq<u32>) -> Seq<u32>
    decreases
        (if set.len() < threads(nodes) {
            threads(nodes) - set.len()
        } else {
            0
        }),
        stack.len() + (if cur is Some {
            1int
        } else {
            0int
        }),
{
    if cur is None && stack.len() == 0 {
        set
    } else {
        let id: u32 = match cur {
            Some(i) => i,
            None => stack.last(),
        };
        let rest = if cur is Some {
            stack
        } else {
            stack.drop_last()
        };
        if set.contains(id) {
            walk(nodes, tail, have, None, rest, set)
        } else if set.len() >= threads(nodes) {
            set
        } else {
            let set1 = set.push(id);
            let tag = (id % 2) as int;
            match nodes[(id / 2) as int] {
                Node::Look(repr, next) => if have & bit_of(repr) != 0 {
                    walk(nodes, tail, have, Some(thread(next, tag)), rest, set1)
                } else {
                    walk(nodes, tail, have, None, rest, set1)
                },
                Node::Union(alts) => if alts@.len() > 0 {
                    walk(nodes, tail, have, Some(thread(alts@[0], tag)), rest + pushed(alts@, tag), set1)
                } else {
                    walk(nodes, tail, have, None, rest, set1)
                },
                Node::Capture(slot, next) => walk(
                    nodes,
                    tail,
                    have,
                    Some(
                        thread(
                            next,
                            if tail == Some(slot) {
                                1
                            } else {
                                tag
                            },
                        ),
                    ),
                    rest,
                    set1,
                ),
                _ => walk(nodes, tail, have, None, rest, set1),
            }
        }
    }
}

/// The closures of `seeds` in order under the looks `have`, each adding
/// to the set the ones before it made.
spec fn closes(nodes: Seq<Node>, tail: Option<usize>, seeds: Seq<u32>, have: u8, set: Seq<u32>) -> Seq<u32>
    decreases seeds.len(),
{
    if seeds.len() == 0 {
        set
    } else {
        closes(nodes, tail, seeds.drop_first(), have, walk(nodes, tail, have, Some(seeds[0]), seq![], set))
    }
}

impl Scratch {
    spec fn inv(&self, n: int) -> bool {
        &&& self.seen@.len() == n
        &&& self.seen@.len() <= 2 * MAX_NODES
        &&& ids_ok(self.stack@, n)
        &&& forall|i: int| 0 <= i < self.seen@.len() ==> #[trigger] self.seen@[i] <= self.generation
    }

    /// The stamps mark exactly the threads of `set`, which are distinct.
    spec fn holds(&self, set: Seq<u32>) -> bool {
        &&& set.no_duplicates()
        &&& ids_ok(set, self.seen@.len() as int)
        &&& forall|i: int| 0 <= i < self.seen@.len() ==> (#[trigger] self.seen@[i] == self.generation) == set.contains(i as u32)
    }

    /// A fresh set: no NFA state is in it.
    fn clear(&mut self) -> (r: Option<()>)
        requires
            old(self).inv(old(self).seen@.len() as int),
        ensures
            final(self).inv(old(self).seen@.len() as int),
            final(self).fuel <= old(self).fuel,
            final(self).seen@.len() == old(self).seen@.len(),
            r is Some ==> final(self).holds(seq![]),
    {
        if self.generation == u32::MAX {
            return None;
        }
        self.generation += 1;
        proof {
            assert forall|i: int| 0 <= i < self.seen@.len() implies (#[trigger] self.seen@[i] == self.generation) == seq![].contains(
                i as u32,
            ) by {
                assert(self.seen@[i] < self.generation);
            }
        }
        Some(())
    }

    /// Spends one unit of work.
    fn spend(&mut self) -> (r: Option<()>)
        ensures
            r is Some ==> final(self).fuel < old(self).fuel,
            final(self).fuel <= old(self).fuel,
            final(self).stack@ == old(self).stack@,
            final(self).seen@ == old(self).seen@,
            final(self).generation == old(self).generation,
    {
        if self.fuel == 0 {
            return None;
        }
        self.fuel -= 1;
        Some(())
    }

    /// Adds `id` to the set `set`, as `SparseSet::insert`: `false` when it
    /// is in it already.
    fn insert(&mut self, id: u32, set: &mut Vec<u32>) -> (r: bool)
        requires
            old(self).inv(old(self).seen@.len() as int),
            (id as int) < old(self).seen@.len(),
            old(self).holds(old(set)@),
        ensures
            final(self).inv(old(self).seen@.len() as int),
            final(self).holds(final(set)@),
            ids_ok(final(set)@, old(self).seen@.len() as int),
            final(self).fuel == old(self).fuel,
            final(self).stack@ == old(self).stack@,
            final(self).seen@.len() == old(self).seen@.len(),
            r == !old(set)@.contains(id),
            final(set)@ == (if r {
                old(set)@.push(id)
            } else {
                old(set)@
            }),
    {
        let i = id as usize;
        if self.seen[i] == self.generation {
            assert(old(set)@.contains(id)) by {
                assert(id as int as u32 == id);
            }
            return false;
        }
        proof {
            assert(!old(set)@.contains(id)) by {
                if old(set)@.contains(id) {
                    assert(self.seen@[id as int] == self.generation);
                }
            }
        }
        self.seen.set(i, self.generation);
        set.push(id);
        proof {
            let s = set@;
            assert(s == old(set)@.push(id));
            assert(s.no_duplicates()) by {
                assert forall|x: int, y: int| 0 <= x < s.len() && 0 <= y < s.len() && x != y implies s[x] != s[y] by {
                    if x < s.len() - 1 && y < s.len() - 1 {
                        assert(old(set)@[x] != old(set)@[y]);
                    } else if x == s.len() - 1 {
                        assert(old(set)@.contains(s[y]) || y == s.len() - 1);
                    } else {
                        assert(old(set)@.contains(s[x]));
                    }
                }
            }
            assert forall|j: int| 0 <= j < self.seen@.len() implies (#[trigger] self.seen@[j] == self.generation) == s.contains(
                j as u32,
            ) by {
                let o = old(set)@;
                assert(j as u32 as int == j);
                assert(old(self).seen@[j] == old(self).generation <==> o.contains(j as u32));
                if j != i as int {
                    assert(old(self).seen@[j] == self.seen@[j]);
                    assert(j as u32 != id);
                    if s.contains(j as u32) {
                        let k = choose|k: int| 0 <= k < s.len() && s[k] == j as u32;
                        assert(k < s.len() - 1);
                        assert(o[k] == j as u32);
                        assert(o.contains(j as u32));
                    }
                    if o.contains(j as u32) {
                        let k = choose|k: int| 0 <= k < o.len() && o[k] == j as u32;
                        assert(s[k] == j as u32);
                        assert(s.contains(j as u32));
                    }
                } else {
                    assert(s[s.len() - 1] == id);
                    assert(j as u32 == id);
                    assert(s.contains(j as u32));
                }
            }
        }
        true
    }

    /// The epsilon closure of the thread `start` under the looks `have`,
    /// added to `set` in priority order (`determinize::epsilon_closure`).
    /// A thread is an NFA state and a tag (`2 * state + tag`): the tag is
    /// set once the thread passes the capture of slot `tail` (the synthetic
    /// group's start), so a match it reaches took the final newline.
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    #[verifier::spinoff_prover]
    fn closure(&mut self, nodes: &[Node], tail: Option<usize>, start: u32, have: u8, set: &mut Vec<u32>) -> (r: Option<()>)
        requires
            nfa_ok(nodes@),
            old(self).inv(threads(nodes@)),
            (start as int) < threads(nodes@),
            old(self).holds(old(set)@),
        ensures
            final(self).inv(threads(nodes@)),
            final(self).holds(final(set)@),
            ids_ok(final(set)@, threads(nodes@)),
            final(self).fuel <= old(self).fuel,
            r is Some ==> final(set)@ == walk(nodes@, tail, have, Some(start), seq![], old(set)@),
    {
        let n = nodes.len();
        let ghost w = walk(nodes@, tail, have, Some(start), seq![], old(set)@);
        if !is_epsilon(&nodes[(start / 2) as usize]) {
            let ghost before = set@;
            let added = self.insert(start, set);
            proof {
                assert(walk(nodes@, tail, have, None, seq![], set@) == set@);
                if added {
                    lemma_distinct_len(set@, threads(nodes@));
                    assert(before.len() < threads(nodes@));
                }
            }
            return Some(());
        }
        self.stack.clear();
        // The thread the walk is at (`None`: take the next from the stack).
        let mut cur: Option<u32> = Some(start);
        loop
            invariant
                nfa_ok(nodes@),
                n == nodes@.len(),
                self.inv(2 * n),
                self.holds(set@),
                ids_ok(set@, 2 * n),
                cur matches Some(i) ==> (i as int) < 2 * n,
                self.fuel <= old(self).fuel,
                walk(nodes@, tail, have, cur, self.stack@, set@) == w,
                w == walk(nodes@, tail, have, Some(start), seq![], old(set)@),
            decreases self.fuel,
        {
            let ghost top = self.fuel;
            let ghost cur0 = cur;
            let ghost stack0 = self.stack@;
            self.spend()?;
            let id = match cur {
                Some(i) => i,
                None => match self.stack.pop() {
                    Some(i) => i,
                    None => {
                        assert(stack0.len() == 0);
                        assert(cur0 is None);
                        assert(walk(nodes@, tail, have, cur0, stack0, set@) == set@);
                        assert(set@ == w);
                        return Some(());
                    },
                },
            };
            cur = None;
            let ghost rest = self.stack@;
            let ghost set0 = set@;
            if !self.insert(id, set) {
                assert(walk(nodes@, tail, have, cur0, stack0, set0) == walk(nodes@, tail, have, None, rest, set0));
                continue;
            }
            proof {
                lemma_distinct_len(set@, threads(nodes@));
                assert(set0.len() < threads(nodes@));
            }
            let state = (id / 2) as usize;
            let tag = id % 2;
            proof {
                assert(super::onepass::node_wf(nodes@[state as int], n as nat));
            }
            match &nodes[state] {
                Node::Look(repr, next) => {
                    let bit = look_bit(*repr).unwrap_or(0);
                    if have & bit != 0 {
                        cur = Some(2 * (*next as u32) + tag);
                    }
                },
                Node::Union(alts) => {
                    if !alts.is_empty() {
                        // The alternates after the first, last first, so the
                        // second is taken next.
                        let mut j = alts.len();
                        while j > 1
                            invariant
                                1 <= j <= alts@.len(),
                                forall|m: int| 0 <= m < alts@.len() ==> (#[trigger] alts@[m]) < n,
                                n == nodes@.len() <= MAX_NODES,
                                tag < 2,
                                self.inv(2 * n),
                                self.holds(set@),
                                ids_ok(set@, 2 * n),
                                self.fuel < top,
                                top <= old(self).fuel,
                                self.stack@ == rest + Seq::new(
                                    (alts@.len() - j) as nat,
                                    |m: int| thread(alts@[alts@.len() - 1 - m], tag as int),
                                ),
                            decreases j,
                        {
                            self.spend()?;
                            j -= 1;
                            let ghost st = self.stack@;
                            self.stack.push(2 * (alts[j] as u32) + tag);
                            assert(self.stack@ =~= rest + Seq::new(
                                (alts@.len() - j) as nat,
                                |m: int| thread(alts@[alts@.len() - 1 - m], tag as int),
                            ));
                        }
                        cur = Some(2 * (alts[0] as u32) + tag);
                        assert(self.stack@ =~= rest + pushed(alts@, tag as int));
                    }
                },
                Node::Capture(slot, next) => {
                    let t = match tail {
                        Some(k) if *slot == k => 1,
                        _ => tag,
                    };
                    cur = Some(2 * (*next as u32) + t);
                },
                _ => {},
            }
        }
    }
}

/// A state the closure walks through (`State::is_epsilon`).
fn is_epsilon(node: &Node) -> (r: bool)
    ensures
        r == (*node is Look || *node is Union || *node is Capture),
{
    match node {
        Node::Look(..) | Node::Union(_) | Node::Capture(..) => true,
        Node::Ranges(_) | Node::Fail | Node::Match => false,
    }
}

/// The look bit of `node`, when it is a look.
fn need_of(node: &Node) -> (r: u8)
    ensures
        r == need_spec(*node),
{
    match node {
        Node::Look(repr, _) => look_bit(*repr).unwrap_or(0),
        _ => 0,
    }
}

/// [`need_of`].
spec fn need_spec(node: Node) -> u8 {
    match node {
        Node::Look(repr, _) => bit_of(repr),
        _ => 0,
    }
}

/// The threads of `set[..i]` a DFA state keeps ([`keep`]).
spec fn kept(nodes: Seq<Node>, set: Seq<u32>, i: int) -> Seq<u32>
    decreases i,
{
    if i <= 0 {
        seq![]
    } else if nodes[(set[i - 1] / 2) as int] is Capture {
        kept(nodes, set, i - 1)
    } else {
        kept(nodes, set, i - 1).push(set[i - 1])
    }
}

/// The looks the threads of `set[..i]` wait on ([`keep`]).
spec fn needs(nodes: Seq<Node>, set: Seq<u32>, i: int) -> u8
    decreases i,
{
    if i <= 0 {
        0
    } else if nodes[(set[i - 1] / 2) as int] is Capture {
        needs(nodes, set, i - 1)
    } else {
        needs(nodes, set, i - 1) | need_spec(nodes[(set[i - 1] / 2) as int])
    }
}

/// The set's threads a DFA state keeps (`determinize::add_nfa_states`):
/// all but captures, with the looks they need.
///
/// Union states are kept, as regex-automata 0.4.18 keeps them, and the
/// restarts rest on it (S-dn1-3): a start state's key begins with the
/// unanchored start's union, which only the prefix's own byte range leads
/// back to, so a state equal to a start state holds no thread from before
/// the position it is entered at. With unions dropped, a loop's state
/// could equal the start state: `a*b|cd|ef|gh` on `xaab` would restart at
/// 2 and 3 and report `3..4` where the VM reports `1..4`.
fn keep(nodes: &[Node], set: &[u32], ids: &mut Vec<u32>) -> (need: u8)
    requires
        nfa_ok(nodes@),
        ids_ok(set@, threads(nodes@)),
        old(ids)@.len() == 0,
    ensures
        ids_ok(final(ids)@, threads(nodes@)),
        final(ids)@ == kept(nodes@, set@, set@.len() as int),
        need == needs(nodes@, set@, set@.len() as int),
{
    let mut need: u8 = 0;
    let mut i: usize = 0;
    while i < set.len()
        invariant
            i <= set@.len(),
            ids_ok(set@, threads(nodes@)),
            ids_ok(ids@, threads(nodes@)),
            ids@ == kept(nodes@, set@, i as int),
            need == needs(nodes@, set@, i as int),
        decreases set@.len() - i,
    {
        let id = set[i];
        let node = &nodes[(id / 2) as usize];
        match node {
            Node::Capture(..) => {},
            _ => {
                need |= need_of(node);
                ids.push(id);
            },
        }
        i += 1;
    }
    need
}

/// The first of the ranges `list[j..]` that holds `b`: its state.
spec fn hit_from(list: Seq<(u8, u8, usize)>, j: int, b: u8) -> Option<usize>
    decreases list.len() - j,
{
    if j < 0 || j >= list.len() {
        None
    } else if list[j].0 <= b && b <= list[j].1 {
        Some(list[j].2)
    } else {
        hit_from(list, j + 1, b)
    }
}

/// The threads that `ids[i..]` step to on `b`, in priority order: each
/// `Ranges` thread's first range that holds `b`, to its state with the
/// thread's tag. A `Match` thread stops the lower ones unless `all`.
spec fn targets(nodes: Seq<Node>, ids: Seq<u32>, i: int, b: u8, all: bool) -> Seq<u32>
    decreases ids.len() - i,
{
    if i < 0 || i >= ids.len() {
        seq![]
    } else {
        let rest = targets(nodes, ids, i + 1, b, all);
        match nodes[(ids[i] / 2) as int] {
            Node::Match => if all {
                rest
            } else {
                seq![]
            },
            Node::Ranges(list) => match hit_from(list@, 0, b) {
                Some(to) => seq![thread(to, (ids[i] % 2) as int)] + rest,
                None => rest,
            },
            _ => rest,
        }
    }
}

/// The tag of the first `Match` thread of `ids[i..]`.
spec fn first_match(nodes: Seq<Node>, ids: Seq<u32>, i: int) -> Option<u32>
    decreases ids.len() - i,
{
    if i < 0 || i >= ids.len() {
        None
    } else if nodes[(ids[i] / 2) as int] is Match {
        Some(ids[i] % 2)
    } else {
        first_match(nodes, ids, i + 1)
    }
}

/// Whether a state with threads `ids` is a match state, and whether its
/// first match thread took the final newline.
spec fn match_spec(nodes: Seq<Node>, ids: Seq<u32>) -> (bool, bool) {
    (first_match(nodes, ids, 0) is Some, first_match(nodes, ids, 0) == Some(1u32))
}

/// The DFA state a key with no looks to resolve (`need == 0`) steps to
/// from the threads `seeds` (its [`targets`] on a unit), as [`next_key`]
/// computes it: the closures of `seeds` in order under the line start
/// when `nl` (the unit is the newline, and the NFA has line looks), the
/// kept threads and the looks they wait on, the word flag when `wd` (the
/// unit is a word unit, and the NFA has word looks) and a thread is left,
/// and the match `m` that the state's own threads give ([`match_spec`]).
spec fn is_succ(k: Key, nodes: Seq<Node>, tail: Option<usize>, seeds: Seq<u32>, nl: bool, wd: bool, m: (bool, bool)) -> bool {
    let have: u8 = if nl {
        LOOK_START_LINE
    } else {
        0
    };
    let set = closes(nodes, tail, seeds, have, seq![]);
    let need = needs(nodes, set, set.len() as int);
    &&& k.ids@ == kept(nodes, set, set.len() as int)
    &&& k.need == need
    &&& k.have == (if need == 0 {
        0u8
    } else {
        have
    })
    &&& k.word == (wd && set.len() > 0)
    &&& k.is_match == m.0
    &&& k.tail == m.1
}

/// [`is_succ`] for the state with threads `from` on the unit `b`.
spec fn succ_of(k: Key, nodes: Seq<Node>, tail: Option<usize>, from: Seq<u32>, b: u8, looks: Looks, newline: u8, all: bool) -> bool {
    is_succ(
        k,
        nodes,
        tail,
        targets(nodes, from, 0, b, all),
        looks.line && b == newline,
        looks.word && word_spec(b),
        match_spec(nodes, from),
    )
}

/// The looks a key's state holds once the unit `unit` (`None`: the end of
/// the subject) is seen, as [`next_key`] adds them: the end and the line
/// end at the end, the line end before a newline, and the word boundary or
/// its negation from the word flag and the unit.
spec fn have_on(key: Key, unit: Option<u8>, newline: u8) -> u8 {
    let h1 = match unit {
        None => key.have | (LOOK_END | LOOK_END_LINE),
        Some(b) => if b == newline {
            key.have | LOOK_END_LINE
        } else {
            key.have
        },
    };
    let uw = match unit {
        Some(b) => word_spec(b),
        None => false,
    };
    if key.word == uw {
        h1 | LOOK_NOT_WORD
    } else {
        h1 | LOOK_WORD
    }
}

/// The threads [`next_key`] steps from: a key whose threads wait on a look
/// the unit decides (`need`, and `have_on` adds one of them) has its
/// closures redone under those looks, in order; any other key's threads
/// are its own.
spec fn cur_of(nodes: Seq<Node>, tail: Option<usize>, key: Key, unit: Option<u8>, newline: u8) -> Seq<u32> {
    let have = have_on(key, unit, newline);
    if key.need != 0 && have & !key.have & key.need != 0 {
        closes(nodes, tail, key.ids@, have, seq![])
    } else {
        key.ids@
    }
}

/// The state [`next_key`] gives `key` on `unit`, in every case: the
/// state [`is_succ`] describes from the targets of [`cur_of`]'s threads on
/// the unit (none at the end of the subject), under the line start when
/// the unit is the newline, with the word flag when it is a word unit, and
/// the match those threads give ([`match_spec`]). For a key with no looks
/// to resolve and a unit it is [`succ_of`].
spec fn next_spec(k: Key, nodes: Seq<Node>, tail: Option<usize>, key: Key, unit: Option<u8>, looks: Looks, newline: u8, all: bool) -> bool {
    let cur = cur_of(nodes, tail, key, unit, newline);
    is_succ(
        k,
        nodes,
        tail,
        match unit {
            Some(b) => targets(nodes, cur, 0, b, all),
            None => seq![],
        },
        looks.line && unit == Some(newline),
        looks.word && (unit matches Some(b) && word_spec(b)),
        match_spec(nodes, cur),
    )
}

/// The DFA state after `key` on `unit` (`None`: the end of the subject), as
/// `determinize::next`: the looks the unit decides are added and the
/// closure redone if a thread waits on one; then each thread in priority
/// order steps on the unit, and a match stops the lower ones unless `all`
/// (regex-automata's `MatchKind::All`, the reverse DFA's). For a key with
/// no looks to resolve and a unit, it is [`succ_of`].
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
#[allow(clippy::too_many_arguments)]
#[verifier::spinoff_prover]
fn next_key(
    nodes: &[Node],
    tail: Option<usize>,
    key: &Key,
    unit: Option<u8>,
    looks: Looks,
    newline: u8,
    all: bool,
    sc: &mut Scratch,
    set2: &mut Vec<u32>,
) -> (r: Option<Key>)
    requires
        nfa_ok(nodes@),
        old(sc).inv(threads(nodes@)),
        ids_ok(key.ids@, threads(nodes@)),
    ensures
        final(sc).inv(threads(nodes@)),
        final(sc).fuel <= old(sc).fuel,
        r matches Some(k) ==> ids_ok(k.ids@, threads(nodes@)),
        r matches Some(k) ==> next_spec(k, nodes@, tail, *key, unit, looks, newline, all),
        r matches Some(k) ==> (unit matches Some(b) ==> (key.need == 0 ==> succ_of(k, nodes@, tail, key.ids@, b, looks, newline, all))),
{
    let n = nodes.len();
    let mut set1: Vec<u32> = Vec::new();
    let mut redo = false;
    let ghost have_s = have_on(*key, unit, newline);
    if key.need != 0 {
        let mut have = key.have;
        match unit {
            None => {
                have |= LOOK_END | LOOK_END_LINE;
            },
            Some(b) => {
                if b == newline {
                    have |= LOOK_END_LINE;
                }
            },
        }
        let unit_word = match unit {
            Some(b) => is_word(b),
            None => false,
        };
        if key.word == unit_word {
            have |= LOOK_NOT_WORD;
        } else {
            have |= LOOK_WORD;
        }
        assert(have == have_s);
        if have & !key.have & key.need != 0 {
            redo = true;
            sc.clear()?;
            proof {
                assert(key.ids@.subrange(0, key.ids@.len() as int) =~= key.ids@);
            }
            let mut i: usize = 0;
            while i < key.ids.len()
                invariant
                    i <= key.ids@.len(),
                    closes(nodes@, tail, key.ids@.subrange(i as int, key.ids@.len() as int), have, set1@) == closes(
                        nodes@,
                        tail,
                        key.ids@,
                        have,
                        seq![],
                    ),
                    nfa_ok(nodes@),
                    n == nodes@.len(),
                    sc.inv(2 * n),
                    sc.holds(set1@),
                    ids_ok(key.ids@, 2 * n),
                    ids_ok(set1@, 2 * n),
                    sc.fuel <= old(sc).fuel,
                decreases key.ids@.len() - i,
            {
                let ghost before = set1@;
                sc.closure(nodes, tail, key.ids[i], have, &mut set1)?;
                proof {
                    let rest = key.ids@.subrange(i as int, key.ids@.len() as int);
                    assert(rest.drop_first() =~= key.ids@.subrange(i + 1, key.ids@.len() as int));
                    assert(rest[0] == key.ids@[i as int]);
                }
                i += 1;
            }
            proof {
                assert(key.ids@.subrange(key.ids@.len() as int, key.ids@.len() as int) =~= Seq::<u32>::empty());
            }
        }
    }
    let cur: &Vec<u32> = if redo {
        &set1
    } else {
        &key.ids
    };
    proof {
        assert(cur@ == cur_of(nodes@, tail, *key, unit, newline));
    }
    let mut next_have: u8 = 0;
    if looks.line {
        if let Some(b) = unit {
            if b == newline {
                next_have = LOOK_START_LINE;
            }
        }
    }
    sc.clear()?;
    // The caller's buffer, so a row's successors reuse one allocation.
    set2.clear();
    proof {
        assert(set2@ =~= seq![]);
    }
    let mut is_match = false;
    let mut is_tail = false;
    let mut i: usize = 0;
    while i < cur.len()
        invariant
            nfa_ok(nodes@),
            n == nodes@.len(),
            sc.inv(2 * n),
            sc.holds(set2@),
            ids_ok(cur@, 2 * n),
            ids_ok(set2@, 2 * n),
            sc.fuel <= old(sc).fuel,
            i <= cur@.len(),
            unit matches Some(b) ==> closes(nodes@, tail, targets(nodes@, cur@, i as int, b, all), next_have, set2@) == closes(
                nodes@,
                tail,
                targets(nodes@, cur@, 0, b, all),
                next_have,
                seq![],
            ),
            if is_match {
                first_match(nodes@, cur@, 0) == Some(if is_tail {
                    1u32
                } else {
                    0u32
                })
            } else {
                first_match(nodes@, cur@, 0) == first_match(nodes@, cur@, i as int)
            },
            unit is None ==> set2@ == Seq::<u32>::empty(),
            !is_match ==> !is_tail,
        ensures
            stops(nodes@, cur@, i as int, all),
            !is_match ==> first_match(nodes@, cur@, i as int) is None,
        decreases cur@.len() - i,
    {
        sc.spend()?;
        let id = cur[i];
        let state = (id / 2) as usize;
        let tag = id % 2;
        proof {
            assert(super::onepass::node_wf(nodes@[state as int], n as nat));
        }
        match &nodes[state] {
            Node::Match => {
                if !is_match {
                    is_tail = tag == 1;
                }
                is_match = true;
                if !all {
                    break;
                }
            },
            Node::Ranges(list) => {
                if let Some(b) = unit {
                    let ghost set0 = set2@;
                    let mut j: usize = 0;
                    while j < list.len()
                        invariant_except_break
                            set2@ == set0,
                            hit_from(list@, 0, b) == hit_from(list@, j as int, b),
                        invariant
                            nfa_ok(nodes@),
                            n == nodes@.len(),
                            tag < 2,
                            sc.inv(2 * n),
                            sc.holds(set2@),
                            ids_ok(set2@, 2 * n),
                            forall|m: int| 0 <= m < list@.len() ==> (#[trigger] list@[m]).2 < n,
                            sc.fuel <= old(sc).fuel,
                            j <= list@.len(),
                            i < cur@.len(),
                            cur@[i as int] == id,
                            nodes@[state as int] == Node::Ranges(*list),
                            state == id / 2,
                            tag == id % 2,
                            closes(nodes@, tail, targets(nodes@, cur@, i as int, b, all), next_have, set0) == closes(
                                nodes@,
                                tail,
                                targets(nodes@, cur@, 0, b, all),
                                next_have,
                                seq![],
                            ),
                        ensures
                            closes(nodes@, tail, targets(nodes@, cur@, i as int + 1, b, all), next_have, set2@) == closes(
                                nodes@,
                                tail,
                                targets(nodes@, cur@, 0, b, all),
                                next_have,
                                seq![],
                            ),
                        decreases list@.len() - j,
                    {
                        let (lo, hi, to) = list[j];
                        if lo <= b && b <= hi {
                            let t = 2 * (to as u32) + tag;
                            assert(t == thread(to, tag as int));
                            assert(hit_from(list@, 0, b) == Some(to));
                            sc.closure(nodes, tail, t, next_have, set2)?;
                            proof {
                                let rest = targets(nodes@, cur@, i as int + 1, b, all);
                                let s = seq![t] + rest;
                                assert(targets(nodes@, cur@, i as int, b, all) == s);
                                assert(s.drop_first() =~= rest);
                                assert(s[0] == t);
                            }
                            break;
                        }
                        j += 1;
                    }
                }
            },
            _ => {},
        }
        i += 1;
    }
    proof {
        if let Some(b) = unit {
            assert(targets(nodes@, cur@, i as int, b, all) == Seq::<u32>::empty());
            assert(closes(nodes@, tail, Seq::<u32>::empty(), next_have, set2@) == set2@);
        }
    }
    let word = looks.word && !set2.is_empty() && match unit {
        Some(b) => is_word(b),
        None => false,
    };
    let mut ids: Vec<u32> = Vec::with_capacity(set2.len());
    let need = keep(nodes, set2, &mut ids);
    if need == 0 {
        next_have = 0;
    }
    proof {
        if !redo {
            assert(cur@ == key.ids@);
        }
    }
    proof {
        assert(match_spec(nodes@, cur@) == (is_match, is_tail));
        if unit is None {
            assert(closes(nodes@, tail, Seq::<u32>::empty(), 0u8, seq![]) == Seq::<u32>::empty());
        }
    }
    Some(Key { ids, have: next_have, need, word, is_match, tail: is_tail })
}

/// The looks a start state of kind `kind` holds before any unit
/// ([`start_key`], `set_lookbehind_from_start`): the text start and the
/// line start at the subject's start, the line start after the NFA's line
/// terminator (only the VM's: `\n` for `K_LF`, `\r` for `K_CR`, any for
/// `K_CUSTOM`).
spec fn start_have(kind: usize, looks: Looks, newline: u8) -> u8 {
    if kind == K_TEXT {
        let h: u8 = if looks.haystack {
            0u8 | LOOK_START
        } else {
            0
        };
        if looks.line {
            h | LOOK_START_LINE
        } else {
            h
        }
    } else if kind == K_LF {
        if looks.line && newline == b'\n' {
            0u8 | LOOK_START_LINE
        } else {
            0
        }
    } else if kind == K_CR {
        if looks.line && newline == b'\r' {
            0u8 | LOOK_START_LINE
        } else {
            0
        }
    } else if kind == K_CUSTOM {
        if looks.line {
            0u8 | LOOK_START_LINE
        } else {
            0
        }
    } else {
        0
    }
}

/// Whether a start state of kind `kind` follows a word unit.
spec fn start_word(kind: usize, looks: Looks, newline: u8) -> bool {
    if kind == K_CUSTOM {
        looks.word && word_spec(newline)
    } else if kind == K_WORD {
        looks.word
    } else {
        false
    }
}

/// The start state [`start_key`] gives for kind `kind` from the NFA state
/// `start`: the closure of its first thread under [`start_have`], the
/// kept threads and the looks they wait on ([`kept`], [`needs`]), the
/// looks held only while a thread waits on one, the word flag
/// [`start_word`], and no match.
spec fn start_spec(k: Key, nodes: Seq<Node>, tail: Option<usize>, start: u32, kind: usize, looks: Looks, newline: u8) -> bool {
    let have = start_have(kind, looks, newline);
    let set = walk(nodes, tail, have, Some((2 * start) as u32), seq![], seq![]);
    let need = needs(nodes, set, set.len() as int);
    &&& k.ids@ == kept(nodes, set, set.len() as int)
    &&& k.need == need
    &&& k.have == (if need == 0 {
        0u8
    } else {
        have
    })
    &&& k.word == start_word(kind, looks, newline)
    &&& !k.is_match
    &&& !k.tail
}

/// The start state of kind `kind` from the NFA state `start`
/// (`determinize::set_lookbehind_from_start`, then the closure).
#[allow(clippy::too_many_arguments)]
fn start_key(nodes: &[Node], tail: Option<usize>, start: u32, kind: usize, looks: Looks, newline: u8, sc: &mut Scratch) -> (r: Option<Key>)
    requires
        nfa_ok(nodes@),
        old(sc).inv(threads(nodes@)),
        (start as int) < nodes@.len(),
    ensures
        final(sc).inv(threads(nodes@)),
        final(sc).fuel <= old(sc).fuel,
        r matches Some(k) ==> ids_ok(k.ids@, threads(nodes@)),
        r matches Some(k) ==> start_spec(k, nodes@, tail, start, kind, looks, newline),
{
    let mut have: u8 = 0;
    let mut word = false;
    if kind == K_TEXT {
        if looks.haystack {
            have |= LOOK_START;
        }
        if looks.line {
            have |= LOOK_START_LINE;
        }
    } else if kind == K_LF {
        // regex-automata's reverse DFA also takes a `\n` after the search
        // for a line end when the terminator is another unit; the VM does
        // not, so neither does this (DN1, "Differences").
        if looks.line && newline == b'\n' {
            have |= LOOK_START_LINE;
        }
    } else if kind == K_CR {
        if looks.line && newline == b'\r' {
            have |= LOOK_START_LINE;
        }
    } else if kind == K_CUSTOM {
        if looks.line {
            have |= LOOK_START_LINE;
        }
        if looks.word && is_word(newline) {
            word = true;
        }
    } else if kind == K_WORD {
        word = looks.word;
    }
    assert(have == start_have(kind, looks, newline));
    assert(word == start_word(kind, looks, newline));
    sc.clear()?;
    let mut set: Vec<u32> = Vec::new();
    sc.closure(nodes, tail, 2 * start, have, &mut set)?;
    let mut ids: Vec<u32> = Vec::new();
    let need = keep(nodes, &set, &mut ids);
    if need == 0 {
        have = 0;
    }
    Some(Key { ids, have, need, word, is_match: false, tail: false })
}

/// The two keys are the same DFA state.
spec fn same_key(a: Key, b: Key) -> bool {
    &&& a.ids@ == b.ids@
    &&& a.have == b.have
    &&& a.need == b.need
    &&& a.word == b.word
    &&& a.is_match == b.is_match
    &&& a.tail == b.tail
}

/// [`same_key`].
fn same(a: &Key, b: &Key) -> (r: bool)
    ensures
        r == same_key(*a, *b),
{
    if a.have != b.have || a.need != b.need || a.word != b.word || a.is_match != b.is_match || a.tail != b.tail {
        return false;
    }
    crate::vm::exec::slices_equal(a.ids.as_slice(), b.ids.as_slice())
}

/// The number of hash buckets.
const BUCKETS: usize = 1024;

/// [`bucket_of`]'s hash after the first `i` thread ids of `ids`, from `h`.
spec fn hash_upto(h: u32, ids: Seq<u32>, i: int) -> u32
    decreases i,
{
    if i <= 0 {
        h
    } else {
        vstd::wrapping::u32_specs::wrapping_mul(hash_upto(h, ids, i - 1) ^ ids[i - 1], 0x9e37_79b1u32)
    }
}

/// The bucket [`bucket_of`] gives `key`: a function of the fields
/// [`same_key`] compares, so two keys that are the same state share it.
spec fn bucket_spec(key: Key) -> int {
    let h0 = (key.have as u32) ^ ((key.need as u32) << 8u32) ^ ((key.word as u32) << 16u32) ^ ((key.is_match as u32)
        << 17u32) ^ ((key.tail as u32) << 18u32);
    ((hash_upto(h0, key.ids@, key.ids@.len() as int) >> 16u32) as int) % (BUCKETS as int)
}

/// A bucket for `key`.
fn bucket_of(key: &Key) -> (r: usize)
    ensures
        r < BUCKETS,
        r as int == bucket_spec(*key),
{
    let mut h: u32 = (key.have as u32) ^ ((key.need as u32) << 8u32) ^ ((key.word as u32) << 16u32) ^ ((key.is_match as u32) << 17u32) ^ ((key.tail as u32) << 18u32);
    let ghost h0 = h;
    let mut i: usize = 0;
    while i < key.ids.len()
        invariant
            i <= key.ids@.len(),
            h == hash_upto(h0, key.ids@, i as int),
        decreases key.ids@.len() - i,
    {
        h = (h ^ key.ids[i]).wrapping_mul(0x9e37_79b1);
        i += 1;
    }
    ((h >> 16u32) as usize) % BUCKETS
}

/// The DFA under construction: its states, each one's transitions by
/// state id (a row of the classes and the end), and a hash of the states:
/// `heads` holds a bucket's newest state plus one (0: none), `link` the
/// state added to its bucket before it, plus one.
struct Det {
    keys: Vec<Key>,
    raw: Vec<u32>,
    heads: Vec<u32>,
    link: Vec<u32>,
}

/// The dead state's key shape: no thread and no match. [`Det::intern`]
/// gives every such key the dead state (0).
spec fn dead_key(key: Key) -> bool {
    key.ids@.len() == 0 && !key.is_match
}

/// State `i` is on the bucket chain that starts at `cur` (a state plus
/// one, 0 for none) and follows `link`.
spec fn on_chain(link: Seq<u32>, cur: int, i: int) -> bool
    decreases cur,
{
    if cur <= 0 || cur > link.len() {
        false
    } else if cur - 1 == i {
        true
    } else if link[cur - 1] as int >= cur {
        false
    } else {
        on_chain(link, link[cur - 1] as int, i)
    }
}

/// A chain through states below `len` is the same after `link` grows.
proof fn lemma_chain_grow(link: Seq<u32>, more: Seq<u32>, cur: int, i: int)
    requires
        link.len() <= more.len(),
        more.subrange(0, link.len() as int) == link,
        cur <= link.len(),
    ensures
        on_chain(more, cur, i) == on_chain(link, cur, i),
    decreases cur,
{
    if cur > 0 && cur - 1 != i && (link[cur - 1] as int) < cur {
        assert(more[cur - 1] == link[cur - 1]);
        lemma_chain_grow(link, more, link[cur - 1] as int, i);
    } else if cur > 0 {
        assert(more[cur - 1] == link[cur - 1]);
    }
}

/// State 0 of `keys` is the dead state, no other state has its shape,
/// and no two are the same state. Opaque, as is [`chained`], so a proof
/// that only carries [`Det::inv`] does not compare its states pairwise:
/// [`Det::intern`] and the lemmas that name a state by its key reveal them.
#[verifier::opaque]
spec fn states_ok(keys: Seq<Key>) -> bool {
    &&& keys.len() >= 1 ==> dead_key(keys[0])
    &&& forall|i: int| 1 <= i < keys.len() ==> !dead_key(#[trigger] keys[i])
    &&& forall|i: int, j: int| 1 <= i < j < keys.len() ==> !same_key(#[trigger] keys[i], #[trigger] keys[j])
}

/// Each state of `keys` but the dead one is on its bucket's chain.
#[verifier::opaque]
spec fn chained(keys: Seq<Key>, link: Seq<u32>, heads: Seq<u32>) -> bool {
    forall|i: int| 1 <= i < keys.len() ==> on_chain(link, heads[bucket_spec(#[trigger] keys[i])] as int, i)
}

impl Det {
    spec fn inv(&self, n: int) -> bool {
        &&& keys_ok(self.keys@, n)
        &&& self.keys@.len() <= MAX_STATES
        &&& self.link@.len() == self.keys@.len()
        &&& self.heads@.len() == BUCKETS
        &&& forall|b: int| 0 <= b < BUCKETS ==> (#[trigger] self.heads@[b] as int) <= self.keys@.len()
        &&& forall|i: int| 0 <= i < self.link@.len() ==> (#[trigger] self.link@[i] as int) <= i
        &&& self.hashed()
    }

    /// The hash holds every state but the dead one: each is on its
    /// bucket's chain, none has the dead state's shape, and no two are
    /// the same state ([`Det::intern`] then gives equal keys one id).
    spec fn hashed(&self) -> bool {
        &&& states_ok(self.keys@)
        &&& chained(self.keys@, self.link@, self.heads@)
    }

    /// The id of the state `key`, added if it is new; `None` past
    /// [`MAX_STATES`]. A state with no NFA state that is not a match state
    /// is the dead state (0). Every other key gets the one state that is
    /// the same as it ([`Det::hashed`]): an existing one, else a new one.
    fn intern(&mut self, key: Key, Ghost(n): Ghost<int>) -> (r: Option<u32>)
        requires
            old(self).inv(n),
            ids_ok(key.ids@, n),
            old(self).keys@.len() >= 1,
        ensures
            final(self).inv(n),
            final(self).keys@.len() >= old(self).keys@.len(),
            final(self).raw@ == old(self).raw@,
            forall|i: int| 0 <= i < old(self).keys@.len() ==> #[trigger] final(self).keys@[i] == old(self).keys@[i],
            r matches Some(id) ==> (id as int) < final(self).keys@.len(),
            r matches Some(id) ==> names_key(final(self).keys@, id, key),
            r matches Some(id) ==> (dead_key(key) <==> id == 0),
            r matches Some(id) ==> forall|j: int|
                1 <= j < final(self).keys@.len() && same_key(#[trigger] final(self).keys@[j], key) ==> j == id,
            r matches Some(id) ==> (id as int) >= old(self).keys@.len() ==> final(self).keys@.len() == old(self).keys@.len() + 1
                && forall|j: int| 1 <= j < old(self).keys@.len() ==> !same_key(#[trigger] old(self).keys@[j], key),
            r matches Some(id) ==> (id as int) < old(self).keys@.len() ==> final(self).keys@ == old(self).keys@,
            r matches Some(id) ==> intern_spec(kviews(old(self).keys@), kview(key)) == Some((kviews(final(self).keys@), id)),
    {
        if key.ids.is_empty() && !key.is_match {
            proof {
                reveal(states_ok);
                reveal(intern_spec);
                assert(intern_spec(kviews(self.keys@), kview(key)) == Some((kviews(self.keys@), 0u32)));
            }
            return Some(0);
        }
        let b = bucket_of(&key);
        let mut cur = self.heads[b];
        proof {
            reveal(chained);
            assert forall|j: int| 1 <= j < self.keys@.len() && same_key(#[trigger] self.keys@[j], key) implies on_chain(self.link@, cur as int, j) by {
                assert(bucket_spec(self.keys@[j]) == bucket_spec(key));
            }
        }
        while cur != 0
            invariant
                self.inv(n),
                self == old(self),
                b as int == bucket_spec(key),
                !dead_key(key),
                (cur as int) <= self.keys@.len(),
                forall|j: int| 1 <= j < self.keys@.len() && same_key(#[trigger] self.keys@[j], key) ==> on_chain(self.link@, cur as int, j),
            decreases cur,
        {
            let id = (cur - 1) as usize;
            if same(&self.keys[id], &key) {
                proof {
                    reveal(states_ok);
                    reveal(kviews);
                    reveal(intern_spec);
                    assert forall|j: int| 1 <= j < self.keys@.len() && same_key(#[trigger] self.keys@[j], key) implies j == id by {
                        if j != id as int {
                            if id >= 1 {
                                if (id as int) < j {
                                    assert(!same_key(self.keys@[id as int], self.keys@[j]));
                                } else {
                                    assert(!same_key(self.keys@[j], self.keys@[id as int]));
                                }
                            }
                        }
                    }
                    if id == 0 {
                        assert(dead_key(self.keys@[0]));
                    }
                    let st = kviews(self.keys@);
                    assert(st[id as int] == kview(key));
                    let j = choose|j: int| 1 <= j < st.len() && #[trigger] st[j] == kview(key);
                    assert(same_key(self.keys@[j], key));
                    assert(intern_spec(kviews(self.keys@), kview(key)) == Some((kviews(self.keys@), id as u32)));
                }
                return Some(id as u32);
            }
            proof {
                assert forall|j: int| 1 <= j < self.keys@.len() && same_key(#[trigger] self.keys@[j], key) implies on_chain(
                    self.link@,
                    self.link@[id as int] as int,
                    j,
                ) by {
                    assert(on_chain(self.link@, cur as int, j));
                    assert(j != id as int);
                }
            }
            cur = self.link[id];
        }
        let id = self.keys.len();
        if id >= MAX_STATES {
            return None;
        }
        let ghost keys0 = self.keys@;
        let ghost link0 = self.link@;
        let ghost heads0 = self.heads@;
        let old_head = self.heads[b];
        self.keys.push(key);
        self.link.push(old_head);
        self.heads.set(b, (id + 1) as u32);
        proof {
            reveal(states_ok);
            reveal(chained);
            reveal(kviews);
            reveal(intern_spec);
            assert(self.link@.subrange(0, link0.len() as int) == link0);
            assert forall|j: int| 1 <= j < keys0.len() implies !same_key(#[trigger] keys0[j], key) by {
                if same_key(keys0[j], key) {
                    assert(on_chain(link0, 0, j));
                }
            }
            assert forall|i: int| 1 <= i < self.keys@.len() implies on_chain(
                self.link@,
                self.heads@[bucket_spec(#[trigger] self.keys@[i])] as int,
                i,
            ) by {
                if i == id as int {
                    assert(self.heads@[b as int] == id + 1);
                } else {
                    let bi = bucket_spec(keys0[i]);
                    assert(self.keys@[i] == keys0[i]);
                    assert(on_chain(link0, heads0[bi] as int, i));
                    lemma_chain_grow(link0, self.link@, heads0[bi] as int, i);
                    if bi == b as int {
                        // The new head links to the old one.
                        assert(self.link@[id as int] == heads0[bi]);
                        assert((heads0[bi] as int) <= id);
                    } else {
                        assert(self.heads@[bi] == heads0[bi]);
                    }
                }
            }
            assert forall|i: int, j: int| 1 <= i < j < self.keys@.len() implies !same_key(
                #[trigger] self.keys@[i],
                #[trigger] self.keys@[j],
            ) by {
                if j == id as int {
                    assert(self.keys@[i] == keys0[i]);
                    if same_key(keys0[i], key) {
                        assert(!same_key(keys0[i], key));
                    }
                } else {
                    assert(self.keys@[i] == keys0[i] && self.keys@[j] == keys0[j]);
                }
            }
            assert forall|j: int| 1 <= j < self.keys@.len() && same_key(#[trigger] self.keys@[j], key) implies j == id by {
                if j < id as int {
                    assert(self.keys@[j] == keys0[j]);
                }
            }
            assert(kviews(self.keys@) =~= kviews(keys0).push(kview(key)));
            assert forall|j: int| 1 <= j < keys0.len() implies #[trigger] kviews(keys0)[j] != kview(key) by {
                assert(!same_key(keys0[j], key));
            }
            assert(states_ok(self.keys@));
            assert(chained(self.keys@, self.link@, self.heads@));
            assert(intern_spec(kviews(keys0), kview(key)) == Some((kviews(self.keys@), id as u32)));
        }
        Some(id as u32)
    }
}

/// The state `id` of `keys` is `key`, or is the dead state and `key` has
/// no thread and is no match state ([`Det::intern`]).
spec fn names_key(keys: Seq<Key>, id: u32, key: Key) -> bool {
    &&& (id as int) < keys.len()
    &&& (same_key(keys[id as int], key) || (id == 0 && key.ids@.len() == 0 && !key.is_match))
}

/// The set of threads [`is_succ`] keeps the threads of.
spec fn succ_set(nodes: Seq<Node>, tail: Option<usize>, seeds: Seq<u32>, nl: bool) -> Seq<u32> {
    closes(
        nodes,
        tail,
        seeds,
        if nl {
            LOOK_START_LINE
        } else {
            0
        },
        seq![],
    )
}

/// The state `id` of `keys` is the successor [`is_succ`] describes, or is
/// the dead state and that successor has no thread and is no match state.
spec fn names(keys: Seq<Key>, id: u32, nodes: Seq<Node>, tail: Option<usize>, seeds: Seq<u32>, nl: bool, wd: bool, m: (bool, bool)) -> bool {
    let set = succ_set(nodes, tail, seeds, nl);
    &&& (id as int) < keys.len()
    &&& (is_succ(keys[id as int], nodes, tail, seeds, nl, wd, m) || (id == 0 && kept(nodes, set, set.len() as int).len() == 0
        && !m.0))
}

/// The entry `id` of a state with threads `from`, on the unit `b`, names
/// that state's successor on `b` ([`succ_of`]).
spec fn entry_ok(keys: Seq<Key>, id: u32, nodes: Seq<Node>, tail: Option<usize>, from: Seq<u32>, b: u8, looks: Looks, newline: u8, all: bool) -> bool {
    names(
        keys,
        id,
        nodes,
        tail,
        targets(nodes, from, 0, b, all),
        looks.line && b == newline,
        looks.word && word_spec(b),
        match_spec(nodes, from),
    )
}

/// Two states that both name a successor ([`names`]) are one state, in a
/// key list whose states are distinct with only state 0 of the dead
/// state's shape ([`Det::hashed`]): [`is_succ`] fixes every field
/// [`same_key`] compares, so a table entry is the one state its key names.
proof fn lemma_names_one(keys: Seq<Key>, a: u32, b: u32, nodes: Seq<Node>, tail: Option<usize>, seeds: Seq<u32>, nl: bool, wd: bool, m: (bool, bool))
    requires
        keys.len() >= 1,
        states_ok(keys),
        names(keys, a, nodes, tail, seeds, nl, wd, m),
        names(keys, b, nodes, tail, seeds, nl, wd, m),
    ensures
        a == b,
{
    reveal(states_ok);
    let set = succ_set(nodes, tail, seeds, nl);
    let (ia, ib) = (a as int, b as int);
    let dead = kept(nodes, set, set.len() as int).len() == 0 && !m.0;
    if is_succ(keys[ia], nodes, tail, seeds, nl, wd, m) && is_succ(keys[ib], nodes, tail, seeds, nl, wd, m) {
        assert(same_key(keys[ia], keys[ib]));
        if ia != ib {
            if ia >= 1 && ib >= 1 {
                if ia < ib {
                    assert(!same_key(keys[ia], keys[ib]));
                } else {
                    assert(!same_key(keys[ib], keys[ia]));
                }
            } else if ia == 0 {
                // State 0 is the dead state; a successor of that shape is
                // dead too, and no other state has it.
                assert(dead_key(keys[ib]));
            } else {
                assert(dead_key(keys[ia]));
            }
        }
    } else if is_succ(keys[ia], nodes, tail, seeds, nl, wd, m) {
        // `b` is the dead state for a dead successor, which `a`'s key is.
        assert(b == 0 && dead);
        assert(dead_key(keys[ia]));
    } else if is_succ(keys[ib], nodes, tail, seeds, nl, wd, m) {
        assert(a == 0 && dead);
        assert(dead_key(keys[ib]));
    }
}

/// A key [`is_succ`] describes, interned as `id`, is the state `id` names.
proof fn lemma_names(keys: Seq<Key>, id: u32, key: Key, nodes: Seq<Node>, tail: Option<usize>, seeds: Seq<u32>, nl: bool, wd: bool, m: (bool, bool))
    requires
        is_succ(key, nodes, tail, seeds, nl, wd, m),
        names_key(keys, id, key),
    ensures
        names(keys, id, nodes, tail, seeds, nl, wd, m),
{
}

/// A DFA state as the fields [`same_key`] compares: two keys are the same
/// state exactly when their views are equal.
// Ghost: only proofs construct it.
#[allow(dead_code)]
ghost struct KeyView {
    ids: Seq<u32>,
    have: u8,
    need: u8,
    word: bool,
    is_match: bool,
    tail: bool,
}

/// `k`'s view.
spec fn kview(k: Key) -> KeyView {
    KeyView { ids: k.ids@, have: k.have, need: k.need, word: k.word, is_match: k.is_match, tail: k.tail }
}

/// The views of a build's states, in order.
#[verifier::opaque]
spec fn kviews(keys: Seq<Key>) -> Seq<KeyView> {
    keys.map_values(|k: Key| kview(k))
}

/// The dead state's view, state 0 of every build.
spec fn dead_kv() -> KeyView {
    KeyView { ids: seq![], have: 0, need: 0, word: false, is_match: false, tail: false }
}

/// [`dead_key`] of a view.
spec fn dead_view(v: KeyView) -> bool {
    v.ids.len() == 0 && !v.is_match
}

/// [`Det::intern`] of a view in the states `st`: the dead state for a view
/// of its shape, else the one state equal to it, else a new state; `None`
/// when there is none and `st` holds [`MAX_STATES`].
#[verifier::opaque]
spec fn intern_spec(st: Seq<KeyView>, v: KeyView) -> Option<(Seq<KeyView>, u32)> {
    if dead_view(v) {
        Some((st, 0u32))
    } else if exists|j: int| 1 <= j < st.len() && #[trigger] st[j] == v {
        Some((st, (choose|j: int| 1 <= j < st.len() && #[trigger] st[j] == v) as u32))
    } else if st.len() >= MAX_STATES {
        None
    } else {
        Some((st.push(v), st.len() as u32))
    }
}

/// The state [`is_succ`] describes, as a view.
#[verifier::opaque]
spec fn succ_view(nodes: Seq<Node>, tail: Option<usize>, seeds: Seq<u32>, nl: bool, wd: bool, m: (bool, bool)) -> KeyView {
    let have: u8 = if nl {
        LOOK_START_LINE
    } else {
        0
    };
    let set = closes(nodes, tail, seeds, have, seq![]);
    let need = needs(nodes, set, set.len() as int);
    KeyView {
        ids: kept(nodes, set, set.len() as int),
        have: if need == 0 {
            0u8
        } else {
            have
        },
        need,
        word: wd && set.len() > 0,
        is_match: m.0,
        tail: m.1,
    }
}

/// The state [`next_spec`] describes, as a function of the view `v` of
/// the state it steps from.
#[verifier::opaque]
spec fn next_view(nodes: Seq<Node>, tail: Option<usize>, v: KeyView, unit: Option<u8>, looks: Looks, newline: u8, all: bool) -> KeyView {
    let h1 = match unit {
        None => v.have | (LOOK_END | LOOK_END_LINE),
        Some(b) => if b == newline {
            v.have | LOOK_END_LINE
        } else {
            v.have
        },
    };
    let uw = match unit {
        Some(b) => word_spec(b),
        None => false,
    };
    let have = if v.word == uw {
        h1 | LOOK_NOT_WORD
    } else {
        h1 | LOOK_WORD
    };
    let cur = if v.need != 0 && have & !v.have & v.need != 0 {
        closes(nodes, tail, v.ids, have, seq![])
    } else {
        v.ids
    };
    succ_view(
        nodes,
        tail,
        match unit {
            Some(b) => targets(nodes, cur, 0, b, all),
            None => seq![],
        },
        looks.line && unit == Some(newline),
        looks.word && (unit matches Some(b) && word_spec(b)),
        match_spec(nodes, cur),
    )
}

/// The start state [`start_spec`] describes, as a view.
#[verifier::opaque]
spec fn start_view(nodes: Seq<Node>, tail: Option<usize>, start: u32, kind: usize, looks: Looks, newline: u8) -> KeyView {
    let have = start_have(kind, looks, newline);
    let set = walk(nodes, tail, have, Some((2 * start) as u32), seq![], seq![]);
    let need = needs(nodes, set, set.len() as int);
    KeyView {
        ids: kept(nodes, set, set.len() as int),
        have: if need == 0 {
            0u8
        } else {
            have
        },
        need,
        word: start_word(kind, looks, newline),
        is_match: false,
        tail: false,
    }
}

/// [`is_succ`] fixes a key's view.
proof fn lemma_succ_view(k: Key, nodes: Seq<Node>, tail: Option<usize>, seeds: Seq<u32>, nl: bool, wd: bool, m: (bool, bool))
    requires
        is_succ(k, nodes, tail, seeds, nl, wd, m),
    ensures
        kview(k) == succ_view(nodes, tail, seeds, nl, wd, m),
{
    reveal(succ_view);
}

/// [`next_spec`] fixes a key's view, from the view of the key it steps
/// from.
proof fn lemma_next_view(k: Key, nodes: Seq<Node>, tail: Option<usize>, key: Key, unit: Option<u8>, looks: Looks, newline: u8, all: bool)
    requires
        next_spec(k, nodes, tail, key, unit, looks, newline, all),
    ensures
        kview(k) == next_view(nodes, tail, kview(key), unit, looks, newline, all),
{
    reveal(next_view);
    reveal(succ_view);
    assert(have_on(key, unit, newline) == {
        let v = kview(key);
        let h1 = match unit {
            None => v.have | (LOOK_END | LOOK_END_LINE),
            Some(b) => if b == newline {
                v.have | LOOK_END_LINE
            } else {
                v.have
            },
        };
        let uw = match unit {
            Some(b) => word_spec(b),
            None => false,
        };
        if v.word == uw {
            h1 | LOOK_NOT_WORD
        } else {
            h1 | LOOK_WORD
        }
    });
}

/// A state with no looks to resolve steps on a unit as [`succ_of`] says.
proof fn lemma_next_plain(nodes: Seq<Node>, tail: Option<usize>, v: KeyView, b: u8, looks: Looks, newline: u8, all: bool)
    requires
        v.need == 0,
    ensures
        next_view(nodes, tail, v, Some(b), looks, newline, all) == succ_view(
            nodes,
            tail,
            targets(nodes, v.ids, 0, b, all),
            looks.line && b == newline,
            looks.word && word_spec(b),
            match_spec(nodes, v.ids),
        ),
{
    reveal(next_view);
}

/// [`start_spec`] fixes a key's view.
proof fn lemma_start_view(k: Key, nodes: Seq<Node>, tail: Option<usize>, start: u32, kind: usize, looks: Looks, newline: u8)
    requires
        start_spec(k, nodes, tail, start, kind, looks, newline),
    ensures
        kview(k) == start_view(nodes, tail, start, kind, looks, newline),
{
    reveal(start_view);
}

/// A state of `keys` that names a successor ([`names`]) is what
/// [`intern_spec`] gives that successor's view, in a key list whose
/// states are distinct with only state 0 of the dead state's shape
/// ([`Det::hashed`]): a memo hit is the found case of the plain build's
/// intern.
proof fn lemma_names_found(keys: Seq<Key>, id: u32, nodes: Seq<Node>, tail: Option<usize>, seeds: Seq<u32>, nl: bool, wd: bool, m: (bool, bool))
    requires
        keys.len() >= 1,
        states_ok(keys),
        names(keys, id, nodes, tail, seeds, nl, wd, m),
    ensures
        intern_spec(kviews(keys), succ_view(nodes, tail, seeds, nl, wd, m)) == Some((kviews(keys), id)),
{
    reveal(states_ok);
    reveal(intern_spec);
    reveal(kviews);
    reveal(succ_view);
    let v = succ_view(nodes, tail, seeds, nl, wd, m);
    let st = kviews(keys);
    let i = id as int;
    if !dead_view(v) {
        assert(is_succ(keys[i], nodes, tail, seeds, nl, wd, m));
        assert(st[i] == v);
        assert(i >= 1) by {
            if i == 0 {
                assert(dead_key(keys[0]));
            }
        }
        assert(exists|j: int| 1 <= j < st.len() && #[trigger] st[j] == v);
        let j = choose|j: int| 1 <= j < st.len() && #[trigger] st[j] == v;
        assert(same_key(keys[j], keys[i]));
        if j < i {
            assert(!same_key(keys[j], keys[i]));
        } else if i < j {
            assert(!same_key(keys[i], keys[j]));
        }
    } else if id != 0 {
        assert(is_succ(keys[i], nodes, tail, seeds, nl, wd, m));
        assert(dead_key(keys[i]));
    }
}

/// A build's views are its states', one for one.
proof fn lemma_kviews(keys: Seq<Key>)
    ensures
        kviews(keys).len() == keys.len(),
        forall|i: int| 0 <= i < keys.len() ==> #[trigger] kviews(keys)[i] == kview(keys[i]),
{
    reveal(kviews);
}

/// A key pushed on a build's states adds its view.
proof fn lemma_kviews_push(keys: Seq<Key>, k: Key)
    ensures
        kviews(keys.push(k)) == kviews(keys).push(kview(k)),
{
    reveal(kviews);
    assert(kviews(keys.push(k)) =~= kviews(keys).push(kview(k)));
}

/// No column of a row is interned before the first.
proof fn lemma_row_zero(
    nodes: Seq<Node>,
    tail: Option<usize>,
    st: Seq<KeyView>,
    from: KeyView,
    rep: Seq<u8>,
    nclasses: int,
    looks: Looks,
    newline: u8,
    all: bool,
)
    ensures
        row_upto(nodes, tail, st, from, rep, nclasses, looks, newline, all, 0) == Some((st, Seq::<u32>::empty())),
{
    reveal_with_fuel(row_upto, 1);
}

/// Column `c` of a row interns the successor on its unit after the
/// columns before it.
proof fn lemma_row_step(
    nodes: Seq<Node>,
    tail: Option<usize>,
    st0: Seq<KeyView>,
    from: KeyView,
    rep: Seq<u8>,
    nclasses: int,
    looks: Looks,
    newline: u8,
    all: bool,
    c: int,
    st: Seq<KeyView>,
    ids: Seq<u32>,
    st1: Seq<KeyView>,
    id: u32,
)
    requires
        c >= 0,
        row_upto(nodes, tail, st0, from, rep, nclasses, looks, newline, all, c) == Some((st, ids)),
        intern_spec(st, next_view(nodes, tail, from, col_unit(rep, nclasses, c), looks, newline, all)) == Some((st1, id)),
    ensures
        row_upto(nodes, tail, st0, from, rep, nclasses, looks, newline, all, c + 1) == Some((st1, ids.push(id))),
{
    reveal_with_fuel(row_upto, 1);
}

/// A memo hit, a state that names the successor of `from` on `b`, is what
/// the plain build's intern gives that successor.
proof fn lemma_hit(
    det: &Det,
    n: int,
    id: u32,
    nodes: Seq<Node>,
    tail: Option<usize>,
    seeds: Seq<u32>,
    from: Key,
    b: u8,
    looks: Looks,
    newline: u8,
    all: bool,
    nl: bool,
    wd: bool,
    m: (bool, bool),
)
    requires
        det.inv(n),
        det.keys@.len() >= 1,
        names(det.keys@, id, nodes, tail, seeds, nl, wd, m),
        from.need == 0,
        seeds == targets(nodes, from.ids@, 0, b, all),
        nl == (looks.line && b == newline),
        wd == (looks.word && word_spec(b)),
        m == match_spec(nodes, from.ids@),
    ensures
        intern_spec(kviews(det.keys@), next_view(nodes, tail, kview(from), Some(b), looks, newline, all)) == Some((kviews(det.keys@), id)),
{
    lemma_names_found(det.keys@, id, nodes, tail, seeds, nl, wd, m);
    lemma_next_plain(nodes, tail, kview(from), b, looks, newline, all);
}

/// A memo miss, the key [`key_of_seeds`] builds for the successor of
/// `from` on `b`, is interned as the plain build's successor is.
proof fn lemma_miss(
    before: Seq<Key>,
    after: Seq<Key>,
    key: Key,
    id: u32,
    nodes: Seq<Node>,
    tail: Option<usize>,
    seeds: Seq<u32>,
    from: Key,
    b: u8,
    looks: Looks,
    newline: u8,
    all: bool,
    nl: bool,
    wd: bool,
    m: (bool, bool),
)
    requires
        intern_spec(kviews(before), kview(key)) == Some((kviews(after), id)),
        is_succ(key, nodes, tail, seeds, nl, wd, m),
        from.need == 0,
        seeds == targets(nodes, from.ids@, 0, b, all),
        nl == (looks.line && b == newline),
        wd == (looks.word && word_spec(b)),
        m == match_spec(nodes, from.ids@),
    ensures
        intern_spec(kviews(before), next_view(nodes, tail, kview(from), Some(b), looks, newline, all)) == Some((kviews(after), id)),
{
    lemma_succ_view(key, nodes, tail, seeds, nl, wd, m);
    lemma_next_plain(nodes, tail, kview(from), b, looks, newline, all);
}

/// [`next_key`]'s key for `from` on `unit` is interned as the plain
/// build's successor is.
proof fn lemma_stepped(
    before: Seq<Key>,
    after: Seq<Key>,
    key: Key,
    id: u32,
    nodes: Seq<Node>,
    tail: Option<usize>,
    from: Key,
    unit: Option<u8>,
    looks: Looks,
    newline: u8,
    all: bool,
)
    requires
        intern_spec(kviews(before), kview(key)) == Some((kviews(after), id)),
        next_spec(key, nodes, tail, from, unit, looks, newline, all),
    ensures
        intern_spec(kviews(before), next_view(nodes, tail, kview(from), unit, looks, newline, all)) == Some((kviews(after), id)),
{
    lemma_next_view(key, nodes, tail, from, unit, looks, newline, all);
}

/// The unit of a row's column `c`: the class's first unit, or the end of
/// the subject past the classes.
spec fn col_unit(rep: Seq<u8>, nclasses: int, c: int) -> Option<u8> {
    if c < nclasses {
        Some(rep[c])
    } else {
        None
    }
}

/// The first `c` columns of the row of the state `from`, interned in
/// order from the states `st`: the states then, and the entries.
#[verifier::opaque]
spec fn row_upto(
    nodes: Seq<Node>,
    tail: Option<usize>,
    st: Seq<KeyView>,
    from: KeyView,
    rep: Seq<u8>,
    nclasses: int,
    looks: Looks,
    newline: u8,
    all: bool,
    c: int,
) -> Option<(Seq<KeyView>, Seq<u32>)>
    decreases c,
{
    if c <= 0 {
        Some((st, seq![]))
    } else {
        match row_upto(nodes, tail, st, from, rep, nclasses, looks, newline, all, c - 1) {
            None => None,
            Some((st1, ids)) => match intern_spec(st1, next_view(nodes, tail, from, col_unit(rep, nclasses, c - 1), looks, newline, all)) {
                None => None,
                Some((st2, id)) => Some((st2, ids.push(id))),
            },
        }
    }
}

/// [`row`] of the state `s` of `st`, whatever the memo does: the states
/// after it, and its `nclasses + 1` entries.
spec fn row_spec(
    nodes: Seq<Node>,
    tail: Option<usize>,
    st: Seq<KeyView>,
    s: int,
    rep: Seq<u8>,
    nclasses: int,
    looks: Looks,
    newline: u8,
    all: bool,
) -> Option<(Seq<KeyView>, Seq<u32>)> {
    row_upto(nodes, tail, st, st[s], rep, nclasses, looks, newline, all, nclasses + 1)
}

/// The rows of the states `s` on of `st`, each appended to `raw`, until
/// every state found has its row: the states and the entries. `None` past
/// [`MAX_STATES`].
#[verifier::opaque]
spec fn rows_from(
    nodes: Seq<Node>,
    tail: Option<usize>,
    rep: Seq<u8>,
    nclasses: int,
    looks: Looks,
    newline: u8,
    all: bool,
    st: Seq<KeyView>,
    raw: Seq<u32>,
    s: int,
) -> Option<(Seq<KeyView>, Seq<u32>)>
    decreases MAX_STATES - s,
{
    if s < 0 || s >= st.len() {
        Some((st, raw))
    } else if s >= MAX_STATES {
        None
    } else {
        match row_spec(nodes, tail, st, s, rep, nclasses, looks, newline, all) {
            None => None,
            Some((st1, r)) => rows_from(nodes, tail, rep, nclasses, looks, newline, all, st1, raw + r, s + 1),
        }
    }
}

/// The first `k` of the 12 start states, interned in order after the dead
/// state: the states then, and the starts.
#[verifier::opaque]
spec fn starts_upto(
    nodes: Seq<Node>,
    tail: Option<usize>,
    unanchored: u32,
    anchored: u32,
    looks: Looks,
    newline: u8,
    k: int,
) -> Option<(Seq<KeyView>, Seq<u32>)>
    decreases k,
{
    if k <= 0 {
        Some((seq![dead_kv()], seq![]))
    } else {
        match starts_upto(nodes, tail, unanchored, anchored, looks, newline, k - 1) {
            None => None,
            Some((st, ids)) => match intern_spec(
                st,
                start_view(
                    nodes,
                    tail,
                    if k - 1 < KINDS {
                        unanchored
                    } else {
                        anchored
                    },
                    ((k - 1) % (KINDS as int)) as usize,
                    looks,
                    newline,
                ),
            ) {
                None => None,
                Some((st1, id)) => Some((st1, ids.push(id))),
            },
        }
    }
}

/// No start state is interned before the first, after the dead state.
proof fn lemma_starts_zero(nodes: Seq<Node>, tail: Option<usize>, unanchored: u32, anchored: u32, looks: Looks, newline: u8)
    ensures
        starts_upto(nodes, tail, unanchored, anchored, looks, newline, 0) == Some((seq![dead_kv()], Seq::<u32>::empty())),
{
    reveal_with_fuel(starts_upto, 1);
}

/// Start state `k` interns its kind's start view after the ones before it.
proof fn lemma_starts_step(
    nodes: Seq<Node>,
    tail: Option<usize>,
    unanchored: u32,
    anchored: u32,
    looks: Looks,
    newline: u8,
    k: int,
    st: Seq<KeyView>,
    ids: Seq<u32>,
    st1: Seq<KeyView>,
    id: u32,
)
    requires
        k >= 0,
        starts_upto(nodes, tail, unanchored, anchored, looks, newline, k) == Some((st, ids)),
        intern_spec(
            st,
            start_view(
                nodes,
                tail,
                if k < KINDS {
                    unanchored
                } else {
                    anchored
                },
                (k % (KINDS as int)) as usize,
                looks,
                newline,
            ),
        ) == Some((st1, id)),
    ensures
        starts_upto(nodes, tail, unanchored, anchored, looks, newline, k + 1) == Some((st1, ids.push(id))),
{
    reveal_with_fuel(starts_upto, 1);
}

/// The rows from state `s` on are its row, then the rows after it.
proof fn lemma_rows_step(
    nodes: Seq<Node>,
    tail: Option<usize>,
    rep: Seq<u8>,
    nclasses: int,
    looks: Looks,
    newline: u8,
    all: bool,
    st: Seq<KeyView>,
    raw: Seq<u32>,
    s: int,
    st1: Seq<KeyView>,
    r: Seq<u32>,
)
    requires
        0 <= s < st.len(),
        s < MAX_STATES,
        row_spec(nodes, tail, st, s, rep, nclasses, looks, newline, all) == Some((st1, r)),
    ensures
        rows_from(nodes, tail, rep, nclasses, looks, newline, all, st, raw, s) == rows_from(
            nodes,
            tail,
            rep,
            nclasses,
            looks,
            newline,
            all,
            st1,
            raw + r,
            s + 1,
        ),
{
    reveal_with_fuel(rows_from, 1);
}

/// Once every state has its row, the rows are done.
proof fn lemma_rows_done(nodes: Seq<Node>, tail: Option<usize>, rep: Seq<u8>, nclasses: int, looks: Looks, newline: u8, all: bool, st: Seq<KeyView>, raw: Seq<u32>, s: int)
    requires
        s >= st.len(),
    ensures
        rows_from(nodes, tail, rep, nclasses, looks, newline, all, st, raw, s) == Some((st, raw)),
{
    reveal_with_fuel(rows_from, 1);
}

/// The looks of the first `i` NFA states ORed, `None` at a look the walk
/// does not know.
spec fn looks_upto(nodes: Seq<Node>, i: int) -> Option<u8>
    decreases i,
{
    if i <= 0 {
        Some(0u8)
    } else {
        match looks_upto(nodes, i - 1) {
            None => None,
            Some(any) => match nodes[i - 1] {
                Node::Look(repr, _) => match super::onepass_walk::look_bit_spec(repr) {
                    Some(x) => Some(any | x),
                    None => None,
                },
                _ => Some(any),
            },
        }
    }
}

/// The NFA's look facts from its looks `any`.
spec fn looks_of(any: u8) -> Looks {
    Looks {
        haystack: any & (LOOK_START | LOOK_END) != 0,
        line: any & (LOOK_START_LINE | LOOK_END_LINE) != 0,
        word: any & (LOOK_WORD | LOOK_NOT_WORD) != 0,
    }
}

/// The classes of the units below `b`, numbered in unit order: each one's
/// first unit, and how many; `None` when a class is out of order.
spec fn reps_upto(classes: [u8; 256], b: int) -> Option<(Seq<u8>, int)>
    decreases b,
{
    if b <= 0 {
        Some((seq![], 0))
    } else {
        match reps_upto(classes, b - 1) {
            None => None,
            Some((rep, nc)) => if classes[b - 1] as int >= nc {
                if classes[b - 1] as int != nc {
                    None
                } else {
                    Some((rep.push((b - 1) as u8), nc + 1))
                }
            } else {
                Some((rep, nc))
            },
        }
    }
}

/// The DFA [`determinize`] makes from the NFA `nodes` with starts
/// `unanchored` and `anchored`, the classes and the newline, as a function
/// of those alone (not of the successor memo): its states, its entries
/// (a row of each class and the end for each state), its 12 starts and
/// its number of classes.
spec fn dfa_spec(
    nodes: Seq<Node>,
    tail: Option<usize>,
    unanchored: u32,
    anchored: u32,
    classes: [u8; 256],
    newline: u8,
    all: bool,
) -> Option<(Seq<KeyView>, Seq<u32>, Seq<u32>, int)> {
    match (looks_upto(nodes, nodes.len() as int), reps_upto(classes, 256)) {
        (Some(any), Some((rep, nc))) => match starts_upto(nodes, tail, unanchored, anchored, looks_of(any), newline, 12) {
            None => None,
            Some((st, starts)) => match rows_from(nodes, tail, rep, nc, looks_of(any), newline, all, st, seq![], 0) {
                None => None,
                Some((st1, raw)) => Some((st1, raw, starts, nc)),
            },
        },
        _ => None,
    }
}
/// A `Ranges` state's first range that holds a unit is to one of the
/// NFA's states.
proof fn lemma_hit_in(list: Seq<(u8, u8, usize)>, j: int, b: u8, n: nat)
    requires
        forall|m: int| 0 <= m < list.len() ==> (#[trigger] list[m]).2 < n,
    ensures
        hit_from(list, j, b) matches Some(to) ==> to < n,
    decreases list.len() - j,
{
    if 0 <= j < list.len() {
        lemma_hit_in(list, j + 1, b, n);
    }
}

/// The threads [`targets`] steps to are threads.
proof fn lemma_targets_ok(nodes: Seq<Node>, ids: Seq<u32>, i: int, b: u8, all: bool)
    requires
        nfa_ok(nodes),
        ids_ok(ids, threads(nodes)),
    ensures
        ids_ok(targets(nodes, ids, i, b, all), threads(nodes)),
    decreases ids.len() - i,
{
    if 0 <= i < ids.len() {
        lemma_targets_ok(nodes, ids, i + 1, b, all);
        let rest = targets(nodes, ids, i + 1, b, all);
        let id = ids[i];
        assert(super::onepass::node_wf(nodes[(id / 2) as int], nodes.len()));
        if let Node::Ranges(list) = nodes[(id / 2) as int] {
            lemma_hit_in(list@, 0, b, nodes.len());
            if let Some(to) = hit_from(list@, 0, b) {
                let s = seq![thread(to, (id % 2) as int)] + rest;
                assert forall|k: int| 0 <= k < s.len() implies (#[trigger] s[k] as int) < threads(nodes) by {
                    if k > 0 {
                        assert(s[k] == rest[k - 1]);
                    }
                }
            }
        }
    }
}

/// The units of `classes`' classes are in unit order: each class is a
/// run of units.
spec fn in_order(classes: [u8; 256]) -> bool {
    forall|b: int| 1 <= b < 256 ==> classes[b - 1] <= #[trigger] classes[b]
}

/// The classes are runs in unit order, numbered from 0, and `rep[k]` is
/// the first unit of class `k`.
#[verifier::opaque]
spec fn runs_ok(classes: [u8; 256], rep: [u8; 256], nclasses: int) -> bool {
    &&& 1 <= nclasses <= 256
    &&& in_order(classes)
    &&& forall|u: int| 0 <= u < 256 ==> (#[trigger] classes[u] as int) < nclasses
    &&& forall|k: int| 0 <= k < nclasses ==> classes[#[trigger] rep[k] as int] as int == k
    &&& forall|u: int| 0 <= u < 256 ==> (#[trigger] rep[classes[u] as int] as int) <= u
}

/// The classes of a range `lo..=hi` are in order, and below `nclasses`.
proof fn lemma_class_below(classes: [u8; 256], rep: [u8; 256], nclasses: int, lo: u8, hi: u8)
    requires
        runs_ok(classes, rep, nclasses),
        lo <= hi,
    ensures
        classes[lo as int] <= classes[hi as int],
        (classes[hi as int] as int) < nclasses,
{
    reveal(runs_ok);
    lemma_mono(classes, lo as int, hi as int);
}

/// Whether the classes are in unit order ([`in_order`]).
fn classes_in_order(classes: &[u8; 256]) -> (r: bool)
    ensures
        r ==> in_order(*classes),
{
    let mut b: usize = 1;
    while b < 256
        invariant
            1 <= b <= 256,
            forall|u: int| 1 <= u < b ==> classes[u - 1] <= #[trigger] classes[u],
        decreases 256 - b,
    {
        if classes[b] < classes[b - 1] {
            return false;
        }
        b += 1;
    }
    true
}

/// In unit order, a later unit's class is no lower.
proof fn lemma_mono(classes: [u8; 256], u: int, v: int)
    requires
        0 <= u <= v < 256,
        in_order(classes),
    ensures
        classes[u] <= classes[v],
    decreases v - u,
{
    if u < v {
        lemma_mono(classes, u, v - 1);
        assert(classes[v - 1] <= classes[v]);
    }
}

/// The first class of the run [`class_seeds`] gives a range from `lo`:
/// the class of `lo`, or the next one when `lo` is not that class's first
/// unit.
spec fn run_start(classes: [u8; 256], rep: [u8; 256], lo: u8) -> int {
    if rep[classes[lo as int] as int] < lo {
        classes[lo as int] as int + 1
    } else {
        classes[lo as int] as int
    }
}

/// A range `lo..=hi` holds class `k`'s first unit exactly when `k` is in
/// the run from [`run_start`] to the class of `hi`.
#[verifier::spinoff_prover]
proof fn lemma_class_run(classes: [u8; 256], rep: [u8; 256], nclasses: int, lo: u8, hi: u8, k: int)
    requires
        runs_ok(classes, rep, nclasses),
        lo <= hi,
        0 <= k < nclasses,
    ensures
        (lo <= rep[k] && rep[k] <= hi) == (run_start(classes, rep, lo) <= k && k <= classes[hi as int] as int),
{
    reveal(runs_ok);
    let r = rep[k] as int;
    assert(classes[r] as int == k);
    let cl = classes[lo as int] as int;
    let ch = classes[hi as int] as int;
    assert(rep[cl] as int <= lo as int);
    assert(rep[ch] as int <= hi as int);
    if lo as int <= r {
        lemma_mono(classes, lo as int, r);
    } else {
        lemma_mono(classes, r, lo as int);
    }
    if r <= hi as int {
        lemma_mono(classes, r, hi as int);
    } else {
        lemma_mono(classes, hi as int, r);
    }
}

/// A successor of the current state that [`row`]'s memo holds: the class
/// whose seeds made it (`Memo::lists`), the unit's newline and word tests,
/// the seeds' hash, and the state.
struct Hit {
    class: usize,
    nl: bool,
    wd: bool,
    hash: u32,
    id: u32,
}

/// The successor memo's buffers, kept across a table's states.
struct Memo {
    /// Each class's seeds for the current state ([`class_seeds`]).
    lists: Vec<Vec<u32>>,
    /// The thread that last gave each class a seed, as a `mark`.
    stamp: Vec<u32>,
    mark: u32,
    /// The current state's successors so far.
    tab: Vec<Hit>,
    /// The closure's set ([`key_of_seeds`]).
    set: Vec<u32>,
}

impl Memo {
    spec fn inv(&self, nclasses: int) -> bool {
        &&& self.lists@.len() == nclasses
        &&& self.stamp@.len() == nclasses
        &&& forall|k: int| 0 <= k < nclasses ==> #[trigger] self.stamp@[k] <= self.mark
    }
}

/// [`class_seeds`]'s state for a class while it reads a thread's ranges
/// `list[..j]`: once a range held the class's first unit `b` (its `stamp`
/// is the thread's `mark`), the class's seeds are the ones before
/// (`before`) and the thread's target on the first such range; until then
/// they are the ones before.
spec fn seeded(seeds: Seq<u32>, stamp: u32, mark: u32, before: Seq<u32>, list: Seq<(u8, u8, usize)>, j: int, b: u8, tag: int) -> bool {
    if stamp == mark {
        match hit_from(list, 0, b) {
            Some(to) => seeds == before.push(thread(to, tag)),
            None => false,
        }
    } else {
        seeds == before && hit_from(list, 0, b) == hit_from(list, j, b)
    }
}

/// A range `list[j]` that does not hold `b` leaves a class of `b` as it
/// was ([`seeded`]).
proof fn lemma_seed_skip(seeds: Seq<u32>, stamp: u32, mark: u32, before: Seq<u32>, list: Seq<(u8, u8, usize)>, j: int, b: u8, tag: int)
    requires
        0 <= j < list.len(),
        !(list[j].0 <= b && b <= list[j].1),
        seeded(seeds, stamp, mark, before, list, j, b, tag),
    ensures
        seeded(seeds, stamp, mark, before, list, j + 1, b, tag),
{
}

/// A range `list[j]` to `to` that holds `b` gives a class of `b` that has
/// no seed from this thread yet the target `thread(to, tag)` and the mark.
proof fn lemma_seed_take(
    seeds: Seq<u32>,
    stamp: u32,
    seeds2: Seq<u32>,
    stamp2: u32,
    mark: u32,
    before: Seq<u32>,
    list: Seq<(u8, u8, usize)>,
    j: int,
    b: u8,
    tag: int,
    to: usize,
)
    requires
        0 <= j < list.len(),
        list[j].0 <= b && b <= list[j].1,
        list[j].2 == to,
        seeded(seeds, stamp, mark, before, list, j, b, tag),
        stamp == mark ==> seeds2 == seeds && stamp2 == stamp,
        stamp != mark ==> seeds2 == seeds.push(thread(to, tag)) && stamp2 == mark,
    ensures
        seeded(seeds2, stamp2, mark, before, list, j + 1, b, tag),
{
    assert(hit_from(list, j, b) == Some(to));
}

/// [`class_seeds`] on one range `lo..=hi` of a thread's ranges `list`
/// (`list[j]`, to the state `to`), whose target is `t`: each class of the
/// run [`lemma_class_run`] names that the thread has not given a seed yet
/// takes `t` and the thread's mark. Each class of the run costs one unit
/// of `sc`'s fuel, as each class cost [`next_key`] a unit per thread.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
#[allow(clippy::too_many_arguments)]
#[verifier::spinoff_prover]
fn seed_range(
    classes: &[u8; 256],
    rep: &[u8; 256],
    nclasses: usize,
    lo: u8,
    hi: u8,
    t: u32,
    memo: &mut Memo,
    sc: &mut Scratch,
    Ghost(before): Ghost<Seq<Vec<u32>>>,
    Ghost(list): Ghost<Seq<(u8, u8, usize)>>,
    Ghost(j): Ghost<int>,
    Ghost(to): Ghost<usize>,
    Ghost(tag): Ghost<int>,
) -> (r: Option<()>)
    requires
        runs_ok(*classes, *rep, nclasses as int),
        old(memo).inv(nclasses as int),
        lo <= hi,
        0 <= j < list.len(),
        list[j] == (lo, hi, to),
        t == thread(to, tag),
        before.len() == nclasses,
        forall|k: int|
            0 <= k < nclasses ==> #[trigger] seeded(
                old(memo).lists@[k]@,
                old(memo).stamp@[k],
                old(memo).mark,
                before[k]@,
                list,
                j,
                rep[k],
                tag,
            ),
    ensures
        final(memo).inv(nclasses as int),
        final(memo).tab@ == old(memo).tab@,
        final(memo).mark == old(memo).mark,
        final(sc).seen@ == old(sc).seen@,
        final(sc).stack@ == old(sc).stack@,
        final(sc).generation == old(sc).generation,
        final(sc).fuel <= old(sc).fuel,
        r is Some ==> forall|k: int|
            0 <= k < nclasses ==> #[trigger] seeded(
                final(memo).lists@[k]@,
                final(memo).stamp@[k],
                final(memo).mark,
                before[k]@,
                list,
                j + 1,
                rep[k],
                tag,
            ),
{
    let cl = classes[lo as usize] as usize;
    let mut c0 = cl;
    if rep[cl] < lo {
        c0 = cl + 1;
    }
    let c1 = classes[hi as usize] as usize;
    proof {
        lemma_class_below(*classes, *rep, nclasses as int, lo, hi);
    }
    let mut k = c0;
    while k <= c1
        invariant
            runs_ok(*classes, *rep, nclasses as int),
            lo <= hi,
            0 <= j < list.len(),
            list[j] == (lo, hi, to),
            c0 == run_start(*classes, *rep, lo),
            c1 == classes[hi as int] as int,
            c1 < nclasses,
            c0 <= k <= c1 + 1,
            t == thread(to, tag),
            memo.inv(nclasses as int),
            memo.tab@ == old(memo).tab@,
            sc.seen@ == old(sc).seen@,
            sc.stack@ == old(sc).stack@,
            sc.generation == old(sc).generation,
            sc.fuel <= old(sc).fuel,
            memo.mark == old(memo).mark,
            before.len() == nclasses,
            forall|k2: int|
                0 <= k2 < nclasses && c0 <= k2 < k ==> #[trigger] seeded(
                    memo.lists@[k2]@,
                    memo.stamp@[k2],
                    memo.mark,
                    before[k2]@,
                    list,
                    j + 1,
                    rep[k2],
                    tag,
                ),
            forall|k2: int|
                0 <= k2 < nclasses && !(c0 <= k2 < k) ==> #[trigger] seeded(
                    memo.lists@[k2]@,
                    memo.stamp@[k2],
                    memo.mark,
                    before[k2]@,
                    list,
                    j,
                    rep[k2],
                    tag,
                ),
        decreases c1 + 1 - k,
    {
        sc.spend()?;
        proof {
            lemma_class_run(*classes, *rep, nclasses as int, lo, hi, k as int);
        }
        let ghost l1 = memo.lists@;
        let ghost s1 = memo.stamp@;
        if memo.stamp[k] != memo.mark {
            memo.stamp.set(k, memo.mark);
            memo.lists[k].push(t);
        }
        proof {
            let ki = k as int;
            assert(seeded(l1[ki]@, s1[ki], memo.mark, before[ki]@, list, j, rep[ki], tag));
            lemma_seed_take(l1[ki]@, s1[ki], memo.lists@[ki]@, memo.stamp@[ki], memo.mark, before[ki]@, list, j, rep[ki], tag, to);
            assert forall|k2: int| 0 <= k2 < nclasses && k2 != ki implies #[trigger] memo.lists@[k2] == l1[k2] && memo.stamp@[k2] == s1[k2] by {
            }
        }
        k += 1;
    }
    proof {
        assert forall|k2: int| 0 <= k2 < nclasses implies #[trigger] seeded(
            memo.lists@[k2]@,
            memo.stamp@[k2],
            memo.mark,
            before[k2]@,
            list,
            j + 1,
            rep[k2],
            tag,
        ) by {
            if !(c0 <= k2 < k) {
                lemma_class_run(*classes, *rep, nclasses as int, lo, hi, k2);
                lemma_seed_skip(memo.lists@[k2]@, memo.stamp@[k2], memo.mark, before[k2]@, list, j, rep[k2], tag);
            }
        }
    }
    Some(())
}

/// Where [`targets`] stops: past the threads, or at a `Match` thread when
/// not `all`.
spec fn stops(nodes: Seq<Node>, ids: Seq<u32>, i: int, all: bool) -> bool {
    i >= ids.len() || (nodes[(ids[i] / 2) as int] is Match && !all)
}

/// Each class's [`targets`] on its first unit, from one pass over the
/// threads `ids`' ranges: the classes whose first unit a range `lo..=hi`
/// holds are a run, from [`run_start`] to the class of `hi`
/// ([`lemma_class_run`]). A thread gives a class only its first range
/// that holds the class's unit, as [`next_key`] takes it: the class is
/// stamped with the thread's mark.
#[allow(clippy::too_many_arguments)]
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn class_seeds(
    nodes: &[Node],
    ids: &[u32],
    all: bool,
    classes: &[u8; 256],
    rep: &[u8; 256],
    nclasses: usize,
    memo: &mut Memo,
    sc: &mut Scratch,
) -> (r: Option<()>)
    requires
        nfa_ok(nodes@),
        ids_ok(ids@, threads(nodes@)),
        runs_ok(*classes, *rep, nclasses as int),
        old(memo).inv(nclasses as int),
    ensures
        final(memo).inv(nclasses as int),
        final(memo).tab@ == old(memo).tab@,
        final(sc).seen@ == old(sc).seen@,
        final(sc).stack@ == old(sc).stack@,
        final(sc).generation == old(sc).generation,
        final(sc).fuel <= old(sc).fuel,
        r is Some ==> forall|k: int| 0 <= k < nclasses ==> (#[trigger] final(memo).lists@[k])@ == targets(nodes@, ids@, 0, rep[k], all),
{
    let n = nodes.len();
    let mut c: usize = 0;
    while c < nclasses
        invariant
            c <= nclasses,
            memo.inv(nclasses as int),
            memo.tab@ == old(memo).tab@,
            forall|k: int| 0 <= k < c ==> (#[trigger] memo.lists@[k])@ == Seq::<u32>::empty(),
        decreases nclasses - c,
    {
        memo.lists[c].clear();
        c += 1;
    }
    proof {
        assert forall|k: int| 0 <= k < nclasses implies (#[trigger] memo.lists@[k])@ + targets(nodes@, ids@, 0, rep[k], all) == targets(
            nodes@,
            ids@,
            0,
            rep[k],
            all,
        ) by {
            assert(memo.lists@[k]@ + targets(nodes@, ids@, 0, rep[k], all) =~= targets(nodes@, ids@, 0, rep[k], all));
        }
    }
    let mut i: usize = 0;
    while i < ids.len()
        invariant
            nfa_ok(nodes@),
            n == nodes@.len(),
            ids_ok(ids@, threads(nodes@)),
            runs_ok(*classes, *rep, nclasses as int),
            i <= ids@.len(),
            memo.inv(nclasses as int),
            memo.tab@ == old(memo).tab@,
            sc.seen@ == old(sc).seen@,
            sc.stack@ == old(sc).stack@,
            sc.generation == old(sc).generation,
            sc.fuel <= old(sc).fuel,
            forall|k: int|
                0 <= k < nclasses ==> (#[trigger] memo.lists@[k])@ + targets(nodes@, ids@, i as int, rep[k], all) == targets(
                    nodes@,
                    ids@,
                    0,
                    rep[k],
                    all,
                ),
        ensures
            stops(nodes@, ids@, i as int, all),
        decreases ids@.len() - i,
    {
        sc.spend()?;
        let id = ids[i];
        let state = (id / 2) as usize;
        let tag = id % 2;
        if memo.mark == u32::MAX {
            let ghost lists0 = memo.lists@;
            let mut k: usize = 0;
            while k < nclasses
                invariant
                    k <= nclasses,
                    memo.lists@ == lists0,
                    memo.tab@ == old(memo).tab@,
                    memo.stamp@.len() == nclasses,
                    forall|k2: int| 0 <= k2 < k ==> #[trigger] memo.stamp@[k2] == 0,
                decreases nclasses - k,
            {
                memo.stamp.set(k, 0);
                k += 1;
            }
            memo.mark = 0;
        }
        memo.mark += 1;
        proof {
            assert(super::onepass::node_wf(nodes@[state as int], n as nat));
        }
        match &nodes[state] {
            Node::Match => {
                if !all {
                    break;
                }
            },
            Node::Ranges(list) => {
                let ghost before = memo.lists@;
                let mut j: usize = 0;
                while j < list.len()
                    invariant
                        nfa_ok(nodes@),
                        n == nodes@.len(),
                        runs_ok(*classes, *rep, nclasses as int),
                        tag < 2,
                        j <= list@.len(),
                        forall|m: int| 0 <= m < list@.len() ==> (#[trigger] list@[m]).2 < n,
                        memo.inv(nclasses as int),
                        memo.tab@ == old(memo).tab@,
                        sc.seen@ == old(sc).seen@,
                        sc.stack@ == old(sc).stack@,
                        sc.generation == old(sc).generation,
                        sc.fuel <= old(sc).fuel,
                        before.len() == nclasses,
                        forall|k: int|
                            0 <= k < nclasses ==> #[trigger] seeded(
                                memo.lists@[k]@,
                                memo.stamp@[k],
                                memo.mark,
                                before[k]@,
                                list@,
                                j as int,
                                rep[k],
                                tag as int,
                            ),
                    decreases list@.len() - j,
                {
                    let (lo, hi, to) = list[j];
                    if lo <= hi {
                        let t = 2 * (to as u32) + tag;
                        assert(t == thread(to, tag as int));
                        seed_range(classes, rep, nclasses, lo, hi, t, memo, sc, Ghost(before), Ghost(list@), Ghost(j as int), Ghost(to), Ghost(tag as int))?;
                    } else {
                        proof {
                            assert forall|k2: int| 0 <= k2 < nclasses implies #[trigger] seeded(
                                memo.lists@[k2]@,
                                memo.stamp@[k2],
                                memo.mark,
                                before[k2]@,
                                list@,
                                j as int + 1,
                                rep[k2],
                                tag as int,
                            ) by {
                                lemma_seed_skip(memo.lists@[k2]@, memo.stamp@[k2], memo.mark, before[k2]@, list@, j as int, rep[k2], tag as int);
                            }
                        }
                    }
                    j += 1;
                }
                proof {
                    assert forall|k: int|
                        0 <= k < nclasses implies (#[trigger] memo.lists@[k])@ + targets(nodes@, ids@, i as int + 1, rep[k], all) == targets(
                        nodes@,
                        ids@,
                        0,
                        rep[k],
                        all,
                    ) by {
                        assert(seeded(memo.lists@[k]@, memo.stamp@[k],
                                memo.mark, before[k]@, list@, j as int, rep[k], tag as int));
                        let rest = targets(nodes@, ids@, i as int + 1, rep[k], all);
                        match hit_from(list@, 0, rep[k]) {
                            Some(to) => {
                                assert(memo.lists@[k]@ + rest =~= before[k]@ + (seq![thread(to, tag as int)] + rest));
                            },
                            None => {},
                        }
                    }
                }
            },
            _ => {},
        }
        i += 1;
    }
    proof {
        assert forall|k: int| 0 <= k < nclasses implies (#[trigger] memo.lists@[k])@ == targets(nodes@, ids@, 0, rep[k], all) by {
            assert(targets(nodes@, ids@, i as int, rep[k], all) == Seq::<u32>::empty());
            assert(memo.lists@[k]@ + Seq::<u32>::empty() =~= memo.lists@[k]@);
        }
    }
    Some(())
}

/// The memo's hash of a seed list. It reads each seed once, and
/// [`seed_range`] charged the build's fuel a unit for each.
fn hash_of(seeds: &[u32]) -> u32 {
    let mut h: u32 = 0x811c_9dc5;
    let mut i: usize = 0;
    while i < seeds.len()
        decreases seeds@.len() - i,
    {
        h = (h ^ seeds[i]).wrapping_mul(0x0100_0193);
        i += 1;
    }
    h
}

/// Whether a state with threads `ids` is a match state, and whether its
/// first match thread took the final newline ([`match_spec`]): what
/// [`next_key`] reads off the `Match` threads, the same for every unit.
fn match_of(nodes: &[Node], ids: &[u32]) -> (r: (bool, bool))
    requires
        nfa_ok(nodes@),
        ids_ok(ids@, threads(nodes@)),
    ensures
        r == match_spec(nodes@, ids@),
{
    let mut i: usize = 0;
    while i < ids.len()
        invariant
            i <= ids@.len(),
            ids_ok(ids@, threads(nodes@)),
            first_match(nodes@, ids@, 0) == first_match(nodes@, ids@, i as int),
        decreases ids@.len() - i,
    {
        if let Node::Match = &nodes[(ids[i] / 2) as usize] {
            return (true, ids[i] % 2 == 1);
        }
        i += 1;
    }
    (false, false)
}

/// [`next_key`] on unit `b` for a key with no looks to resolve, from the
/// targets it steps to on `b` (`seeds`, [`class_seeds`]) and its match
/// (`matched`, [`match_of`]): [`is_succ`].
#[allow(clippy::too_many_arguments)]
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn key_of_seeds(
    nodes: &[Node],
    tail: Option<usize>,
    seeds: &[u32],
    b: u8,
    looks: Looks,
    newline: u8,
    matched: (bool, bool),
    sc: &mut Scratch,
    set: &mut Vec<u32>,
) -> (r: Option<Key>)
    requires
        nfa_ok(nodes@),
        old(sc).inv(threads(nodes@)),
        ids_ok(seeds@, threads(nodes@)),
    ensures
        final(sc).inv(threads(nodes@)),
        final(sc).fuel <= old(sc).fuel,
        r matches Some(k) ==> ids_ok(k.ids@, threads(nodes@)),
        r matches Some(k) ==> is_succ(k, nodes@, tail, seeds@, looks.line && b == newline, looks.word && word_spec(b), matched),
{
    let n = nodes.len();
    let mut next_have: u8 = 0;
    if looks.line && b == newline {
        next_have = LOOK_START_LINE;
    }
    let ghost have = next_have;
    sc.clear()?;
    set.clear();
    proof {
        assert(set@ =~= seq![]);
        assert(seeds@.subrange(0, seeds@.len() as int) =~= seeds@);
    }
    let mut i: usize = 0;
    while i < seeds.len()
        invariant
            nfa_ok(nodes@),
            n == nodes@.len(),
            sc.inv(2 * n),
            sc.holds(set@),
            ids_ok(seeds@, 2 * n),
            ids_ok(set@, 2 * n),
            sc.fuel <= old(sc).fuel,
            i <= seeds@.len(),
            next_have == have,
            closes(nodes@, tail, seeds@.subrange(i as int, seeds@.len() as int), have, set@) == closes(nodes@, tail, seeds@, have, seq![]),
        decreases seeds@.len() - i,
    {
        sc.spend()?;
        let ghost set0 = set@;
        sc.closure(nodes, tail, seeds[i], next_have, set)?;
        proof {
            let s = seeds@.subrange(i as int, seeds@.len() as int);
            assert(s.drop_first() =~= seeds@.subrange(i as int + 1, seeds@.len() as int));
            assert(s[0] == seeds@[i as int]);
        }
        i += 1;
    }
    proof {
        assert(seeds@.subrange(seeds@.len() as int, seeds@.len() as int) =~= Seq::<u32>::empty());
        assert(seeds@.subrange(0, seeds@.len() as int) =~= seeds@);
    }
    let word = looks.word && !set.is_empty() && is_word(b);
    let mut ids: Vec<u32> = Vec::with_capacity(set.len());
    let need = keep(nodes, set, &mut ids);
    if need == 0 {
        next_have = 0;
    }
    Some(Key { ids, have: next_have, need, word, is_match: matched.0, tail: matched.1 })
}

/// The earlier successor in `tab` from the same seeds (`lists[c]`) and the
/// same newline and word tests, if there is one; `None` when the build's
/// fuel runs out. Each entry read and each seed compared costs one unit of
/// `sc`'s fuel. ([`hash_of`] reads each seed once, and [`seed_range`]
/// paid a unit for each.)
fn memo_find(tab: &[Hit], lists: &[Vec<u32>], nl: bool, wd: bool, hash: u32, c: usize, sc: &mut Scratch) -> (r: Option<Option<usize>>)
    requires
        c < lists@.len(),
        forall|k: int| 0 <= k < tab@.len() ==> (#[trigger] tab@[k]).class < lists@.len(),
    ensures
        final(sc).seen@ == old(sc).seen@,
        final(sc).stack@ == old(sc).stack@,
        final(sc).generation == old(sc).generation,
        final(sc).fuel <= old(sc).fuel,
        r matches Some(Some(k)) ==> k < tab@.len() && tab@[k as int].nl == nl && tab@[k as int].wd == wd && lists@[tab@[k as int].class as int]@
            == lists@[c as int]@,
{
    let seeds = &lists[c];
    let mut k: usize = 0;
    while k < tab.len()
        invariant
            c < lists@.len(),
            seeds@ == lists@[c as int]@,
            forall|k: int| 0 <= k < tab@.len() ==> (#[trigger] tab@[k]).class < lists@.len(),
            sc.seen@ == old(sc).seen@,
            sc.stack@ == old(sc).stack@,
            sc.generation == old(sc).generation,
            sc.fuel <= old(sc).fuel,
        decreases tab@.len() - k,
    {
        sc.spend()?;
        let m = &tab[k];
        if m.hash == hash && m.nl == nl && m.wd == wd {
            let other = &lists[m.class];
            if other.len() == seeds.len() {
                let mut same = true;
                let mut j: usize = 0;
                while same && j < seeds.len()
                    invariant
                        other@.len() == seeds@.len(),
                        j <= seeds@.len(),
                        same ==> forall|q: int| 0 <= q < j ==> other@[q] == seeds@[q],
                        sc.seen@ == old(sc).seen@,
                        sc.stack@ == old(sc).stack@,
                        sc.generation == old(sc).generation,
                        sc.fuel <= old(sc).fuel,
                    decreases seeds@.len() - j,
                {
                    sc.spend()?;
                    if other[j] != seeds[j] {
                        same = false;
                    }
                    j += 1;
                }
                if same {
                    assert(other@ =~= seeds@);
                    return Some(Some(k));
                }
            }
        }
        k += 1;
    }
    Some(None)
}

/// The memo's successors are the states their classes' seeds name.
spec fn tab_ok(tab: Seq<Hit>, lists: Seq<Vec<u32>>, keys: Seq<Key>, nodes: Seq<Node>, tail: Option<usize>, m: (bool, bool)) -> bool {
    forall|k: int|
        0 <= k < tab.len() ==> (#[trigger] tab[k]).class < lists.len() && names(
            keys,
            tab[k].id,
            nodes,
            tail,
            lists[tab[k].class as int]@,
            tab[k].nl,
            tab[k].wd,
            m,
        )
}

/// The row of state `s`: its successor on each class's first unit, then
/// at the end of the subject, interned in `det` and pushed to its entries.
/// A state with no looks to resolve, with the memo on (`on`), takes each
/// class's targets from [`class_seeds`], and a class whose targets and
/// newline and word tests are an earlier class's takes that class's state
/// (the memo); a miss builds the key from the targets ([`key_of_seeds`]).
/// Any other entry is [`next_key`]'s. Either way, each entry of a state
/// with no looks to resolve, on a class, names the state's successor on
/// the class's first unit ([`entry_ok`]), and the row and the states it
/// adds are [`row_spec`]'s, which the memo does not appear in.
#[allow(clippy::too_many_arguments)]
#[verifier::spinoff_prover]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn row(
    nodes: &[Node],
    tail: Option<usize>,
    s: usize,
    classes: &[u8; 256],
    rep: &[u8; 256],
    nclasses: usize,
    looks: Looks,
    newline: u8,
    all: bool,
    on: bool,
    det: &mut Det,
    sc: &mut Scratch,
    memo: &mut Memo,
) -> (r: Option<()>)
    requires
        nfa_ok(nodes@),
        old(det).inv(threads(nodes@)),
        old(det).keys@.len() >= 1,
        s < old(det).keys@.len(),
        old(sc).inv(threads(nodes@)),
        nclasses <= 256,
        on ==> runs_ok(*classes, *rep, nclasses as int),
        on ==> old(memo).inv(nclasses as int),
        forall|j: int| 0 <= j < old(det).raw@.len() ==> (#[trigger] old(det).raw@[j] as int) < old(det).keys@.len(),
    ensures
        final(det).inv(threads(nodes@)),
        final(det).keys@.len() >= old(det).keys@.len(),
        forall|i: int| 0 <= i < old(det).keys@.len() ==> #[trigger] final(det).keys@[i] == old(det).keys@[i],
        final(sc).inv(threads(nodes@)),
        final(sc).fuel <= old(sc).fuel,
        on ==> final(memo).inv(nclasses as int),
        forall|j: int| 0 <= j < final(det).raw@.len() ==> (#[trigger] final(det).raw@[j] as int) < final(det).keys@.len(),
        r is Some ==> final(det).raw@.len() == old(det).raw@.len() + nclasses + 1,
        r is Some ==> final(det).raw@.subrange(0, old(det).raw@.len() as int) == old(det).raw@,
        r is Some ==> forall|c: int|
            0 <= c < nclasses ==> old(det).keys@[s as int].need == 0 ==> entry_ok(
                final(det).keys@,
                #[trigger] final(det).raw@[old(det).raw@.len() + c],
                nodes@,
                tail,
                old(det).keys@[s as int].ids@,
                rep[c],
                looks,
                newline,
                all,
            ),
        // The entry is the one state that names the successor: no other
        // state of the table does (the memo can name no stale or duplicate
        // state).
        r is Some ==> forall|c: int, id: u32|
            0 <= c < nclasses && old(det).keys@[s as int].need == 0 && #[trigger] entry_ok(
                final(det).keys@,
                id,
                nodes@,
                tail,
                old(det).keys@[s as int].ids@,
                rep[c],
                looks,
                newline,
                all,
            ) ==> id == final(det).raw@[old(det).raw@.len() + c],
        // The row is the plain build's, whatever the memo does.
        r is Some ==> row_spec(nodes@, tail, kviews(old(det).keys@), s as int, rep@.subrange(0, nclasses as int), nclasses as int, looks, newline, all)
            == Some((kviews(final(det).keys@), final(det).raw@.subrange(old(det).raw@.len() as int, final(det).raw@.len() as int))),
{
    let n = nodes.len();
    let width = nclasses + 1;
    let ghost raw0 = det.raw@;
    let ghost keys0 = det.keys@;
    let ghost from = keys0[s as int].ids@;
    let ghost reps = rep@.subrange(0, nclasses as int);
    proof {
        assert(ids_ok(from, 2 * n as int));
    }
    let by_class = on && det.keys[s].need == 0;
    let mut matched = (false, false);
    if by_class {
        matched = match_of(nodes, &det.keys[s].ids);
        class_seeds(nodes, &det.keys[s].ids, all, classes, rep, nclasses, memo, sc)?;
        memo.tab.clear();
    }
    proof {
        assert(det.raw@.subrange(raw0.len() as int, det.raw@.len() as int) =~= seq![]);
        lemma_row_zero(nodes@, tail, kviews(keys0), kview(keys0[s as int]), reps, nclasses as int, looks, newline, all);
    }
    let mut c: usize = 0;
    while c < width
        invariant
            nfa_ok(nodes@),
            n == nodes@.len(),
            det.inv(2 * n as int),
            det.keys@.len() >= keys0.len(),
            keys0.len() >= 1,
            s < keys0.len(),
            from == keys0[s as int].ids@,
            ids_ok(from, 2 * n as int),
            keys0 == old(det).keys@,
            raw0 == old(det).raw@,
            forall|i: int| 0 <= i < keys0.len() ==> #[trigger] det.keys@[i] == keys0[i],
            sc.inv(2 * n as int),
            sc.fuel <= old(sc).fuel,
            c <= width == nclasses + 1,
            nclasses <= 256,
            on ==> memo.inv(nclasses as int),
            by_class ==> on && keys0[s as int].need == 0,
            det.raw@.len() == raw0.len() + c,
            det.raw@.subrange(0, raw0.len() as int) == raw0,
            forall|j: int| 0 <= j < det.raw@.len() ==> (#[trigger] det.raw@[j] as int) < det.keys@.len(),
            by_class ==> matched == match_spec(nodes@, from),
            by_class ==> forall|k: int| 0 <= k < nclasses ==> (#[trigger] memo.lists@[k])@ == targets(nodes@, from, 0, rep[k], all),
            by_class ==> tab_ok(memo.tab@, memo.lists@, det.keys@, nodes@, tail, matched),
            reps == rep@.subrange(0, nclasses as int),
            row_upto(nodes@, tail, kviews(keys0), kview(keys0[s as int]), reps, nclasses as int, looks, newline, all, c as int) == Some(
                (kviews(det.keys@), det.raw@.subrange(raw0.len() as int, det.raw@.len() as int)),
            ),
            forall|c2: int|
                0 <= c2 < c && c2 < nclasses ==> keys0[s as int].need == 0 ==> entry_ok(
                    det.keys@,
                    #[trigger] det.raw@[raw0.len() + c2],
                    nodes@,
                    tail,
                    from,
                    rep[c2],
                    looks,
                    newline,
                    all,
                ),
        decreases width - c,
    {
        let ghost keys1 = det.keys@;
        let ghost st = kviews(keys1);
        let ghost v = next_view(nodes@, tail, kview(keys0[s as int]), col_unit(reps, nclasses as int, c as int), looks, newline, all);
        let id = if by_class && c < nclasses {
            let b = rep[c];
            let nl = looks.line && b == newline;
            let wd = looks.word && is_word(b);
            let hash = hash_of(&memo.lists[c]);
            match memo_find(&memo.tab, &memo.lists, nl, wd, hash, c, sc)? {
                Some(k) => {
                    proof {
                        let h = memo.tab@[k as int];
                        assert(names(det.keys@, h.id, nodes@, tail, memo.lists@[h.class as int]@, h.nl, h.wd, matched));
                        lemma_hit(det, 2 * n as int, h.id, nodes@, tail, memo.lists@[c as int]@, keys0[s as int], b, looks, newline, all, nl, wd, matched);
                        assert(reps[c as int] == b);
                        assert(intern_spec(st, v) == Some((kviews(det.keys@), h.id)));
                    }
                    memo.tab[k].id
                },
                None => {
                    proof {
                        lemma_targets_ok(nodes@, from, 0, b, all);
                    }
                    let key = key_of_seeds(nodes, tail, &memo.lists[c], b, looks, newline, matched, sc, &mut memo.set)?;
                    let ghost kv = key;
                    let id = det.intern(key, Ghost(2 * n as int))?;
                    proof {
                        lemma_names(det.keys@, id, kv, nodes@, tail, memo.lists@[c as int]@, nl, wd, matched);
                        lemma_miss(keys1, det.keys@, kv, id, nodes@, tail, memo.lists@[c as int]@, keys0[s as int], b, looks, newline, all, nl, wd, matched);
                        assert(reps[c as int] == b);
                        assert(intern_spec(st, v) == Some((kviews(det.keys@), id)));
                    }
                    memo.tab.push(Hit { class: c, nl, wd, hash, id });
                    id
                },
            }
        } else {
            let unit = if c < nclasses {
                Some(rep[c])
            } else {
                None
            };
            let key = next_key(nodes, tail, &det.keys[s], unit, looks, newline, all, sc, &mut memo.set)?;
            let ghost kv = key;
            let id = det.intern(key, Ghost(2 * n as int))?;
            proof {
                lemma_stepped(keys1, det.keys@, kv, id, nodes@, tail, keys0[s as int], unit, looks, newline, all);
                if c < nclasses {
                    assert(reps[c as int] == rep[c as int]);
                }
                assert(unit == col_unit(reps, nclasses as int, c as int));
                assert(intern_spec(st, v) == Some((kviews(det.keys@), id)));
                if c < nclasses && keys0[s as int].need == 0 {
                    lemma_names(
                        det.keys@,
                        id,
                        kv,
                        nodes@,
                        tail,
                        targets(nodes@, from, 0, rep[c as int], all),
                        looks.line && rep[c as int] == newline,
                        looks.word && word_spec(rep[c as int]),
                        match_spec(nodes@, from),
                    );
                }
            }
            id
        };
        let ghost raw1 = det.raw@;
        det.raw.push(id);
        proof {
            assert(det.raw@.subrange(raw0.len() as int, det.raw@.len() as int) =~= raw1.subrange(raw0.len() as int, raw1.len() as int).push(id));
            lemma_row_step(
                nodes@,
                tail,
                kviews(keys0),
                kview(keys0[s as int]),
                reps,
                nclasses as int,
                looks,
                newline,
                all,
                c as int,
                st,
                raw1.subrange(raw0.len() as int, raw1.len() as int),
                kviews(det.keys@),
                id,
            );
            assert(det.raw@.subrange(0, raw0.len() as int) =~= raw0) by {
                assert(raw1.subrange(0, raw0.len() as int) == raw0);
            }
            assert forall|c2: int|
                0 <= c2 < c + 1 && c2 < nclasses && keys0[s as int].need == 0 implies entry_ok(
                det.keys@,
                #[trigger] det.raw@[raw0.len() + c2],
                nodes@,
                tail,
                from,
                rep[c2],
                looks,
                newline,
                all,
            ) by {
                if c2 < c {
                    assert(det.raw@[raw0.len() + c2] == raw1[raw0.len() + c2]);
                }
            }
        }
        c += 1;
    }
    proof {
        assert forall|c: int, id: u32|
            0 <= c < nclasses && keys0[s as int].need == 0 && #[trigger] entry_ok(det.keys@, id, nodes@, tail, from, rep[c], looks, newline, all)
            implies id == det.raw@[raw0.len() + c] by {
            let e = det.raw@[raw0.len() + c];
            assert(entry_ok(det.keys@, e, nodes@, tail, from, rep[c], looks, newline, all));
            lemma_names_one(
                det.keys@,
                id,
                e,
                nodes@,
                tail,
                targets(nodes@, from, 0, rep[c], all),
                looks.line && rep[c] == newline,
                looks.word && word_spec(rep[c]),
                match_spec(nodes@, from),
            );
        }
        lemma_kviews(keys0);
    }
    Some(())
}

/// One direction's table from the NFA `nodes`, or `None` past the limits
/// or for a look the walk does not know: the DFA's states and transitions
/// ([`determinize`]), classes with equal columns merged
/// ([`merge_columns`]), then the table ([`finish`]). With `memo`, each
/// state's row may take the successor memo ([`row`]); what it returns is
/// [`built_spec`]'s, in which the memo does not appear, so the memoized and
/// the plain build, when both make a table, move alike on every unit.
#[allow(clippy::too_many_arguments)]
fn build_table(
    nodes: &[Node],
    tail: Option<usize>,
    unanchored: u32,
    anchored: u32,
    classes: [u8; 256],
    newline: u8,
    reverse: bool,
    memo: bool,
    slow_start_useless: bool,
    fuel: u64,
) -> (r: Option<Table>)
    requires
        nfa_ok(nodes@),
        (unanchored as int) < nodes@.len(),
        (anchored as int) < nodes@.len(),
    ensures
        r matches Some(t) ==> t.wf(),
        r matches Some(t) ==> built_spec(nodes@, tail, unanchored, anchored, classes, newline, reverse, t),
{
    let (mut det, starts, nclasses) = determinize(nodes, tail, unanchored, anchored, classes, newline, reverse, memo, slow_start_useless, fuel)?;
    let ghost st = kviews(det.keys@);
    let ghost raw = det.raw@;
    proof {
        lemma_kviews(det.keys@);
        lemma_same_moves_self(raw, nclasses as int, classes, st.len() as int);
    }
    let states = det.keys.len();
    match merge_columns(det.raw.as_slice(), nclasses, &classes, states) {
        Some((raw2, n2, classes2)) => {
            det.raw = raw2;
            proof {
                lemma_kviews(det.keys@);
            }
            let t = finish(&det, n2, classes2, starts)?;
            proof {
                assert(kviews(det.keys@) == st);
                assert(same_moves(raw, nclasses as int, classes, det.raw@, n2 as int, classes2, st.len() as int));
                assert(t.classes == classes2 && (t.stride as int, t.trans@, t.runs@, t.starts@) == finish_spec(
                    st,
                    det.raw@,
                    n2 as int,
                    classes2,
                    starts@,
                ));
                assert(dfa_spec(nodes@, tail, unanchored, anchored, classes, newline, reverse) == Some((st, raw, starts@, nclasses as int)));
                lemma_built(nodes@, tail, unanchored, anchored, classes, newline, reverse, t, st, raw, starts@, nclasses as int, det.raw@, n2 as int, classes2);
            }
            Some(t)
        },
        None => {
            let t = finish(&det, nclasses, classes, starts)?;
            proof {
                assert(same_moves(raw, nclasses as int, classes, raw, nclasses as int, classes, st.len() as int));
                assert(t.classes == classes && (t.stride as int, t.trans@, t.runs@, t.starts@) == finish_spec(
                    st,
                    raw,
                    nclasses as int,
                    classes,
                    starts@,
                ));
                assert(dfa_spec(nodes@, tail, unanchored, anchored, classes, newline, reverse) == Some((st, raw, starts@, nclasses as int)));
                lemma_built(nodes@, tail, unanchored, anchored, classes, newline, reverse, t, st, raw, starts@, nclasses as int, raw, nclasses as int, classes);
            }
            Some(t)
        },
    }
}

/// The table `t` is [`finish`]'s of the DFA [`dfa_spec`] gives (the
/// determinizer's states and rows), with its classes merged where their
/// columns are equal in every row ([`same_moves`]): each state goes on each
/// unit, and at the end, to the state the determinizer's row names.
spec fn built_spec(
    nodes: Seq<Node>,
    tail: Option<usize>,
    unanchored: u32,
    anchored: u32,
    classes: [u8; 256],
    newline: u8,
    all: bool,
    t: Table,
) -> bool {
    match dfa_spec(nodes, tail, unanchored, anchored, classes, newline, all) {
        Some((st, raw, starts, nclasses)) => exists|raw2: Seq<u32>, n2: int, classes2: [u8; 256]|
            #[trigger] same_moves(raw, nclasses, classes, raw2, n2, classes2, st.len() as int) && t.classes == classes2
                && (t.stride as int, t.trans@, t.runs@, t.starts@) == finish_spec(st, raw2, n2, classes2, starts),
        None => false,
    }
}

/// [`built_spec`] from its witnesses.
proof fn lemma_built(
    nodes: Seq<Node>,
    tail: Option<usize>,
    unanchored: u32,
    anchored: u32,
    classes: [u8; 256],
    newline: u8,
    all: bool,
    t: Table,
    st: Seq<KeyView>,
    raw: Seq<u32>,
    starts: Seq<u32>,
    n: int,
    raw2: Seq<u32>,
    n2: int,
    classes2: [u8; 256],
)
    requires
        dfa_spec(nodes, tail, unanchored, anchored, classes, newline, all) == Some((st, raw, starts, n)),
        same_moves(raw, n, classes, raw2, n2, classes2, st.len() as int),
        t.classes == classes2,
        (t.stride as int, t.trans@, t.runs@, t.starts@) == finish_spec(st, raw2, n2, classes2, starts),
    ensures
        built_spec(nodes, tail, unanchored, anchored, classes, newline, all, t),
{
    let r = dfa_spec(nodes, tail, unanchored, anchored, classes, newline, all);
    assert(r is Some);
    let (st0, raw0, starts0, n0) = r.unwrap();
    assert(st0 == st && raw0 == raw && starts0 == starts && n0 == n);
    assert(same_moves(raw0, n0, classes, raw2, n2, classes2, st0.len() as int));
    assert(exists|x: Seq<u32>, y: int, z: [u8; 256]|
        #[trigger] same_moves(raw0, n0, classes, x, y, z, st0.len() as int) && t.classes == z
            && (t.stride as int, t.trans@, t.runs@, t.starts@) == finish_spec(st0, x, y, z, starts0));
}

/// Row `s`'s entry in column `c` of rows `w` wide.
spec fn cell(raw: Seq<u32>, w: int, s: int, c: int) -> u32 {
    raw[s * w + c]
}

/// `raw2`, rows of `n2 + 1` columns under `classes2`, moves as `raw`, rows
/// of `n + 1` under `classes`, for each of `states` rows: on every unit and
/// at the end (the last column). Opaque, so that [`built_spec`]'s
/// existential is found by this name.
#[verifier::opaque]
spec fn same_moves(raw: Seq<u32>, n: int, classes: [u8; 256], raw2: Seq<u32>, n2: int, classes2: [u8; 256], states: int) -> bool {
    &&& 0 <= n2 <= n <= 256
    &&& raw.len() == states * (n + 1)
    &&& raw2.len() == states * (n2 + 1)
    &&& forall|b: int| 0 <= b < 256 ==> (#[trigger] classes2[b] as int) < n2
    &&& forall|s: int, b: int|
        0 <= s < states && 0 <= b < 256 ==> #[trigger] cell(raw2, n2 + 1, s, classes2[b] as int) == #[trigger] cell(
            raw,
            n + 1,
            s,
            classes[b] as int,
        )
    &&& forall|s: int| 0 <= s < states ==> #[trigger] cell(raw2, n2 + 1, s, n2) == cell(raw, n + 1, s, n)
}

/// The rows unmerged move as themselves.
proof fn lemma_same_moves_self(raw: Seq<u32>, n: int, classes: [u8; 256], states: int)
    requires
        0 <= n <= 256,
        raw.len() == states * (n + 1),
        forall|b: int| 0 <= b < 256 ==> (#[trigger] classes[b] as int) < n,
    ensures
        same_moves(raw, n, classes, raw, n, classes, states),
{
    reveal(same_moves);
}

/// `s * w + c` is inside rows `w` wide, `states` of them.
proof fn lemma_in_rows(s: int, c: int, w: int, states: int)
    requires
        0 <= s < states,
        0 <= c < w,
    ensures
        0 <= s * w + c < states * w,
        s * w + w <= states * w,
{
    assert(s * w + w == (s + 1) * w) by (nonlinear_arith);
    assert((s + 1) * w <= states * w) by (nonlinear_arith)
        requires
            s + 1 <= states,
            0 <= w,
    ;
    assert(0 <= s * w) by (nonlinear_arith)
        requires
            0 <= s,
            0 <= w,
    ;
}

/// Whether columns `a` and `b` of `states` rows `w` wide are equal in
/// every row.
fn columns_equal(raw: &[u32], w: usize, states: usize, a: usize, b: usize) -> (r: bool)
    requires
        a < w <= 257,
        b < w,
        states <= MAX_STATES,
        raw@.len() == states * w,
    ensures
        r ==> forall|s: int| 0 <= s < states ==> #[trigger] cell(raw@, w as int, s, a as int) == cell(raw@, w as int, s, b as int),
{
    proof {
        assert(states * w <= 512 * 257) by (nonlinear_arith)
            requires
                states <= 512,
                w <= 257,
        ;
    }
    let mut s: usize = 0;
    let mut base: usize = 0;
    while s < states
        invariant
            a < w,
            b < w,
            raw@.len() == states * w,
            states * w <= 512 * 257,
            s <= states,
            base == s * w,
            forall|q: int| 0 <= q < s ==> #[trigger] cell(raw@, w as int, q, a as int) == cell(raw@, w as int, q, b as int),
        decreases states - s,
    {
        proof {
            lemma_in_rows(s as int, a as int, w as int, states as int);
            lemma_in_rows(s as int, b as int, w as int, states as int);
        }
        if raw[base + a] != raw[base + b] {
            return false;
        }
        proof {
            assert(base + w == (s + 1) * w) by (nonlinear_arith)
                requires
                    base == s * w,
            ;
        }
        base += w;
        s += 1;
    }
    true
}

/// The rows `raw` of `states` states and `n` classes (and the end column)
/// with each class whose column is an earlier one's in every row merged
/// into it, and the classes renumbered to match; `None` when no two
/// columns are equal, or memory runs out. A caseless letter's two cases
/// are two classes (the NFA's ranges end at each), with equal columns, so
/// merging them about halves a caseless pattern's rows (#1327).
fn merge_columns(raw: &[u32], n: usize, classes: &[u8; 256], states: usize) -> (r: Option<(Vec<u32>, usize, [u8; 256])>)
    requires
        n <= 256,
        states <= MAX_STATES,
        raw@.len() == states * (n + 1),
        forall|b: int| 0 <= b < 256 ==> (#[trigger] classes[b] as int) < n,
    ensures
        r matches Some((raw2, n2, classes2)) ==> same_moves(raw@, n as int, *classes, raw2@, n2 as int, classes2, states as int),
        r matches Some((raw2, n2, classes2)) ==> n2 <= n && forall|b: int| 0 <= b < 256 ==> (#[trigger] classes2[b] as int) < n2,
{
    let w = n + 1;
    // Each column's class among the kept columns (`reps`), whose columns
    // are its own in every row.
    let mut map: Vec<usize> = Vec::new();
    let mut reps: Vec<usize> = Vec::new();
    let mut c: usize = 0;
    while c < n
        invariant
            n <= 256,
            w == n + 1,
            raw@.len() == states * w,
            states <= MAX_STATES,
            c <= n,
            map@.len() == c,
            reps@.len() <= c,
            forall|k: int| 0 <= k < reps@.len() ==> (#[trigger] reps@[k]) < c,
            forall|j: int| 0 <= j < c ==> (#[trigger] map@[j]) < reps@.len(),
            forall|j: int, s: int|
                0 <= j < c && 0 <= s < states ==> #[trigger] cell(raw@, w as int, s, j) == cell(raw@, w as int, s, reps@[map@[j] as int] as int),
        decreases n - c,
    {
        let mut k: usize = 0;
        let mut found = false;
        while !found && k < reps.len()
            invariant
                n <= 256,
                w == n + 1,
                raw@.len() == states * w,
                states <= MAX_STATES,
                c < n,
                k <= reps@.len(),
                forall|k2: int| 0 <= k2 < reps@.len() ==> (#[trigger] reps@[k2]) < c,
                found ==> k < reps@.len(),
                found ==> forall|s: int| 0 <= s < states ==> #[trigger] cell(raw@, w as int, s, c as int) == cell(
                    raw@,
                    w as int,
                    s,
                    reps@[k as int] as int,
                ),
            decreases reps@.len() - k + if found {
                0int
            } else {
                1int
            },
        {
            if columns_equal(raw, w, states, c, reps[k]) {
                found = true;
            } else {
                k += 1;
            }
        }
        if found {
            map.push(k);
        } else {
            map.push(reps.len());
            reps.push(c);
        }
        c += 1;
    }
    let n2 = reps.len();
    if n2 == n {
        return None;
    }
    let w2 = n2 + 1;
    proof {
        assert(states * w2 <= 512 * 257) by (nonlinear_arith)
            requires
                states <= 512,
                w2 <= 257,
        ;
    }
    proof {
        assert(states * w <= 512 * 257) by (nonlinear_arith)
            requires
                states <= 512,
                w <= 257,
        ;
    }
    let mut raw2: Vec<u32> = Vec::new();
    if budget::try_reserve_exact(&mut raw2, states * w2).is_err() {
        return None;
    }
    let mut s: usize = 0;
    let mut base: usize = 0;
    while s < states
        invariant
            n <= 256,
            w == n + 1,
            w2 == n2 + 1,
            n2 == reps@.len(),
            n2 < n,
            raw@.len() == states * w,
            states * w <= 512 * 257,
            s <= states,
            base == s * w,
            raw2@.len() == s * w2,
            forall|k: int| 0 <= k < reps@.len() ==> (#[trigger] reps@[k]) < n,
            forall|q: int, k: int| 0 <= q < s && 0 <= k < n2 ==> #[trigger] cell(raw2@, w2 as int, q, k) == cell(raw@, w as int, q, reps@[k] as int),
            forall|q: int| 0 <= q < s ==> #[trigger] cell(raw2@, w2 as int, q, n2 as int) == cell(raw@, w as int, q, n as int),
        decreases states - s,
    {
        proof {
            lemma_in_rows(s as int, n as int, w as int, states as int);
        }
        let ghost before = raw2@;
        let mut k: usize = 0;
        while k < n2
            invariant
                n <= 256,
                w == n + 1,
                w2 == n2 + 1,
                n2 == reps@.len(),
                raw@.len() == states * w,
                states * w <= 512 * 257,
                s < states,
                base == s * w,
                base + w <= states * w,
                k <= n2,
                forall|k2: int| 0 <= k2 < reps@.len() ==> (#[trigger] reps@[k2]) < n,
                before.len() == s * w2,
                raw2@.len() == s * w2 + k,
                forall|i: int| 0 <= i < s * w2 ==> #[trigger] raw2@[i] == before[i],
                forall|k2: int| 0 <= k2 < k ==> #[trigger] cell(raw2@, w2 as int, s as int, k2) == cell(raw@, w as int, s as int, reps@[k2] as int),
            decreases n2 - k,
        {
            let ghost prev = raw2@;
            raw2.push(raw[base + reps[k]]);
            proof {
                assert forall|k2: int| 0 <= k2 < k + 1 implies #[trigger] cell(raw2@, w2 as int, s as int, k2) == cell(
                    raw@,
                    w as int,
                    s as int,
                    reps@[k2] as int,
                ) by {
                    if k2 < k {
                        assert(raw2@[s * w2 + k2] == prev[s * w2 + k2]);
                        assert(cell(prev, w2 as int, s as int, k2) == cell(raw@, w as int, s as int, reps@[k2] as int));
                    } else {
                        assert(s * w2 + k2 == prev.len());
                    }
                }
                assert forall|i: int| 0 <= i < s * w2 implies #[trigger] raw2@[i] == before[i] by {
                    assert(raw2@[i] == prev[i]);
                }
            }
            k += 1;
        }
        let ghost mid = raw2@;
        raw2.push(raw[base + n]);
        proof {
            assert(raw2@.len() == (s + 1) * w2) by (nonlinear_arith)
                requires
                    raw2@.len() == s * w2 + n2 + 1,
                    w2 == n2 + 1,
            ;
            assert forall|q: int, k2: int| 0 <= q < s + 1 && 0 <= k2 < n2 implies #[trigger] cell(raw2@, w2 as int, q, k2) == cell(
                raw@,
                w as int,
                q,
                reps@[k2] as int,
            ) by {
                lemma_in_rows(q, k2, w2 as int, s + 1);
                if q < s {
                    lemma_in_rows(q, k2, w2 as int, s as int);
                    assert(raw2@[q * w2 + k2] == mid[q * w2 + k2]);
                    assert(mid[q * w2 + k2] == before[q * w2 + k2]);
                    assert(cell(before, w2 as int, q, k2) == cell(raw@, w as int, q, reps@[k2] as int));
                } else {
                    assert(raw2@[s * w2 + k2] == mid[s * w2 + k2]);
                    assert(cell(mid, w2 as int, s as int, k2) == cell(raw@, w as int, s as int, reps@[k2] as int));
                }
            }
            assert forall|q: int| 0 <= q < s + 1 implies #[trigger] cell(raw2@, w2 as int, q, n2 as int) == cell(raw@, w as int, q, n as int) by {
                lemma_in_rows(q, n2 as int, w2 as int, s + 1);
                if q < s {
                    lemma_in_rows(q, n2 as int, w2 as int, s as int);
                    assert(raw2@[q * w2 + n2] == mid[q * w2 + n2]);
                    assert(mid[q * w2 + n2] == before[q * w2 + n2]);
                    assert(cell(before, w2 as int, q, n2 as int) == cell(raw@, w as int, q, n as int));
                } else {
                    assert(s * w2 + n2 == mid.len());
                }
            }
            assert(base + w == (s + 1) * w) by (nonlinear_arith)
                requires
                    base == s * w,
            ;
        }
        base += w;
        s += 1;
    }
    let mut classes2 = [0u8; 256];
    let mut b: usize = 0;
    while b < 256
        invariant
            n <= 256,
            n2 == reps@.len(),
            n2 < n,
            map@.len() == n,
            forall|j: int| 0 <= j < n ==> (#[trigger] map@[j]) < reps@.len(),
            forall|u: int| 0 <= u < 256 ==> (#[trigger] classes[u] as int) < n,
            b <= 256,
            forall|u: int| 0 <= u < b ==> (#[trigger] classes2[u] as int) == map@[classes[u] as int],
        decreases 256 - b,
    {
        classes2[b] = map[classes[b] as usize] as u8;
        b += 1;
    }
    proof {
        reveal(same_moves);
        assert forall|q: int, u: int| 0 <= q < states && 0 <= u < 256 implies #[trigger] cell(raw2@, w2 as int, q, classes2[u] as int)
            == #[trigger] cell(raw@, w as int, q, classes[u] as int) by {
            let j = classes[u] as int;
            let k2 = map@[j] as int;
            assert(classes2[u] as int == k2);
            assert(cell(raw2@, w2 as int, q, k2) == cell(raw@, w as int, q, reps@[k2] as int));
            assert(cell(raw@, w as int, q, j) == cell(raw@, w as int, q, reps@[map@[j] as int] as int));
        }
    }
    Some((raw2, n2, classes2))
}

/// A whole DFA's transitions: the states of `det` with a row each of its
/// `nclasses` classes and the end ([`row`]), every entry and each of the
/// 12 starts a state.
spec fn complete(det: Det, starts: [u32; 12], nclasses: int, n: int) -> bool {
    &&& det.inv(n)
    &&& det.keys@.len() >= 1
    &&& nclasses <= 256
    &&& det.raw@.len() == det.keys@.len() * (nclasses + 1)
    &&& forall|j: int| 0 <= j < det.raw@.len() ==> (#[trigger] det.raw@[j] as int) < det.keys@.len()
    &&& forall|j: int| 0 <= j < 12 ==> (#[trigger] starts[j] as int) < det.keys@.len()
}

/// What [`determinize`] reads before any state: the NFA's looks `any`
/// ([`looks_upto`]) and their facts `looks`, and the classes' first units
/// `rep` and number `nclasses` ([`reps_upto`]).
spec fn prep_ok(nodes: Seq<Node>, classes: [u8; 256], any: u8, looks: Looks, rep: Seq<u8>, nclasses: int) -> bool {
    &&& looks_upto(nodes, nodes.len() as int) == Some(any)
    &&& looks == looks_of(any)
    &&& reps_upto(classes, 256) == Some((rep.subrange(0, nclasses), nclasses))
}

/// The DFA [`build_table`] makes its table from: its states, from the
/// start states in the order they are found, each with its row
/// ([`row`]), the 12 start states and the number of classes. `None` past
/// the limits, for a look the walk does not know, or, with
/// `slow_start_useless`, once an unanchored start has more than three
/// exit units ([`start_exits`]). What it returns is [`dfa_spec`]'s, a
/// function of the NFA, the classes and the newline: the memo (with the
/// work it charges to `FUEL`) and the gate decide only whether it
/// returns.
#[allow(clippy::too_many_arguments)]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn determinize(
    nodes: &[Node],
    tail: Option<usize>,
    unanchored: u32,
    anchored: u32,
    classes: [u8; 256],
    newline: u8,
    reverse: bool,
    memo: bool,
    slow_start_useless: bool,
    fuel: u64,
) -> (r: Option<(Det, [u32; 12], usize)>)
    requires
        nfa_ok(nodes@),
        (unanchored as int) < nodes@.len(),
        (anchored as int) < nodes@.len(),
    ensures
        r matches Some((det, starts, nclasses)) ==> complete(det, starts, nclasses as int, threads(nodes@)),
        r matches Some((det, starts, nclasses)) ==> forall|u: int| 0 <= u < 256 ==> (#[trigger] classes[u] as int) < nclasses,
        // The DFA is a function of the NFA, the classes and the newline,
        // whatever the memo does.
        r matches Some((det, starts, nclasses)) ==> dfa_spec(nodes@, tail, unanchored, anchored, classes, newline, reverse) == Some(
            (kviews(det.keys@), det.raw@, starts@, nclasses as int),
        ),
{
    let n = nodes.len();
    // The looks the NFA has, each one the walk knows.
    let mut any: u8 = 0;
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n == nodes@.len(),
            looks_upto(nodes@, i as int) == Some(any),
        decreases n - i,
    {
        if let Node::Look(repr, _) = &nodes[i] {
            any |= look_bit(*repr)?;
        }
        i += 1;
    }
    let looks = Looks {
        haystack: any & (LOOK_START | LOOK_END) != 0,
        line: any & (LOOK_START_LINE | LOOK_END_LINE) != 0,
        word: any & (LOOK_WORD | LOOK_NOT_WORD) != 0,
    };
    // The classes, and one unit of each.
    let mut nclasses: usize = 0;
    let mut rep = [0u8; 256];
    let mut b: usize = 0;
    while b < 256
        invariant
            b <= 256,
            nclasses <= b,
            forall|u: int| 0 <= u < b ==> (#[trigger] classes[u] as int) < nclasses,
            forall|k: int| 0 <= k < nclasses ==> (#[trigger] rep[k] as int) < b && classes[rep[k] as int] as int == k,
            forall|u: int| 0 <= u < b ==> (#[trigger] rep[classes[u] as int] as int) <= u,
            looks_upto(nodes@, n as int) == Some(any),
            looks == looks_of(any),
            reps_upto(classes, b as int) == Some((rep@.subrange(0, nclasses as int), nclasses as int)),
        decreases 256 - b,
    {
        let c = classes[b] as usize;
        if c >= nclasses {
            if c != nclasses {
                // Classes are numbered in unit order.
                return None;
            }
            let ghost rep0 = rep@;
            rep[c] = b as u8;
            nclasses += 1;
            proof {
                assert(rep@.subrange(0, nclasses as int) =~= rep0.subrange(0, c as int).push(b as u8));
            }
        }
        b += 1;
    }
    // The successor memo takes the classes as runs of units, which
    // regex-automata's byte classes are.
    let on = memo && classes_in_order(&classes);
    proof {
        assert((classes[0] as int) < nclasses);
        reveal(runs_ok);
    }
    let width = nclasses + 1;
    let mut sc = Scratch { stack: Vec::new(), seen: Vec::new(), generation: 0, fuel };
    if budget::try_reserve_exact(&mut sc.seen, 2 * n).is_err() {
        return None;
    }
    let mut k: usize = 0;
    while k < 2 * n
        invariant
            forall|u: int| 0 <= u < 256 ==> (#[trigger] classes[u] as int) < nclasses,
            k <= 2 * n,
            on ==> runs_ok(classes, rep, nclasses as int),
            n == nodes@.len() <= MAX_NODES,
            prep_ok(nodes@, classes, any, looks, rep@, nclasses as int),
            sc.seen@.len() == k,
            sc.stack@.len() == 0,
            sc.generation == 0,
            forall|i: int| 0 <= i < k ==> #[trigger] sc.seen@[i] == 0,
        decreases 2 * n - k,
    {
        sc.seen.push(0);
        k += 1;
    }
    let mut heads: Vec<u32> = Vec::new();
    let mut k: usize = 0;
    while k < BUCKETS
        invariant
            forall|u: int| 0 <= u < 256 ==> (#[trigger] classes[u] as int) < nclasses,
            k <= BUCKETS,
            on ==> runs_ok(classes, rep, nclasses as int),
            heads@.len() == k,
            prep_ok(nodes@, classes, any, looks, rep@, nclasses as int),
            forall|c: int| 0 <= c < k ==> #[trigger] heads@[c] == 0,
        decreases BUCKETS - k,
    {
        heads.push(0);
        k += 1;
    }
    let mut det = Det { keys: Vec::new(), raw: Vec::new(), heads, link: Vec::new() };
    det.keys.push(Key { ids: Vec::new(), have: 0, need: 0, word: false, is_match: false, tail: false });
    det.link.push(0);
    proof {
        reveal(states_ok);
        reveal(chained);
        assert(states_ok(det.keys@));
        assert(chained(det.keys@, det.link@, det.heads@));
    }
    // The start states.
    let mut starts = [0u32; 12];
    proof {
        lemma_kviews(det.keys@);
        assert(kviews(det.keys@) =~= seq![dead_kv()]);
        lemma_starts_zero(nodes@, tail, unanchored, anchored, looks, newline);
        assert(starts@.subrange(0, 0) =~= Seq::<u32>::empty());
    }
    let mut k: usize = 0;
    while k < 12
        invariant
            forall|u: int| 0 <= u < 256 ==> (#[trigger] classes[u] as int) < nclasses,
            nfa_ok(nodes@),
            on ==> runs_ok(classes, rep, nclasses as int),
            n == nodes@.len(),
            (unanchored as int) < n,
            (anchored as int) < n,
            det.inv(2 * n as int),
            det.keys@.len() >= 1,
            sc.inv(2 * n as int),
            forall|j: int| 0 <= j < k ==> (#[trigger] starts[j] as int) < det.keys@.len(),
            det.raw@.len() == 0,
            prep_ok(nodes@, classes, any, looks, rep@, nclasses as int),
            starts_upto(nodes@, tail, unanchored, anchored, looks, newline, k as int) == Some((kviews(det.keys@), starts@.subrange(0, k as int))),
            k <= 12,
        decreases 12 - k,
    {
        let nfa_start = if k < KINDS {
            unanchored
        } else {
            anchored
        };
        let key = start_key(nodes, tail, nfa_start, k % KINDS, looks, newline, &mut sc)?;
        let ghost keys1 = det.keys@;
        let ghost starts1 = starts@;
        proof {
            lemma_start_view(key, nodes@, tail, nfa_start, k % KINDS, looks, newline);
        }
        let id = det.intern(key, Ghost(2 * n as int))?;
        starts[k] = id;
        proof {
            lemma_starts_step(
                nodes@,
                tail,
                unanchored,
                anchored,
                looks,
                newline,
                k as int,
                kviews(keys1),
                starts1.subrange(0, k as int),
                kviews(det.keys@),
                id,
            );
            assert(starts@.subrange(0, k + 1) =~= starts1.subrange(0, k as int).push(id));
        }
        k += 1;
    }
    let ghost st0 = kviews(det.keys@);
    let ghost reps = rep@.subrange(0, nclasses as int);
    proof {
        assert(0 * width == 0) by (nonlinear_arith);
        assert(starts@.subrange(0, 12) =~= starts@);
        assert(det.raw@ =~= Seq::<u32>::empty());
    }
    // Each state's transitions, in the order the states are found.
    let mut cache = Memo { lists: Vec::new(), stamp: Vec::new(), mark: 0, tab: Vec::new(), set: Vec::new() };
    if on {
        let mut k: usize = 0;
        while k < nclasses
            invariant
                forall|u: int| 0 <= u < 256 ==> (#[trigger] classes[u] as int) < nclasses,
                k <= nclasses,
                cache.lists@.len() == k,
                cache.stamp@.len() == k,
                cache.mark == 0,
                runs_ok(classes, rep, nclasses as int),
                forall|k2: int| 0 <= k2 < k ==> #[trigger] cache.stamp@[k2] == 0,
                prep_ok(nodes@, classes, any, looks, rep@, nclasses as int),
                starts_upto(nodes@, tail, unanchored, anchored, looks, newline, 12) == Some((st0, starts@)),
                st0 == kviews(det.keys@),
                det.raw@ == Seq::<u32>::empty(),
            decreases nclasses - k,
        {
            cache.lists.push(Vec::new());
            cache.stamp.push(0);
            k += 1;
        }
    }
    let mut s: usize = 0;
    while s < det.keys.len()
        invariant
            forall|u: int| 0 <= u < 256 ==> (#[trigger] classes[u] as int) < nclasses,
            nfa_ok(nodes@),
            n == nodes@.len(),
            det.inv(2 * n as int),
            det.keys@.len() >= 1,
            sc.inv(2 * n as int),
            s <= det.keys@.len(),
            width == nclasses + 1,
            nclasses <= 256,
            on ==> runs_ok(classes, rep, nclasses as int),
            on ==> cache.inv(nclasses as int),
            det.raw@.len() == s * width,
            forall|j: int| 0 <= j < det.raw@.len() ==> (#[trigger] det.raw@[j] as int) < det.keys@.len(),
            forall|j: int| 0 <= j < 12 ==> (#[trigger] starts[j] as int) < det.keys@.len(),
            prep_ok(nodes@, classes, any, looks, rep@, nclasses as int),
            reps == rep@.subrange(0, nclasses as int),
            starts_upto(nodes@, tail, unanchored, anchored, looks, newline, 12) == Some((st0, starts@)),
            rows_from(nodes@, tail, reps, nclasses as int, looks, newline, reverse, st0, Seq::<u32>::empty(), 0) == rows_from(
                nodes@,
                tail,
                reps,
                nclasses as int,
                looks,
                newline,
                reverse,
                kviews(det.keys@),
                det.raw@,
                s as int,
            ),
        decreases MAX_STATES + 1 - s,
    {
        let ghost keys1 = det.keys@;
        let ghost raw1 = det.raw@;
        row(nodes, tail, s, &classes, &rep, nclasses, looks, newline, reverse, on, &mut det, &mut sc, &mut cache)?;
        proof {
            let r = det.raw@.subrange(raw1.len() as int, det.raw@.len() as int);
            assert(det.raw@ =~= raw1 + r);
            lemma_kviews(keys1);
            lemma_rows_step(nodes@, tail, reps, nclasses as int, looks, newline, reverse, kviews(keys1), raw1, s as int, kviews(det.keys@), r);
        }
        // A search that can use the table only from a run start (`Dense::scans_fast`)
        // stops at the first unanchored start with more than three exit units: no
        // such start is a run, so the rest of the build would never be walked.
        if slow_start_useless && s != 0 && start_exits(&starts, &classes, det.raw.as_slice(), s, width) > 3 {
            return None;
        }
        proof {
            assert((s + 1) * width == s * width + width) by (nonlinear_arith);
        }
        s += 1;
    }
    proof {
        lemma_kviews(det.keys@);
        lemma_rows_done(nodes@, tail, reps, nclasses as int, looks, newline, reverse, kviews(det.keys@), det.raw@, s as int);
    }
    Some((det, starts, nclasses))
}

/// The exit units of state `s` (its row is `raw[s * width..]`) when it is one
/// of the unanchored starts, counted to 4; 0 when it is not a start, or
/// when none is below 0x80.
fn start_exits(starts: &[u32; 12], classes: &[u8; 256], raw: &[u32], s: usize, width: usize) -> (r: usize)
    ensures
        r <= 4,
{
    let mut k: usize = 0;
    let mut start = false;
    while k < KINDS
        invariant
            k <= KINDS,
        decreases KINDS - k,
    {
        if starts[k] as usize == s {
            start = true;
        }
        k += 1;
    }
    if !start {
        return 0;
    }
    let base = match s.checked_mul(width) {
        Some(b) => b,
        None => return 0,
    };
    let mut exits: usize = 0;
    let mut low = false;
    let mut b: usize = 0;
    while b < 256 && (exits <= 3 || !low)
        invariant
            b <= 256,
            exits <= 4,
        decreases 256 - b,
    {
        let c = classes[b] as usize;
        if base < raw.len() && c < raw.len() - base && raw[base + c] as usize != s {
            if exits < 4 {
                exits += 1;
            }
            if b < 0x80 {
                low = true;
            }
        }
        b += 1;
    }
    // None below 0x80: a run all of ASCII (`Exit::High`).
    if low {
        exits
    } else {
        0
    }
}

/// `v` is one of the first `count` (at most three) of `exit`.
spec fn exit_in(exit: [u8; 3], count: int, v: u8) -> bool {
    (count > 0 && exit[0] == v) || (count > 1 && exit[1] == v) || (count > 2 && exit[2] == v)
}

/// Every unit but `x`'s exits takes state `s`'s row at `base` back to `s`.
spec fn run_holds(raw: Seq<u32>, classes: [u8; 256], base: int, s: int, x: Exit) -> bool {
    forall|b: u8| !exits(x, b) ==> base + classes[b as int] < raw.len() && raw[base + classes[b as int]] as int == s
}

/// What [`finish`]'s first loop knows of state `j`'s entry and run.
spec fn entry_holds(
    raw: Seq<u32>,
    classes: [u8; 256],
    entry: Seq<u32>,
    run_of: Seq<u32>,
    runs: Seq<Exit>,
    stride: int,
    width: int,
    j: int,
) -> bool {
    &&& row_of(entry[j]) == j * stride
    &&& run_of[j] as int <= j
    &&& entry[j] & F_RUN != 0 ==> {
        &&& entry[j] & (F_DEAD | F_MATCH) == 0
        &&& (run_of[j] as int) < runs.len()
        &&& run_holds(raw, classes, j * width, j, runs[run_of[j] as int])
    }
}

/// What [`finish`]'s second loop knows of the table's entry `i`: a state's
/// entry for a unit class or the end, or the state's run index.
spec fn cell_holds(
    raw: Seq<u32>,
    entry: Seq<u32>,
    run_of: Seq<u32>,
    trans: Seq<u32>,
    stride: int,
    width: int,
    i: int,
) -> bool {
    let (j, c) = (i / stride, i % stride);
    if c < width {
        &&& j * width + c < raw.len()
        &&& (raw[j * width + c] as int) < entry.len()
        &&& trans[i] == entry[raw[j * width + c] as int]
    } else {
        trans[i] == run_of[j]
    }
}

/// An entry's row and flags: `row | flags` keeps the row below
/// [`ROW_MASK`] and the flags above it.
proof fn lemma_entry_bits(row: u32, flags: u32)
    requires
        row <= 0x00ff_ffff,
        flags & 0x00ff_ffff == 0,
    ensures
        (row | flags) & ROW_MASK == row,
        (row | flags) & F_RUN == flags & F_RUN,
        (row | flags) & (F_DEAD | F_MATCH) == flags & (F_DEAD | F_MATCH),
{
    assert((row | flags) & 0x00ff_ffffu32 == row && (row | flags) & 0x4000_0000u32 == flags & 0x4000_0000u32 && (row
        | flags) & (0x2000_0000u32 | 0x8000_0000u32) == flags & (0x2000_0000u32 | 0x8000_0000u32)) by (bit_vector)
        requires
            row <= 0x00ff_ffffu32,
            flags & 0x00ff_ffffu32 == 0,
    ;
}

/// The flags [`finish`] gives an entry are above the row bits, and adding
/// [`F_START`] keeps the others.
proof fn lemma_flag_bits(flags: u32, st: u32)
    requires
        flags == F_DEAD || flags == F_MATCH | F_TAIL || flags == F_MATCH || flags == F_RUN || flags == 0,
        st == 0 || st == F_START,
    ensures
        (flags | st) & 0x00ff_ffff == 0,
        (flags | st) & F_RUN == flags & F_RUN,
        (flags | st) & (F_DEAD | F_MATCH) == flags & (F_DEAD | F_MATCH),
        flags & F_RUN != 0 ==> flags & (F_DEAD | F_MATCH) == 0,
        flags & F_RUN != 0 ==> flags == F_RUN,
{
    assert(((flags | st) & 0x00ff_ffffu32 == 0) && ((flags | st) & 0x4000_0000u32 == flags & 0x4000_0000u32) && ((flags
        | st) & (0x2000_0000u32 | 0x8000_0000u32) == flags & (0x2000_0000u32 | 0x8000_0000u32)) && (flags
        & 0x4000_0000u32 != 0 ==> flags & (0x2000_0000u32 | 0x8000_0000u32) == 0) && (flags & 0x4000_0000u32 != 0 ==> flags == 0x4000_0000u32)) by (bit_vector)
        requires
            flags == 0x2000_0000u32 || flags == 0x8000_0000u32 | 0x1000_0000u32 || flags == 0x8000_0000u32 || flags
                == 0x4000_0000u32 || flags == 0,
            st == 0 || st == 0x0800_0000u32,
    ;
}

/// Adding [`F_START`] to `flags | st`, where `st` is 0 or [`F_START`], is
/// adding it to `flags`.
proof fn lemma_start_bit(flags: u32, st: u32)
    requires
        st == 0 || st == F_START,
    ensures
        (flags | st) | F_START == flags | F_START,
{
    assert((flags | st) | 0x0800_0000u32 == flags | 0x0800_0000u32) by (bit_vector)
        requires
            st == 0 || st == 0x0800_0000u32,
    ;
}

/// A run index below [`MAX_STATES`] is its own row and has no flag.
proof fn lemma_small_bits(x: u32)
    requires
        x < 512,
    ensures
        x & ROW_MASK == x,
        x & F_RUN == 0,
{
    assert(x & 0x00ff_ffffu32 == x && x & 0x4000_0000u32 == 0) by (bit_vector)
        requires
            x < 512u32,
    ;
}

/// `j * stride + c` is entry `c` of row `j`.
proof fn lemma_cell_index(j: int, c: int, stride: int)
    requires
        0 <= j,
        0 <= c < stride,
    ensures
        (j * stride + c) / stride == j,
        (j * stride + c) % stride == c,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(j * stride + c, stride, j, c);
}

/// The entry of a state `to` of [`finish`]'s table is well formed.
proof fn lemma_finish_entry(
    t: &Table,
    raw: Seq<u32>,
    entry: Seq<u32>,
    run_of: Seq<u32>,
    states: int,
    width: int,
    to: int,
)
    requires
        0 <= to < states == entry.len() == run_of.len(),
        t.stride == width + 1,
        2 <= t.stride,
        t.trans@.len() == states * t.stride,
        forall|j: int| 0 <= j < states ==> entry_holds(raw, t.classes, entry, run_of, t.runs@, t.stride as int, width, j),
        forall|i: int| 0 <= i < t.trans@.len() ==> #[trigger] cell_holds(raw, entry, run_of, t.trans@, t.stride as int, width, i),
        forall|b: int| 0 <= b < 256 ==> (#[trigger] t.classes[b] as int) < t.stride - 2,
    ensures
        t.entry_ok(entry[to]),
{
    let stride = t.stride as int;
    let e = entry[to];
    assert(entry_holds(raw, t.classes, entry, run_of, t.runs@, stride, width, to));
    assert(row_of(e) + stride <= t.trans@.len()) by (nonlinear_arith)
        requires
            row_of(e) == to * stride,
            0 <= to < states,
            t.trans@.len() == states * stride,
    ;
    if e & F_RUN != 0 {
        let r = to * stride;
        lemma_cell_index(to, width, stride);
        assert(cell_holds(raw, entry, run_of, t.trans@, stride, width, r + width));
        assert(r + width < t.trans@.len()) by (nonlinear_arith)
            requires
                r == to * stride,
                0 <= to < states,
                t.trans@.len() == states * stride,
                width == stride - 1,
        ;
        assert(t.run_index(r) == run_of[to] as int);
        let x = t.runs@[run_of[to] as int];
        assert forall|b: u8| !exits(x, b) implies t.trans@[r + t.classes[b as int] as int] == e by {
            let c = t.classes[b as int] as int;
            lemma_cell_index(to, c, stride);
            assert(r + c < t.trans@.len()) by (nonlinear_arith)
                requires
                    r == to * stride,
                    0 <= to < states,
                    t.trans@.len() == states * stride,
                    0 <= c < stride,
            ;
            assert(cell_holds(raw, entry, run_of, t.trans@, stride, width, r + c));
        }
    }
}

/// A run index of [`finish`]'s table, read as an entry, is well formed:
/// a row inside the table and no flag.
proof fn lemma_finish_run_index(t: &Table, x: u32, states: int)
    requires
        (x as int) < states <= MAX_STATES,
        2 <= t.stride,
        t.trans@.len() == states * t.stride,
    ensures
        t.entry_ok(x),
{
    lemma_small_bits(x);
    let stride = t.stride as int;
    assert(x + stride <= states * stride) by (nonlinear_arith)
        requires
            0 <= x < states,
            2 <= stride,
    ;
}

/// The units below `b` that leave the state `s`, whose row starts at
/// `base` of `raw`, in order.
spec fn exits_upto(raw: Seq<u32>, base: int, s: int, classes: [u8; 256], b: int) -> Seq<u8>
    decreases b,
{
    if b <= 0 {
        seq![]
    } else {
        let l = exits_upto(raw, base, s, classes, b - 1);
        if raw[base + classes[b - 1] as int] as int != s {
            l.push((b - 1) as u8)
        } else {
            l
        }
    }
}

/// A unit below `b` and below 0x80 leaves the state `s`, whose row starts
/// at `base` of `raw`.
spec fn low_upto(raw: Seq<u32>, base: int, s: int, classes: [u8; 256], b: int) -> bool
    decreases b,
{
    if b <= 0 {
        false
    } else {
        low_upto(raw, base, s, classes, b - 1) || (b - 1 < 0x80 && raw[base + classes[b - 1] as int] as int != s)
    }
}

/// The units that leave the state `s` of a DFA with `nclasses` classes.
spec fn state_exits(raw: Seq<u32>, nclasses: int, classes: [u8; 256], s: int) -> Seq<u8> {
    exits_upto(raw, s * (nclasses + 1), s, classes, 256)
}

/// The run whose exits are `l`: at most three of them, or more, all at or
/// above 0x80.
spec fn exit_of(l: Seq<u8>) -> Exit {
    if l.len() == 0 {
        Exit::Zero
    } else if l.len() == 1 {
        Exit::One(l[0])
    } else if l.len() == 2 {
        Exit::Two(l[0], l[1])
    } else if l.len() == 3 {
        Exit::Three(l[0], l[1], l[2])
    } else {
        Exit::High
    }
}

/// The state `s` of `st` is a run: neither the dead state nor a match
/// state, with at most three units that leave it, or none below 0x80.
spec fn is_run(st: Seq<KeyView>, raw: Seq<u32>, nclasses: int, classes: [u8; 256], s: int) -> bool {
    s != 0 && !st[s].is_match && (state_exits(raw, nclasses, classes, s).len() <= 3 || !low_upto(
        raw,
        s * (nclasses + 1),
        s,
        classes,
        256,
    ))
}

/// The state `s`'s flags before the start flag.
spec fn base_flags(st: Seq<KeyView>, raw: Seq<u32>, nclasses: int, classes: [u8; 256], s: int) -> u32 {
    if s == 0 {
        F_DEAD
    } else if st[s].is_match {
        if st[s].tail {
            F_MATCH | F_TAIL
        } else {
            F_MATCH
        }
    } else if is_run(st, raw, nclasses, classes, s) {
        F_RUN
    } else {
        0
    }
}

/// The flags `f` with [`F_START`] added for each of the first `k` starts
/// that is the state `s`, the dead state aside.
spec fn start_bits(f: u32, starts: Seq<u32>, s: int, k: int) -> u32
    decreases k,
{
    if k <= 0 {
        f
    } else {
        let g = start_bits(f, starts, s, k - 1);
        if s != 0 && starts[k - 1] as int == s {
            g | F_START
        } else {
            g
        }
    }
}

/// The entry of the state `s`: its row and flags.
spec fn entry_spec(st: Seq<KeyView>, raw: Seq<u32>, nclasses: int, classes: [u8; 256], starts: Seq<u32>, s: int) -> u32 {
    ((s * (nclasses + 2)) as u32) | start_bits(base_flags(st, raw, nclasses, classes, s), starts, s, KINDS as int)
}

/// The runs of the states below `s`, in order.
spec fn runs_upto(st: Seq<KeyView>, raw: Seq<u32>, nclasses: int, classes: [u8; 256], s: int) -> Seq<Exit>
    decreases s,
{
    if s <= 0 {
        seq![]
    } else {
        let r = runs_upto(st, raw, nclasses, classes, s - 1);
        if is_run(st, raw, nclasses, classes, s - 1) {
            r.push(exit_of(state_exits(raw, nclasses, classes, s - 1)))
        } else {
            r
        }
    }
}

/// The run column of the state `s`: its run's index, or 0.
spec fn run_col(st: Seq<KeyView>, raw: Seq<u32>, nclasses: int, classes: [u8; 256], s: int) -> u32 {
    if is_run(st, raw, nclasses, classes, s) {
        runs_upto(st, raw, nclasses, classes, s).len() as u32
    } else {
        0
    }
}

/// The first `c` entries of the state `s`'s row: the entries of the
/// states its transitions name.
spec fn row_trans(st: Seq<KeyView>, raw: Seq<u32>, nclasses: int, classes: [u8; 256], starts: Seq<u32>, s: int, c: int) -> Seq<u32>
    decreases c,
{
    if c <= 0 {
        seq![]
    } else {
        row_trans(st, raw, nclasses, classes, starts, s, c - 1).push(
            entry_spec(st, raw, nclasses, classes, starts, raw[s * (nclasses + 1) + c - 1] as int),
        )
    }
}

/// The rows of the states below `s`: each one's entries, then its run
/// column.
spec fn trans_upto(st: Seq<KeyView>, raw: Seq<u32>, nclasses: int, classes: [u8; 256], starts: Seq<u32>, s: int) -> Seq<u32>
    decreases s,
{
    if s <= 0 {
        seq![]
    } else {
        trans_upto(st, raw, nclasses, classes, starts, s - 1) + row_trans(st, raw, nclasses, classes, starts, s - 1, nclasses + 1).push(
            run_col(st, raw, nclasses, classes, s - 1),
        )
    }
}

/// The table [`finish`] makes from the states `st`, their transitions
/// `raw` (a row of `nclasses + 1` for each) and the 12 starts, when it
/// makes one: its stride, its entries, its runs and its start entries.
spec fn finish_spec(st: Seq<KeyView>, raw: Seq<u32>, nclasses: int, classes: [u8; 256], starts: Seq<u32>) -> (int, Seq<u32>, Seq<Exit>, Seq<u32>) {
    (
        nclasses + 2,
        trans_upto(st, raw, nclasses, classes, starts, st.len() as int),
        runs_upto(st, raw, nclasses, classes, st.len() as int),
        Seq::new(12, |k: int| entry_spec(st, raw, nclasses, classes, starts, starts[k] as int)),
    )
}

/// The table from the DFA's states: rows of `nclasses + 2` entries, the
/// flags of each state, and the runs. It is well formed by construction,
/// and when it makes one, it is [`finish_spec`]'s, a function of the
/// states' views, the transitions, the classes and the starts.
fn finish(det: &Det, nclasses: usize, classes: [u8; 256], starts: [u32; 12]) -> (r: Option<Table>)
    requires
        nclasses <= 256,
        det.keys@.len() <= MAX_STATES,
        forall|b: int| 0 <= b < 256 ==> (#[trigger] classes[b] as int) < nclasses,
    ensures
        r matches Some(t) ==> t.wf(),
        r matches Some(t) ==> t.classes == classes && (t.stride as int, t.trans@, t.runs@, t.starts@) == finish_spec(
            kviews(det.keys@),
            det.raw@,
            nclasses as int,
            classes,
            starts@,
        ),
{
    let ghost sv = kviews(det.keys@);
    let ghost sts = starts@;
    proof {
        lemma_kviews(det.keys@);
    }
    let states = det.keys.len();
    let width = nclasses + 1;
    let stride = nclasses + 2;
    let ghost raw = det.raw@;
    // Each state's entry: its row and flags.
    let mut entry: Vec<u32> = Vec::new();
    let mut runs: Vec<Exit> = Vec::new();
    let mut run_of: Vec<u32> = Vec::new();
    let mut row: usize = 0;
    let mut base: usize = 0;
    let mut s: usize = 0;
    while s < states
        invariant
            row <= MAX_ENTRIES,
            states == det.keys@.len() <= MAX_STATES,
            s <= states,
            stride == nclasses + 2,
            width == nclasses + 1,
            nclasses <= 256,
            raw == det.raw@,
            runs@.len() <= s,
            row == s * stride,
            base == s * width,
            entry@.len() == s,
            run_of@.len() == s,
            forall|b: int| 0 <= b < 256 ==> (#[trigger] classes[b] as int) < nclasses,
            forall|j: int|
                0 <= j < s ==> entry_holds(raw, classes, entry@, run_of@, runs@, stride as int, width as int, j),
            sv.len() == states,
            forall|i: int| 0 <= i < states ==> #[trigger] sv[i] == kview(det.keys@[i]),
            sts == starts@,
            forall|j: int| 0 <= j < s ==> #[trigger] entry@[j] == entry_spec(sv, raw, nclasses as int, classes, sts, j),
            forall|j: int| 0 <= j < s ==> #[trigger] run_of@[j] == run_col(sv, raw, nclasses as int, classes, j),
            runs@ == runs_upto(sv, raw, nclasses as int, classes, s as int),
        decreases states - s,
    {
        if row > MAX_ENTRIES - stride {
            return None;
        }
        let ghost runs0 = runs@;
        let mut flags: u32 = 0;
        let mut x: u32 = 0;
        if s == 0 {
            flags = F_DEAD;
        } else if det.keys[s].is_match {
            flags = if det.keys[s].tail {
                F_MATCH | F_TAIL
            } else {
                F_MATCH
            };
            proof {
                assert(0x8000_0000u32 | 0x1000_0000u32 == 0x9000_0000u32) by (bit_vector);
            }
        } else {
            // A run: the units that leave the state, at most three or none
            // below 0x80.
            let mut exit: [u8; 3] = [0; 3];
            let mut count: usize = 0;
            let mut low = false;
            let mut b: usize = 0;
            while b < 256
                invariant
                    b <= 256,
                    count <= 4,
                    s < states == det.keys@.len(),
                    flags == 0,
                    x == 0,
                    runs@ == runs0,
                    raw == det.raw@,
                    base == s * width,
                    width == nclasses + 1,
                    forall|u: int| 0 <= u < 256 ==> (#[trigger] classes[u] as int) < nclasses,
                    forall|u: int|
                        0 <= u < b ==> base + classes[u] < raw.len() && (raw[base + #[trigger] classes[u]] as int != s
                            ==> count >= 4 || exit_in(exit, count as int, u as u8)),
                    nclasses <= 256,
                    count as int == (if exits_upto(raw, base as int, s as int, classes, b as int).len() < 4 {
                        exits_upto(raw, base as int, s as int, classes, b as int).len()
                    } else {
                        4
                    }),
                    forall|i: int|
                        0 <= i < 3 && i < exits_upto(raw, base as int, s as int, classes, b as int).len() ==> #[trigger] exit[i]
                            == exits_upto(raw, base as int, s as int, classes, b as int)[i],
                    low == low_upto(raw, base as int, s as int, classes, b as int),
                    forall|u: int|
                        0 <= u < b && u < 0x80 && raw[base + #[trigger] classes[u]] as int != s ==> low,
                decreases 256 - b,
            {
                let c = classes[b] as usize;
                let i = base.checked_add(c)?;
                if c < nclasses && i < det.raw.len() {
                    if det.raw[i] as usize != s {
                        if b < 0x80 {
                            low = true;
                        }
                        if count < 3 {
                            exit[count] = b as u8;
                        }
                        if count < 4 {
                            count += 1;
                        }
                    }
                } else {
                    return None;
                }
                b += 1;
            }
            if count <= 3 || !low {
                x = runs.len() as u32;
                let ex = if count == 0 {
                    Exit::Zero
                } else if count == 1 {
                    Exit::One(exit[0])
                } else if count == 2 {
                    Exit::Two(exit[0], exit[1])
                } else if count == 3 {
                    Exit::Three(exit[0], exit[1], exit[2])
                } else {
                    Exit::High
                };
                proof {
                    assert forall|v: u8| !exits(ex, v) implies base + classes[v as int] < raw.len() && raw[base
                        + classes[v as int]] as int == s by {
                        assert(0 <= v as int && (v as int) < 256);
                        assert(((v as int) as u8) == v);
                    }
                }
                runs.push(ex);
                flags = F_RUN;
                proof {
                    assert(runs@[x as int] == ex);
                    assert(run_holds(raw, classes, base as int, s as int, ex));
                    assert((x as int) == runs0.len());
                }
            }
        }
        proof {
            assert(flags == F_RUN ==> (x as int) == runs0.len() && runs@.len() == runs0.len() + 1 && run_holds(
                raw,
                classes,
                base as int,
                s as int,
                runs@[x as int],
            ));
            assert(flags != F_RUN ==> runs@ == runs0 && x == 0);
        }
        // An unanchored start state, which a walk that comes back to it
        // can restart from.
        let mut st: u32 = 0;
        let mut k: usize = 0;
        proof {
            assert(flags | 0u32 == flags) by (bit_vector);
        }
        while k < KINDS
            invariant
                st == 0 || st == F_START,
                k <= KINDS,
                sts == starts@,
                flags | st == start_bits(flags, sts, s as int, k as int),
            decreases KINDS - k,
        {
            if s != 0 && starts[k] as usize == s {
                proof {
                    lemma_start_bit(flags, st);
                }
                st = F_START;
            }
            k += 1;
        }
        proof {
            lemma_flag_bits(flags, st);
            lemma_entry_bits(row as u32, flags | st);
        }
        let ghost entry0 = entry@;
        let ghost run_of0 = run_of@;
        entry.push((row as u32) | (flags | st));
        run_of.push(x);
        proof {
            assert forall|j: int| 0 <= j < s + 1 implies entry_holds(
                raw,
                classes,
                entry@,
                run_of@,
                runs@,
                stride as int,
                width as int,
                j,
            ) by {
                if j < s {
                    assert(entry_holds(raw, classes, entry0, run_of0, runs0, stride as int, width as int, j));
                    assert(entry@[j] == entry0[j] && run_of@[j] == run_of0[j]);
                    if entry0[j] & F_RUN != 0 {
                        assert(runs@[run_of0[j] as int] == runs0[run_of0[j] as int]);
                    }
                } else {
                    assert(entry@[j] == (row as u32) | (flags | st));
                }
            }
            assert((s + 1) * stride == s * stride + stride) by (nonlinear_arith);
            assert((s + 1) * width == s * width + width) by (nonlinear_arith);
        }
        row += stride;
        base = base.checked_add(width)?;
        s += 1;
    }
    let ghost entries = entry@;
    let ghost run_ofs = run_of@;
    let mut trans: Vec<u32> = Vec::new();
    if budget::try_reserve_exact(&mut trans, row).is_err() {
        return None;
    }
    let mut base: usize = 0;
    let mut s: usize = 0;
    while s < states
        invariant
            s <= states == entry@.len() == run_of@.len(),
            entry@ == entries,
            run_of@ == run_ofs,
            raw == det.raw@,
            stride == nclasses + 2,
            width == nclasses + 1,
            nclasses <= 256,
            base == s * width,
            trans@.len() == s * stride,
            forall|i: int|
                0 <= i < trans@.len() ==> #[trigger] cell_holds(raw, entries, run_ofs, trans@, stride as int, width as int, i),
            sv.len() == states,
            sts == starts@,
            forall|j: int| 0 <= j < states ==> #[trigger] entries[j] == entry_spec(sv, raw, nclasses as int, classes, sts, j),
            forall|j: int| 0 <= j < states ==> #[trigger] run_ofs[j] == run_col(sv, raw, nclasses as int, classes, j),
            runs@ == runs_upto(sv, raw, nclasses as int, classes, states as int),
            trans@ == trans_upto(sv, raw, nclasses as int, classes, sts, s as int),
        decreases states - s,
    {
        let ghost row_start = trans@.len();
        let mut c: usize = 0;
        while c < width
            invariant
                c <= width,
                s < states == entry@.len() == run_of@.len(),
                entry@ == entries,
                run_of@ == run_ofs,
                raw == det.raw@,
                stride == width + 1,
                width == nclasses + 1,
                nclasses <= 256,
                base == s * width,
                row_start == s * stride,
                trans@.len() == row_start + c,
                forall|i: int|
                    0 <= i < trans@.len() ==> #[trigger] cell_holds(raw, entries, run_ofs, trans@, stride as int, width as int, i),
                sv.len() == states,
                sts == starts@,
                forall|j: int| 0 <= j < states ==> #[trigger] entries[j] == entry_spec(sv, raw, nclasses as int, classes, sts, j),
                forall|j: int| 0 <= j < states ==> #[trigger] run_ofs[j] == run_col(sv, raw, nclasses as int, classes, j),
                runs@ == runs_upto(sv, raw, nclasses as int, classes, states as int),
                trans@ == trans_upto(sv, raw, nclasses as int, classes, sts, s as int) + row_trans(sv, raw, nclasses as int, classes, sts, s as int, c as int),
            decreases width - c,
        {
            let i = base.checked_add(c)?;
            if i >= det.raw.len() {
                return None;
            }
            let to = det.raw[i] as usize;
            if to >= entry.len() {
                return None;
            }
            // A match that took the final newline ends only at the end.
            if c < nclasses && to < det.keys.len() && det.keys[to].tail {
                return None;
            }
            let ghost t0 = trans@;
            trans.push(entry[to]);
            proof {
                let a = trans_upto(sv, raw, nclasses as int, classes, sts, s as int);
                let r = row_trans(sv, raw, nclasses as int, classes, sts, s as int, c as int);
                assert(trans@ =~= a + r.push(entry_spec(sv, raw, nclasses as int, classes, sts, raw[s * width + c] as int)));
                lemma_cell_index(s as int, c as int, stride as int);
                assert forall|i2: int| 0 <= i2 < trans@.len() implies #[trigger] cell_holds(
                    raw,
                    entries,
                    run_ofs,
                    trans@,
                    stride as int,
                    width as int,
                    i2,
                ) by {
                    if i2 < t0.len() {
                        assert(cell_holds(raw, entries, run_ofs, t0, stride as int, width as int, i2));
                        assert(trans@[i2] == t0[i2]);
                    }
                }
            }
            c += 1;
        }
        if s >= run_of.len() {
            return None;
        }
        let ghost t0 = trans@;
        trans.push(run_of[s]);
        proof {
            let a = trans_upto(sv, raw, nclasses as int, classes, sts, s as int);
            let r = row_trans(sv, raw, nclasses as int, classes, sts, s as int, width as int);
            assert(trans@ =~= a + r.push(run_col(sv, raw, nclasses as int, classes, s as int)));
            lemma_cell_index(s as int, width as int, stride as int);
            assert forall|i2: int| 0 <= i2 < trans@.len() implies #[trigger] cell_holds(
                raw,
                entries,
                run_ofs,
                trans@,
                stride as int,
                width as int,
                i2,
            ) by {
                if i2 < t0.len() {
                    assert(cell_holds(raw, entries, run_ofs, t0, stride as int, width as int, i2));
                    assert(trans@[i2] == t0[i2]);
                }
            }
            assert((s + 1) * stride == s * stride + stride) by (nonlinear_arith);
            assert((s + 1) * width == s * width + width) by (nonlinear_arith);
        }
        base = base.checked_add(width)?;
        s += 1;
    }
    let mut st = [0u32; 12];
    let mut k: usize = 0;
    while k < 12
        invariant
            k <= 12,
            states == entry@.len(),
            entry@ == entries,
            forall|j: int| 0 <= j < k ==> exists|to: int| 0 <= to < states && #[trigger] st[j] == entries[to],
            sv.len() == states,
            sts == starts@,
            forall|j: int| 0 <= j < states ==> #[trigger] entries[j] == entry_spec(sv, raw, nclasses as int, classes, sts, j),
            forall|j: int| 0 <= j < states ==> #[trigger] run_ofs[j] == run_col(sv, raw, nclasses as int, classes, j),
            runs@ == runs_upto(sv, raw, nclasses as int, classes, states as int),
            trans@ == trans_upto(sv, raw, nclasses as int, classes, sts, states as int),
            raw == det.raw@,
            nclasses <= 256,
            forall|j: int| 0 <= j < k ==> #[trigger] st[j] == entry_spec(sv, raw, nclasses as int, classes, sts, sts[j] as int),
        decreases 12 - k,
    {
        let to = starts[k] as usize;
        if to >= entry.len() {
            return None;
        }
        st[k] = entry[to];
        proof {
            assert(st[k as int] == entries[to as int]);
        }
        k += 1;
    }
    let t = Table { classes, stride, trans, runs, starts: st };
    proof {
        assert(st@ =~= Seq::new(12, |k: int| entry_spec(sv, raw, nclasses as int, classes, sts, sts[k] as int)));
        assert forall|i: int| 0 <= i < t.trans@.len() implies t.entry_ok(#[trigger] t.trans@[i]) by {
            assert(cell_holds(raw, entries, run_ofs, t.trans@, stride as int, width as int, i));
            let (j, c) = (i / stride as int, i % stride as int);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, stride as int);
            assert(0 <= j < states) by (nonlinear_arith)
                requires
                    0 <= i < states * stride,
                    i == stride * j + c,
                    0 <= c < stride,
                    stride >= 2,
            ;
            if c < width {
                lemma_finish_entry(&t, raw, entries, run_ofs, states as int, width as int, raw[j * width + c] as int);
            } else {
                assert(entry_holds(raw, classes, entries, run_ofs, t.runs@, stride as int, width as int, j));
                lemma_finish_run_index(&t, run_ofs[j], states as int);
            }
        }
        assert forall|k2: int| 0 <= k2 < 12 implies t.entry_ok(#[trigger] t.starts[k2]) by {
            let to = choose|to: int| 0 <= to < states && st[k2] == entries[to];
            lemma_finish_entry(&t, raw, entries, run_ofs, states as int, width as int, to);
        }
    }
    Some(t)
}

/// The dense DFAs of `hir` (lowered for the linear engine, with the
/// pattern's newline and its synthetic group, `Facts::synthetic`), or `None` when a table would pass the limits or the
/// pattern has a look the walk does not know. The NFAs are the meta
/// engine's ([`nfa_read`]), the reverse one shrunk, the construction
/// regex-automata's determinizer, and the tables are well formed by
/// construction ([`Table::wf`]). The engine builds through [`build_for`]
/// (`linear::dense_of`); the tests build the whole DFA here.
#[cfg(any(test, feature = "test-util"))]
pub(crate) fn build(hir: &Hir, newline: u8, synthetic: Option<u32>) -> (r: Option<Dense>)
    ensures
        r matches Some(d) ==> d.wf(),
{
    build_with(hir, newline, synthetic, true, false, FUEL)
}

/// The dense DFAs of `hir`, as `build` makes them, or, for searches that
/// can use the DFA only from a run start
/// (`slow_start_useless`: unanchored, with no prefilter): `None`, and no
/// reverse table, as soon as an unanchored start has more than three exit
/// units, unless every match starts at the search's start. Such a search on a
/// pattern led by a wide class (`wide_lead`) reads no NFA at all.
pub(crate) fn build_for(
    hir: &Hir,
    newline: u8,
    synthetic: Option<u32>,
    slow_start_useless: bool,
    wide_lead: bool,
) -> (r: Option<Dense>)
    ensures
        r matches Some(d) ==> d.wf(),
{
    // A pattern led by a wide class (`class::leads_wide`) has an unanchored
    // start that is no run: a search that can walk the tables only from a
    // run start never walks them, so not even the forward NFA is read.
    if slow_start_useless && wide_lead {
        return None;
    }
    build_with(hir, newline, synthetic, true, slow_start_useless, FUEL)
}

/// [`build_for`], with the per-state successor memo or without it (the
/// tables are the same; the memo only skips recomputing a successor), and
/// `fuel` for each table's construction ([`FUEL`] but in tests).
pub(crate) fn build_with(
    hir: &Hir,
    newline: u8,
    synthetic: Option<u32>,
    memo: bool,
    slow_start_useless: bool,
    fuel: u64,
) -> (r: Option<Dense>)
    ensures
        r matches Some(d) ==> d.wf(),
{
    // The synthetic group's start slot (regex-automata numbers group `g`'s
    // slots `2g` and `2g + 1`), which tags the threads that take the final
    // newline.
    let tail = match synthetic {
        Some(g) => Some((g as usize).checked_mul(2)?),
        None => None,
    };
    let (fnodes, funanch, fanch, fclasses) = nfa_read(hir, newline, false, tail.is_some())?;
    if !nodes_ok(&fnodes) {
        return None;
    }
    let fast = slow_start_useless && funanch != fanch;
    let fwd = build_table(&fnodes, tail, funanch, fanch, fclasses, newline, false, memo, fast, fuel)?;
    let (rnodes, runanch, ranch, rclasses) = nfa_read(hir, newline, true, false)?;
    if !nodes_ok(&rnodes) {
        return None;
    }
    let rev = build_table(&rnodes, None, runanch, ranch, rclasses, newline, true, memo, false, fuel)?;
    // `build_table` proves both tables well formed; debug builds still run
    // the check, as the proof's oracle.
    if cfg!(debug_assertions) && (!fwd.check() || !rev.check()) {
        return None;
    }
    let fwd_one_start = same_starts(&fwd, 0);
    let rev_one_start = same_starts(&rev, KINDS);
    Some(Dense { fwd, rev, always_anchored: funanch == fanch, newline, fwd_one_start, rev_one_start })
}

/// The six start entries of `t` from `at` (0 or [`KINDS`]) are one.
pub(crate) open spec fn one_start(t: &Table, at: int) -> bool {
    forall|k: int| 0 <= k < KINDS ==> #[trigger] t.starts[at + k] == t.starts[at]
}

/// [`one_start`], computed.
fn same_starts(t: &Table, at: usize) -> (r: bool)
    requires
        at == 0 || at == KINDS,
    ensures
        r ==> one_start(t, at as int),
{
    let mut k: usize = 1;
    while k < KINDS
        invariant
            1 <= k <= KINDS,
            at == 0 || at == KINDS,
            forall|j: int| 0 <= j < k ==> #[trigger] t.starts[at + j] == t.starts[at as int],
        decreases KINDS - k,
    {
        if t.starts[at + k] != t.starts[at] {
            return false;
        }
        k += 1;
    }
    true
}

/// [`nfa_ok`], checked, with both starts in range.
fn nodes_ok(nodes: &[Node]) -> (r: bool)
    ensures
        r ==> nfa_ok(nodes@),
{
    nodes.len() <= MAX_NODES && super::onepass::nodes_ok(nodes)
}

/// The NFA the meta engine builds from `hir` for a match-only search
/// (forward, or reverse for the start), as [`Node`]s, with its
/// unanchored and anchored starts and unit classes; with `captures`, its
/// capture states too (the synthetic group's tags the threads). The
/// reverse NFA is built with regex-automata's `shrink`, which the meta
/// engine leaves off (`Config::to_thompson_config`): it keeps the reversed
/// language and makes a reverse UTF-8 class's NFA several times smaller
/// (`\p{Lu}`: 758 states to 88).
///
/// Trusted (S-dn1-1): regex-automata's NFA compiler, read state by state,
/// and that its shrink keeps the reverse NFA's language; [`build_for`] checks
/// what it reads.
#[verifier::external_body]
fn nfa_read(hir: &Hir, newline: u8, reverse: bool, captures: bool) -> (r: Option<(Vec<Node>, u32, u32, [u8; 256])>)
    ensures
        r matches Some((nodes, u, a, _)) ==> (u as int) < nodes@.len() && (a as int) < nodes@.len(),
{
    let mut look = LookMatcher::new();
    look.set_line_terminator(newline);
    let nfa: NFA = thompson::Compiler::new()
        .configure(
            thompson::Config::new()
                .utf8(false)
                .nfa_size_limit(Some(NFA_LIMIT))
                .shrink(reverse)
                .which_captures(if captures { WhichCaptures::All } else { WhichCaptures::None })
                .reverse(reverse)
                .look_matcher(look),
        )
        .build_from_hir(hir)
        .ok()?;
    if nfa.pattern_len() != 1 || nfa.states().len() > MAX_NODES {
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
    let unanchored = u32::try_from(nfa.start_unanchored().as_usize()).ok()?;
    let anchored = u32::try_from(nfa.start_anchored().as_usize()).ok()?;
    Some((nodes, unanchored, anchored, classes))
}

} // verus!

#[cfg(test)]
mod tests;
