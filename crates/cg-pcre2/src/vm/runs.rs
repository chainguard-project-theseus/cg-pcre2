//! The class run table (`MatchState::runs`, #316, #407): where the runs of
//! a repeated one-unit item ended earlier in one match call. Inside
//! `verus!` (verus/theorems/MR1.md): its byte counts, its capacity and
//! what its entries hold are proved.

use std::mem::size_of;

use super::script_run::SrEntry;
use crate::budget;
use vstd::prelude::*;

verus! {

#[cfg(verus_keep_ghost)]
use vstd::layout::size_of as spec_size_of;

/// Where the runs of a repeated single-unit class (outside UTF mode) ended
/// earlier in one match call, one entry per one-unit `RepeatOne` (numbered by
/// `VerifiedProgram::class_runs`), so a run that reaches one of them ends
/// where it did without being scanned again (#316). Upstream scans such a
/// run (`\S*+` before `$`) again each time, uncounted, and so did cg-pcre2:
/// one scan per count of a group around it per start position, quadratic
/// work that `match_limit` never sees.
///
/// A run that reaches a unit inside an earlier run `from..end` of the same
/// item over the same subject takes every unit up to `end` and stops there
/// as that one did, at the same mismatching unit or at the end of the
/// subject, provided the repeat's count limit does not stop it first. The
/// other one-unit repeats (`VerifiedProgram::class_runs` lists them too: a
/// class in UTF mode, a character, `.` and `\C`, #407) record `count`
/// items from where they had their minimum, and a repeat that has its
/// minimum at `from` again takes them whole and tests the item after
/// them; one that stands elsewhere scans, since in UTF mode an item's
/// width is not known without decoding it. Each
/// entry records the subject the attempt saw (cut at its bounds, or
/// narrowed by `(*scan_substring:)`) and the match call it belongs to, so
/// a new call costs nothing and a run over another subject is a miss that
/// replaces the entry. The driver starts a call for each match call and
/// runs its attempts in it; each public `vm::exec_with` call is a call of
/// its own ([`Runs::start_call`]). A callout does not end a call. The table is charged
/// to the heap limit and gives way to it: a run that does not fit is not
/// recorded, and a table dropped before the limit would trip stays off
/// for the rest of the call, so it cannot be refilled and dropped again
/// and again.
///
/// [`Runs::holds`] states a property of every entry the current call
/// reads ([`Runs::live`]): [`Runs::put`] keeps any property the run it
/// records has, and nothing else makes an entry live
/// (verus/theorems/MR1.md).
#[derive(Debug)]
pub(crate) struct Runs {
    /// The current match call's number; entries of other calls are stale.
    call: u32,
    /// Off for the rest of the call: the table gave way to the heap limit.
    off: bool,
    /// A match call has started that no attempt has run in yet
    /// ([`Runs::start_call`]).
    pending: bool,
    entries: Vec<Entry>,
    /// The script-run table (`script_run::SrEntry`,
    /// verus/theorems/SC1.md): a cache of what the current attempt's
    /// checks learned of the runs from its starts, an entry live when its
    /// stamp is `stamp`. Each entry names its start, and a check reads only
    /// an entry for its own, so the slot a start takes is free to choose:
    /// `Machine::script_slot` takes its distance past the attempt's start,
    /// modulo the length where the table does not reach it. The table
    /// grows within max(16, 4 × (`filled` + 1)) entries, so its size
    /// follows the starts checked, not how far apart they are. It grows within the
    /// heap limit as the class runs do, and it gives way to the limit with
    /// them, its buffer freed ([`Runs::drop_table`]). A new attempt makes
    /// every entry stale without touching them ([`Runs::begin`]).
    table: Vec<TEntry>,
    /// The current attempt's stamp; entries of other attempts are stale.
    stamp: u32,
    /// How many entries the current attempt recorded where the slot held
    /// none of its start: a slot it had not recorded in, or one another
    /// start held (two starts that share a slot count each time they
    /// displace each other, so the table grows apart from them). Each is
    /// a start's first check since its entry, if any, was displaced, which
    /// read at least one character, a match call.
    filled: usize,
}

/// One script-run table entry: the attempt it was recorded in, and what
/// it learned.
#[derive(Copy, Debug)]
struct TEntry {
    stamp: u32,
    e: SrEntry,
}

impl Clone for TEntry {
    /// A copy, which Verus needs to know of the entries a resize fills
    /// the table with.
    #[inline(always)]
    fn clone(&self) -> (r: TEntry)
        ensures
            r == *self,
    {
        *self
    }
}

impl TEntry {
    /// What an entry holds before a check records one: stamp 0, which no
    /// attempt has ([`Runs::begin`]).
    fn blank() -> (r: TEntry)
        ensures
            r.stamp == 0,
    {
        TEntry { stamp: 0, e: SrEntry::blank() }
    }
}

/// `n` times the size of a script-run table entry, saturating at
/// `usize::MAX`, as [`Runs::bytes`] and [`Runs::table_growth`] count.
spec fn table_bytes(n: int) -> usize {
    if n * spec_size_of::<TEntry>() <= usize::MAX {
        (n * spec_size_of::<TEntry>()) as usize
    } else {
        usize::MAX
    }
}

/// `a + b`, saturating at `usize::MAX`.
spec fn add_sat(a: usize, b: usize) -> usize {
    if a + b <= usize::MAX {
        (a + b) as usize
    } else {
        usize::MAX
    }
}

/// One [`Runs`] entry: the match call it was recorded in, and the run.
#[derive(Copy, Debug)]
struct Entry {
    call: u32,
    run: Run,
}

impl Clone for Entry {
    /// A copy, which Verus needs to know of the entries a resize fills
    /// the table with.
    #[inline(always)]
    fn clone(&self) -> (r: Entry)
        ensures
            r == *self,
    {
        *self
    }
}

impl Entry {
    /// What a slot holds before a run is recorded in it: call 0, which no
    /// attempt runs in ([`Runs::begin`]).
    const BLANK: Entry = Entry {
        call: 0,
        run: Run { subject: RunsSubject { start: 0, len: 0 }, from: 0, end: 0, count: 0, mismatch: false },
    };
}

/// The subject an attempt sees, by address: its start and its length.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, StructuralEq)]
pub(crate) struct RunsSubject {
    pub(crate) start: usize,
    pub(crate) len: usize,
}

/// One run: a `RepeatOne` over `subject` took the units `from..end`, as
/// `count` items. A class run outside UTF mode (one item per unit) also
/// stopped there, at a unit that did not match (`mismatch`) or at the
/// end of the subject; any other run (#407) is the items past the
/// repeat's minimum, says nothing of where it stopped, and the repeat
/// that takes it tests the item after it again.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, StructuralEq)]
pub(crate) struct Run {
    pub(crate) subject: RunsSubject,
    pub(crate) from: usize,
    pub(crate) end: usize,
    pub(crate) count: usize,
    pub(crate) mismatch: bool,
}

/// `n` times the size of an entry, saturating at `usize::MAX`, as
/// [`Runs::bytes`] and [`Runs::growth`] count.
spec fn entry_bytes(n: int) -> usize {
    if n * spec_size_of::<Entry>() <= usize::MAX {
        (n * spec_size_of::<Entry>()) as usize
    } else {
        usize::MAX
    }
}

/// No entries take no bytes.
proof fn lemma_no_bytes()
    ensures
        entry_bytes(0) == 0,
{
    assert(0 * spec_size_of::<Entry>() == 0) by (nonlinear_arith);
    assert(0 * spec_size_of::<TEntry>() == 0) by (nonlinear_arith);
}

/// Bytes that grow by at most `g` in one of the two tables grow the sum by
/// at most `g`.
proof fn lemma_add_sat_le(a: usize, a2: usize, b: usize, b2: usize, g: int)
    requires
        0 <= g,
        a2 as int + b2 as int <= a as int + b as int + g,
    ensures
        add_sat(a2, b2) as int <= add_sat(a, b) as int + g,
{
}

/// More class run entries take at least as many bytes.
proof fn lemma_entry_bytes(l0: int, l1: int)
    requires
        0 <= l0 <= l1,
    ensures
        entry_bytes(l0) <= entry_bytes(l1),
{
    let z = spec_size_of::<Entry>() as int;
    assert(l0 * z <= l1 * z) by (nonlinear_arith)
        requires
            l0 <= l1,
            z >= 0,
    ;
}

/// More table entries take at least as many bytes, and `n` more at most
/// the bytes of `n`.
proof fn lemma_table_bytes(l0: int, l1: int)
    requires
        0 <= l0 <= l1,
    ensures
        table_bytes(l0) <= table_bytes(l1),
        table_bytes(l1) as int <= table_bytes(l0) as int + table_bytes(l1 - l0) as int,
{
    let z = spec_size_of::<TEntry>() as int;
    assert(l0 * z <= l1 * z) by (nonlinear_arith)
        requires
            l0 <= l1,
            z >= 0,
    ;
    assert(l1 * z == l0 * z + (l1 - l0) * z) by (nonlinear_arith);
    assert(0 <= (l1 - l0) * z) by (nonlinear_arith)
        requires
            l0 <= l1,
            z >= 0,
    ;
}

// `Default` and `Clone` by hand: Verus checks that each keeps the type
// invariant.
#[allow(clippy::derivable_impls)]
impl Default for Runs {
    fn default() -> Runs {
        Runs {
            call: 0,
            off: false,
            pending: false,
            entries: Vec::new(),
            table: Vec::new(),
            stamp: 0,
            filled: 0,
        }
    }
}

impl Clone for Runs {
    fn clone(&self) -> Runs {
        proof {
            use_type_invariant(self);
        }
        let entries = self.entries.clone();
        proof {
            assert forall|i: int| 0 <= i < entries@.len() implies #[trigger] entries@[i] == self.entries@[i] by {
                assert(cloned::<Entry>(self.entries@[i], entries@[i]));
            }
        }
        let table = self.table.clone();
        proof {
            assert forall|i: int| 0 <= i < table@.len() implies #[trigger] table@[i] == self.table@[i] by {
                assert(cloned::<TEntry>(self.table@[i], table@[i]));
            }
        }
        Runs {
            call: self.call,
            off: self.off,
            pending: self.pending,
            entries,
            table,
            stamp: self.stamp,
            filled: self.filled,
        }
    }
}

impl Runs {
    /// The tables are well formed, always: no class run entry belongs to a
    /// call after the current one, so a new call makes every entry stale,
    /// and no script-run entry to an attempt after the current one, so a
    /// new attempt makes every entry stale.
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        &&& forall|i: int| 0 <= i < self.entries@.len() ==> #[trigger] self.entries@[i].call <= self.call
        &&& forall|i: int| 0 <= i < self.table@.len() ==> #[trigger] self.table@[i].stamp <= self.stamp
    }

    /// Script-run table entry `i` is one the current attempt reads.
    pub(crate) closed spec fn table_live(&self, i: int) -> bool {
        &&& 0 <= i < self.table@.len()
        &&& self.stamp != 0
        &&& self.table@[i].stamp == self.stamp
    }

    /// What script-run table entry `i` holds.
    pub(crate) closed spec fn table_at(&self, i: int) -> SrEntry {
        self.table@[i].e
    }

    /// The script-run table's length.
    pub(crate) closed spec fn spec_table_len(&self) -> int {
        self.table@.len() as int
    }

    /// An empty script-run table has no entry to read.
    pub(crate) proof fn lemma_empty_table(&self)
        requires
            self.spec_table_len() == 0,
        ensures
            forall|i: int| !(#[trigger] self.table_live(i)),
    {
    }

    /// Every script-run table entry the current attempt reads has
    /// property `p`.
    pub(crate) open spec fn table_holds(&self, p: spec_fn(SrEntry) -> bool) -> bool {
        forall|i: int| #[trigger] self.table_live(i) ==> p(self.table_at(i))
    }

    /// The bytes [`Runs::grow_table`] to `len` adds at most
    /// ([`Runs::table_growth`]).
    pub(crate) closed spec fn spec_table_growth(&self, len: usize) -> usize {
        table_bytes(
            if len > self.table@.len() {
                len - self.table@.len()
            } else {
                0
            },
        )
    }

    /// `self` is `o` but for the script-run table: the class runs and the
    /// cache the same, and every entry `o` reads read the same.
    pub(crate) open spec fn same_but_table(&self, o: &Runs) -> bool {
        &&& self.starts_call() == o.starts_call()
        &&& self.begun() == o.begun()
        &&& self.is_off() == o.is_off()
        &&& forall|i: int| #[trigger] self.live(i) == o.live(i)
        &&& forall|i: int| #[trigger] self.run_at(i) == o.run_at(i)
        &&& forall|s: usize| #[trigger] self.spec_growth(s) == o.spec_growth(s)
        &&& forall|i: int| #[trigger] o.table_live(i) ==> self.table_live(i) && self.table_at(i) == o.table_at(i)
        &&& forall|i: int| #[trigger] self.table_live(i) ==> o.table_live(i)
    }

    /// The next attempt starts a new call ([`Runs::begin`]), to which
    /// every entry is stale.
    pub(crate) closed spec fn starts_call(&self) -> bool {
        self.pending || self.call == 0
    }

    /// An attempt has begun in the current call, so a blank entry is not
    /// live.
    pub(crate) closed spec fn begun(&self) -> bool {
        self.call != 0 && !self.pending
    }

    /// Entry `i` is one the current call reads.
    pub(crate) closed spec fn live(&self, i: int) -> bool {
        &&& 0 <= i < self.entries@.len()
        &&& !self.off
        &&& self.entries@[i].call == self.call
    }

    /// The table gave way to the heap limit for the rest of the call.
    pub(crate) closed spec fn is_off(&self) -> bool {
        self.off
    }

    /// The run in entry `i`.
    pub(crate) closed spec fn run_at(&self, i: int) -> Run {
        self.entries@[i].run
    }

    /// `self` has `o`'s script-run table, as every view of it reads it.
    pub(crate) open spec fn same_script_table(&self, o: &Runs) -> bool {
        &&& self.spec_table_len() == o.spec_table_len()
        &&& forall|i: int| #[trigger] self.table_live(i) == o.table_live(i)
        &&& forall|i: int| #[trigger] self.table_at(i) == o.table_at(i)
    }

    /// The script-run table's length.
    pub(crate) fn table_len(&self) -> (r: usize)
        ensures
            r == self.spec_table_len(),
    {
        self.table.len()
    }

    /// How many slots the current attempt has recorded an entry in
    /// (saturating).
    pub(crate) fn table_filled(&self) -> usize {
        self.filled
    }

    /// What script-run table entry `i` holds for the current attempt, if
    /// anything.
    pub(crate) fn table_get(&self, i: usize) -> (r: Option<SrEntry>)
        ensures
            r matches Some(e) ==> self.table_live(i as int) && self.table_at(i as int) == e,
    {
        if i < self.table.len() && self.stamp != 0 && self.table[i].stamp == self.stamp {
            Some(self.table[i].e)
        } else {
            None
        }
    }

    /// Records `e` in script-run table entry `i` for the current attempt,
    /// and changes nothing else.
    pub(crate) fn table_put(&mut self, i: usize, e: SrEntry)
        requires
            (i as int) < old(self).spec_table_len(),
        ensures
            final(self).same_table(old(self)),
            final(self).spec_bytes() == old(self).spec_bytes(),
            final(self).spec_table_len() == old(self).spec_table_len(),
            forall|j: int| j != i ==> #[trigger] final(self).table_live(j) == old(self).table_live(j),
            forall|j: int| j != i ==> #[trigger] final(self).table_at(j) == old(self).table_at(j),
            final(self).table_at(i as int) == e,
    {
        proof {
            use_type_invariant(&*self);
        }
        let stamp = self.stamp;
        if !(stamp != 0 && self.table[i].stamp == stamp && self.table[i].e.start() == e.start()) {
            self.filled = self.filled.saturating_add(1);
        }
        budget::set_copy(&mut self.table, i, TEntry { stamp, e });
    }

    /// The bytes [`Runs::grow_table`] to `len` would add (`None` when the
    /// tables are off).
    pub(crate) fn table_growth(&self, len: usize) -> (r: Option<usize>)
        ensures
            r matches Some(b) ==> b == self.spec_table_growth(len),
    {
        if self.off {
            return None;
        }
        Some(len.saturating_sub(self.table.len()).saturating_mul(size_of::<TEntry>()))
    }

    /// Grows the script-run table to `len` entries, none of them read by
    /// the current attempt. It grows only into room `try_reserve` made
    /// (verus/theorems/HL2.md); where the allocation fails it stays as it
    /// is, and each check reads its run as it would without a table.
    pub(crate) fn grow_table(&mut self, len: usize)
        ensures
            final(self).same_but_table(old(self)),
            final(self).spec_bytes() as int <= old(self).spec_bytes() as int + old(self).spec_table_growth(len) as int,
    {
        proof {
            use_type_invariant(&*self);
        }
        let ghost before = self.table@;
        if self.table.len() < len {
            let more = len - self.table.len();
            if budget::try_reserve(&mut self.table, more).is_err() {
                proof {
                    assert(self.table@ == before);
                    lemma_add_sat_le(
                        entry_bytes(self.entries@.len() as int),
                        entry_bytes(self.entries@.len() as int),
                        table_bytes(before.len() as int),
                        table_bytes(before.len() as int),
                        0,
                    );
                }
                return;
            }
            // (`resize(len, TEntry::blank())`, one push at a time into the
            // room just reserved: a push there cannot unwind, which the
            // type invariant needs of a call that borrows `table`.)
            while self.table.len() < len
                invariant
                    before.len() <= self.table@.len() <= len,
                    budget::spec_capacity(&self.table) >= len,
                    forall|i: int| 0 <= i < before.len() ==> #[trigger] self.table@[i] == before[i],
                    forall|i: int| before.len() <= i < self.table@.len() ==> (#[trigger] self.table@[i]).stamp == 0,
                    self.stamp == old(self).stamp,
                    self.entries == old(self).entries,
                    self.call == old(self).call,
                    self.off == old(self).off,
                    self.pending == old(self).pending,
                    forall|i: int| 0 <= i < self.table@.len() ==> #[trigger] self.table@[i].stamp <= self.stamp,
                    forall|i: int| 0 <= i < self.entries@.len() ==> #[trigger] self.entries@[i].call <= self.call,
                decreases len - self.table@.len(),
            {
                budget::push_within(&mut self.table, TEntry::blank());
            }
        }
        proof {
            let (l0, l1) = (before.len() as int, self.table@.len() as int);
            lemma_table_bytes(l0, l1);
            let eb = entry_bytes(self.entries@.len() as int);
            lemma_add_sat_le(eb, eb, table_bytes(l0), table_bytes(l1), old(self).spec_table_growth(len) as int);
            assert forall|i: int| #[trigger] old(self).table_live(i) implies self.table_live(i) && self.table_at(i)
                == old(self).table_at(i) by {
                assert(self.table@[i] == before[i]);
            }
            assert forall|i: int| #[trigger] self.table_live(i) implies old(self).table_live(i) by {
                if i >= l0 {
                    assert(self.table@[i].stamp == 0);
                } else {
                    assert(self.table@[i] == before[i]);
                }
            }
        }
    }

    /// `self` has `o`'s class run table, as every view of it reads it.
    pub(crate) open spec fn same_table(&self, o: &Runs) -> bool {
        &&& self.starts_call() == o.starts_call()
        &&& self.begun() == o.begun()
        &&& self.is_off() == o.is_off()
        &&& forall|i: int| #[trigger] self.live(i) == o.live(i)
        &&& forall|i: int| #[trigger] self.run_at(i) == o.run_at(i)
        &&& forall|s: usize| #[trigger] self.spec_growth(s) == o.spec_growth(s)
    }

    /// Every entry the current call reads has property `p` of its class
    /// repeat number and its run.
    pub(crate) open spec fn holds(&self, p: spec_fn(int, Run) -> bool) -> bool {
        forall|i: int| #[trigger] self.live(i) ==> p(i, self.run_at(i))
    }

    /// Bytes in use ([`Runs::bytes`]).
    pub(crate) closed spec fn spec_bytes(&self) -> usize {
        add_sat(entry_bytes(self.entries@.len() as int), table_bytes(self.table@.len() as int))
    }

    /// The bytes [`Runs::put`] for `slot` adds at most ([`Runs::growth`]).
    pub(crate) closed spec fn spec_growth(&self, slot: usize) -> usize {
        let next: int = if slot < usize::MAX {
            slot + 1
        } else {
            usize::MAX as int
        };
        entry_bytes(
            if next > self.entries@.len() {
                next - self.entries@.len()
            } else {
                0
            },
        )
    }

    /// A match call starts: the driver's, or each `vm::exec_with` call.
    /// Callouts do not start one.
    pub(crate) fn start_call(&mut self)
        ensures
            final(self).starts_call(),
            final(self).spec_bytes() == old(self).spec_bytes(),
    {
        proof {
            use_type_invariant(&*self);
        }
        self.pending = true;
    }

    /// The match call goes on after an attempt that ended in an error, after
    /// which nothing states what the table holds: its entries go
    /// (verus/theorems/MR1.md). A table that gave way to the heap limit
    /// stays off for the rest of the call.
    pub(crate) fn restart_call(&mut self)
        ensures
            forall|p: spec_fn(int, Run) -> bool| #[trigger] final(self).holds(p),
            final(self).spec_bytes() == 0,
            final(self).is_off() == old(self).is_off(),
            final(self).begun() == old(self).begun(),
            final(self).starts_call() == old(self).starts_call(),
            final(self).spec_table_len() == 0,
    {
        proof {
            use_type_invariant(&*self);
        }
        budget::clear_copies(&mut self.entries);
        budget::clear_copies(&mut self.table);
        self.filled = 0;
        proof {
            lemma_no_bytes();
        }
    }

    /// An attempt starts, with every script-run table entry stale. The
    /// first of a new match call makes every class run entry stale.
    /// Neither touches the entries.
    pub(crate) fn begin(&mut self)
        ensures
            final(self).begun(),
            final(self).spec_bytes() <= old(self).spec_bytes(),
            old(self).starts_call() ==> forall|i: int| !(#[trigger] final(self).live(i)),
            !old(self).starts_call() ==> final(self).same_table(old(self)),
            forall|i: int| !(#[trigger] final(self).table_live(i)),
    {
        proof {
            use_type_invariant(&*self);
        }
        let ghost e0 = self.entries@.len() as int;
        let ghost t0 = self.table@.len() as int;
        // A new stamp, or, once the stamps run out, no entries.
        self.filled = 0;
        let next = self.stamp.checked_add(1);
        match next {
            Some(stamp) => {
                self.stamp = stamp;
            },
            None => {
                budget::clear_copies(&mut self.table);
                self.stamp = 1;
            },
        }
        proof {
            assert forall|i: int| !(#[trigger] self.table_live(i)) by {
                if 0 <= i < self.table@.len() {
                    assert(self.table@[i] == old(self).table@[i]);
                    assert(self.table@[i].stamp < self.stamp);
                }
            }
        }
        // (`std::mem::take(&mut self.pending)`.)
        let pending = self.pending;
        self.pending = false;
        if pending || self.call == 0 {
            self.call = match self.call.checked_add(1) {
                Some(call) => call,
                None => {
                    budget::clear_copies(&mut self.entries);
                    1
                },
            };
            self.off = false;
        }
        proof {
            lemma_no_bytes();
            let (e1, t1) = (self.entries@.len() as int, self.table@.len() as int);
            lemma_entry_bytes(e1, e0);
            lemma_table_bytes(t1, t0);
            lemma_add_sat_le(entry_bytes(e0), entry_bytes(e1), table_bytes(t0), table_bytes(t1), 0);
        }
    }

    /// Drops the tables for the rest of the call (the heap limit): the
    /// class runs and the script-run table, which the call does not grow
    /// again. Their buffers go too, so the memory the heap check then
    /// counts as given back is.
    pub(crate) fn drop_table(&mut self)
        ensures
            final(self).spec_bytes() == 0,
            final(self).begun() == old(self).begun(),
            forall|i: int| !(#[trigger] final(self).live(i)),
            final(self).spec_table_len() == 0,
    {
        proof {
            use_type_invariant(&*self);
        }
        self.entries = Vec::new();
        self.table = Vec::new();
        self.filled = 0;
        self.off = true;
        proof {
            lemma_no_bytes();
            assert(self.entries@.len() == 0 && self.table@.len() == 0);
            assert(table_bytes(0) == 0);
        }
    }

    /// Bytes in use.
    pub(crate) fn bytes(&self) -> (r: usize)
        ensures
            r == self.spec_bytes(),
    {
        self.entries.len().saturating_mul(size_of::<Entry>()).saturating_add(
            self.table.len().saturating_mul(size_of::<TEntry>()),
        )
    }

    /// Bytes held.
    pub(crate) fn capacity_bytes(&self) -> usize {
        budget::capacity(&self.entries).saturating_mul(size_of::<Entry>()).saturating_add(
            budget::capacity(&self.table).saturating_mul(size_of::<TEntry>()),
        )
    }

    /// The run recorded in this call for class repeat `slot` over
    /// `subject`, if any.
    pub(crate) fn get(&self, slot: usize, subject: RunsSubject) -> (r: Option<Run>)
        ensures
            r matches Some(run) ==> self.live(slot as int) && self.run_at(slot as int) == run && run.subject
                == subject,
    {
        let e = self.entries.get(slot)?;
        (!self.off && e.call == self.call && e.run.subject == subject).then_some(e.run)
    }

    /// The bytes [`Runs::put`] for `slot` would add (`None` when the
    /// table is off).
    pub(crate) fn growth(&self, slot: usize) -> (r: Option<usize>)
        ensures
            r matches Some(b) ==> b == self.spec_growth(slot),
    {
        if self.off {
            return None;
        }
        let bytes = slot.saturating_add(1).saturating_sub(self.entries.len()).saturating_mul(size_of::<Entry>());
        Some(bytes)
    }

    /// Records a run of class repeat `slot` that stopped before its count
    /// limit, unless the one recorded for the same subject in this call
    /// ends further on (start positions only move forward, so that one is
    /// more use). The table grows only into room `try_reserve` made
    /// (verus/theorems/HL2.md).
    pub(crate) fn put(&mut self, slot: usize, run: Run) -> (r: Result<(), i32>)
        requires
            old(self).begun(),
        ensures
            r matches Err(e) ==> e == cg_pcre2_syntax::codes::ERROR_INTERNAL || e == cg_pcre2_syntax::codes::ERROR_NOMEMORY,
            final(self).begun(),
            final(self).spec_bytes() as int <= old(self).spec_bytes() as int + old(self).spec_growth(slot) as int,
            forall|p: spec_fn(int, Run) -> bool|
                #![trigger final(self).holds(p)]
                old(self).holds(p) && p(slot as int, run) ==> final(self).holds(p),
            final(self).same_script_table(old(self)),
    {
        proof {
            use_type_invariant(&*self);
        }
        let len = slot.checked_add(1).ok_or(cg_pcre2_syntax::codes::ERROR_INTERNAL)?;
        let ghost before = self.entries@;
        if self.entries.len() < len {
            // (`self.entries.try_reserve(..).map_err(..)?`, then `resize`.)
            let more = len - self.entries.len();
            if budget::try_reserve(&mut self.entries, more).is_err() {
                proof {
                    assert(self.entries@ == before);
                    assert forall|p: spec_fn(int, Run) -> bool|
                        #![trigger self.holds(p)]
                        old(self).holds(p) implies self.holds(p) by {
                        assert forall|i: int| #[trigger] self.live(i) implies p(i, self.run_at(i)) by {
                            assert(old(self).live(i));
                        }
                    }
                }
                return Err(cg_pcre2_syntax::codes::ERROR_NOMEMORY);
            }
            // (`resize(len, Entry::default())`, one push at a time into the
            // room just reserved: a push there cannot unwind, which the
            // type invariant needs of a call that borrows `entries`.)
            while self.entries.len() < len
                invariant
                    before.len() <= self.entries@.len() <= len,
                    budget::spec_capacity(&self.entries) >= len,
                    forall|i: int| 0 <= i < before.len() ==> #[trigger] self.entries@[i] == before[i],
                    forall|i: int| before.len() <= i < self.entries@.len() ==> #[trigger] self.entries@[i] == Entry::BLANK,
                    self.call == old(self).call,
                    self.off == old(self).off,
                    self.pending == old(self).pending,
                    forall|i: int| 0 <= i < self.entries@.len() ==> #[trigger] self.entries@[i].call <= self.call,
                    self.table == old(self).table,
                    self.stamp == old(self).stamp,
                    forall|i: int| 0 <= i < self.table@.len() ==> #[trigger] self.table@[i].stamp <= self.stamp,
                decreases len - self.entries@.len(),
            {
                budget::push_within(&mut self.entries, Entry::BLANK);
            }
        }
        proof {
            assert(forall|i: int| 0 <= i < self.entries@.len() ==> #[trigger] self.entries@[i].call <= self.call);
        }
        let ghost grown = self.entries@;
        let call = self.call;
        // (A let chain, `if let Some(e) = self.entries.get_mut(slot) && ..`.)
        if slot < self.entries.len() {
            let e = self.entries[slot];
            if e.call != call || e.run.subject != run.subject || e.run.end <= run.end {
                budget::set_copy(&mut self.entries, slot, Entry { call, run });
            }
        }
        proof {
            let s = slot as int;
            assert forall|p: spec_fn(int, Run) -> bool|
                #![trigger self.holds(p)]
                old(self).holds(p) && p(s, run) implies self.holds(p) by {
                assert forall|i: int| #[trigger] self.live(i) implies p(i, self.run_at(i)) by {
                    if self.entries@[i] == grown[i] {
                        if i < before.len() {
                            assert(old(self).live(i));
                        }
                    }
                }
            }
            let (l0, l1, z) = (before.len() as int, self.entries@.len() as int, spec_size_of::<Entry>() as int);
            assert((l1 - l0) * z == l1 * z - l0 * z) by (nonlinear_arith);
            assert(l0 <= l1 ==> l0 * z <= l1 * z) by (nonlinear_arith)
                requires
                    z >= 0,
            ;
            assert(entry_bytes(l1) as int <= entry_bytes(l0) as int + old(self).spec_growth(slot) as int);
            let tb = table_bytes(self.table@.len() as int);
            lemma_add_sat_le(entry_bytes(l0), entry_bytes(l1), tb, tb, old(self).spec_growth(slot) as int);
        }
        Ok(())
    }
}

} // verus!

#[cfg(test)]
impl Runs {
    /// The current call's number (tests).
    pub(crate) fn call(&self) -> u32 {
        self.call
    }

    /// The call number of class repeat `slot`'s entry, if it has one
    /// (tests).
    pub(crate) fn entry_call(&self, slot: usize) -> Option<u32> {
        self.entries.get(slot).map(|e| e.call)
    }

    /// The run in one-unit repeat `slot`'s entry, if it has one (tests).
    pub(crate) fn entry_run(&self, slot: usize) -> Option<Run> {
        self.entries.get(slot).map(|e| e.run)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(end: usize) -> Run {
        Run {
            subject: RunsSubject { start: 16, len: 8 },
            from: 0,
            end,
            count: end,
            mismatch: true,
        }
    }

    /// Runs carry across the attempts of a call, callouts or not, and no
    /// further (#316).
    #[test]
    fn runs_last_one_call() {
        let mut runs = Runs::default();
        let subject = RunsSubject { start: 16, len: 8 };
        runs.start_call();
        runs.begin();
        assert_eq!(runs.put(2, run(5)), Ok(()));
        // The next attempts of the call (a callout clears only the
        // callout flags) see it.
        runs.begin();
        runs.begin();
        assert_eq!(runs.get(2, subject), Some(run(5)));
        assert_eq!(runs.get(1, subject), None);
        assert_eq!(runs.get(2, RunsSubject { start: 16, len: 7 }), None);
        // A shorter run does not replace a longer one.
        assert_eq!(runs.put(2, run(4)), Ok(()));
        assert_eq!(runs.get(2, subject), Some(run(5)));
        // A new call does not.
        runs.start_call();
        runs.begin();
        assert_eq!(runs.get(2, subject), None);
        // Dropped at the heap limit: off until the next call.
        assert_eq!(runs.put(2, run(5)), Ok(()));
        runs.drop_table();
        assert_eq!(runs.growth(2), None);
        runs.begin();
        assert_eq!(runs.get(2, subject), None);
        runs.start_call();
        runs.begin();
        assert!(runs.growth(2).is_some());
    }

    /// An attempt run again after an error (`restart_on`) loses the call's
    /// runs but stays in the call: a table dropped at the heap limit stays
    /// off.
    #[test]
    fn runs_restart_keeps_off() {
        let mut runs = Runs::default();
        let subject = RunsSubject { start: 16, len: 8 };
        runs.start_call();
        runs.begin();
        assert_eq!(runs.put(2, run(5)), Ok(()));
        runs.restart_call();
        runs.begin();
        assert_eq!(runs.get(2, subject), None);
        assert!(runs.growth(2).is_some());
        runs.drop_table();
        runs.restart_call();
        runs.begin();
        assert_eq!(runs.growth(2), None);
        assert_eq!(runs.put(2, run(5)), Ok(()));
        assert_eq!(runs.get(2, subject), None);
    }

    /// A script-run table dropped at the heap limit gives its buffer back
    /// and stays off, across attempts and a restart, until the next call.
    #[test]
    fn script_table_drop_frees_and_stays_off() {
        let mut runs = Runs::default();
        runs.start_call();
        runs.begin();
        runs.grow_table(64);
        assert_eq!(runs.table_len(), 64);
        runs.drop_table();
        assert_eq!((runs.bytes(), runs.capacity_bytes()), (0, 0));
        for restart in [false, true] {
            if restart {
                runs.restart_call();
            }
            runs.begin();
            assert_eq!(runs.table_growth(64), None);
        }
        runs.start_call();
        runs.begin();
        assert_eq!(runs.table_growth(64), Some(64 * size_of::<TEntry>()));
        runs.grow_table(64);
        assert_eq!(runs.table_len(), 64);
    }
}
