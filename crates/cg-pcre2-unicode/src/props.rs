//! Unicode property lookup (design 4.6): the per-code-point record from the
//! generated two-stage table (`props_tables.rs`), `\p{...}` name resolution
//! with PCRE2's loose matching (`names.rs`), and the property test PCRE2's
//! matcher applies for each property type.
//!
//! Both tables come from `scripts/ucdgen`; the enum values equal
//! PCRE2 10.49's `ucp_*` values.

// Verus does not support `while let`, so the verified code here writes it
// as `loop` with a `match`; nor does it know what an unannotated closure
// returns, so `Option::map` with one is a `match` too.
#![allow(clippy::while_let_loop, clippy::manual_map)]

use crate::names::NAMES;
use crate::props_tables::{BLOCK_SHIFT, BOOL_PROPS, BOOL_SETS, RECORDS, SCX_SCRIPTS, SCX_SETS};
#[cfg(verus_keep_ghost)]
use crate::props_tables::{
    BOOL_SETS_DATA, RECORDS_DATA, SCX_SETS_DATA, STAGE1_DATA, STAGE2_DATA, lemma_stage1_blocks,
};
use crate::props_tables::{STAGE1, STAGE2};
use core::cmp::Ordering;
use vstd::prelude::*;

pub use crate::props_tables::{
    BidiClass, BoolProp, CategoryGroup, GeneralCategory, GraphemeBreak, Script,
};

verus! {

/// The properties of one code point (PCRE2's `ucd_record`, minus the case
/// data, which lives with case folding).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Record {
    /// Script.
    pub script: Script,
    /// General_Category.
    pub category: GeneralCategory,
    /// Grapheme_Cluster_Break, with Extended_Pictographic folded in as PCRE2
    /// does (`GraphemeBreak::ExtendedPictographic`).
    pub grapheme_break: GraphemeBreak,
    /// Bidi_Class.
    pub bidi: BidiClass,
    /// Script_Extensions, as an index into the table of distinct sets; 0 is
    /// the empty set (no extensions beyond `script`).
    pub scx: u16,
    /// Boolean properties, as an index into the table of distinct sets; 0 is
    /// the empty set.
    pub bprops: u16,
}

impl Record {
    pub(crate) const fn new(
        script: Script,
        category: GeneralCategory,
        grapheme_break: GraphemeBreak,
        bidi: BidiClass,
        scx: u16,
        bprops: u16,
    ) -> (r: Self)
        ensures
            r == (Record { script, category, grapheme_break, bidi, scx, bprops }),
    {
        Self {
            script,
            category,
            grapheme_break,
            bidi,
            scx,
            bprops,
        }
    }

    /// [`in_script_extensions`](Self::in_script_extensions), in
    /// specifications.
    pub closed spec fn spec_in_script_extensions(&self, script: Script) -> bool {
        (script as u8) < SCX_SCRIPTS && spec_bit(SCX_SETS_DATA@, self.scx as int, script as u8 as usize)
    }

    /// Whether `script` is in this code point's Script_Extensions list.
    /// This does not look at `self.script`; `has_property` with
    /// `Property::ScriptExtensions` checks both, as PCRE2 does.
    pub fn in_script_extensions(&self, script: Script) -> (r: bool)
        ensures
            r == self.spec_in_script_extensions(script),
    {
        let i = usize::from(script as u8);
        i < SCX_SCRIPTS && bit(SCX_SETS.get(usize::from(self.scx)), i)
    }

    /// This code point's Script_Extensions set as a bitmap over `Script`
    /// values (bit `s % 32` of word `s / 32`; only scripts below
    /// `Script::Unknown` can be in it). Empty when the code point has no
    /// extensions. PCRE2's script runs use the whole set at once.
    pub fn script_extension_bits(&self) -> (r: [u32; 4])
        ensures
            r@ == self.spec_scx_bits(),
    {
        // (`SCX_SETS.get(..).copied().unwrap_or_default()`.)
        match SCX_SETS.get(usize::from(self.scx)) {
            Some(w) => *w,
            None => [0; 4],
        }
    }

    /// [`script_extension_bits`](Self::script_extension_bits), in
    /// specifications: the words of this code point's set in the generated
    /// table.
    pub closed spec fn spec_scx_bits(&self) -> Seq<u32> {
        if (self.scx as int) < SCX_SETS_DATA@.len() {
            SCX_SETS_DATA@[self.scx as int]@
        } else {
            seq![0u32, 0u32, 0u32, 0u32]
        }
    }

    /// [`has`](Self::has), in specifications.
    pub closed spec fn spec_has(&self, prop: BoolProp) -> bool {
        (prop as u8) < BOOL_PROPS && spec_bit(BOOL_SETS_DATA@, self.bprops as int, prop as u8 as usize)
    }

    /// Whether this code point has the Boolean property `prop`.
    pub fn has(&self, prop: BoolProp) -> (r: bool)
        ensures
            r == self.spec_has(prop),
    {
        let i = usize::from(prop as u8);
        i < BOOL_PROPS && bit(BOOL_SETS.get(usize::from(self.bprops)), i)
    }
}

/// Bit `i` of set `k` of `sets`, a table of bitmaps: false when either is
/// out of range. Open, so that [`ascii_has_property`] reads the ASCII
/// literals by the same rule as [`Record::spec_has`] reads the tables.
pub open spec fn spec_bit<const N: usize>(sets: Seq<[u32; N]>, k: int, i: usize) -> bool {
    0 <= k < sets.len() && i / 32 < N && (sets[k]@[(i / 32) as int] >> (i % 32)) & 1 != 0
}

/// Bit `i` of the bitmap `words`, `false` when it has none.
fn bit<const N: usize>(words: Option<&[u32; N]>, i: usize) -> (r: bool)
    ensures
        r == (words matches Some(w) && i / 32 < N && (w@[(i / 32) as int] >> (i % 32)) & 1 != 0),
{
    // (`words.and_then(|w| w.get(i / 32)).is_some_and(|&w| ...)`.)
    match words {
        Some(w) => match w.get(i / 32) {
            Some(&w) => (w >> (i % 32)) & 1 != 0,
            None => false,
        },
        None => false,
    }
}

/// [`DEFAULT_RECORD`], in specifications.
pub open spec fn spec_default_record() -> Record {
    Record {
        script: Script::Unknown,
        category: GeneralCategory::Cn,
        grapheme_break: GraphemeBreak::Other,
        bidi: BidiClass::LeftToRight,
        scx: 0,
        bprops: 0,
    }
}

/// The record for code points outside 0..=0x10FFFF (PCRE2's
/// `dummy_ucd_record`): Unknown script, Cn, grapheme break Other, Bidi_Class
/// L, no extensions, no Boolean properties.
pub exec static DEFAULT_RECORD: Record
    ensures
        DEFAULT_RECORD == spec_default_record(),
{
    Record::new(
        Script::Unknown,
        GeneralCategory::Cn,
        GraphemeBreak::Other,
        BidiClass::LeftToRight,
        0,
        0,
    )
}

/// [`props`], in specifications: the generated tables' record for `cp`.
pub closed spec fn spec_props(cp: u32) -> Record {
    match spec_record_index(cp) {
        Some(i) if i < RECORDS_DATA@.len() => RECORDS_DATA@[i],
        _ => spec_default_record(),
    }
}

/// The properties of `cp`. Values above 0x10FFFF get `DEFAULT_RECORD`;
/// this never panics.
pub fn props(cp: u32) -> (r: &'static Record)
    ensures
        *r == spec_props(cp),
{
    // (`record_index(cp).and_then(|i| RECORDS.get(i)).unwrap_or(&DEFAULT_RECORD)`.)
    match record_index(cp) {
        Some(i) => match RECORDS.get(i) {
            Some(r) => r,
            None => &DEFAULT_RECORD,
        },
        None => &DEFAULT_RECORD,
    }
}

/// [`record_index`], in specifications: the two-stage lookup.
spec fn spec_record_index(cp: u32) -> Option<int> {
    let block = cp as int / 128;
    if block < STAGE1_DATA@.len() {
        let i = STAGE1_DATA@[block] as int * 128 + cp as int % 128;
        if i < STAGE2_DATA@.len() {
            Some(STAGE2_DATA@[i] as int)
        } else {
            None
        }
    } else {
        None
    }
}

fn record_index(cp: u32) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> spec_record_index(cp) == Some(i as int),
        r is None ==> spec_record_index(cp) is None,
{
    let cp = usize::try_from(cp).ok()?;
    assert(cp >> 7usize == cp / 128 && cp & 127usize == cp % 128) by (bit_vector);
    let block = usize::from(*STAGE1.get(cp >> BLOCK_SHIFT)?);
    assert(BLOCK_SHIFT == 7);
    assert((1usize << 7usize) == 128) by (bit_vector);
    let size = 1usize << BLOCK_SHIFT;
    let i = block.checked_mul(size)?.checked_add(cp & (size - 1))?;
    // (`STAGE2.get(i).map(|&r| usize::from(r))`.)
    match STAGE2.get(i) {
        Some(&r) => Some(usize::from(r)),
        None => None,
    }
}

/// `STAGE1[block]`: the `STAGE2` block that code point block `block` uses,
/// if `block` is in the table. Every `STAGE1` entry names a whole block of
/// `STAGE2` (the generator's `lemma_stage1_blocks`, evaluated on the table;
/// `stage1_names_whole_stage2_blocks` checks it too).
#[inline(always)]
fn block_base(block: usize) -> (r: Option<u16>)
    ensures
        r is Some <==> block < 8704,
        r matches Some(b) ==> (b as int + 1) * 128 <= 40192,
        r matches Some(b) ==> b == STAGE1_DATA@[block as int],
{
    proof {
        lemma_stage1_blocks();
    }
    STAGE1.get(block).copied()
}

/// The runs of code points in 0..=0x10FFFF that share one property
/// record, in order from 0: each run's first code point and the record
/// [`props`] gives every code point of the run. Neighbouring runs have
/// different records (by identity, so `core::ptr::eq` tells them apart).
///
/// The walk goes block by block through the two-stage table. A block that
/// holds a single record costs one look, and so does each repeat of the
/// block before it, so the whole walk costs about the distinct blocks
/// times the block size, not one lookup per code point.
pub fn record_runs() -> (r: RecordRuns)
    ensures
        r.wf(),
        r.fresh(),
{
    RecordRuns {
        block: 0,
        pos: 0,
        last: None,
        uniform: false,
        start: 0,
    }
}

/// Code point `x`'s record index in the two-stage table, for `x` in
/// 0..=0x10FFFF ([`spec_record_index`]'s value there).
spec fn index_at(x: int) -> int {
    STAGE2_DATA@[STAGE1_DATA@[x / 128] as int * 128 + x % 128] as int
}

/// Every entry of `STAGE2` block `b` is its first.
spec fn block_uniform(b: int) -> bool {
    forall|k: int| 0 <= k < 128 ==> #[trigger] STAGE2_DATA@[b * 128 + k] == STAGE2_DATA@[b * 128]
}

/// Code points `x` and `y`, both in 0..=0x10FFFF, with the same record
/// index have the same record.
proof fn lemma_same_index(x: int, y: int)
    requires
        0 <= x <= 0x10_ffff,
        0 <= y <= 0x10_ffff,
        index_at(x) == index_at(y),
    ensures
        spec_props(x as u32) == spec_props(y as u32),
{
    lemma_record_index_at(x);
    lemma_record_index_at(y);
}

/// [`spec_record_index`] is [`index_at`] inside the table.
proof fn lemma_record_index_at(x: int)
    requires
        0 <= x <= 0x10_ffff,
    ensures
        spec_record_index(x as u32) == Some(index_at(x)),
{
    lemma_stage1_blocks();
    assert(STAGE1_DATA@.len() == 8704);
    assert(STAGE2_DATA@.len() == 40192);
    let b = x / 128;
    assert(0 <= b < 8704);
    assert((STAGE1_DATA@[b] as int + 1) * 128 <= 40192);
}

/// Code point `x` of block `block`, whose `STAGE2` block is `base`, has
/// that block's entry at its position.
proof fn lemma_block_index(block: int, base: int, x: int)
    requires
        0 <= block < 8704,
        base == STAGE1_DATA@[block],
        block * 128 <= x < block * 128 + 128,
    ensures
        index_at(x) == STAGE2_DATA@[base * 128 + (x - block * 128)] as int,
        0 <= x <= 0x10_ffff,
{
    assert(x / 128 == block);
    assert(x % 128 == x - block * 128);
}

/// The iterator [`record_runs`] returns.
#[derive(Clone, Debug)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct RecordRuns {
    /// The `STAGE1` index of the block being walked.
    block: usize,
    /// The next position within that block.
    pos: usize,
    /// The record index (`STAGE2` value) of the run being walked.
    last: Option<u16>,
    /// Whether the block last entered holds a single record. A block that
    /// repeats the one before it has the same contents.
    uniform: bool,
    /// The first code point of the run being walked.
    start: u32,
}

impl RecordRuns {
    /// Where the walk is: the first code point it has not looked at.
    pub closed spec fn at(&self) -> int {
        self.block * 128 + self.pos
    }

    /// The first code point of the run being walked (the last one
    /// [`next_run`](Self::next_run) returned).
    pub closed spec fn start(&self) -> int {
        (self.start as int)
    }

    /// Every code point from the run's first to `end` (exclusive) has the
    /// run's record.
    pub open spec fn run_to(&self, end: int) -> bool {
        forall|x: int| self.start() <= x < end ==> #[trigger] spec_props(x as u32) == spec_props(self.start() as u32)
    }

    /// The walk is inside the table (a block at most past its end, a
    /// position at most past the block's end), and every code point it
    /// has looked at since the run's first has the run's record index.
    pub closed spec fn wf(&self) -> bool {
        &&& self.block <= 8704 && self.pos <= 128
        &&& self.block == 8704 ==> self.pos == 0
        &&& self.last matches Some(r) ==> {
            &&& 0 <= (self.start as int) < self.at()
            &&& (self.start as int) <= 0x10_ffff
            &&& forall|x: int| (self.start as int) <= x < self.at() ==> #[trigger] index_at(x) == r as int
        }
        &&& self.last is None ==> self.at() == 0
        &&& self.uniform ==> self.pos == 0 && 0 < self.block && block_uniform(STAGE1_DATA@[self.block - 1] as int)
    }

    /// The run's record covers what the walk looked at: [`run_to`](Self::run_to)
    /// [`at`](Self::at).
    proof fn lemma_run_to_at(&self)
        requires
            self.wf(),
            self.last is Some,
        ensures
            self.run_to(self.at()),
            self.at() <= 0x11_0000,
    {
        assert forall|x: int| self.start() <= x < self.at() implies #[trigger] spec_props(x as u32) == spec_props(
            self.start() as u32,
        ) by {
            lemma_same_index(x, (self.start as int));
        }
    }

    /// Inside the table, the walk is at most a block past its end.
    pub proof fn lemma_at_bounded(&self)
        requires
            self.wf(),
        ensures
            0 <= self.at() <= 0x11_0080,
    {
    }

    /// The walk has not begun.
    pub closed spec fn fresh(&self) -> bool {
        self.block == 0 && self.pos == 0 && self.last is None
    }

    fn run(&mut self, block: usize, pos: usize, r: u16) -> (o: Option<(u32, &'static Record)>)
        requires
            block < 8704,
            pos < 128,
        ensures
            o matches Some((cp, _)) && cp == block * 128 + pos,
            o matches Some((_, rec)) && *rec == (if (r as int) < RECORDS_DATA@.len() {
                RECORDS_DATA@[r as int]
            } else {
                spec_default_record()
            }),
            final(self).block == old(self).block,
            final(self).pos == old(self).pos,
            final(self).uniform == old(self).uniform,
            final(self).last == Some(r),
            final(self).start == block * 128 + pos,
    {
        self.last = Some(r);
        assert(BLOCK_SHIFT == 7);
        assert((1usize << 7usize) == 128) by (bit_vector);
        let cp = block.checked_mul(1 << BLOCK_SHIFT)?.checked_add(pos)?;
        let cp = u32::try_from(cp).ok()?;
        self.start = cp;
        let record = RECORDS.get(usize::from(r)).unwrap_or(&DEFAULT_RECORD);
        Some((cp, record))
    }

    /// The walk's measure: it moves on a block at a time (`STAGE1.get`
    /// ends it at the table's end).
    spec fn blocks_left(&self) -> nat {
        (usize::MAX - self.block) as nat
    }

    /// [`Iterator::next`]'s body: the next run. It ends: each turn of its
    /// loop moves on a block, and the scan inside a block moves on a
    /// position. A run starts where the walk is or past it, at a code
    /// point, and the walk moves past it; the first starts at 0.
    #[inline(always)]
    pub fn next_run(&mut self) -> (r: Option<(u32, &'static Record)>)
        ensures
            old(self).wf() ==> final(self).wf(),
            old(self).wf() ==> (r matches Some((cp, _)) ==> old(self).at() <= cp < final(self).at() && cp <= 0x10_ffff),
            old(self).fresh() ==> (r matches Some((cp, _)) && cp == 0),
            old(self).wf() ==> (r matches Some((cp, rec)) ==> *rec == spec_props(cp) && final(self).start() == cp),
            old(self).wf() && !old(self).fresh() ==> old(self).run_to(
                match r {
                    Some((cp, _)) => cp as int,
                    None => 0x11_0000,
                },
            ),
    {
        let ghost w = old(self).wf();
        let size = 1usize << BLOCK_SHIFT;
        assert(BLOCK_SHIFT == 7);
        assert((1usize << 7usize) == 128) by (bit_vector);
        proof {
            lemma_stage1_blocks();
        }
        loop
            invariant
                size == 128,
                w == old(self).wf(),
                w ==> self.wf() && old(self).at() <= self.at(),
                w ==> self.last == old(self).last && self.start == old(self).start,
                old(self).fresh() ==> self.fresh(),
                forall|j: int| 0 <= j < 8704 ==> (#[trigger] STAGE1_DATA@[j] as int + 1) * 128 <= 40192,
            decreases self.blocks_left(),
        {
            let ghost s0 = *self;
            let block = self.block;
            let base = match block_base(block) {
                Some(b) => b,
                None => {
                    proof {
                        if w {
                            assert(s0.wf());
                            assert(s0.at() == 0x11_0000);
                            if !old(self).fresh() {
                                s0.lemma_run_to_at();
                                assert(s0.start() == old(self).start());
                            }
                        }
                    }
                    return None;
                },
            };
            proof {
                assert(base == STAGE1_DATA@[block as int]);
            }
            let start = usize::from(base).checked_mul(size)?;
            let entries = STAGE2.get(start..start.checked_add(size)?)?;
            proof {
                assert(entries@ == STAGE2_DATA@.subrange(start as int, start + 128));
            }
            if self.pos == 0 {
                // (`block.checked_sub(1).and_then(|b| STAGE1.get(b)) == Some(&base)`.)
                let repeat = match block.checked_sub(1) {
                    Some(b) => match STAGE1.get(b) {
                        Some(&prev) => prev == base,
                        None => false,
                    },
                    None => false,
                };
                if !repeat {
                    // (`entries.iter().all(|r| Some(r) == entries.first())`.)
                    let mut uniform = true;
                    let mut k: usize = 0;
                    while k < entries.len()
                        invariant
                            k <= entries@.len(),
                            entries@.len() == 128,
                            uniform ==> forall|j: int| 0 <= j < k ==> #[trigger] entries@[j] == entries@[0],
                        ensures
                            uniform ==> forall|j: int| 0 <= j < 128 ==> #[trigger] entries@[j] == entries@[0],
                        decreases entries@.len() - k,
                    {
                        if entries[k] != entries[0] {
                            uniform = false;
                            break;
                        }
                        k += 1;
                    }
                    self.uniform = uniform;
                }
                if self.uniform {
                    proof {
                        if w {
                            assert(block_uniform(base as int)) by {
                                if !repeat {
                                    assert forall|k: int| 0 <= k < 128 implies #[trigger] STAGE2_DATA@[base * 128 + k]
                                        == STAGE2_DATA@[base * 128] by {
                                        assert(entries@[k] == entries@[0]);
                                    }
                                } else {
                                    assert(STAGE1_DATA@[block - 1] == base);
                                }
                            }
                        }
                    }
                    // One record: the block continues the run or starts one
                    // (never after a repeat, whose record is the run's).
                    self.block = block.checked_add(1)?;
                    let &r = entries.first()?;
                    proof {
                        assert(r == entries@[0]);
                        if w {
                            assert forall|x: int| block * 128 <= x < block * 128 + 128 implies #[trigger] index_at(x)
                                == r as int by {
                                lemma_block_index(block as int, base as int, x);
                                assert(STAGE2_DATA@[base * 128 + (x - block * 128)] == STAGE2_DATA@[base * 128]);
                            }
                        }
                    }
                    if self.last != Some(r) {
                        proof {
                            if w && !old(self).fresh() {
                                s0.lemma_run_to_at();
                            }
                            lemma_record_index_at(block * 128);
                        }
                        return self.run(block, 0, r);
                    }
                    continue;
                }
            }
            loop
                invariant
                    self.block == block,
                    block < 8704,
                    size == 128,
                    entries@.len() == 128,
                    entries@ == STAGE2_DATA@.subrange(base * 128, base * 128 + 128),
                    base == STAGE1_DATA@[block as int],
                    (base as int + 1) * 128 <= 40192,
                    w ==> !self.uniform,
                    w == old(self).wf(),
                    w ==> self.wf() && old(self).at() <= self.at(),
                    w ==> self.last == old(self).last && self.start == old(self).start,
                    old(self).fresh() ==> self.fresh(),
                ensures
                    !old(self).fresh(),
                    w ==> self.pos == 128,
                decreases entries@.len() - self.pos,
            {
                let ghost s1 = *self;
                let r = match entries.get(self.pos) {
                    Some(&r) => r,
                    None => break,
                };
                let pos = self.pos;
                proof {
                    lemma_block_index(block as int, base as int, block * 128 + pos);
                    lemma_record_index_at(block * 128 + pos);
                    assert(index_at(block * 128 + pos) == r as int);
                }
                self.pos = pos.checked_add(1)?;
                if self.last != Some(r) {
                    proof {
                        if w {
                            assert(s1.at() == block * 128 + pos);
                            assert(old(self).at() <= block * 128 + pos);
                            if !old(self).fresh() {
                                s1.lemma_run_to_at();
                            }
                        }
                    }
                    return self.run(block, pos, r);
                }
            }
            self.pos = 0;
            self.block = block.checked_add(1)?;
        }
    }
}

// `RecordRuns` claims none of vstd's iterator laws: callers read the runs
// with `next_run` and its own contract.
#[cfg(verus_keep_ghost)]
impl vstd::std_specs::iter::IteratorSpecImpl for RecordRuns {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool {
        false
    }

    uninterp spec fn remaining(&self) -> Seq<Self::Item>;

    uninterp spec fn produces(&self) -> Seq<bool>;

    uninterp spec fn decrease(&self) -> Option<nat>;

    open spec fn peek(&self, index: int) -> Option<Self::Item> {
        None
    }
}

impl Iterator for RecordRuns {
    type Item = (u32, &'static Record);

    fn next(&mut self) -> Option<Self::Item> {
        self.next_run()
    }
}

/// A property `\p{...}` can name: PCRE2's `PT_*` type plus its value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Property {
    /// `Any` (`PT_ANY`): every character.
    Any,
    /// `L&` or `LC` (`PT_LAMP`): Lu, Ll or Lt.
    LAmp,
    /// A General_Category group such as `L` (`PT_GC`).
    Group(CategoryGroup),
    /// A General_Category value such as `Lu` (`PT_PC`).
    Category(GeneralCategory),
    /// Script only (`PT_SC`): `sc=` or a script that is in no
    /// Script_Extensions list.
    Script(Script),
    /// Script or Script_Extensions (`PT_SCX`): a bare name or `scx=` of a
    /// script that occurs in some Script_Extensions list.
    ScriptExtensions(Script),
    /// A Bidi_Class value (`PT_BIDICL`), named `bidiXX` or `bc=XX`.
    Bidi(BidiClass),
    /// A Boolean property (`PT_BOOL`).
    Bool(BoolProp),
    /// `Xan` (`PT_ALNUM`): letters and numbers.
    Xan,
    /// `Xps` (`PT_PXSPACE`): POSIX space, the same set as `Xsp`.
    Xps,
    /// `Xsp` (`PT_SPACE`): Perl space, Z plus HT, LF, VT, FF, CR, NEL and
    /// U+180E.
    Xsp,
    /// `Xuc` (`PT_UCNC`): characters a universal character name may
    /// denote.
    Xuc,
    /// `Xwd` (`PT_WORD`): letters, numbers, Mn and Pc.
    Xwd,
}

/// The most significant characters a property name may have: PCRE2 reads
/// `\p{...}` into a 50-unit buffer and fails at the 49th character.
const MAX_NAME_LEN: usize = 48;

/// The rounds a counted lookup runs (#1168, PW6): one per round of each
/// loop. Ghost: ordinary builds keep the type but erase the code that
/// reads it.
#[allow(dead_code, missing_debug_implementations)]
pub tracked struct Rounds {
    pub ghost n: nat,
}

/// Unicode loose matching as PCRE2 applies it: these are skipped.
fn ignorable(b: u8) -> bool {
    matches!(b, b'_' | b'-' | b' ' | 0x09..=0x0d)
}

/// The keys of `s` in Unicode loose matching, as PCRE2 applies it, are
/// `lit`: `s` with the ignorable bytes dropped and ASCII lowercased (a
/// `filter`, `map` and `Iterator::eq`). At most `s.len() + 1` rounds on
/// `w`: each round but the last reads a byte of `s`.
fn loose_eq(s: &[u8], lit: &[u8], Tracked(w): Tracked<&mut Rounds>) -> (r: bool)
    ensures
        final(w).n <= old(w).n + s@.len() + 1,
{
    let mut i: usize = 0;
    let mut j: usize = 0;
    loop
        invariant
            i <= s@.len(),
            j <= lit@.len(),
            w.n <= old(w).n + i,
        decreases s@.len() - i,
    {
        proof {
            w.n = w.n + 1;
        }
        let ghost i0 = i;
        while i < s.len() && ignorable(s[i])
            invariant
                i0 <= i <= s@.len(),
                w.n <= old(w).n + i + 1,
            decreases s@.len() - i,
        {
            proof {
                w.n = w.n + 1;
            }
            i += 1;
        }
        if i == s.len() {
            return j == lit.len();
        }
        if j == lit.len() || s[i].to_ascii_lowercase() != lit[j] {
            return false;
        }
        i += 1;
        j += 1;
    }
}

/// `n` against `prefix` followed by the loose form of `value`, in byte
/// order, the shorter first when one is a prefix of the other (an
/// `Iterator::cmp` over a `chain`). At most `prefix.len() + value.len() +
/// 1` rounds on `w`: each round but the last reads a byte of `prefix` or
/// `value`, whatever `n` is.
fn key_cmp(n: &[u8], prefix: &[u8], value: &[u8], Tracked(w): Tracked<&mut Rounds>) -> (r: Ordering)
    ensures
        final(w).n <= old(w).n + prefix@.len() + value@.len() + 1,
{
    let mut i: usize = 0;
    let mut p: usize = 0;
    let mut v: usize = 0;
    loop
        invariant
            i <= n@.len(),
            p <= prefix@.len(),
            v <= value@.len(),
            w.n <= old(w).n + p + v,
        decreases n@.len() - i,
    {
        proof {
            w.n = w.n + 1;
        }
        // The key's next byte.
        let next = if p < prefix.len() {
            p += 1;
            Some(prefix[p - 1])
        } else {
            while v < value.len() && ignorable(value[v])
                invariant
                    v <= value@.len(),
                    w.n <= old(w).n + p + v + 1,
                decreases value@.len() - v,
            {
                proof {
                    w.n = w.n + 1;
                }
                v += 1;
            }
            if v < value.len() {
                v += 1;
                Some(value[v - 1].to_ascii_lowercase())
            } else {
                None
            }
        };
        if i == n.len() {
            return match next {
                Some(_) => Ordering::Less,
                None => Ordering::Equal,
            };
        }
        let a = n[i];
        let Some(b) = next else {
            return Ordering::Greater;
        };
        if a != b {
            return if a < b {
                Ordering::Less
            } else {
                Ordering::Greater
            };
        }
        i += 1;
    }
}

/// The name table (`&NAMES`).
#[inline(always)]
fn names() -> (r: &'static [(&'static str, Property)])
    ensures
        r@.len() == name_count(),
{
    &NAMES
}

/// The entries of the name table.
spec fn name_count() -> nat {
    518
}

/// The rounds of a binary search of `size` entries: each keeps `size -
/// size / 2` of them, until one is left.
spec fn search_rounds(size: nat) -> nat
    decreases size,
{
    if size <= 1 {
        0
    } else {
        1 + search_rounds((size - size / 2) as nat)
    }
}

/// The rounds of [`lookup_property_counted`] for a name of `len` bytes:
/// its read of the name, at most six [`loose_eq`]s of the part before a
/// separator, and a [`find`] (at most [`find_bound`], the prefix at most
/// `bidi`).
pub open spec fn lookup_bound(len: nat) -> nat {
    len + 6 * (len + 1) + find_bound(4, len)
}

/// The rounds of [`find`] for a key of `prefix` and `value` bytes: the
/// search's rounds and its last compare, each a round and a [`key_cmp`]
/// (`search_rounds(name_count()) == 10`).
pub open spec fn find_bound(prefix: nat, value: nat) -> nat {
    11 * (prefix + value + 2)
}

/// Resolves a property name as PCRE2 10.49's `\p{...}` does: `name` is the
/// text between the braces, with any negating `^` already removed (or the
/// single letter of `\pL`). ASCII case, spaces, hyphens, underscores and
/// HT..CR are ignored. A first `:` or `=` separates a property from a value; the
/// property must be `Script`/`sc`, `Script_Extensions`/`scx` or
/// `Bidi_Class`/`bc` (`gc=` and others are errors in PCRE2, so `None`
/// here). Unknown names give `None`.
#[inline(always)]
pub fn lookup_property(name: &[u8]) -> Option<Property> {
    let tracked mut w = Rounds { n: 0 };
    lookup_property_counted(name, Tracked(&mut w))
}

/// [`lookup_property`], its rounds counted on `w` (#1168): at most
/// [`lookup_bound`] of the name's length.
pub fn lookup_property_counted(name: &[u8], Tracked(w): Tracked<&mut Rounds>) -> (r: Option<Property>)
    ensures
        final(w).n <= old(w).n + lookup_bound(name@.len() as nat),
{
    let mut significant = 0usize;
    let mut sep: Option<usize> = None;
    // (A `for (i, &b) in name.iter().enumerate()` loop.)
    let mut i: usize = 0;
    while i < name.len()
        invariant
            i <= name@.len(),
            significant <= MAX_NAME_LEN,
            sep matches Some(s) ==> s < name@.len(),
            w.n <= old(w).n + i,
        decreases name@.len() - i,
    {
        proof {
            w.n = w.n + 1;
        }
        let b = name[i];
        if ignorable(b) {
            i += 1;
            continue;
        }
        if !matches!(b, b'&'..=b'z') {
            return None;
        }
        if (b == b':' || b == b'=') && sep.is_none() {
            sep = Some(i);
        }
        significant += 1;
        if significant > MAX_NAME_LEN {
            return None;
        }
        i += 1;
    }
    let Some(sep) = sep else {
        return find(b"", name, Tracked(w));
    };
    let key = name.get(0..sep)?;
    let value = name.get(sep + 1..name.len())?;
    if loose_eq(key, b"bidiclass", Tracked(w)) || loose_eq(key, b"bc", Tracked(w)) {
        find(b"bidi", value, Tracked(w))
    } else if loose_eq(key, b"script", Tracked(w)) || loose_eq(key, b"sc", Tracked(w)) {
        match find(b"", value, Tracked(w))? {
            Property::Script(s) | Property::ScriptExtensions(s) => Some(Property::Script(s)),
            _ => None,
        }
    } else if loose_eq(key, b"scriptextensions", Tracked(w)) || loose_eq(key, b"scx", Tracked(w)) {
        match find(b"", value, Tracked(w))? {
            Property::Script(s) => Some(Property::Script(s)),
            Property::ScriptExtensions(s) => Some(Property::ScriptExtensions(s)),
            _ => None,
        }
    } else {
        None
    }
}

/// Binary search of the name table for `prefix` followed by the loose form
/// of `value`: the standard library's `binary_search_by` (its search,
/// step for step), comparing each entry with [`key_cmp`]. At most
/// [`find_bound`] rounds on `w`.
fn find(prefix: &[u8], value: &[u8], Tracked(w): Tracked<&mut Rounds>) -> (r: Option<Property>)
    ensures
        final(w).n <= old(w).n + find_bound(prefix@.len() as nat, value@.len() as nat),
{
    let names = names();
    let ghost k = prefix@.len() + value@.len() + 2;
    proof {
        assert(search_rounds(name_count()) == 10) by (compute_only);
    }
    let mut size = names.len();
    if size == 0 {
        return None;
    }
    let mut base: usize = 0;
    while size > 1
        invariant
            0 < size,
            base + size <= names@.len(),
            names@.len() == name_count(),
            k == prefix@.len() + value@.len() + 2,
            w.n + search_rounds(size as nat) * k <= old(w).n + 10 * k,
        decreases size,
    {
        let half = size / 2;
        let mid = base + half;
        proof {
            w.n = w.n + 1;
            let h = search_rounds((size - half) as nat);
            assert(search_rounds(size as nat) == h + 1);
            assert((h + 1) * k == h * k + k) by (nonlinear_arith);
        }
        let cmp = key_cmp(names[mid].0.as_bytes(), prefix, value, Tracked(w));
        // Greater: the entry is after the key.
        base = if matches!(cmp, Ordering::Greater) { base } else { mid };
        size -= half;
    }
    proof {
        w.n = w.n + 1;
    }
    let entry = names[base];
    let cmp = key_cmp(entry.0.as_bytes(), prefix, value, Tracked(w));
    if matches!(cmp, Ordering::Equal) {
        Some(entry.1)
    } else {
        None
    }
}

/// [`has_property`], in specifications: a function of `cp`, `prop` and
/// the generated tables. Closed: open, its body would enter every proof
/// that mentions a property test, and take the matcher's
/// (`vm::assert::step`) past its rlimit. A module that reasons about
/// property tests `broadcast use`s [`lemma_has_property_def`].
pub closed spec fn spec_has_property(cp: u32, prop: Property) -> bool {
    spec_has_property_def(cp, prop)
}

/// [`spec_has_property`]'s definition.
pub open spec fn spec_has_property_def(cp: u32, prop: Property) -> bool {
    let r = spec_props(cp);
    let group = r.category.spec_group();
    match prop {
        Property::Any => true,
        Property::LAmp => r.category is Lu || r.category is Ll || r.category is Lt,
        Property::Group(g) => group == g,
        Property::Category(c) => r.category == c,
        Property::Script(s) => r.script == s,
        Property::ScriptExtensions(s) => r.script == s || r.spec_in_script_extensions(s),
        Property::Bidi(b) => r.bidi == b,
        Property::Bool(b) => r.spec_has(b),
        Property::Xan => group is L || group is N,
        Property::Xps | Property::Xsp => spec_is_pcre_space(cp) || group is Z,
        Property::Xwd => group is L || group is N || r.category is Mn || r.category is Pc,
        Property::Xuc => cp == 0x24 || cp == 0x40 || cp == 0x60 || (0xa0 <= cp <= 0xd7ff) || cp
            >= 0xe000,
    }
}

/// [`spec_has_property`] is [`spec_has_property_def`], in the modules
/// that `broadcast use` this.
pub broadcast proof fn lemma_has_property_def(cp: u32, prop: Property)
    ensures
        #[trigger] spec_has_property(cp, prop) == spec_has_property_def(cp, prop),
{
}

/// Whether `cp` has `prop`, with the semantics of PCRE2 10.49's matcher
/// (`OP_PROP`). Code points above 0x10FFFF use `DEFAULT_RECORD`.
pub fn has_property(cp: u32, prop: Property) -> (b: bool)
    ensures
        b == spec_has_property(cp, prop),
{
    let r = props(cp);
    let group = r.category.group();
    match prop {
        Property::Any => true,
        Property::LAmp => matches!(
            r.category,
            GeneralCategory::Lu | GeneralCategory::Ll | GeneralCategory::Lt
        ),
        Property::Group(g) => group == g,
        Property::Category(c) => r.category == c,
        Property::Script(s) => r.script == s,
        Property::ScriptExtensions(s) => r.script == s || r.in_script_extensions(s),
        Property::Bidi(b) => r.bidi == b,
        Property::Bool(b) => r.has(b),
        Property::Xan => matches!(group, CategoryGroup::L | CategoryGroup::N),
        Property::Xps | Property::Xsp => is_pcre_space(cp) || group == CategoryGroup::Z,
        Property::Xwd => {
            matches!(group, CategoryGroup::L | CategoryGroup::N)
                || matches!(r.category, GeneralCategory::Mn | GeneralCategory::Pc)
        }
        Property::Xuc => matches!(cp, 0x24 | 0x40 | 0x60 | 0xa0..=0xd7ff) || cp >= 0xe000,
    }
}

/// A script property (`Script` or `Script_Extensions`) of record `r`, as
/// [`spec_has_property`] reads it.
spec fn rec_script(r: Record, prop: Property) -> bool {
    match prop {
        Property::Script(s) => r.script == s,
        Property::ScriptExtensions(s) => r.script == s || r.spec_in_script_extensions(s),
        _ => true,
    }
}

/// [`rec_script`], decided.
fn rec_has_script(r: &Record, prop: Property) -> (b: bool)
    ensures
        b == rec_script(*r, prop),
{
    match prop {
        Property::Script(s) => r.script == s,
        Property::ScriptExtensions(s) => r.script == s || r.in_script_extensions(s),
        _ => true,
    }
}

/// Whether no code point has both `a` and `b`, each a `Script` or
/// `Script_Extensions` property, decided over every record of the tables:
/// `\p{Han}` and `\p{Arabic}` share none, `\p{Greek}` and `\p{Latin}`
/// share U+00B7. `false` for any other property.
pub fn scripts_disjoint(a: Property, b: Property) -> (r: bool)
    ensures
        r ==> forall|cp: u32| !(#[trigger] spec_has_property(cp, a) && spec_has_property(cp, b)),
{
    if !matches!(a, Property::Script(_) | Property::ScriptExtensions(_))
        || !matches!(b, Property::Script(_) | Property::ScriptExtensions(_))
    {
        return false;
    }
    if rec_has_script(&DEFAULT_RECORD, a) && rec_has_script(&DEFAULT_RECORD, b) {
        return false;
    }
    let n = RECORDS.len();
    proof {
        assert(n == RECORDS_DATA@.len());
    }
    let mut i: usize = 0;
    while i < n
        invariant
            n == RECORDS_DATA@.len(),
            !(rec_script(spec_default_record(), a) && rec_script(spec_default_record(), b)),
            forall|j: int| 0 <= j < i ==> !(rec_script(#[trigger] RECORDS_DATA@[j], a) && rec_script(RECORDS_DATA@[j], b)),
        decreases n - i,
    {
        let Some(r) = RECORDS.get(i) else {
            return false;
        };
        proof {
            assert(*r == RECORDS_DATA@[i as int]);
        }
        if rec_has_script(r, a) && rec_has_script(r, b) {
            return false;
        }
        i += 1;
    }
    proof {
        assert forall|cp: u32| !(#[trigger] spec_has_property(cp, a) && spec_has_property(cp, b)) by {
            let r = spec_props(cp);
            assert(spec_has_property(cp, a) == rec_script(r, a));
            assert(spec_has_property(cp, b) == rec_script(r, b));
            if let Some(k) = spec_record_index(cp) {
                if k < RECORDS_DATA@.len() {
                    assert(r == RECORDS_DATA@[k]);
                }
            }
        }
    }
    true
}

/// `cp` is an ASCII letter, digit or `_`: ASCII's word test (regex-automata's
/// `Look::WordAscii`, and PCRE2's default tables' `ctype_word`).
pub open spec fn spec_ascii_word(cp: u32) -> bool {
    (0x30 <= cp <= 0x39) || (0x41 <= cp <= 0x5a) || (0x61 <= cp <= 0x7a) || cp == 0x5f
}

/// `Xwd` (PCRE2's UCP `\w` and `\b`) and [`spec_ascii_word`] agree on every
/// code point of `lo..hi`. Each step halves the range, so `by (compute_only)`
/// recurses only logarithmically deep.
spec fn xwd_is_ascii_word(lo: int, hi: int) -> bool
    decreases hi - lo,
{
    if hi - lo <= 0 {
        true
    } else if hi - lo == 1 {
        spec_has_property(lo as u32, Property::Xwd) == spec_ascii_word(lo as u32)
    } else {
        let mid = lo + (hi - lo) / 2;
        xwd_is_ascii_word(lo, mid) && xwd_is_ascii_word(mid, hi)
    }
}

/// [`xwd_is_ascii_word`] for one code point.
proof fn lemma_xwd_is_ascii_word_at(lo: int, hi: int, j: int)
    requires
        xwd_is_ascii_word(lo, hi),
        lo <= j < hi,
    ensures
        spec_has_property(j as u32, Property::Xwd) == spec_ascii_word(j as u32),
    decreases hi - lo,
{
    if hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if j < mid {
            lemma_xwd_is_ascii_word_at(lo, mid, j);
        } else {
            lemma_xwd_is_ascii_word_at(mid, hi, j);
        }
    }
}

/// [`xwd_is_ascii_word`] on `0..8`, evaluated on the tables.
proof fn lemma_xwd_block_0()
    ensures
        xwd_is_ascii_word(0, 8),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    assert(xwd_is_ascii_word(0, 8)) by (compute_only);
}

/// [`xwd_is_ascii_word`] on `8..16`, evaluated on the tables.
proof fn lemma_xwd_block_1()
    ensures
        xwd_is_ascii_word(8, 16),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    assert(xwd_is_ascii_word(8, 16)) by (compute_only);
}

/// [`xwd_is_ascii_word`] on `16..24`, evaluated on the tables.
proof fn lemma_xwd_block_2()
    ensures
        xwd_is_ascii_word(16, 24),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    assert(xwd_is_ascii_word(16, 24)) by (compute_only);
}

/// [`xwd_is_ascii_word`] on `24..32`, evaluated on the tables.
proof fn lemma_xwd_block_3()
    ensures
        xwd_is_ascii_word(24, 32),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    assert(xwd_is_ascii_word(24, 32)) by (compute_only);
}

/// [`xwd_is_ascii_word`] on `32..40`, evaluated on the tables.
proof fn lemma_xwd_block_4()
    ensures
        xwd_is_ascii_word(32, 40),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    assert(xwd_is_ascii_word(32, 40)) by (compute_only);
}

/// [`xwd_is_ascii_word`] on `40..48`, evaluated on the tables.
proof fn lemma_xwd_block_5()
    ensures
        xwd_is_ascii_word(40, 48),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    assert(xwd_is_ascii_word(40, 48)) by (compute_only);
}

/// [`xwd_is_ascii_word`] on `48..56`, evaluated on the tables.
proof fn lemma_xwd_block_6()
    ensures
        xwd_is_ascii_word(48, 56),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    assert(xwd_is_ascii_word(48, 56)) by (compute_only);
}

/// [`xwd_is_ascii_word`] on `56..64`, evaluated on the tables.
proof fn lemma_xwd_block_7()
    ensures
        xwd_is_ascii_word(56, 64),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    assert(xwd_is_ascii_word(56, 64)) by (compute_only);
}

/// [`xwd_is_ascii_word`] on `64..72`, evaluated on the tables.
proof fn lemma_xwd_block_8()
    ensures
        xwd_is_ascii_word(64, 72),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    assert(xwd_is_ascii_word(64, 72)) by (compute_only);
}

/// [`xwd_is_ascii_word`] on `72..80`, evaluated on the tables.
proof fn lemma_xwd_block_9()
    ensures
        xwd_is_ascii_word(72, 80),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    assert(xwd_is_ascii_word(72, 80)) by (compute_only);
}

/// [`xwd_is_ascii_word`] on `80..88`, evaluated on the tables.
proof fn lemma_xwd_block_10()
    ensures
        xwd_is_ascii_word(80, 88),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    assert(xwd_is_ascii_word(80, 88)) by (compute_only);
}

/// [`xwd_is_ascii_word`] on `88..96`, evaluated on the tables.
proof fn lemma_xwd_block_11()
    ensures
        xwd_is_ascii_word(88, 96),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    assert(xwd_is_ascii_word(88, 96)) by (compute_only);
}

/// [`xwd_is_ascii_word`] on `96..104`, evaluated on the tables.
proof fn lemma_xwd_block_12()
    ensures
        xwd_is_ascii_word(96, 104),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    assert(xwd_is_ascii_word(96, 104)) by (compute_only);
}

/// [`xwd_is_ascii_word`] on `104..112`, evaluated on the tables.
proof fn lemma_xwd_block_13()
    ensures
        xwd_is_ascii_word(104, 112),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    assert(xwd_is_ascii_word(104, 112)) by (compute_only);
}

/// [`xwd_is_ascii_word`] on `112..120`, evaluated on the tables.
proof fn lemma_xwd_block_14()
    ensures
        xwd_is_ascii_word(112, 120),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    assert(xwd_is_ascii_word(112, 120)) by (compute_only);
}

/// [`xwd_is_ascii_word`] on `120..128`, evaluated on the tables.
proof fn lemma_xwd_block_15()
    ensures
        xwd_is_ascii_word(120, 128),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    assert(xwd_is_ascii_word(120, 128)) by (compute_only);
}

/// UB1: on ASCII, PCRE2's UCP word test (`Xwd`: letters, numbers, Mn and
/// Pc) is ASCII's, evaluated on the generated tables.
pub proof fn lemma_xwd_ascii(cp: u32)
    requires
        cp < 0x80,
    ensures
        spec_has_property(cp, Property::Xwd) == spec_ascii_word(cp),
{
    // In blocks of 8, each evaluated on its own (one evaluation of all 128
    // times out).
    if cp < 8 {
        lemma_xwd_block_0();
        lemma_xwd_is_ascii_word_at(0, 8, cp as int);
    } else if cp < 16 {
        lemma_xwd_block_1();
        lemma_xwd_is_ascii_word_at(8, 16, cp as int);
    } else if cp < 24 {
        lemma_xwd_block_2();
        lemma_xwd_is_ascii_word_at(16, 24, cp as int);
    } else if cp < 32 {
        lemma_xwd_block_3();
        lemma_xwd_is_ascii_word_at(24, 32, cp as int);
    } else if cp < 40 {
        lemma_xwd_block_4();
        lemma_xwd_is_ascii_word_at(32, 40, cp as int);
    } else if cp < 48 {
        lemma_xwd_block_5();
        lemma_xwd_is_ascii_word_at(40, 48, cp as int);
    } else if cp < 56 {
        lemma_xwd_block_6();
        lemma_xwd_is_ascii_word_at(48, 56, cp as int);
    } else if cp < 64 {
        lemma_xwd_block_7();
        lemma_xwd_is_ascii_word_at(56, 64, cp as int);
    } else if cp < 72 {
        lemma_xwd_block_8();
        lemma_xwd_is_ascii_word_at(64, 72, cp as int);
    } else if cp < 80 {
        lemma_xwd_block_9();
        lemma_xwd_is_ascii_word_at(72, 80, cp as int);
    } else if cp < 88 {
        lemma_xwd_block_10();
        lemma_xwd_is_ascii_word_at(80, 88, cp as int);
    } else if cp < 96 {
        lemma_xwd_block_11();
        lemma_xwd_is_ascii_word_at(88, 96, cp as int);
    } else if cp < 104 {
        lemma_xwd_block_12();
        lemma_xwd_is_ascii_word_at(96, 104, cp as int);
    } else if cp < 112 {
        lemma_xwd_block_13();
        lemma_xwd_is_ascii_word_at(104, 112, cp as int);
    } else if cp < 120 {
        lemma_xwd_block_14();
        lemma_xwd_is_ascii_word_at(112, 120, cp as int);
    } else if cp < 128 {
        lemma_xwd_block_15();
        lemma_xwd_is_ascii_word_at(120, 128, cp as int);
    }
}

/// Each ASCII code point's record index: `STAGE2` from 0, `STAGE1`'s
/// first block being block 0 ([`lemma_ascii_props`]).
pub open spec fn ascii_index() -> Seq<int> {
    seq![
        0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 5, 6,
        7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23,
        23, 24, 25, 26, 27, 26, 8, 13, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29,
        29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 15, 13, 16, 30, 31, 32, 33, 33, 33, 33, 33, 33, 34, 34,
        35, 35, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 15, 27, 16, 27, 0,
    ]
}

/// The records the ASCII code points have: the tables' first 36.
pub open spec fn ascii_records() -> Seq<Record> {
    seq![
        Record { script: Script::Common, category: GeneralCategory::Cc, grapheme_break: GraphemeBreak::Control, bidi: BidiClass::BoundaryNeutral, scx: 0, bprops: 1 },
        Record { script: Script::Common, category: GeneralCategory::Cc, grapheme_break: GraphemeBreak::Control, bidi: BidiClass::SegmentSeparator, scx: 0, bprops: 2 },
        Record { script: Script::Common, category: GeneralCategory::Cc, grapheme_break: GraphemeBreak::Lf, bidi: BidiClass::ParagraphSeparator, scx: 0, bprops: 2 },
        Record { script: Script::Common, category: GeneralCategory::Cc, grapheme_break: GraphemeBreak::Control, bidi: BidiClass::WhiteSpace, scx: 0, bprops: 2 },
        Record { script: Script::Common, category: GeneralCategory::Cc, grapheme_break: GraphemeBreak::Cr, bidi: BidiClass::ParagraphSeparator, scx: 0, bprops: 2 },
        Record { script: Script::Common, category: GeneralCategory::Cc, grapheme_break: GraphemeBreak::Control, bidi: BidiClass::ParagraphSeparator, scx: 0, bprops: 1 },
        Record { script: Script::Common, category: GeneralCategory::Cc, grapheme_break: GraphemeBreak::Control, bidi: BidiClass::SegmentSeparator, scx: 0, bprops: 1 },
        Record { script: Script::Common, category: GeneralCategory::Zs, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::WhiteSpace, scx: 0, bprops: 3 },
        Record { script: Script::Common, category: GeneralCategory::Po, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::OtherNeutral, scx: 0, bprops: 4 },
        Record { script: Script::Common, category: GeneralCategory::Po, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::OtherNeutral, scx: 0, bprops: 5 },
        Record { script: Script::Common, category: GeneralCategory::Po, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::EuropeanTerminator, scx: 0, bprops: 6 },
        Record { script: Script::Common, category: GeneralCategory::Sc, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::EuropeanTerminator, scx: 0, bprops: 7 },
        Record { script: Script::Common, category: GeneralCategory::Po, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::EuropeanTerminator, scx: 0, bprops: 7 },
        Record { script: Script::Common, category: GeneralCategory::Po, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::OtherNeutral, scx: 0, bprops: 7 },
        Record { script: Script::Common, category: GeneralCategory::Po, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::OtherNeutral, scx: 0, bprops: 8 },
        Record { script: Script::Common, category: GeneralCategory::Ps, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::OtherNeutral, scx: 0, bprops: 9 },
        Record { script: Script::Common, category: GeneralCategory::Pe, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::OtherNeutral, scx: 0, bprops: 9 },
        Record { script: Script::Common, category: GeneralCategory::Po, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::OtherNeutral, scx: 0, bprops: 6 },
        Record { script: Script::Common, category: GeneralCategory::Sm, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::EuropeanSeparator, scx: 0, bprops: 10 },
        Record { script: Script::Common, category: GeneralCategory::Po, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::CommonSeparator, scx: 0, bprops: 11 },
        Record { script: Script::Common, category: GeneralCategory::Pd, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::EuropeanSeparator, scx: 0, bprops: 12 },
        Record { script: Script::Common, category: GeneralCategory::Po, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::CommonSeparator, scx: 0, bprops: 13 },
        Record { script: Script::Common, category: GeneralCategory::Po, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::CommonSeparator, scx: 0, bprops: 7 },
        Record { script: Script::Common, category: GeneralCategory::Nd, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::EuropeanNumber, scx: 0, bprops: 14 },
        Record { script: Script::Common, category: GeneralCategory::Po, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::CommonSeparator, scx: 0, bprops: 15 },
        Record { script: Script::Common, category: GeneralCategory::Po, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::OtherNeutral, scx: 0, bprops: 11 },
        Record { script: Script::Common, category: GeneralCategory::Sm, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::OtherNeutral, scx: 0, bprops: 16 },
        Record { script: Script::Common, category: GeneralCategory::Sm, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::OtherNeutral, scx: 0, bprops: 10 },
        Record { script: Script::Latin, category: GeneralCategory::Lu, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::LeftToRight, scx: 0, bprops: 17 },
        Record { script: Script::Latin, category: GeneralCategory::Lu, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::LeftToRight, scx: 0, bprops: 18 },
        Record { script: Script::Common, category: GeneralCategory::Sk, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::OtherNeutral, scx: 0, bprops: 19 },
        Record { script: Script::Common, category: GeneralCategory::Pc, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::OtherNeutral, scx: 0, bprops: 20 },
        Record { script: Script::Common, category: GeneralCategory::Sk, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::OtherNeutral, scx: 0, bprops: 21 },
        Record { script: Script::Latin, category: GeneralCategory::Ll, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::LeftToRight, scx: 0, bprops: 22 },
        Record { script: Script::Latin, category: GeneralCategory::Ll, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::LeftToRight, scx: 0, bprops: 23 },
        Record { script: Script::Latin, category: GeneralCategory::Ll, grapheme_break: GraphemeBreak::Other, bidi: BidiClass::LeftToRight, scx: 0, bprops: 24 },
    ]
}

/// The Boolean-property sets the ASCII records name: the tables' first 25.
pub open spec fn ascii_bool_sets() -> Seq<[u32; 2]> {
    seq![
        [0x00000000, 0x00000000], [0x00000001, 0x00000000], [0x00000001, 0x00400800], [0x00800001, 0x00400800],
        [0x00800001, 0x00050400], [0x00800001, 0x00002400], [0x00830001, 0x00000400], [0x00800001, 0x00000400],
        [0x00800021, 0x00002400], [0x00800011, 0x00000400], [0x00800001, 0x00000480], [0x00800001, 0x00040400],
        [0x00801001, 0x00000400], [0x00800021, 0x00050400], [0x04830003, 0x00800001], [0x00800021, 0x00040400],
        [0x00800011, 0x00000480], [0x048003c7, 0x01900003], [0x008003c5, 0x01900003], [0x00808021, 0x00000480],
        [0x00800001, 0x00800001], [0x00808021, 0x00000400], [0x04800d47, 0x01800043], [0x00800d45, 0x01800043],
        [0x00800d45, 0x01820043],
    ]
}

/// ASCII code point `cp`'s record, from the literals above.
pub open spec fn ascii_record(cp: u32) -> Record {
    ascii_records()[ascii_index()[cp as int]]
}

/// [`spec_has_property_def`] for an ASCII code point, read from the
/// literals above rather than the tables: a form a proof can evaluate
/// cheaply ([`lemma_ascii_has_property`]). Every ASCII record's
/// Script_Extensions set is the empty set 0.
pub open spec fn ascii_has_property(cp: u32, prop: Property) -> bool {
    let r = ascii_record(cp);
    let group = r.category.spec_group();
    match prop {
        Property::Any => true,
        Property::LAmp => r.category is Lu || r.category is Ll || r.category is Lt,
        Property::Group(g) => group == g,
        Property::Category(c) => r.category == c,
        Property::Script(s) => r.script == s,
        Property::ScriptExtensions(s) => r.script == s,
        Property::Bidi(b) => r.bidi == b,
        Property::Bool(b) => (b as u8) < 57 && spec_bit(ascii_bool_sets(), r.bprops as int, b as u8 as usize),
        Property::Xan => group is L || group is N,
        Property::Xps | Property::Xsp => spec_is_pcre_space(cp) || group is Z,
        Property::Xwd => group is L || group is N || r.category is Mn || r.category is Pc,
        Property::Xuc => cp == 0x24 || cp == 0x40 || cp == 0x60 || (0xa0 <= cp <= 0xd7ff) || cp >= 0xe000,
    }
}

/// `STAGE2` from 0 holds [`ascii_index`] on `lo..hi`.
spec fn index_holds(lo: int, hi: int) -> bool
    decreases hi - lo,
{
    if hi - lo <= 0 {
        true
    } else if hi - lo == 1 {
        STAGE2_DATA@[lo] as int == ascii_index()[lo]
    } else {
        let mid = lo + (hi - lo) / 2;
        index_holds(lo, mid) && index_holds(mid, hi)
    }
}

/// [`index_holds`] at one position.
proof fn lemma_index_at(lo: int, hi: int, j: int)
    requires
        index_holds(lo, hi),
        lo <= j < hi,
    ensures
        STAGE2_DATA@[j] as int == ascii_index()[j],
    decreases hi - lo,
{
    if hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if j < mid {
            lemma_index_at(lo, mid, j);
        } else {
            lemma_index_at(mid, hi, j);
        }
    }
}

/// [`index_holds`] on `0..32`, evaluated on the tables.
proof fn lemma_index_block_0()
    ensures
        index_holds(0, 32),
{
    reveal(STAGE2_DATA);
    assert(index_holds(0, 32)) by (compute_only);
}

/// [`index_holds`] on `32..64`, evaluated on the tables.
proof fn lemma_index_block_1()
    ensures
        index_holds(32, 64),
{
    reveal(STAGE2_DATA);
    assert(index_holds(32, 64)) by (compute_only);
}

/// [`index_holds`] on `64..96`, evaluated on the tables.
proof fn lemma_index_block_2()
    ensures
        index_holds(64, 96),
{
    reveal(STAGE2_DATA);
    assert(index_holds(64, 96)) by (compute_only);
}

/// [`index_holds`] on `96..128`, evaluated on the tables.
proof fn lemma_index_block_3()
    ensures
        index_holds(96, 128),
{
    reveal(STAGE2_DATA);
    assert(index_holds(96, 128)) by (compute_only);
}

/// The tables' first 36 records are [`ascii_records`], their first 25
/// Boolean-property sets [`ascii_bool_sets`], `STAGE1`'s first block is 0,
/// and every ASCII record's Boolean set is below 25 and its
/// Script_Extensions set 0, the empty set.
proof fn lemma_ascii_tables()
    ensures
        STAGE1_DATA@[0] == 0,
        RECORDS_DATA@.subrange(0, 36) == ascii_records(),
        forall|k: int|
            0 <= k < 25 ==> (#[trigger] BOOL_SETS_DATA@[k])@[0] == ascii_bool_sets()[k]@[0] && BOOL_SETS_DATA@[k]@[1]
                == ascii_bool_sets()[k]@[1],
        SCX_SETS_DATA@[0]@[0] == 0 && SCX_SETS_DATA@[0]@[1] == 0 && SCX_SETS_DATA@[0]@[2] == 0 && SCX_SETS_DATA@[0]@[3] == 0,
        forall|i: int| 0 <= i < 36 ==> (#[trigger] ascii_records()[i]).bprops < 25 && ascii_records()[i].scx == 0,
        forall|j: int| 0 <= j < 128 ==> 0 <= #[trigger] ascii_index()[j] < 36,
{
    reveal(STAGE1_DATA);
    reveal(RECORDS_DATA);
    reveal(BOOL_SETS_DATA);
    reveal(SCX_SETS_DATA);
    assert(STAGE1_DATA@[0] == 0) by (compute_only);
    assert(RECORDS_DATA@.subrange(0, 36) =~= ascii_records()) by (compute_only);
    assert(bool_holds(0, 25)) by (compute_only);
    assert forall|k: int|
        0 <= k < 25 implies (#[trigger] BOOL_SETS_DATA@[k])@[0] == ascii_bool_sets()[k]@[0] && BOOL_SETS_DATA@[k]@[1]
        == ascii_bool_sets()[k]@[1] by {
        lemma_bool_at(0, 25, k);
    }
    assert(SCX_SETS_DATA@[0]@[0] == 0 && SCX_SETS_DATA@[0]@[1] == 0 && SCX_SETS_DATA@[0]@[2] == 0
        && SCX_SETS_DATA@[0]@[3] == 0) by (compute_only);
    assert(ascii_records_small(0, 36)) by (compute_only);
    assert(ascii_index_small(0, 128)) by (compute_only);
    assert forall|i: int| 0 <= i < 36 implies (#[trigger] ascii_records()[i]).bprops < 25 && ascii_records()[i].scx == 0 by {
        lemma_records_small_at(0, 36, i);
    }
    assert forall|j: int| 0 <= j < 128 implies 0 <= #[trigger] ascii_index()[j] < 36 by {
        lemma_index_small_at(0, 128, j);
    }
}

/// The tables' Boolean-property sets on `lo..hi` hold [`ascii_bool_sets`]'s
/// words.
spec fn bool_holds(lo: int, hi: int) -> bool
    decreases hi - lo,
{
    if hi - lo <= 0 {
        true
    } else {
        BOOL_SETS_DATA@[lo]@[0] == ascii_bool_sets()[lo]@[0] && BOOL_SETS_DATA@[lo]@[1] == ascii_bool_sets()[lo]@[1]
            && bool_holds(lo + 1, hi)
    }
}

/// [`bool_holds`] at one position.
proof fn lemma_bool_at(lo: int, hi: int, j: int)
    requires
        bool_holds(lo, hi),
        lo <= j < hi,
    ensures
        BOOL_SETS_DATA@[j]@[0] == ascii_bool_sets()[j]@[0] && BOOL_SETS_DATA@[j]@[1] == ascii_bool_sets()[j]@[1],
    decreases hi - lo,
{
    if j > lo {
        lemma_bool_at(lo + 1, hi, j);
    }
}

/// Every record of [`ascii_records`] on `lo..hi` has a Boolean set below
/// 25 and Script_Extensions set 0.
spec fn ascii_records_small(lo: int, hi: int) -> bool
    decreases hi - lo,
{
    if hi - lo <= 0 {
        true
    } else {
        ascii_records()[lo].bprops < 25 && ascii_records()[lo].scx == 0 && ascii_records_small(lo + 1, hi)
    }
}

/// [`ascii_records_small`] at one position.
proof fn lemma_records_small_at(lo: int, hi: int, j: int)
    requires
        ascii_records_small(lo, hi),
        lo <= j < hi,
    ensures
        ascii_records()[j].bprops < 25 && ascii_records()[j].scx == 0,
    decreases hi - lo,
{
    if j > lo {
        lemma_records_small_at(lo + 1, hi, j);
    }
}

/// Every entry of [`ascii_index`] on `lo..hi` is a record below 36.
spec fn ascii_index_small(lo: int, hi: int) -> bool
    decreases hi - lo,
{
    if hi - lo <= 0 {
        true
    } else {
        0 <= ascii_index()[lo] < 36 && ascii_index_small(lo + 1, hi)
    }
}

/// [`ascii_index_small`] at one position.
proof fn lemma_index_small_at(lo: int, hi: int, j: int)
    requires
        ascii_index_small(lo, hi),
        lo <= j < hi,
    ensures
        0 <= ascii_index()[j] < 36,
    decreases hi - lo,
{
    if j > lo {
        lemma_index_small_at(lo + 1, hi, j);
    }
}

/// An ASCII code point's record is [`ascii_record`].
pub proof fn lemma_ascii_props(cp: u32)
    requires
        cp < 0x80,
    ensures
        spec_props(cp) == ascii_record(cp),
{
    lemma_ascii_tables();
    let j = cp as int;
    if j < 32 {
        lemma_index_block_0();
        lemma_index_at(0, 32, j);
    } else if j < 64 {
        lemma_index_block_1();
        lemma_index_at(32, 64, j);
    } else if j < 96 {
        lemma_index_block_2();
        lemma_index_at(64, 96, j);
    } else {
        lemma_index_block_3();
        lemma_index_at(96, 128, j);
    }
    let i = ascii_index()[j];
    assert(RECORDS_DATA@.subrange(0, 36)[i] == RECORDS_DATA@[i]);
    assert(spec_record_index(cp) == Some(i));
}

/// SC1-L1: what a script run's check needs of a Latin-1 code point (an
/// 8-bit unit outside UTF mode, #1600): its script is Latin, Common or
/// Inherited; its Script_Extensions set is empty or has Latin (script 0,
/// bit 0 of the first word: U+00B7's); and it is a decimal digit (`Nd`)
/// only in `0x30..=0x39`, the ASCII digits' set of ten.
pub open spec fn latin1_fact(cp: u32) -> bool {
    let r = spec_props(cp);
    let x = r.spec_scx_bits();
    &&& r.script == Script::Latin || r.script == Script::Common || r.script == Script::Inherited
    &&& x.len() == 4
    &&& (x[0] & 1u32) == 1u32 || (x[0] == 0u32 && x[1] == 0u32 && x[2] == 0u32 && x[3] == 0u32)
    &&& r.category == GeneralCategory::Nd ==> 0x30 <= cp <= 0x39
}

/// [`latin1_fact`] on every code point of `lo..hi`. Each step halves the
/// range, so `by (compute_only)` recurses only logarithmically deep.
spec fn latin1_holds(lo: int, hi: int) -> bool
    decreases hi - lo,
{
    if hi - lo <= 0 {
        true
    } else if hi - lo == 1 {
        latin1_fact(lo as u32)
    } else {
        let mid = lo + (hi - lo) / 2;
        latin1_holds(lo, mid) && latin1_holds(mid, hi)
    }
}

/// [`latin1_holds`] for one code point.
proof fn lemma_latin1_at(lo: int, hi: int, j: int)
    requires
        latin1_holds(lo, hi),
        lo <= j < hi,
    ensures
        latin1_fact(j as u32),
    decreases hi - lo,
{
    if hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if j < mid {
            lemma_latin1_at(lo, mid, j);
        } else {
            lemma_latin1_at(mid, hi, j);
        }
    }
}

/// [`latin1_holds`] on `0..32`, evaluated on the tables.
proof fn lemma_latin1_block_0()
    ensures
        latin1_holds(0, 32),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    reveal(SCX_SETS_DATA);
    assert(latin1_holds(0, 32)) by (compute_only);
}

/// [`latin1_holds`] on `32..64`, evaluated on the tables.
proof fn lemma_latin1_block_1()
    ensures
        latin1_holds(32, 64),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    reveal(SCX_SETS_DATA);
    assert(latin1_holds(32, 64)) by (compute_only);
}

/// [`latin1_holds`] on `64..96`, evaluated on the tables.
proof fn lemma_latin1_block_2()
    ensures
        latin1_holds(64, 96),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    reveal(SCX_SETS_DATA);
    assert(latin1_holds(64, 96)) by (compute_only);
}

/// [`latin1_holds`] on `96..128`, evaluated on the tables.
proof fn lemma_latin1_block_3()
    ensures
        latin1_holds(96, 128),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    reveal(SCX_SETS_DATA);
    assert(latin1_holds(96, 128)) by (compute_only);
}

/// [`latin1_holds`] on `128..160`, evaluated on the tables.
proof fn lemma_latin1_block_4()
    ensures
        latin1_holds(128, 160),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    reveal(SCX_SETS_DATA);
    assert(latin1_holds(128, 160)) by (compute_only);
}

/// [`latin1_holds`] on `160..192`, evaluated on the tables.
proof fn lemma_latin1_block_5()
    ensures
        latin1_holds(160, 192),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    reveal(SCX_SETS_DATA);
    assert(latin1_holds(160, 192)) by (compute_only);
}

/// [`latin1_holds`] on `192..224`, evaluated on the tables.
proof fn lemma_latin1_block_6()
    ensures
        latin1_holds(192, 224),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    reveal(SCX_SETS_DATA);
    assert(latin1_holds(192, 224)) by (compute_only);
}

/// [`latin1_holds`] on `224..256`, evaluated on the tables.
proof fn lemma_latin1_block_7()
    ensures
        latin1_holds(224, 256),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    reveal(SCX_SETS_DATA);
    assert(latin1_holds(224, 256)) by (compute_only);
}

/// SC1-L1: every Latin-1 code point (`cp < 0x100`) has [`latin1_fact`],
/// evaluated on the generated tables. A script run's check outside UTF
/// mode reads only these (`vm::script_run::lemma_sr_pass_8bit`).
pub proof fn lemma_latin1_props(cp: u32)
    requires
        cp < 0x100,
    ensures
        latin1_fact(cp),
{
    if cp < 32 {
        lemma_latin1_block_0();
        lemma_latin1_at(0, 32, cp as int);
    } else if cp < 64 {
        lemma_latin1_block_1();
        lemma_latin1_at(32, 64, cp as int);
    } else if cp < 96 {
        lemma_latin1_block_2();
        lemma_latin1_at(64, 96, cp as int);
    } else if cp < 128 {
        lemma_latin1_block_3();
        lemma_latin1_at(96, 128, cp as int);
    } else if cp < 160 {
        lemma_latin1_block_4();
        lemma_latin1_at(128, 160, cp as int);
    } else if cp < 192 {
        lemma_latin1_block_5();
        lemma_latin1_at(160, 192, cp as int);
    } else if cp < 224 {
        lemma_latin1_block_6();
        lemma_latin1_at(192, 224, cp as int);
    } else if cp < 256 {
        lemma_latin1_block_7();
        lemma_latin1_at(224, 256, cp as int);
    }
}

/// BT-X (#2019): what a lone `\X` outside UTF mode needs of a Latin-1
/// code point's grapheme break property: CR only at U+000D, LF only at
/// U+000A, and every other one Control, Other or Extended_Pictographic
/// (no Extend, SpacingMark, ZWJ, Prepend, Hangul or Regional_Indicator),
/// so that only CR joins what follows it.
pub open spec fn latin1_gb_fact(cp: u32) -> bool {
    let g = spec_props(cp).grapheme_break;
    &&& (g == GraphemeBreak::Cr) == (cp == 0x0d)
    &&& (g == GraphemeBreak::Lf) == (cp == 0x0a)
    &&& g == GraphemeBreak::Cr || g == GraphemeBreak::Lf || g == GraphemeBreak::Control || g == GraphemeBreak::Other
        || g == GraphemeBreak::ExtendedPictographic
}

/// [`latin1_gb_fact`] on every code point of `lo..hi`, halving as
/// [`latin1_holds`] does.
spec fn latin1_gb_holds(lo: int, hi: int) -> bool
    decreases hi - lo,
{
    if hi - lo <= 0 {
        true
    } else if hi - lo == 1 {
        latin1_gb_fact(lo as u32)
    } else {
        let mid = lo + (hi - lo) / 2;
        latin1_gb_holds(lo, mid) && latin1_gb_holds(mid, hi)
    }
}

/// [`latin1_gb_holds`] for one code point.
proof fn lemma_latin1_gb_at(lo: int, hi: int, j: int)
    requires
        latin1_gb_holds(lo, hi),
        lo <= j < hi,
    ensures
        latin1_gb_fact(j as u32),
    decreases hi - lo,
{
    if hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if j < mid {
            lemma_latin1_gb_at(lo, mid, j);
        } else {
            lemma_latin1_gb_at(mid, hi, j);
        }
    }
}

/// [`latin1_gb_holds`] on `0..32`, evaluated on the tables (32 code
/// points a block, as [`latin1_holds`]'s, for the rlimit share).
proof fn lemma_latin1_gb_block_0()
    ensures
        latin1_gb_holds(0, 32),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    assert(latin1_gb_holds(0, 32)) by (compute_only);
}

/// [`latin1_gb_holds`] on `32..64`, evaluated on the tables.
proof fn lemma_latin1_gb_block_1()
    ensures
        latin1_gb_holds(32, 64),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    assert(latin1_gb_holds(32, 64)) by (compute_only);
}

/// [`latin1_gb_holds`] on `64..96`, evaluated on the tables.
proof fn lemma_latin1_gb_block_2()
    ensures
        latin1_gb_holds(64, 96),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    assert(latin1_gb_holds(64, 96)) by (compute_only);
}

/// [`latin1_gb_holds`] on `96..128`, evaluated on the tables.
proof fn lemma_latin1_gb_block_3()
    ensures
        latin1_gb_holds(96, 128),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    assert(latin1_gb_holds(96, 128)) by (compute_only);
}

/// [`latin1_gb_holds`] on `128..160`, evaluated on the tables.
proof fn lemma_latin1_gb_block_4()
    ensures
        latin1_gb_holds(128, 160),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    assert(latin1_gb_holds(128, 160)) by (compute_only);
}

/// [`latin1_gb_holds`] on `160..192`, evaluated on the tables.
proof fn lemma_latin1_gb_block_5()
    ensures
        latin1_gb_holds(160, 192),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    assert(latin1_gb_holds(160, 192)) by (compute_only);
}

/// [`latin1_gb_holds`] on `192..224`, evaluated on the tables.
proof fn lemma_latin1_gb_block_6()
    ensures
        latin1_gb_holds(192, 224),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    assert(latin1_gb_holds(192, 224)) by (compute_only);
}

/// [`latin1_gb_holds`] on `224..256`, evaluated on the tables.
proof fn lemma_latin1_gb_block_7()
    ensures
        latin1_gb_holds(224, 256),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    assert(latin1_gb_holds(224, 256)) by (compute_only);
}

/// BT-X: every Latin-1 code point (`cp < 0x100`) has [`latin1_gb_fact`],
/// evaluated on the generated tables.
pub proof fn lemma_latin1_gb(cp: u32)
    requires
        cp < 0x100,
    ensures
        latin1_gb_fact(cp),
{
    if cp < 32 {
        lemma_latin1_gb_block_0();
        lemma_latin1_gb_at(0, 32, cp as int);
    } else if cp < 64 {
        lemma_latin1_gb_block_1();
        lemma_latin1_gb_at(32, 64, cp as int);
    } else if cp < 96 {
        lemma_latin1_gb_block_2();
        lemma_latin1_gb_at(64, 96, cp as int);
    } else if cp < 128 {
        lemma_latin1_gb_block_3();
        lemma_latin1_gb_at(96, 128, cp as int);
    } else if cp < 160 {
        lemma_latin1_gb_block_4();
        lemma_latin1_gb_at(128, 160, cp as int);
    } else if cp < 192 {
        lemma_latin1_gb_block_5();
        lemma_latin1_gb_at(160, 192, cp as int);
    } else if cp < 224 {
        lemma_latin1_gb_block_6();
        lemma_latin1_gb_at(192, 224, cp as int);
    } else {
        lemma_latin1_gb_block_7();
        lemma_latin1_gb_at(224, 256, cp as int);
    }
}

/// On ASCII, [`spec_has_property`] is [`ascii_has_property`]: a property
/// test of an ASCII code point, read from literals a proof can evaluate.
pub proof fn lemma_ascii_has_property(cp: u32, prop: Property)
    requires
        cp < 0x80,
    ensures
        spec_has_property(cp, prop) == ascii_has_property(cp, prop),
{
    lemma_ascii_props(cp);
    lemma_ascii_tables();
    lemma_has_property_def(cp, prop);
    let r = ascii_record(cp);
    assert(0 <= ascii_index()[cp as int] < 36);
    assert(r.bprops < 25 && r.scx == 0);
    assert(BOOL_PROPS == 57);
    match prop {
        Property::Bool(b) => {
            let k = r.bprops as int;
            let i = b as u8 as usize;
            assert(BOOL_SETS_DATA@[k]@[0] == ascii_bool_sets()[k]@[0] && BOOL_SETS_DATA@[k]@[1] == ascii_bool_sets()[k]@[1]);
            if i / 32 < 2 {
                assert(BOOL_SETS_DATA@[k]@[(i / 32) as int] == ascii_bool_sets()[k]@[(i / 32) as int]);
            }
            assert(r.spec_has(b) == spec_bit(ascii_bool_sets(), k, i));
        },
        Property::ScriptExtensions(s) => {
            let i = s as u8 as usize;
            if i / 32 < 4 {
                let w = SCX_SETS_DATA@[0]@[(i / 32) as int];
                assert(w == 0);
                assert((0u32 >> ((i % 32) as u32)) & 1u32 == 0u32) by (bit_vector);
            }
            assert(!r.spec_in_script_extensions(s));
        },
        _ => {},
    }
}

/// [`is_pcre_space`], in specifications.
pub open spec fn spec_is_pcre_space(cp: u32) -> bool {
    (0x09 <= cp <= 0x0d) || cp == 0x20 || cp == 0x85 || cp == 0xa0 || cp == 0x1680 || cp == 0x180e
        || (0x2000 <= cp <= 0x200a) || cp == 0x2028 || cp == 0x2029 || cp == 0x202f || cp == 0x205f
        || cp == 0x3000
}

/// PCRE2's `HSPACE_CASES` and `VSPACE_CASES`.
fn is_pcre_space(cp: u32) -> (r: bool)
    ensures
        r == spec_is_pcre_space(cp),
{
    matches!(
        cp,
        0x09..=0x0d
            | 0x20
            | 0x85
            | 0xa0
            | 0x1680
            | 0x180e
            | 0x2000..=0x200a
            | 0x2028
            | 0x2029
            | 0x202f
            | 0x205f
            | 0x3000
    )
}

} // verus!

#[cfg(test)]
mod tests {
    use crate::props_tables::{BLOCK_SHIFT, STAGE1, STAGE2};

    /// `block_base`'s contract: the tables have the sizes it states, and
    /// every `STAGE1` entry names a whole block of `STAGE2`.
    #[test]
    fn stage1_names_whole_stage2_blocks() {
        assert_eq!(1usize << BLOCK_SHIFT, 128);
        assert_eq!(STAGE1.len(), 8704);
        assert_eq!(STAGE2.len(), 40192);
        for &b in &STAGE1 {
            assert!((usize::from(b) + 1) * 128 <= STAGE2.len(), "block {b}");
        }
    }

    /// SC1-L1 (`lemma_latin1_props`) against the tables at run time: every
    /// Latin-1 code point is Latin, Common or Inherited, its
    /// Script_Extensions set is empty or has Latin, and only the ASCII
    /// digits are `Nd`; U+00B7 is the one with a set, and it is not empty.
    #[test]
    fn latin1_code_points_keep_a_script_run() {
        use super::{GeneralCategory, Script, props};
        let mut with_set = [0u32; 0x100];
        let mut n = 0;
        for cp in 0u32..0x100 {
            let r = props(cp);
            assert!(
                matches!(r.script, Script::Latin | Script::Common | Script::Inherited),
                "{cp:#x}: {:?}",
                r.script
            );
            let x = r.script_extension_bits();
            if x != [0; 4] {
                assert_eq!(x[0] & 1, 1, "{cp:#x}: Script_Extensions without Latin");
                with_set[n] = cp;
                n += 1;
            }
            assert_eq!(
                r.category == GeneralCategory::Nd,
                (0x30..=0x39).contains(&cp),
                "{cp:#x}"
            );
        }
        assert_eq!(with_set[..n], [0xb7]);
    }
}
