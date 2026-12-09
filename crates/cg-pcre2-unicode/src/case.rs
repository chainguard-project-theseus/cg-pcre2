//! Case data: PCRE2's "other case" and caseless sets, Turkish casing, the
//! `CASELESS_RESTRICT` rule, simple case mappings and pcre2_substitute's
//! case forcing (design 4.6).
//!
//! Every function is total over `u32`: values above U+10FFFF have no other
//! case, no caseless set and map to themselves.
//!
//! The lookups' results are stated over the generated tables' entries
//! (`spec_other_case`, `spec_caseless_set`, `spec_to_upper`, ...), and
//! [`lemma_ascii_case`] evaluates them below 128.

// Verus does not support let chains, so the verified code here writes them
// as nested `if`s; nor does it know what an unannotated closure returns, so
// `Option::map` with one is a `match`.
#![allow(clippy::collapsible_if, clippy::manual_map)]

use crate::case_tables::{BLOCK_SHIFT, CASELESS_SETS, RECORDS, STAGE1, STAGE2};
#[cfg(verus_keep_ghost)]
use crate::case_tables::{RECORDS_DATA, STAGE1_DATA, STAGE2_DATA, caseless_sets_data};
use vstd::prelude::*;

verus! {

/// One distinct combination of case data. The deltas are added to the code
/// point; 0 means "none" or "unchanged".
#[derive(Debug)]
pub(crate) struct CaseRecord {
    /// Upstream's `other_case` field (design 4.6).
    pub(crate) other: i32,
    /// Simple uppercase mapping (UnicodeData.txt field 12).
    pub(crate) upper: i32,
    /// Simple lowercase mapping (field 13).
    pub(crate) lower: i32,
    /// Simple titlecase mapping (field 14, defaulting to field 12).
    pub(crate) title: i32,
    /// Index into `CASELESS_SETS` plus one; 0 means none.
    pub(crate) set: u8,
    /// `KIND_*`; set only when `other` is not 0.
    pub(crate) kind: u8,
}

const KIND_LU: u8 = 1;
const KIND_LL: u8 = 2;
const KIND_OTHER_LETTER: u8 = 3;

/// [`NO_CASE`], in specifications.
spec fn spec_no_case() -> CaseRecord {
    CaseRecord { other: 0, upper: 0, lower: 0, title: 0, set: 0, kind: 0 }
}

exec static NO_CASE: CaseRecord
    ensures
        NO_CASE == spec_no_case(),
{
    CaseRecord { other: 0, upper: 0, lower: 0, title: 0, set: 0, kind: 0 }
}

/// The two-stage lookup over `stage1` and `stage2`: `cp`'s index into the
/// records, if the tables reach it.
spec fn index_in(stage1: Seq<u8>, stage2: Seq<u8>, cp: u32) -> Option<int> {
    let block = cp as int / 128;
    if block < stage1.len() {
        let i = stage1[block] as int * 128 + cp as int % 128;
        if i < stage2.len() {
            Some(stage2[i] as int)
        } else {
            None
        }
    } else {
        None
    }
}

/// `cp`'s record in `records` by [`index_in`], or the no-case record.
spec fn record_in(
    stage1: Seq<u8>,
    stage2: Seq<u8>,
    records: Seq<CaseRecord>,
    cp: u32,
) -> CaseRecord {
    match index_in(stage1, stage2, cp) {
        Some(i) if i < records.len() => records[i],
        _ => spec_no_case(),
    }
}

/// [`record_index`], in specifications.
spec fn spec_record_index(cp: u32) -> Option<int> {
    index_in(STAGE1_DATA@, STAGE2_DATA@, cp)
}

/// [`record`], in specifications: the generated tables' record for `cp`.
spec fn spec_record(cp: u32) -> CaseRecord {
    record_in(STAGE1_DATA@, STAGE2_DATA@, RECORDS_DATA@, cp)
}

fn record_index(cp: u32) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> spec_record_index(cp) == Some(i as int),
        r is None ==> spec_record_index(cp) is None,
{
    let cp = usize::try_from(cp).ok()?;
    assert(cp >> 7usize == cp / 128 && cp & 127usize == cp % 128) by (bit_vector);
    assert(BLOCK_SHIFT == 7);
    let block = usize::from(*STAGE1.get(cp >> BLOCK_SHIFT)?);
    assert((1usize << 7usize) == 128) by (bit_vector);
    let size = 1usize << BLOCK_SHIFT;
    let i = block.checked_mul(size)?.checked_add(cp & (size - 1))?;
    // (`STAGE2.get(i).map(|&r| usize::from(r))`.)
    match STAGE2.get(i) {
        Some(&r) => Some(usize::from(r)),
        None => None,
    }
}

fn record(cp: u32) -> (r: &'static CaseRecord)
    ensures
        *r == spec_record(cp),
{
    // (`record_index(cp).and_then(|i| RECORDS.get(i)).unwrap_or(&NO_CASE)`.)
    match record_index(cp) {
        Some(i) => match RECORDS.get(i) {
            Some(r) => r,
            None => &NO_CASE,
        },
        None => &NO_CASE,
    }
}

/// `cp` plus `delta`, if that is a `u32`.
spec fn spec_add(cp: u32, delta: i32) -> Option<u32> {
    if 0 <= cp + delta <= u32::MAX {
        Some((cp + delta) as u32)
    } else {
        None
    }
}

/// [`apply`], in specifications.
spec fn spec_apply(cp: u32, delta: i32) -> u32 {
    match spec_add(cp, delta) {
        Some(c) => c,
        None => cp,
    }
}

fn apply(cp: u32, delta: i32) -> (r: u32)
    ensures
        r == spec_apply(cp, delta),
{
    cp.checked_add_signed(delta).unwrap_or(cp)
}

/// `cp`'s other case by its record `r`.
spec fn other_case_in(r: CaseRecord, cp: u32) -> Option<u32> {
    if r.other == 0 {
        None
    } else {
        spec_add(cp, r.other)
    }
}

/// [`other_case`], in specifications: the generated tables' other case.
pub closed spec fn spec_other_case(cp: u32) -> Option<u32> {
    other_case_in(spec_record(cp), cp)
}

/// Upstream's `UCD_OTHERCASE`: the character's other case under simple case
/// folding, or `None` if it has none.
///
/// For a member of a caseless set this is one partner only; use
/// [`caseless_set`] for the full set. As upstream does, the non-ASCII
/// members of a set whose other case would be ASCII (U+017F, U+212A) have
/// none, so `CASELESS_RESTRICT` can simply ignore those sets.
pub fn other_case(cp: u32) -> (r: Option<u32>)
    ensures
        r == spec_other_case(cp),
{
    match record(cp).other {
        0 => None,
        d => cp.checked_add_signed(d),
    }
}

/// The caseless set the record `r` names in `sets`.
spec fn set_in(r: CaseRecord, sets: Seq<Seq<u32>>) -> Option<Seq<u32>> {
    let s = r.set as int;
    if 1 <= s <= sets.len() {
        Some(sets[s - 1])
    } else {
        None
    }
}

/// [`caseless_set`], in specifications: the generated tables' set.
pub closed spec fn spec_caseless_set(cp: u32) -> Option<Seq<u32>> {
    set_in(spec_record(cp), caseless_sets_data())
}

/// Every caseless set has at most four members (PW6, #1168): read off the
/// generated sets.
proof fn lemma_caseless_set_sizes()
    ensures
        forall|i: int| 0 <= i < caseless_sets_data().len() ==> (#[trigger] caseless_sets_data()[i]).len() <= 4,
{
    reveal(caseless_sets_data);
}

/// The caseless set containing `cp`, if it has more than one other case:
/// upstream's `ucd_caseless_sets` entry, sorted ascending, including `cp`
/// itself. The Turkish sets are not included; see [`turkish_other_case`].
/// At most four members (PW6, #1168).
pub fn caseless_set(cp: u32) -> (r: Option<&'static [u32]>)
    ensures
        r is None <==> spec_caseless_set(cp) is None,
        r matches Some(s) ==> spec_caseless_set(cp) == Some(s@),
        r matches Some(s) ==> s@.len() <= 4,
{
    proof {
        lemma_caseless_set_sizes();
    }
    // (`set.checked_sub(1).and_then(|i| CASELESS_SETS.get(i)).copied()`.)
    let set = usize::from(record(cp).set);
    if set == 0 {
        return None;
    }
    match CASELESS_SETS.get(set - 1) {
        Some(&s) => Some(s),
        None => None,
    }
}

/// [`lemma_ascii_case`]'s other case: ASCII letters swap case, nothing
/// else below 128 has an other case.
pub open spec fn spec_ascii_other_case(cp: u32) -> Option<u32> {
    if 0x41 <= cp <= 0x5a {
        Some((cp + 0x20) as u32)
    } else if 0x61 <= cp <= 0x7a {
        Some((cp - 0x20) as u32)
    } else {
        None
    }
}

/// [`lemma_ascii_case`]'s caseless sets: `K` and `k` with U+212A (KELVIN
/// SIGN), `S` and `s` with U+017F (LATIN SMALL LETTER LONG S); no other
/// character below 128 is in one.
pub open spec fn spec_ascii_caseless_set(cp: u32) -> Option<Seq<u32>> {
    if cp == 0x4b || cp == 0x6b {
        Some(seq![0x4bu32, 0x6bu32, 0x212au32])
    } else if cp == 0x53 || cp == 0x73 {
        Some(seq![0x53u32, 0x73u32, 0x17fu32])
    } else {
        None
    }
}

/// The tables `stage1`, `stage2`, `records` and `sets` agree with
/// [`spec_ascii_other_case`] and [`spec_ascii_caseless_set`] on `lo..hi`.
/// The tables are arguments so that `by (compute_only)` evaluates each
/// once, and each step halves the range, so it recurses only
/// logarithmically deep.
spec fn ascii_agrees(
    stage1: Seq<u8>,
    stage2: Seq<u8>,
    records: Seq<CaseRecord>,
    sets: Seq<Seq<u32>>,
    lo: u32,
    hi: u32,
) -> bool
    decreases hi - lo,
{
    if hi <= lo {
        true
    } else if hi - lo == 1 {
        let r = record_in(stage1, stage2, records, lo);
        other_case_in(r, lo) == spec_ascii_other_case(lo) && set_in(r, sets)
            == spec_ascii_caseless_set(lo)
    } else {
        let mid = (lo + (hi - lo) / 2) as u32;
        ascii_agrees(stage1, stage2, records, sets, lo, mid) && ascii_agrees(
            stage1,
            stage2,
            records,
            sets,
            mid,
            hi,
        )
    }
}

/// [`ascii_agrees`] for one code point.
proof fn lemma_ascii_agrees(
    stage1: Seq<u8>,
    stage2: Seq<u8>,
    records: Seq<CaseRecord>,
    sets: Seq<Seq<u32>>,
    lo: u32,
    hi: u32,
    cp: u32,
)
    requires
        ascii_agrees(stage1, stage2, records, sets, lo, hi),
        lo <= cp < hi,
    ensures
        other_case_in(record_in(stage1, stage2, records, cp), cp) == spec_ascii_other_case(cp),
        set_in(record_in(stage1, stage2, records, cp), sets) == spec_ascii_caseless_set(cp),
    decreases hi - lo,
{
    if hi - lo > 1 {
        let mid = (lo + (hi - lo) / 2) as u32;
        if cp < mid {
            lemma_ascii_agrees(stage1, stage2, records, sets, lo, mid, cp);
        } else {
            lemma_ascii_agrees(stage1, stage2, records, sets, mid, hi, cp);
        }
    }
}

/// Below 128, [`other_case`] and [`caseless_set`] are ASCII casing:
/// letters swap case, only `K`, `k`, `S` and `s` have a caseless set (with
/// U+212A and U+017F), and nothing else has either. Evaluated on the
/// generated tables.
pub proof fn lemma_ascii_case(cp: u32)
    requires
        cp < 128,
    ensures
        spec_other_case(cp) == spec_ascii_other_case(cp),
        spec_caseless_set(cp) == spec_ascii_caseless_set(cp),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    reveal(caseless_sets_data);
    assert(ascii_agrees(STAGE1_DATA@, STAGE2_DATA@, RECORDS_DATA@, caseless_sets_data(), 0, 128))
        by (compute_only);
    lemma_ascii_agrees(STAGE1_DATA@, STAGE2_DATA@, RECORDS_DATA@, caseless_sets_data(), 0, 128, cp);
}

/// [`lemma_latin1_case`]'s other case: the letters of ASCII and of
/// Latin-1 (but U+00D7 and U+00F7) swap case, U+00B5 pairs with U+03BC,
/// U+00DF with U+1E9E and U+00FF with U+0178; nothing else below 256 has
/// one.
pub open spec fn spec_latin1_other_case(cp: u32) -> Option<u32> {
    if 0x41 <= cp <= 0x5a || (0xc0 <= cp <= 0xde && cp != 0xd7) {
        Some((cp + 0x20) as u32)
    } else if 0x61 <= cp <= 0x7a || (0xe0 <= cp <= 0xfe && cp != 0xf7) {
        Some((cp - 0x20) as u32)
    } else if cp == 0xb5 {
        Some(0x3bcu32)
    } else if cp == 0xdf {
        Some(0x1e9eu32)
    } else if cp == 0xff {
        Some(0x178u32)
    } else {
        None
    }
}

/// [`lemma_latin1_case`]'s caseless sets: [`spec_ascii_caseless_set`]'s,
/// and U+00B5's (with U+039C and U+03BC) and U+00C5's and U+00E5's (with
/// U+212B, ANGSTROM SIGN).
pub open spec fn spec_latin1_caseless_set(cp: u32) -> Option<Seq<u32>> {
    if cp == 0xb5 {
        Some(seq![0xb5u32, 0x39cu32, 0x3bcu32])
    } else if cp == 0xc5 || cp == 0xe5 {
        Some(seq![0xc5u32, 0xe5u32, 0x212bu32])
    } else {
        spec_ascii_caseless_set(cp)
    }
}

/// [`ascii_agrees`] over [`spec_latin1_other_case`] and
/// [`spec_latin1_caseless_set`].
spec fn latin1_agrees(
    stage1: Seq<u8>,
    stage2: Seq<u8>,
    records: Seq<CaseRecord>,
    sets: Seq<Seq<u32>>,
    lo: u32,
    hi: u32,
) -> bool
    decreases hi - lo,
{
    if hi <= lo {
        true
    } else if hi - lo == 1 {
        let r = record_in(stage1, stage2, records, lo);
        other_case_in(r, lo) == spec_latin1_other_case(lo) && set_in(r, sets)
            == spec_latin1_caseless_set(lo)
    } else {
        let mid = (lo + (hi - lo) / 2) as u32;
        latin1_agrees(stage1, stage2, records, sets, lo, mid) && latin1_agrees(
            stage1,
            stage2,
            records,
            sets,
            mid,
            hi,
        )
    }
}

/// [`latin1_agrees`] for one code point.
proof fn lemma_latin1_agrees(
    stage1: Seq<u8>,
    stage2: Seq<u8>,
    records: Seq<CaseRecord>,
    sets: Seq<Seq<u32>>,
    lo: u32,
    hi: u32,
    cp: u32,
)
    requires
        latin1_agrees(stage1, stage2, records, sets, lo, hi),
        lo <= cp < hi,
    ensures
        other_case_in(record_in(stage1, stage2, records, cp), cp) == spec_latin1_other_case(cp),
        set_in(record_in(stage1, stage2, records, cp), sets) == spec_latin1_caseless_set(cp),
    decreases hi - lo,
{
    if hi - lo > 1 {
        let mid = (lo + (hi - lo) / 2) as u32;
        if cp < mid {
            lemma_latin1_agrees(stage1, stage2, records, sets, lo, mid, cp);
        } else {
            lemma_latin1_agrees(stage1, stage2, records, sets, mid, hi, cp);
        }
    }
}

/// Below 256, [`other_case`] and [`caseless_set`] are
/// [`spec_latin1_other_case`] and [`spec_latin1_caseless_set`] (BT-ref-iu,
/// #2035). Evaluated on the generated tables, as [`lemma_ascii_case`].
pub proof fn lemma_latin1_case(cp: u32)
    requires
        cp < 256,
    ensures
        spec_other_case(cp) == spec_latin1_other_case(cp),
        spec_caseless_set(cp) == spec_latin1_caseless_set(cp),
{
    reveal(STAGE1_DATA);
    reveal(STAGE2_DATA);
    reveal(RECORDS_DATA);
    reveal(caseless_sets_data);
    assert(latin1_agrees(STAGE1_DATA@, STAGE2_DATA@, RECORDS_DATA@, caseless_sets_data(), 0, 256))
        by (compute_only);
    lemma_latin1_agrees(STAGE1_DATA@, STAGE2_DATA@, RECORDS_DATA@, caseless_sets_data(), 0, 256, cp);
}

/// Every caseless set, in upstream's table order (without the two Turkish
/// sets upstream appends).
pub fn caseless_sets() -> &'static [&'static [u32]] {
    &CASELESS_SETS
}

/// Upstream's `UCD_ANY_I`: one of `i`, `I`, U+0130 and U+0131, the
/// characters whose casing `PCRE2_EXTRA_TURKISH_CASING` changes.
pub fn is_turkish_i(cp: u32) -> (r: bool)
    ensures
        r <==> (cp == 0x69 || cp == 0x49 || cp == 0x0130 || cp == 0x0131),
{
    assert((cp | 0x20) == 0x69 <==> (cp == 0x69 || cp == 0x49)) by (bit_vector);
    assert((cp | 1) == 0x0131 <==> (cp == 0x0130 || cp == 0x0131)) by (bit_vector);
    (cp | 0x20) == 0x69 || (cp | 1) == 0x0131
}

/// The other case under `PCRE2_EXTRA_TURKISH_CASING`: `i` and U+0130 pair,
/// as do `I` and U+0131. Every other character has its [`other_case`].
pub fn turkish_other_case(cp: u32) -> (r: Option<u32>)
    ensures
        cp == 0x69 ==> r == Some(0x0130u32),
        cp == 0x0130 ==> r == Some(0x69u32),
        cp == 0x49 ==> r == Some(0x0131u32),
        cp == 0x0131 ==> r == Some(0x49u32),
{
    match cp {
        0x69 => Some(0x0130),
        0x0130 => Some(0x69),
        0x49 => Some(0x0131),
        0x0131 => Some(0x49),
        _ => other_case(cp),
    }
}

/// Every character that has an [`other_case`], a [`caseless_set`] or
/// Turkish casing ([`is_turkish_i`]), in ascending order: the characters
/// that have a caseless partner in some mode.
///
/// The walk goes block by block through the two-stage table and skips a
/// block whose records have no case data (and that holds no Turkish I), so
/// it looks at the few blocks with cased characters, not at every code
/// point.
pub fn cased_chars() -> (r: CasedChars)
    ensures
        r.wf(),
{
    CasedChars {
        block: 0,
        prev: None,
        next: 0,
        end: 0,
    }
}

/// The iterator [`cased_chars`] returns.
#[derive(Clone, Debug)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct CasedChars {
    /// The `STAGE1` index of the next block to look at.
    block: usize,
    /// The last block's `STAGE1` value and whether it has case data.
    prev: Option<(u8, bool)>,
    /// The next code point to test in the block being walked...
    next: u32,
    /// ... up to this one (exclusive); `next == end` between blocks.
    end: u32,
}

impl CasedChars {
    /// Where the walk is: the first code point it has not looked at.
    pub closed spec fn at(&self) -> int {
        if self.next < self.end {
            self.next as int
        } else {
            self.block * 128
        }
    }

    /// The walk is inside the table, and a block being walked is the one
    /// before `block`.
    pub closed spec fn wf(&self) -> bool {
        &&& self.block <= 8704
        &&& self.next <= self.end
        &&& self.next < self.end ==> self.block > 0 && (self.block - 1) * 128 <= self.next && self.end
            == self.block * 128
    }

    /// Inside the table, the walk is at most at its end.
    pub proof fn lemma_at_bounded(&self)
        requires
            self.wf(),
        ensures
            0 <= self.at() <= 0x11_0000,
    {
    }

    /// [`Iterator::next`]'s body: the next cased character, at or past
    /// where the walk is, and the walk moves past it.
    pub fn next_char(&mut self) -> (r: Option<u32>)
        ensures
            old(self).wf() ==> final(self).wf(),
            old(self).wf() ==> (r matches Some(c) ==> old(self).at() <= c < final(self).at()),
    {
        loop
            invariant
                old(self).wf() ==> self.wf() && old(self).at() <= self.at(),
            decreases usize::MAX - self.block, if self.next < self.end {
                self.end - self.next
            } else {
                0
            },
        {
            // (`flat_map` over the block's `first..=first | 127`, filtered.)
            if self.next < self.end {
                let c = self.next;
                self.next = c + 1;
                if other_case(c).is_some() || caseless_set(c).is_some() || is_turkish_i(c) {
                    return Some(c);
                }
                continue;
            }
            // (The blocks `STAGE1.iter().enumerate()` yields, filtered.)
            let b = self.block;
            let &base = STAGE1.get(b)?;
            self.block = b + 1;
            let has_case = match self.prev {
                Some((p, has_case)) if p == base => has_case,
                _ => block_has_case(base),
            };
            self.prev = Some((base, has_case));
            // The blocks of `I`/`i` and of U+0130/U+0131 (Turkish casing).
            if has_case || b == 0x49 >> BLOCK_SHIFT || b == 0x130 >> BLOCK_SHIFT {
                // (`u32::try_from(b).ok()?.checked_mul(1 << BLOCK_SHIFT)`,
                // which never fails here: `b` is below 8704.)
                if let Ok(b) = u32::try_from(b) {
                    let first = b * 128;
                    self.next = first;
                    self.end = first + 128;
                }
            }
        }
    }
}

// `CasedChars` claims none of vstd's iterator laws: callers read the
// characters with `next_char` and its own contract.
#[cfg(verus_keep_ghost)]
impl vstd::std_specs::iter::IteratorSpecImpl for CasedChars {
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

impl Iterator for CasedChars {
    type Item = u32;

    fn next(&mut self) -> Option<u32> {
        self.next_char()
    }
}

/// Whether some record in the `STAGE2` block `base` has case data.
fn block_has_case(base: u8) -> bool {
    let size = 1usize << BLOCK_SHIFT;
    // (`STAGE2.get(start..start + size)`, empty when out of range.)
    let entries: &[u8] = match usize::from(base).checked_mul(size) {
        Some(start) => match start.checked_add(size) {
            Some(end) => match STAGE2.get(start..end) {
                Some(e) => e,
                None => &[],
            },
            None => &[],
        },
        None => &[],
    };
    // (`entries.iter().filter_map(..).any(..)`.)
    let mut k: usize = 0;
    while k < entries.len()
        invariant
            k <= entries@.len(),
        decreases entries@.len() - k,
    {
        if let Some(r) = RECORDS.get(usize::from(entries[k])) {
            if r.other != 0 || r.set != 0 {
                return true;
            }
        }
        k += 1;
    }
    false
}

/// `PCRE2_EXTRA_CASELESS_RESTRICT`: true if `a` and `b` are caseless
/// partners under the Unicode rules but one is ASCII and the other is not,
/// so the restriction stops them matching (`k` and U+212A, `s` and
/// U+017F).
pub fn is_ascii_restricted_pair(a: u32, b: u32) -> bool {
    if (a < 128) == (b < 128) {
        return false;
    }
    other_case(a) == Some(b)
        || other_case(b) == Some(a)
        || caseless_set(a).is_some_and(|s| s.contains(&b))
}

/// [`to_upper`], in specifications: the generated tables' mapping.
pub closed spec fn spec_to_upper(cp: u32) -> u32 {
    spec_apply(cp, spec_record(cp).upper)
}

/// [`to_lower`], in specifications: the generated tables' mapping.
pub closed spec fn spec_to_lower(cp: u32) -> u32 {
    spec_apply(cp, spec_record(cp).lower)
}

/// [`to_title`], in specifications: the generated tables' mapping.
pub closed spec fn spec_to_title(cp: u32) -> u32 {
    spec_apply(cp, spec_record(cp).title)
}

/// Simple uppercase mapping (UnicodeData.txt); unchanged if none. U+00DF
/// stays U+00DF.
pub fn to_upper(cp: u32) -> (r: u32)
    ensures
        r == spec_to_upper(cp),
{
    apply(cp, record(cp).upper)
}

/// Simple lowercase mapping (UnicodeData.txt); unchanged if none.
pub fn to_lower(cp: u32) -> (r: u32)
    ensures
        r == spec_to_lower(cp),
{
    apply(cp, record(cp).lower)
}

/// Simple titlecase mapping (UnicodeData.txt, which defaults it to the
/// uppercase mapping); unchanged if none.
pub fn to_title(cp: u32) -> (r: u32)
    ensures
        r == spec_to_title(cp),
{
    apply(cp, record(cp).title)
}

/// The case forcing upstream 10.49's `pcre2_substitute` applies in UTF or
/// UCP mode (`\U`, `\L`, `\u`, `\l`), which is not the simple mapping.
///
/// Below 128 it is ASCII casing (upstream uses the character tables there;
/// these are the default tables' results). From 128 up, a letter that is
/// not already the requested case (Lu for upper, Ll for lower; Lt, Lm and
/// Lo never are) becomes its [`other_case`]. So U+00DF uppercases to
/// U+1E9E, and U+01C5 (Lt) becomes U+01C6 either way.
pub fn substitute_case(cp: u32, upper: bool) -> (r: u32)
    ensures
        cp < 128 ==> r == if upper && 0x61 <= cp <= 0x7a {
            (cp - 0x20) as u32
        } else if !upper && 0x41 <= cp <= 0x5a {
            (cp + 0x20) as u32
        } else {
            cp
        },
{
    if cp < 128 {
        return match (upper, cp) {
            (true, 0x61..=0x7a) => cp - 0x20,
            (false, 0x41..=0x5a) => cp + 0x20,
            _ => cp,
        };
    }
    let r = record(cp);
    let change = match r.kind {
        KIND_LU => !upper,
        KIND_LL => upper,
        KIND_OTHER_LETTER => true,
        _ => false,
    };
    if change { apply(cp, r.other) } else { cp }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stage1_covers_unicode_exactly() {
        assert_eq!(STAGE1.len() << BLOCK_SHIFT, 0x11_0000);
    }

    #[test]
    fn out_of_range_is_caseless() {
        for cp in [0x11_0000, 0x7fff_ffff, u32::MAX] {
            assert!(core::ptr::eq(record(cp), &NO_CASE));
        }
    }
}
