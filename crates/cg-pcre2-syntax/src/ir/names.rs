//! Group names: upstream's duplicate and mismatch rules while groups are
//! numbered, and the name table in `PCRE2_INFO_NAMETABLE` order.
//!
//! Upstream records named groups in a list as the parser meets them
//! (`named_groups` in `pcre2_compile.c`), then builds the sorted table
//! between its compile passes (`compile_add_name_to_table`).
//! [`NameCollector`] is that list, with the same checks in the same order;
//! [`NameCollector::finish`] builds the table. Names are code units of any
//! width, widened to `u32` (design 4.9).

use alloc::{boxed::Box, vec::Vec};
use core::cmp::Ordering;

use crate::Width;
use crate::codes;
use crate::parse::ParseError;
use crate::sort::Steps;
use vstd::prelude::*;

verus! {

/// The most named groups a pattern may have (`MAX_NAME_COUNT`).
pub const MAX_NAME_COUNT: usize = 10_000;

/// One entry of the name table: a name and one group that has it.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct NameEntry {
    /// The name, in code units widened to `u32`.
    pub name: Box<[u32]>,
    /// The group number.
    pub group: u32,
}

/// The name table, in upstream's order: sorted by name ([`name_order`]),
/// and a duplicated name's entries together in the order their groups
/// appear in the pattern.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct NameTable {
    entries: Vec<NameEntry>,
    longest: usize,
}

impl NameTable {
    /// The entries, in table order.
    pub closed spec fn spec_entries(&self) -> Seq<NameEntry> {
        self.entries@
    }

    /// The entries, in table order.
    pub fn entries(&self) -> (r: &[NameEntry])
        ensures
            r@ == self.spec_entries(),
    {
        &self.entries
    }

    /// The number of entries (`PCRE2_INFO_NAMECOUNT`).
    pub fn len(&self) -> (r: usize)
        ensures
            r == self.spec_entries().len(),
    {
        self.entries.len()
    }

    /// True if the pattern has no named groups.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// The length of the longest name, in code units.
    pub fn longest_name(&self) -> usize {
        self.longest
    }

    /// Two adjacent entries have the same name.
    pub closed spec fn adjacent_duplicate(&self) -> bool {
        exists|i: int|
            #![trigger self.entries@[i]]
            1 <= i < self.entries@.len() && self.entries@[i].name@ == self.entries@[i - 1].name@
    }

    /// True if some name belongs to more than one group: the table keeps a
    /// name's entries together, so exactly when two adjacent entries have
    /// the same name.
    // Nested `if let`s, not a let chain, which Verus does not support.
    #[allow(clippy::collapsible_if)]
    pub fn has_duplicates(&self) -> (r: bool)
        ensures
            r == self.adjacent_duplicate(),
    {
        let mut i: usize = 1;
        while i < self.entries.len()
            invariant
                1 <= i,
                forall|j: int|
                    #![trigger self.entries@[j]]
                    1 <= j < i && j < self.entries@.len() ==> self.entries@[j].name@ != self.entries@[j
                        - 1].name@,
            decreases self.entries@.len() - i,
        {
            if let (Some(a), Some(b)) = (self.entries.get(i - 1), self.entries.get(i)) {
                if *a.name == *b.name {
                    proof {
                        assert(a.name@ =~= b.name@);
                    }
                    return true;
                }
            }
            i += 1;
        }
        false
    }

    /// [`NameTable::entry_size`], as a spec.
    pub closed spec fn entry_size_spec(&self, width: Width) -> int {
        if self.entries@.len() == 0 {
            0
        } else {
            let number = match width {
                Width::W8 => 2int,
                _ => 1int,
            };
            if self.longest + number + 1 > usize::MAX {
                usize::MAX as int
            } else {
                self.longest + number + 1
            }
        }
    }

    /// The size of one entry in code units (`PCRE2_INFO_NAMEENTRYSIZE`):
    /// the group number (two bytes in the 8-bit library, one code unit
    /// otherwise), the longest name and a terminating zero. 0 without
    /// names, as upstream.
    pub fn entry_size(&self, width: Width) -> (r: usize)
        ensures
            r == self.entry_size_spec(width),
            self.spec_entries().len() == 0 ==> r == 0,
    {
        if self.entries.is_empty() {
            return 0;
        }
        let number = match width {
            Width::W8 => 2,
            Width::W16 | Width::W32 => 1,
        };
        self.longest.saturating_add(number + 1)
    }

    /// The table as the 8-bit library lays it out for
    /// `PCRE2_INFO_NAMETABLE`: entries of [`NameTable::entry_size`] bytes,
    /// each the group number (big-endian, two bytes), the name, and zeros
    /// up to the entry size. `None` if allocation fails, or if a name has
    /// a unit above 0xff (not an 8-bit pattern's).
    pub fn to_bytes(&self) -> (r: Option<Vec<u8>>)
        ensures
            r matches Some(v) ==> v@.len() == self.entry_size_spec(Width::W8) * self.len_spec(),
    {
        let size = self.entry_size(Width::W8);
        let total = size.checked_mul(self.entries.len())?;
        let mut out = Vec::new();
        out.try_reserve_exact(total).ok()?;
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                size == self.entry_size_spec(Width::W8),
                i <= self.entries@.len(),
                out@.len() == size * i,
            decreases self.entries@.len() - i,
        {
            let e = &self.entries[i];
            let number = u16::try_from(e.group).ok()?;
            out.extend_from_slice(&be_bytes(number));
            // (`for &u in e.name.iter()`.)
            let mut k: usize = 0;
            while k < e.name.len()
                invariant
                    k <= e.name@.len(),
                    out@.len() == size * i + 2 + k,
                decreases e.name@.len() - k,
            {
                out.push(u8::try_from(e.name[k]).ok()?);
                k += 1;
            }
            let used = e.name.len().checked_add(2)?;
            out.resize(out.len().checked_add(size.checked_sub(used)?)?, 0);
            proof {
                assert(size * (i + 1) == size * i + size) by (nonlinear_arith);
            }
            i += 1;
        }
        Some(out)
    }

    /// The number of entries, as a spec.
    pub closed spec fn len_spec(&self) -> int {
        self.entries@.len() as int
    }

    /// The number of leading entries whose name is below `name`
    /// (`partition_point`, which is `binary_search_by` step for step).
    /// Its rounds (PW6): at most [`halvings`] of the entries, as the range
    /// halves each round.
    fn names_below(&self, name: &[u32], Tracked(s): Tracked<&mut Steps>) -> (r: usize)
        ensures
            r <= self.entries@.len(),
            final(s).n <= old(s).n + halvings(self.entries@.len() as int),
    {
        let entries = self.entries.as_slice();
        let mut size = entries.len();
        proof {
            lemma_halvings_nonneg(size as int);
        }
        if size == 0 {
            return 0;
        }
        let mut base: usize = 0;
        while size > 1
            invariant
                0 < size,
                base + size <= entries@.len(),
                entries@.len() <= usize::MAX,
                entries@.len() == self.entries@.len(),
                s.n + halvings(size as int) <= old(s).n + halvings(entries@.len() as int),
            decreases size,
        {
            proof {
                lemma_halve(size as int);
                s.n = s.n + 1;
            }
            let half = size / 2;
            let mid = base + half;
            let Some(e) = entries.get(mid) else {
                return 0;
            };
            // Greater: the name is not below `name`.
            base = if !name_less(&e.name, name) { base } else { mid };
            size -= half;
        }
        let Some(e) = entries.get(base) else {
            return 0;
        };
        base + if name_less(&e.name, name) { 1 } else { 0 }
    }

    /// The entries for `name`: one per group that has it, in table order.
    /// Empty if no group has it.
    pub fn find(&self, name: &[u32]) -> (r: &[NameEntry])
        ensures
            r@.len() <= self.spec_entries().len(),
    {
        let tracked mut s = Steps { n: 0 };
        self.find_counted(name, Tracked(&mut s))
    }

    /// [`NameTable::find`], its rounds counted (PW6): the search's
    /// [`halvings`] of the entries, then one per entry of the run, which
    /// is within the entries.
    fn find_counted(&self, name: &[u32], Tracked(s): Tracked<&mut Steps>) -> (r: &[NameEntry])
        ensures
            r@.len() <= self.spec_entries().len(),
            final(s).n <= old(s).n + halvings(self.spec_entries().len() as int) + self.spec_entries().len(),
    {
        let start = self.names_below(name, Tracked(s));
        // The run of entries with this name (`take_while` and `count`).
        let rest = self.entries.get(start..).unwrap_or_default();
        let ghost s1 = s.n;
        let mut len: usize = 0;
        while len < rest.len() && *rest[len].name == *name
            invariant
                len <= rest@.len(),
                rest@.len() <= self.entries@.len(),
                s.n == s1 + len,
            decreases rest@.len() - len,
        {
            proof {
                s.n = s.n + 1;
            }
            len += 1;
        }
        // (`unwrap_or_default`, written out so the empty run's length is
        // known: PW6's bound on a name's groups.)
        match self.entries.get(start..start.saturating_add(len)) {
            Some(run) => run,
            None => &[],
        }
    }

    /// The group numbers that have `name`, in table order: [`NameTable::groups`]
    /// collected; `ERROR_HEAP_FAILED` at `offset` if memory runs out. Its
    /// rounds (PW6): [`NameTable::find_counted`]'s, then one per group, at
    /// most three per entry in all.
    pub(crate) fn group_numbers(
        &self,
        name: &[u32],
        offset: usize,
        Tracked(s): Tracked<&mut Steps>,
    ) -> (r: Result<Box<[u32]>, crate::parse::ParseError>)
        ensures
            crate::subset::heap_only(r),
            r matches Ok(g) ==> g@.len() <= self.spec_entries().len(),
            final(s).n <= old(s).n + 3 * self.spec_entries().len(),
    {
        let entries = self.find_counted(name, Tracked(s));
        proof {
            lemma_halvings_le(self.spec_entries().len() as int);
        }
        let mut v = Vec::new();
        if crate::room::try_reserve_exact(&mut v, entries.len()).is_err() {
            return Err(crate::parse::ParseError { code: crate::codes::ERROR_HEAP_FAILED, offset });
        }
        let ghost s1 = s.n;
        let mut k: usize = 0;
        while k < entries.len()
            invariant
                k <= entries@.len(),
                v@.len() == k,
                crate::room::spec_capacity(&v) >= entries@.len(),
                s.n == s1 + k,
            decreases entries@.len() - k,
        {
            proof {
                s.n = s.n + 1;
            }
            crate::room::push_within(&mut v, entries[k].group);
            k += 1;
        }
        match crate::room::try_boxed(v) {
            Some(b) => Ok(b),
            None => Err(crate::parse::ParseError { code: crate::codes::ERROR_HEAP_FAILED, offset }),
        }
    }
}

/// `floor(log2(n))` ([`crate::sort::lg`]).
pub(crate) open spec fn lg(n: int) -> int {
    crate::sort::lg(n)
}

/// The rounds a binary search over `size` entries takes at most (PW6):
/// `lg(size - 1) + 1`, none for one entry or none.
pub(crate) open spec fn halvings(size: int) -> int {
    if size <= 1 {
        0
    } else {
        lg(size - 1) + 1
    }
}

/// [`halvings`] is not negative.
proof fn lemma_halvings_nonneg(size: int)
    ensures
        0 <= halvings(size),
{
    if size > 1 {
        crate::sort::lemma_lg_mono(0, size - 1);
    }
}

/// A round of a binary search keeps `size - size / 2` entries: one
/// [`halvings`] fewer.
proof fn lemma_halve(size: int)
    requires
        size > 1,
    ensures
        halvings(size - size / 2) + 1 <= halvings(size),
        0 <= halvings(size - size / 2),
{
    let t = size - size / 2;
    lemma_halvings_nonneg(t);
    crate::sort::lemma_lg_mono(0, size - 1);
    if t > 1 {
        assert(t - 1 == (size - 1) / 2);
        vstd::arithmetic::logarithm::lemma_log_s(2, size - 1);
    }
}

/// `lg(1) == 0`.
proof fn lemma_lg_one()
    ensures
        lg(1) == 0,
{
    reveal(vstd::arithmetic::logarithm::log);
    assert(vstd::arithmetic::logarithm::log(2, 1) == 0);
}

/// `lg(n) <= n`.
proof fn lemma_lg_le(n: int)
    requires
        0 <= n,
    ensures
        lg(n) <= n,
    decreases n,
{
    if n >= 2 {
        vstd::arithmetic::logarithm::lemma_log_s(2, n);
        lemma_lg_le(n / 2);
    } else {
        crate::sort::lemma_lg_mono(n, 1);
        lemma_lg_one();
    }
}

/// `a * b`, opaque so that `finish_counted`'s loop sees no product.
#[verifier::opaque]
pub(crate) closed spec fn mul(a: int, b: int) -> int {
    a * b
}

/// One more of `b`.
proof fn lemma_mul_step(a: int, b: int)
    ensures
        mul(a + 1, b) == mul(a, b) + b,
{
    reveal(mul);
    assert((a + 1) * b == a * b + b) by (nonlinear_arith);
}

/// None of `b`.
proof fn lemma_mul_zero(b: int)
    ensures
        mul(0, b) == 0,
{
    reveal(mul);
}

/// [`mul`] is not negative and grows with both factors.
proof fn lemma_mul_mono(a: int, c: int, b: int, d: int)
    requires
        0 <= a <= c,
        0 <= b <= d,
    ensures
        0 <= mul(a, b) <= mul(c, d),
{
    reveal(mul);
    assert(0 <= a * b <= c * d) by (nonlinear_arith)
        requires
            0 <= a <= c,
            0 <= b <= d,
    ;
}

/// [`NameCollector::finish_counted`]'s rounds for `c` entries (PW6): one
/// per entry to part primaries from duplicates, the two heap sorts, and
/// for each primary a round, its search of the duplicates and its loop
/// over them. A primary's loop reads the pairs it takes, each of them
/// taken by no other primary, and at most one more, where it stops: all
/// the loops together read at most a pair per duplicate and one per
/// primary. With the search's `lg(c) + 1` rounds, each primary costs at
/// most `lg(c) + 3` and each duplicate one, so the bound is linear in
/// the entries, beyond the sorts.
pub(crate) open spec fn finish_bound(c: int) -> int {
    c + 2 * crate::sort::sort_bound(c) + mul(c, lg(c) + 3)
}

/// [`finish_bound`] is not negative and grows with the entries.
pub(crate) proof fn lemma_finish_bound_mono(a: int, b: int)
    requires
        0 <= a <= b,
    ensures
        0 <= finish_bound(a) <= finish_bound(b),
{
    crate::sort::lemma_sort_bound_mono(a, b);
    crate::sort::lemma_lg_mono(0, a);
    crate::sort::lemma_lg_mono(a, b);
    lemma_mul_mono(a, b, lg(a) + 3, lg(b) + 3);
}

/// What [`NameCollector::finish_counted`] has spent once it has sorted
/// (`x`), and its last loop's rounds (`w` per primary, one per
/// duplicate), are within [`finish_bound`].
proof fn lemma_finish_total(c: int, p: int, d: int, x: int)
    requires
        0 <= p,
        0 <= d,
        p + d == c,
        x <= c + crate::sort::sort_bound(p) + crate::sort::sort_bound(d),
    ensures
        0 <= halvings(d),
        x + mul(p, 2 + halvings(d)) + d <= finish_bound(c),
{
    crate::sort::lemma_sort_bound_mono(p, c);
    crate::sort::lemma_sort_bound_mono(d, c);
    lemma_halvings_le(d);
    crate::sort::lemma_lg_mono(0, d);
    crate::sort::lemma_lg_mono(d, c);
    let k = lg(c) + 3;
    lemma_mul_mono(p, p, 2 + halvings(d), k);
    reveal(mul);
    assert(mul(p, k) + d <= mul(c, k)) by (nonlinear_arith)
        requires
            0 <= p,
            0 <= d,
            p + d == c,
            k >= 1,
            mul(p, k) == p * k,
            mul(c, k) == c * k,
    ;
}

/// [`halvings`] is at most `lg(size) + 1`, and at most `size`.
pub(crate) proof fn lemma_halvings_le(size: int)
    requires
        0 <= size,
    ensures
        halvings(size) <= lg(size) + 1,
        halvings(size) <= size,
        0 <= halvings(size),
{
    lemma_halvings_nonneg(size);
    crate::sort::lemma_lg_mono(0, size);
    if size > 1 {
        crate::sort::lemma_lg_mono(size - 1, size);
        lemma_lg_le(size - 1);
    }
}

/// `a < b` in [`name_order`]: the first difference decides, by the units'
/// [`unit_key`]s, else the shorter is less.
fn name_less(a: &[u32], b: &[u32]) -> (r: bool)
    ensures
        r == (cmp_from(a@, b@, 0) < 0),
{
    let mut i: usize = 0;
    while i < a.len() && i < b.len()
        invariant
            i <= a@.len(),
            i <= b@.len(),
            cmp_from(a@, b@, 0) == cmp_from(a@, b@, i as int),
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            proof {
                lemma_unit_key_injective(a@[i as int], b@[i as int]);
            }
            return unit_key(a[i]) < unit_key(b[i]);
        }
        i += 1;
    }
    a.len() < b.len()
}

/// Different units have different keys: [`unit_key`] only moves bytes.
proof fn lemma_unit_key_injective(x: u32, y: u32)
    requires
        x != y,
    ensures
        spec_unit_key(x) != spec_unit_key(y),
{
    assert(x != y ==> ((x >> 24) | ((x >> 8) & 0xff00) | ((x << 8) & 0x00ff_0000) | (x << 24))
        != ((y >> 24) | ((y >> 8) & 0xff00) | ((y << 8) & 0x00ff_0000) | (y << 24))) by (bit_vector);
}


impl NameTable {
    /// The group numbers that have `name`, in table order.
    pub fn groups(&self, name: &[u32]) -> Groups<'_> {
        Groups { entries: self.find(name), next: 0 }
    }
}

/// The iterator [`NameTable::groups`] returns.
#[derive(Clone, Debug)]
pub struct Groups<'a> {
    /// The entries for the name.
    entries: &'a [NameEntry],
    /// The index of the next entry to yield.
    next: usize,
}

// `Groups` claims none of vstd's iterator laws: no caller inside Verus
// reads it.
#[cfg(verus_keep_ghost)]
impl<'a> vstd::std_specs::iter::IteratorSpecImpl for Groups<'a> {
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

impl<'a> Iterator for Groups<'a> {
    type Item = u32;

    fn next(&mut self) -> Option<u32> {
        if self.next < self.entries.len() {
            let group = self.entries[self.next].group;
            self.next += 1;
            Some(group)
        } else {
            None
        }
    }
}

/// The order of names in the table: upstream's `memcmp` of the names'
/// code units as they lie in memory (`compile_add_name_to_table`), a
/// prefix before the longer name. Every supported target is little-endian,
/// so a unit compares by its bytes from the lowest: in the 8-bit library
/// that is the units' order, but in the 16- and 32-bit ones `U+10400`
/// (UTF-16 `D801 DC00`, UTF-32 `00010400`) comes before `U+FB01`. A
/// `u32`'s bytes from the lowest up, read as a number, are its
/// `swap_bytes`, and a narrower unit's bytes are the same with equal zero
/// bytes after them, so one key serves every width.
///
/// (An `Iterator::cmp` of the keys: the first difference decides, else the
/// shorter is less.)
pub fn name_order(a: &[u32], b: &[u32]) -> (r: Ordering)
    ensures
        (r == Ordering::Less) == (cmp_from(a@, b@, 0) < 0),
        (r == Ordering::Greater) == (cmp_from(a@, b@, 0) > 0),
{
    let mut i: usize = 0;
    while i < a.len() && i < b.len()
        invariant
            i <= a@.len(),
            i <= b@.len(),
            cmp_from(a@, b@, 0) == cmp_from(a@, b@, i as int),
        decreases a@.len() - i,
    {
        let (x, y) = (unit_key(a[i]), unit_key(b[i]));
        if x != y {
            return if x < y {
                Ordering::Less
            } else {
                Ordering::Greater
            };
        }
        i += 1;
    }
    if a.len() < b.len() {
        Ordering::Less
    } else if a.len() > b.len() {
        Ordering::Greater
    } else {
        Ordering::Equal
    }
}

/// [`name_order`] of `a` and `b` from index `i` on: negative, zero or
/// positive for less, equal or greater.
pub open spec fn cmp_from(a: Seq<u32>, b: Seq<u32>, i: int) -> int
    decreases a.len() - i,
{
    if i < 0 || i >= a.len() || i >= b.len() {
        if a.len() < b.len() {
            -1
        } else if a.len() > b.len() {
            1
        } else {
            0
        }
    } else if spec_unit_key(a[i]) != spec_unit_key(b[i]) {
        if spec_unit_key(a[i]) < spec_unit_key(b[i]) {
            -1
        } else {
            1
        }
    } else {
        cmp_from(a, b, i + 1)
    }
}

proof fn lemma_cmp_antisym(a: Seq<u32>, b: Seq<u32>, i: int)
    ensures
        cmp_from(a, b, i) == -cmp_from(b, a, i),
    decreases a.len() - i,
{
    if 0 <= i < a.len() && i < b.len() && spec_unit_key(a[i]) == spec_unit_key(b[i]) {
        lemma_cmp_antisym(a, b, i + 1);
    }
}

proof fn lemma_cmp_trans(a: Seq<u32>, b: Seq<u32>, c: Seq<u32>, i: int)
    requires
        cmp_from(a, b, i) <= 0,
        cmp_from(b, c, i) <= 0,
    ensures
        cmp_from(a, c, i) <= 0,
    decreases a.len() - i,
{
    if 0 <= i < a.len() && i < b.len() && i < c.len() && spec_unit_key(a[i]) == spec_unit_key(b[i])
        && spec_unit_key(b[i]) == spec_unit_key(c[i]) {
        lemma_cmp_trans(a, b, c, i + 1);
    }
}

/// [`unit_key`].
pub open spec fn spec_unit_key(u: u32) -> u32 {
    (u >> 24) | ((u >> 8) & 0xff00) | ((u << 8) & 0x00ff_0000) | (u << 24)
}

/// A unit's key in [`name_order`]: its bytes from the lowest up, read as
/// a number (`u32::swap_bytes`, spelled out in shifts and masks).
fn unit_key(u: u32) -> (r: u32)
    ensures
        r == spec_unit_key(u),
{
    (u >> 24) | ((u >> 8) & 0xff00) | ((u << 8) & 0x00ff_0000) | (u << 24)
}

/// `u16::to_be_bytes`, spelled out: the high byte, then the low.
#[allow(clippy::cast_possible_truncation)]
fn be_bytes(x: u16) -> (r: [u8; 2])
    ensures
        r[0] == (x >> 8u16) as u8,
        r[1] == x as u8,
{
    [(x >> 8) as u8, x as u8]
}

/// One named group as the parser met it (upstream's `named_group`).
#[derive(Debug)]
struct Collected {
    /// The name; empty for a duplicate entry, whose name is its
    /// primary's.
    name: Box<[u32]>,
    /// Index of the first entry with this name (itself for a primary).
    primary: usize,
    /// The group number.
    group: u32,
    /// For a primary: another group has the name too.
    duplicated: bool,
}

impl Collected {
    fn is_primary(&self, index: usize) -> (r: bool)
        ensures
            r == (self.primary == index),
    {
        self.primary == index
    }
}

/// Sorts `primaries` by their entries' names in `list`, in
/// [`name_order`] (`sort_unstable_by`'s result: names are unique among
/// primaries, so none tie). Its rounds: the heap sort's (PW8's
/// [`crate::sort::sort_bound`]).
fn sort_primaries(list: &[Collected], primaries: &mut [usize], Tracked(s): Tracked<&mut Steps>)
    ensures
        final(primaries)@.len() == old(primaries)@.len(),
        final(primaries)@.to_multiset() == old(primaries)@.to_multiset(),
        crate::sort::sorted_by(&ByName { list }, final(primaries)@),
        final(s).n <= old(s).n + crate::sort::sort_bound(old(primaries)@.len() as int),
{
    crate::sort::heap_sort_counted(&ByName { list }, primaries, Tracked(s));
}

/// The name of entry `i` of `list`; empty past its end.
spec fn name_at(list: Seq<Collected>, i: usize) -> Seq<u32> {
    if i < list.len() {
        list[i as int].name@
    } else {
        Seq::empty()
    }
}

/// [`name_at`].
fn name_of(list: &[Collected], i: usize) -> (r: &[u32])
    ensures
        r@ == name_at(list@, i),
{
    match list.get(i) {
        Some(e) => &e.name,
        None => &[],
    }
}

/// Entry indexes of `list`, in the [`name_order`] of their names, compared
/// by [`name_less`], the comparator [`NameTable::find`] searches with.
struct ByName<'a> {
    list: &'a [Collected],
}

impl crate::sort::Order<usize> for ByName<'_> {
    closed spec fn le(&self, a: usize, b: usize) -> bool {
        cmp_from(name_at(self.list@, a), name_at(self.list@, b), 0) <= 0
    }

    proof fn lemma_total(&self, a: usize, b: usize) {
        lemma_cmp_antisym(name_at(self.list@, a), name_at(self.list@, b), 0);
    }

    proof fn lemma_trans(&self, a: usize, b: usize, c: usize) {
        lemma_cmp_trans(name_at(self.list@, a), name_at(self.list@, b), name_at(self.list@, c), 0);
    }

    fn lt(&self, a: &usize, b: &usize) -> bool {
        proof {
            lemma_cmp_antisym(name_at(self.list@, *a), name_at(self.list@, *b), 0);
        }
        name_less(name_of(self.list, *a), name_of(self.list, *b))
    }
}

/// Sorts `v` (`sort_unstable`; pairs tie only when equal, so the heap sort
/// gives the same order). Its rounds: the heap sort's.
pub(crate) fn sort_pairs(v: &mut [(usize, usize)], Tracked(s): Tracked<&mut Steps>)
    ensures
        final(v)@.len() == old(v)@.len(),
        final(v)@.to_multiset() == old(v)@.to_multiset(),
        crate::sort::sorted_by(&crate::sort::PairOrder, final(v)@),
        final(s).n <= old(s).n + crate::sort::sort_bound(old(v)@.len() as int),
{
    crate::sort::heap_sort_counted(&crate::sort::PairOrder, v, Tracked(s));
}

/// The number of leading pairs of `dups` whose first is below `p`
/// (`partition_point`, which is `binary_search_by` step for step). Its
/// rounds (PW6): at most [`halvings`] of the pairs.
fn dups_below(dups: &[(usize, usize)], p: usize, Tracked(s): Tracked<&mut Steps>) -> (r: usize)
    ensures
        r <= dups@.len(),
        final(s).n <= old(s).n + halvings(dups@.len() as int),
{
    let mut size = dups.len();
    proof {
        lemma_halvings_nonneg(size as int);
    }
    if size == 0 {
        return 0;
    }
    let mut base: usize = 0;
    while size > 1
        invariant
            0 < size,
            base + size <= dups@.len(),
            dups@.len() <= usize::MAX,
            s.n + halvings(size as int) <= old(s).n + halvings(dups@.len() as int),
        decreases size,
    {
        proof {
            lemma_halve(size as int);
            s.n = s.n + 1;
        }
        let half = size / 2;
        let mid = base + half;
        let Some(&(q, _)) = dups.get(mid) else {
            return 0;
        };
        // Greater: not below `p`.
        base = if q >= p { base } else { mid };
        size -= half;
    }
    let Some(&(q, _)) = dups.get(base) else {
        return 0;
    };
    base + if q < p { 1 } else { 0 }
}

/// The list of named groups, built in pattern order while groups are
/// numbered.
#[derive(Debug, Default)]
pub(crate) struct NameCollector {
    list: Vec<Collected>,
    longest: usize,
}

impl NameCollector {
    /// No names (`NameCollector::default()`).
    pub(crate) fn new() -> (r: NameCollector)
        ensures
            r.count() == 0,
    {
        NameCollector { list: Vec::new(), longest: 0 }
    }

    /// The number of entries recorded.
    pub(crate) closed spec fn count(&self) -> int {
        self.list@.len() as int
    }

    /// Some recorded name belongs to more than one group.
    pub(crate) closed spec fn any_duplicated(&self) -> bool {
        exists|i: int| 0 <= i < self.list@.len() && #[trigger] self.list@[i].duplicated
    }

    /// Records that group `group` is named `name`, as upstream does after
    /// reading `(?<name>`: `ERROR_TOO_MANY_NAMED_SUBPATTERNS` past
    /// [`MAX_NAME_COUNT`] entries; the same name on the same group again
    /// (in another `(?|` branch) is ignored; the same name on another group
    /// is `ERROR_DUPLICATE_SUBPATTERN_NAME` unless `dupnames`; a different
    /// name on a group number met earlier is
    /// `ERROR_SUBPATTERN_NAMES_MISMATCH`. Errors are at `offset`.
    ///
    /// Lowering calls [`NameCollector::add_counted`]; this wrapper, with a
    /// meter of its own, serves the tests.
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn add(
        &mut self,
        name: &[u32],
        group: u32,
        dupnames: bool,
        offset: usize,
    ) -> (r: Result<(), ParseError>)
        ensures
            final(self).count() <= old(self).count() + 1,
            old(self).count() >= MAX_NAME_COUNT ==> r == Err::<(), ParseError>(
                ParseError { code: codes::ERROR_TOO_MANY_NAMED_SUBPATTERNS, offset },
            ) && final(self).count() == old(self).count(),
            r is Err ==> final(self).count() == old(self).count(),
            r matches Err(e) ==> e.offset == offset && (e.code
                == codes::ERROR_TOO_MANY_NAMED_SUBPATTERNS || e.code
                == codes::ERROR_SUBPATTERN_NAMES_MISMATCH || e.code
                == codes::ERROR_DUPLICATE_SUBPATTERN_NAME || e.code == codes::ERROR_HEAP_FAILED),
    {
        let tracked mut s = Steps { n: 0 };
        self.add_counted(name, group, dupnames, offset, Tracked(&mut s))
    }

    /// [`NameCollector::add`], its rounds counted (PW6): upstream's scan
    /// of the entries up to the first with this name, then of that name's
    /// entries, at most the entries and one more in all. A name compare
    /// (`*e.name == *name`) counts as one step: names are at most
    /// `MAX_NAME_SIZE` (128) units, which the parser enforces
    /// (`crate::parse::MAX_NAME_SIZE`; not proved of the AST here).
    pub(crate) fn add_counted(
        &mut self,
        name: &[u32],
        group: u32,
        dupnames: bool,
        offset: usize,
        Tracked(s): Tracked<&mut Steps>,
    ) -> (r: Result<(), ParseError>)
        ensures
            final(s).n <= old(s).n + old(self).count() + 1,
            final(self).count() <= old(self).count() + 1,
            old(self).count() >= MAX_NAME_COUNT ==> r == Err::<(), ParseError>(
                ParseError { code: codes::ERROR_TOO_MANY_NAMED_SUBPATTERNS, offset },
            ) && final(self).count() == old(self).count(),
            r is Err ==> final(self).count() == old(self).count(),
            r matches Err(e) ==> e.offset == offset && (e.code
                == codes::ERROR_TOO_MANY_NAMED_SUBPATTERNS || e.code
                == codes::ERROR_SUBPATTERN_NAMES_MISMATCH || e.code
                == codes::ERROR_DUPLICATE_SUBPATTERN_NAME || e.code == codes::ERROR_HEAP_FAILED),
    {
        let error = |code: i32| -> (e: ParseError)
            ensures
                e.code == code && e.offset == offset,
            { ParseError { code, offset } };
        if self.list.len() >= MAX_NAME_COUNT {
            return Err(error(codes::ERROR_TOO_MANY_NAMED_SUBPATTERNS));
        }
        self.longest = self.longest.max(name.len());

        // Upstream's scan: entries before the first one with this name are
        // checked for a clashing number; the scan stops at that entry.
        let mut found: Option<usize> = None;
        let mut i: usize = 0;
        while i < self.list.len()
            invariant_except_break
                found is None,
            invariant
                i <= self.list@.len(),
                found matches Some(p) ==> p < self.list@.len() && p == i,
                self.list@ == old(self).list@,
                old(self).list@.len() < MAX_NAME_COUNT,
                forall|c: i32| error.requires((c,)),
                forall|c: i32, e: ParseError| error.ensures((c,), e) ==> e.code == c && e.offset == offset,
                s.n <= old(s).n + i + if found is Some { 1int } else { 0int },
            decreases self.list@.len() - i,
        {
            proof {
                s.n = s.n + 1;
            }
            let e = &self.list[i];
            if e.is_primary(i) && *e.name == *name {
                found = Some(i);
                break;
            }
            if e.group == group {
                return Err(error(codes::ERROR_SUBPATTERN_NAMES_MISMATCH));
            }
            i += 1;
        }
        let primary = match found {
            None => self.list.len(),
            Some(p) => {
                if self.list.get(p).is_some_and(|e: &Collected| e.group == group) {
                    return Ok(());
                }
                if !dupnames {
                    return Err(error(codes::ERROR_DUPLICATE_SUBPATTERN_NAME));
                }
                if let Some(e) = self.list.get_mut(p) {
                    e.duplicated = true;
                }
                // The same name may already be on this group number too.
                let mut k = p;
                while k < self.list.len()
                    invariant
                        self.list@.len() == old(self).list@.len(),
                        old(self).list@.len() < MAX_NAME_COUNT,
                        p <= k,
                        p < self.list@.len(),
                        s.n <= old(s).n + k + 1,
                        k <= self.list@.len(),
                    decreases self.list@.len() - k,
                {
                    proof {
                        s.n = s.n + 1;
                    }
                    let e = &self.list[k];
                    if e.primary == p && e.group == group {
                        return Ok(());
                    }
                    k += 1;
                }
                p
            }
        };
        let name: Box<[u32]> = if found.is_none() {
            let Some(b) = crate::room::try_boxed_copy(name) else {
                return Err(error(codes::ERROR_HEAP_FAILED));
            };
            b
        } else {
            Box::default()
        };
        let entry = Collected {
            name,
            primary,
            group,
            duplicated: false,
        };
        if crate::room::reserve_one(&mut self.list).is_err() {
            return Err(error(codes::ERROR_HEAP_FAILED));
        }
        crate::room::push_within(&mut self.list, entry);
        Ok(())
    }

    /// True if some name belongs to more than one group. Its rounds
    /// counted (PW6): at most one per entry.
    pub(crate) fn has_duplicates_counted(&self, Tracked(s): Tracked<&mut Steps>) -> (r: bool)
        ensures
            r == self.any_duplicated(),
            final(s).n <= old(s).n + self.count(),
    {
        let mut i: usize = 0;
        while i < self.list.len()
            invariant
                i <= self.list@.len(),
                forall|j: int| 0 <= j < i ==> !#[trigger] self.list@[j].duplicated,
                s.n == old(s).n + i,
            decreases self.list@.len() - i,
        {
            proof {
                s.n = s.n + 1;
            }
            if self.list[i].duplicated {
                return true;
            }
            i += 1;
        }
        false
    }
}

/// A permutation of a sequence without duplicates has none.
proof fn lemma_permuted_distinct(a: Seq<usize>, b: Seq<usize>)
    requires
        a.no_duplicates(),
        a.to_multiset() == b.to_multiset(),
    ensures
        b.no_duplicates(),
{
    a.lemma_multiset_has_no_duplicates();
    b.lemma_multiset_has_no_duplicates_conv();
}

/// Every pair in `used` is a pair of `dups` (an index of it) whose entry
/// in `list` is a duplicate of a primary in `done`.
spec fn owned(list: Seq<Collected>, dups: Seq<(usize, usize)>, done: Seq<usize>, used: Set<int>) -> bool {
    forall|j: int|
        #[trigger] used.contains(j) ==> 0 <= j < dups.len() && dups[j].1 < list.len() && done.contains(
            list[dups[j].1 as int].primary,
        )
}

/// [`NameCollector::finish_counted`]'s round `n` (primary `ps[n - 1]`):
/// the pairs used so far are still of the primaries done, and none is of
/// this round's primary, which no earlier round had.
proof fn lemma_owned_next(list: Seq<Collected>, dups: Seq<(usize, usize)>, ps: Seq<usize>, n: int, used: Set<int>)
    requires
        1 <= n <= ps.len(),
        ps.no_duplicates(),
        owned(list, dups, ps.subrange(0, n - 1), used),
    ensures
        owned(list, dups, ps.subrange(0, n), used),
        forall|j: int| #[trigger] used.contains(j) ==> list[dups[j].1 as int].primary != ps[n - 1],
{
    assert forall|j: int| #[trigger] used.contains(j) implies ps.subrange(0, n).contains(list[dups[j].1 as int].primary)
        && list[dups[j].1 as int].primary != ps[n - 1] by {
        let q = list[dups[j].1 as int].primary;
        let i = choose|i: int| 0 <= i < n - 1 && #[trigger] ps.subrange(0, n - 1)[i] == q;
        assert(ps.subrange(0, n)[i] == q);
        assert(ps[i] == q);
    }
}

/// A pair of this round's primary `p` that `used` lacks joins it.
proof fn lemma_owned_insert(
    list: Seq<Collected>,
    dups: Seq<(usize, usize)>,
    done: Seq<usize>,
    used: Set<int>,
    p: usize,
    x: int,
)
    requires
        owned(list, dups, done, used),
        done.contains(p),
        0 <= x < dups.len(),
        dups[x].1 < list.len(),
        list[dups[x].1 as int].primary == p,
        forall|j: int| #[trigger] used.contains(j) && list[dups[j].1 as int].primary == p ==> j < x,
    ensures
        !used.contains(x),
        used.insert(x).len() == used.len() + 1,
        owned(list, dups, done, used.insert(x)),
        forall|j: int| #[trigger] used.insert(x).contains(j) && list[dups[j].1 as int].primary == p ==> j < x + 1,
{
}

/// The pairs used are at most the pairs.
proof fn lemma_owned_len(list: Seq<Collected>, dups: Seq<(usize, usize)>, done: Seq<usize>, used: Set<int>)
    requires
        owned(list, dups, done, used),
    ensures
        used.len() <= dups.len(),
{
    vstd::set_lib::lemma_int_range(0, dups.len() as int);
    assert(used.subset_of(vstd::set_lib::set_int_range(0, dups.len() as int)));
    vstd::set_lib::lemma_len_subset(used, vstd::set_lib::set_int_range(0, dups.len() as int));
}

impl NameCollector {
    /// Builds the table: names sorted, each followed by its duplicates in
    /// pattern order (`compile_add_name_to_table`).
    ///
    /// Lowering calls [`NameCollector::finish_counted`]; this wrapper, with
    /// a meter of its own, serves the tests.
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn finish(self) -> (r: Result<NameTable, ParseError>)
        ensures
            self.count() == 0 ==> (r matches Ok(t) && t.spec_entries().len() == 0),
            r matches Ok(t) ==> t.spec_entries().len() <= self.count(),
    {
        let tracked mut s = Steps { n: 0 };
        self.finish_counted(Tracked(&mut s))
    }

    /// [`NameCollector::finish`], its rounds counted (PW6): at most
    /// [`finish_bound`] of the entries. A name's copy into the table
    /// counts with the round that makes it (names are at most
    /// `MAX_NAME_SIZE` units, as for [`NameCollector::add_counted`]).
    /// The table has at most an entry per name recorded: a primary's in
    /// its round, and a duplicate's only in its primary's round, which no
    /// other round shares (primaries are distinct entries).
    pub(crate) fn finish_counted(self, Tracked(s): Tracked<&mut Steps>) -> (r: Result<NameTable, ParseError>)
        ensures
            self.count() == 0 ==> (r matches Ok(t) && t.spec_entries().len() == 0),
            r matches Ok(t) ==> t.spec_entries().len() <= self.count(),
            final(s).n <= old(s).n + finish_bound(self.count()),
    {
        let ghost count = self.count();
        let ghost cap: int = old(s).n + finish_bound(count);
        proof {
            lemma_finish_bound_mono(0, count);
        }
        if self.list.is_empty() {
            return Ok(NameTable { entries: Vec::new(), longest: self.longest });
        }
        let heap = ParseError {
            code: codes::ERROR_HEAP_FAILED,
            offset: 0,
        };
        let mut primaries: Vec<usize> = Vec::new();
        if crate::room::try_reserve(&mut primaries, self.list.len()).is_err() {
            return Err(heap);
        }
        // Duplicate entries as (primary, index), grouped by primary.
        let mut dups: Vec<(usize, usize)> = Vec::new();
        if crate::room::try_reserve(&mut dups, self.list.len()).is_err() {
            return Err(heap);
        }
        let mut i: usize = 0;
        while i < self.list.len()
            invariant
                i <= self.list@.len(),
                primaries@.len() + dups@.len() == i,
                crate::room::spec_capacity(&primaries) >= self.list@.len(),
                crate::room::spec_capacity(&dups) >= self.list@.len(),
                s.n == old(s).n + i,
                forall|j: int| 0 <= j < primaries@.len() ==> #[trigger] primaries@[j] < i,
                primaries@.no_duplicates(),
            decreases self.list@.len() - i,
        {
            proof {
                s.n = s.n + 1;
            }
            let e = &self.list[i];
            if e.is_primary(i) {
                crate::room::push_within(&mut primaries, i);
            } else {
                crate::room::push_within(&mut dups, (e.primary, i));
            }
            i += 1;
        }
        let ghost unsorted = primaries@;
        sort_primaries(&self.list, &mut primaries, Tracked(s));
        sort_pairs(&mut dups, Tracked(s));
        proof {
            lemma_permuted_distinct(unsorted, primaries@);
        }
        // Each round of the loop below: itself, `dups_below`'s search and
        // the pair where the duplicates' loop stops (`w`). Every other
        // pair that loop reads joins `used`, so it counts once in all.
        let ghost big_p: int = primaries@.len() as int;
        let ghost big_d: int = dups@.len() as int;
        let ghost w: int = 2 + halvings(big_d);
        let ghost s1: int = s.n as int;
        proof {
            lemma_finish_total(count, big_p, big_d, s1 - old(s).n);
            lemma_mul_zero(w);
            lemma_mul_mono(0, big_p, w, w);
        }

        // Room for every name; the proof does not count the entries the
        // loops below make, so each push still follows `reserve_one`.
        let mut entries = Vec::new();
        entries.try_reserve(self.list.len()).map_err(|_| heap)?;
        // The table's entries: a primary's at most once per round, and a
        // duplicate's for each pair in `used`, which holds only pairs of
        // the primaries done so far (`owned`), each at most once.
        let ghost mut used: Set<int> = Set::empty();
        let ghost mut pushed: int = 0;
        let mut n: usize = 0;
        while n < primaries.len()
            invariant
                n <= primaries@.len(),
                primaries@.len() == big_p,
                dups@.len() == big_d,
                big_p + big_d == self.count(),
                primaries@.no_duplicates(),
                w == 2 + halvings(big_d),
                w >= 2,
                0 <= big_d,
                s.n <= s1 + mul(n as int, w) + used.len(),
                s1 + mul(big_p, w) + big_d <= cap,
                cap == old(s).n + finish_bound(self.count()),
                entries@.len() == pushed + used.len(),
                0 <= pushed <= n,
                owned(self.list@, dups@, primaries@.subrange(0, n as int), used),
            decreases primaries@.len() - n,
        {
            proof {
                s.n = s.n + 1;
            }
            let p = primaries[n];
            n += 1;
            proof {
                lemma_mul_step(n - 1, w);
                lemma_mul_mono(n as int, big_p, w, w);
                lemma_owned_next(self.list@, dups@, primaries@, n as int, used);
                lemma_owned_len(self.list@, dups@, primaries@.subrange(0, n as int), used);
            }
            let Some(primary) = self.list.get(p) else {
                continue;
            };
            if crate::room::reserve_one(&mut entries).is_err() {
                return Err(heap);
            }
            let Some(name) = crate::room::try_boxed_copy(&primary.name) else {
                return Err(heap);
            };
            crate::room::push_within(&mut entries, NameEntry {
                name,
                group: primary.group,
            });
            proof {
                pushed = pushed + 1;
            }
            let start = dups_below(&dups, p, Tracked(s));
            let ghost top: int = s1 + mul(n - 1, w) + 1 + halvings(big_d);
            let mut k = start;
            while k < dups.len()
                invariant_except_break
                    s.n <= top + used.len(),
                invariant
                    start <= k <= dups@.len(),
                    dups@.len() == big_d,
                    s.n <= top + 1 + used.len(),
                    used.len() <= big_d,
                    top + 1 == s1 + mul(n as int, w),
                    top + 1 + big_d <= cap,
                    cap == old(s).n + finish_bound(self.count()),
                    entries@.len() == pushed + used.len(),
                    owned(self.list@, dups@, primaries@.subrange(0, n as int), used),
                    1 <= n <= primaries@.len(),
                    p == primaries@[n - 1],
                    forall|j: int|
                        #[trigger] used.contains(j) && self.list@[dups@[j].1 as int].primary == p ==> j < k,
                decreases dups@.len() - k,
            {
                proof {
                    s.n = s.n + 1;
                }
                let d = dups[k].1;
                k += 1;
                let Some(dup) = self.list.get(d).filter(
                    |e: &&Collected| -> (b: bool)
                        ensures
                            b == (e.primary == p),
                        { e.primary == p },
                ) else {
                    break;
                };
                if crate::room::reserve_one(&mut entries).is_err() {
                    return Err(heap);
                }
                let Some(name) = crate::room::try_boxed_copy(&primary.name) else {
                    return Err(heap);
                };
                crate::room::push_within(&mut entries, NameEntry {
                    name,
                    group: dup.group,
                });
                proof {
                    assert(primaries@.subrange(0, n as int)[n - 1] == p);
                    lemma_owned_insert(self.list@, dups@, primaries@.subrange(0, n as int), used, p, k - 1);
                    used = used.insert(k - 1);
                    lemma_owned_len(self.list@, dups@, primaries@.subrange(0, n as int), used);
                }
            }
        }
        proof {
            lemma_owned_len(self.list@, dups@, primaries@.subrange(0, n as int), used);
        }
        Ok(NameTable {
            entries,
            longest: self.longest,
        })
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn wide(name: &[u8]) -> Vec<u32> {
        name.iter().map(|&b| u32::from(b)).collect()
    }

    fn table(names: &[(&[u8], u32)], dupnames: bool) -> Result<NameTable, ParseError> {
        let mut c = NameCollector::default();
        for &(name, group) in names {
            c.add(&wide(name), group, dupnames, 0)?;
        }
        c.finish()
    }

    fn order(t: &NameTable) -> Vec<(Vec<u8>, u32)> {
        t.entries()
            .iter()
            .map(|e| {
                let name = e.name.iter().map(|&u| u8::try_from(u).unwrap()).collect();
                (name, e.group)
            })
            .collect()
    }

    fn names(list: &[(&[u8], u32)]) -> Vec<(Vec<u8>, u32)> {
        list.iter().map(|&(n, g)| (n.to_vec(), g)).collect()
    }

    #[test]
    fn wide_units_sort_and_find_by_their_bytes() {
        // Key order (the units' bytes from the lowest) differs from numeric
        // order here: 0x100 < 0x10400 < 0xFB01 < 0xFF.
        let list = [(0xFFu32, 1u32), (0x100, 2), (0xFB01, 3), (0x10400, 4)];
        let mut c = NameCollector::default();
        for (unit, group) in list {
            c.add(&[unit], group, false, 0).unwrap();
        }
        let t = c.finish().unwrap();
        let order: Vec<Vec<u32>> = t.entries().iter().map(|e| e.name.to_vec()).collect();
        assert_eq!(order, [[0x100], [0x10400], [0xFB01], [0xFF]]);
        assert!(
            order
                .windows(2)
                .all(|w| name_order(&w[0], &w[1]) == Ordering::Less)
        );
        for (unit, group) in list {
            assert_eq!(t.groups(&[unit]).collect::<Vec<_>>(), [group]);
        }
        assert!(t.find(&[0x101]).is_empty());
    }

    #[test]
    fn sorted_with_prefix_first() {
        let t = table(&[(b"b", 1), (b"ab", 2), (b"a", 3), (b"B", 4)], false).unwrap();
        assert_eq!(
            order(&t),
            names(&[(b"B", 4), (b"a", 3), (b"ab", 2), (b"b", 1)])
        );
        assert_eq!(t.entry_size(Width::W8), 5);
        assert_eq!(t.entry_size(Width::W16), 4);
    }

    #[test]
    fn duplicates_follow_in_pattern_order() {
        let t = table(&[(b"x", 3), (b"a", 1), (b"x", 2), (b"x", 5)], true).unwrap();
        assert_eq!(
            order(&t),
            names(&[(b"a", 1), (b"x", 3), (b"x", 2), (b"x", 5)])
        );
        assert_eq!(t.groups(&wide(b"x")).collect::<Vec<_>>(), [3, 2, 5]);
        assert!(t.find(&wide(b"y")).is_empty());
        assert!(t.has_duplicates());
    }

    /// Two names, each with duplicates (#1512): no name loses its
    /// duplicates. A duplicates loop that starts before the name's run (not
    /// at `dups_below`'s answer) meets another name's pair first, which
    /// the `filter` refuses, so the loop stops and `a` loses group 4.
    #[test]
    fn two_duplicated_names_keep_their_own_groups() {
        let t = table(
            &[(b"b", 1), (b"a", 2), (b"b", 3), (b"a", 4), (b"b", 5)],
            true,
        )
        .unwrap();
        assert_eq!(
            order(&t),
            names(&[(b"a", 2), (b"a", 4), (b"b", 1), (b"b", 3), (b"b", 5)])
        );
        assert_eq!(t.groups(&wide(b"a")).collect::<Vec<_>>(), [2, 4]);
        assert_eq!(t.groups(&wide(b"b")).collect::<Vec<_>>(), [1, 3, 5]);
    }

    #[test]
    fn same_name_same_group_is_ignored() {
        let t = table(&[(b"a", 1), (b"a", 1)], false).unwrap();
        assert_eq!(order(&t), names(&[(b"a", 1)]));
        let t = table(&[(b"a", 1), (b"a", 2), (b"a", 2)], true).unwrap();
        assert_eq!(order(&t), names(&[(b"a", 1), (b"a", 2)]));
    }

    #[test]
    fn errors() {
        let code = |r: Result<NameTable, ParseError>| r.unwrap_err().code;
        assert_eq!(
            code(table(&[(b"a", 1), (b"a", 2)], false)),
            codes::ERROR_DUPLICATE_SUBPATTERN_NAME
        );
        assert_eq!(
            code(table(&[(b"a", 1), (b"b", 1)], true)),
            codes::ERROR_SUBPATTERN_NAMES_MISMATCH
        );
        // A duplicate entry's number clashes too.
        assert_eq!(
            code(table(&[(b"a", 1), (b"a", 2), (b"b", 2)], true)),
            codes::ERROR_SUBPATTERN_NAMES_MISMATCH
        );
    }

    #[test]
    fn distinct_names_have_no_duplicates() {
        let t = table(&[(b"b", 1), (b"ab", 2), (b"a", 3)], true).unwrap();
        assert!(
            !t.has_duplicates(),
            "has_duplicates: got = true, wanted = false"
        );
        assert!(!table(&[], false).unwrap().has_duplicates());
    }

    #[test]
    fn too_many_names_wins_at_the_limit() {
        let mut c = NameCollector::default();
        for g in 0..MAX_NAME_COUNT {
            let name = [u32::try_from(g).unwrap()];
            c.add(&name, u32::try_from(g).unwrap() + 1, false, 0)
                .unwrap();
        }
        // The next name is a duplicate of the first, on another group: at
        // the limit it is still too many names, as upstream reports.
        let err = c.add(&[0], 20_000, false, 7).unwrap_err();
        assert_eq!(
            err.code,
            codes::ERROR_TOO_MANY_NAMED_SUBPATTERNS,
            "code: got = {}, wanted = {}",
            err.code,
            codes::ERROR_TOO_MANY_NAMED_SUBPATTERNS
        );
        assert_eq!(err.offset, 7, "offset: got = {}, wanted = 7", err.offset);
        assert_eq!(
            c.list.len(),
            MAX_NAME_COUNT,
            "count: got = {}, wanted = {MAX_NAME_COUNT}",
            c.list.len()
        );
    }

    #[test]
    fn empty_table() {
        let t = table(&[], false).unwrap();
        assert_eq!(t.entry_size(Width::W8), 0);
        assert_eq!(t.to_bytes().unwrap(), b"");
    }
}
