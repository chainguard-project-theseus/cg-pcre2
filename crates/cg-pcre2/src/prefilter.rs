//! cg-pcre2's own literal prefilters for the VM's start-position loop
//! (design 4.3 "Driver", design 9 item 1, #187).
//!
//! A [`Prefilter`] is built from the literal facts of the analysis
//! ([`Literals`], #186): the literals one of which every match starts with
//! (a single one is found with `memchr::memmem`; a few that share a
//! prefix of at least [`COMMON_MIN`] units by finding that prefix with
//! `memchr::memmem` and comparing the rest; more than [`COMPARE_MAX`] whose
//! first two units each fold to at most four values with a verified scan
//! for that pair of units ([`Pair`]); any other set with `aho-corasick`'s
//! packed Teddy searcher, or its automaton where Teddy is unavailable, both
//! leftmost-first), the literal every match contains
//! within a range of distances from its start (`memchr::memmem`), and the
//! units every match is preceded by, with the prefix when there is only
//! one (`memchr::memmem`, from that many units back). For a
//! position, [`Prefilter::candidate`] gives the first position at or after
//! it where a match can start, or `None` when no match can start there or
//! later.
//!
//! The facts over-approximate the pattern at the code-unit level, so a
//! position the prefilter skips is one where every attempt fails. Skipping
//! attempts is still observable through callouts, verbs, partial matching
//! and the limits (architecture 3.3), so the code object builds a
//! prefilter only for a pattern without callout points, verbs or
//! recursion and subroutine calls (#383: a call that loops at one position
//! is upstream's `PCRE2_ERROR_RECURSELOOP` in an attempt it makes), and the
//! driver uses it only when matching neither partially nor anchored,
//! without `PCRE2_FIRSTLINE`, and with no limit lowered below the build's
//! default. The facts are empty when start-of-match optimization is off.
//! Under the default limits, a limit error at a skipped position becomes
//! a no-match (ABI-004).
//!
//! The facts are UTF-8 for a UTF pattern, so the prefilter is for the
//! 8-bit library; the wider widths run without one (design 4.9 rule 4).
//!
//! The facts count a UTF-mode `.` or `\N` as one to four code units,
//! which holds on a valid subject. A subject passed with
//! `PCRE2_NO_UTF_CHECK` may be invalid, and there the VM's dot takes its
//! first unit and every continuation unit after it, so it has no upper
//! length (design 6 rule 6, #361). There, in a pattern with such a dot,
//! the required literal's greatest distance is used only when it equals
//! the least: then no item of variable length comes before the literal,
//! a dot included, so the distance is the same on any subject
//! (`Required::max_unchecked`). Properties and classes decode one
//! character of at most four units, and literals compare units, so the
//! other facts hold as they are, and a pattern without a dot keeps its
//! greatest distance (#1255).

#[cfg(any(test, feature = "test-util"))]
use std::cell::Cell;

use aho_corasick::{AhoCorasick, MatchKind, packed};
use memchr::memmem::Finder;

use crate::analysis::literals::{Literal, Literals};
use crate::driver::{PatternFacts, suffix};
use crate::vm::exec::slices_equal;

use vstd::prelude::*;

verus! {

// The searchers (memchr's `memmem` and aho-corasick's), opaque
// (verus/theorems/PF1.md, S-s3b-1).
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExFinder<'n>(Finder<'n>);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExPackedSearcher(packed::Searcher);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExAhoCorasick(AhoCorasick);

/// The searchers for one code object, built once (`engine::Program`).
#[derive(Debug)]
pub struct Prefilter {
    prefixes: Option<Prefixes>,
    /// Every prefix searched for is at least two units ([`Prefilter::long_prefixes`]).
    long: bool,
    /// The prefixes when there are at most [`COMPARE_MAX`]: a search
    /// often starts where one already is (after upstream's scans), which
    /// comparing finds sooner than a searcher.
    compare: Vec<Literal>,
    required: Option<RequiredFinder>,
    behind: Option<BehindFinder>,
}

/// The most prefixes compared at the search's start before searching.
const COMPARE_MAX: usize = 8;

/// The shortest common prefix found in place of a set of prefixes.
/// `memchr::memmem` skips most of a haystack on the needle's rarest
/// units, and three or more units seldom occur without going on to one of
/// the prefixes; a shorter one (`in`, of `int ` and `inline`) can occur
/// often enough that Teddy is faster.
const COMMON_MIN: usize = 3;

/// The searcher for the prefixes.
#[derive(Debug)]
enum Prefixes {
    One(Finder<'static>),
    /// The searcher for a set's common prefix, and the set (at most
    /// [`COMPARE_MAX`] prefixes) to compare where it is found.
    Common(Finder<'static>, Vec<Literal>),
    /// The pair scan for a set whose first and second units each fold to
    /// at most four entries ([`Pair`]).
    Pair(Pair),
    Packed(packed::Searcher),
    Automaton(AhoCorasick),
}

/// The searcher for the required literal and its distances from the
/// match start, in code units.
#[derive(Debug)]
struct RequiredFinder {
    finder: Finder<'static>,
    min: usize,
    max: Option<usize>,
    /// The greatest distance on an unchecked subject
    /// (`Required::max_unchecked`).
    max_unchecked: Option<usize>,
}

/// The searcher for the units every match is preceded by
/// ([`Literals::behind`]), followed by the match's prefix when there is
/// only one, and how many of its units come before the match start.
#[derive(Debug)]
struct BehindFinder {
    finder: Finder<'static>,
    back: usize,
}

/// What one search remembers between attempts: where the prefix and the
/// required literal were last found. A search's positions only grow, so a
/// position found at or after the current one is still the first there.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Memory {
    prefix: Option<usize>,
    required: Option<usize>,
    /// The candidate the behind searcher found last.
    behind: Option<usize>,
}

/// What `m` remembers lies inside a subject of `len` units.
pub(crate) closed spec fn memory_within(m: Memory, len: int) -> bool {
    &&& (m.prefix matches Some(f) ==> f <= len)
    &&& (m.required matches Some(f) ==> f <= len)
    &&& (m.behind matches Some(f) ==> f <= len)
}

impl Memory {
    /// A search that has found nothing yet (`Memory::default()`).
    pub(crate) fn empty() -> (r: Memory)
        ensures
            forall|len: int| 0 <= len ==> memory_within(r, len),
    {
        Memory { prefix: None, required: None, behind: None }
    }
}

/// A searcher for `needle` that owns it (`Finder::new(..).into_owned()`).
///
/// Trusted (verus/theorems/PF1.md, S-s3b-1): memchr's `memmem`.
#[verifier::external_body]
#[inline(always)]
fn finder(needle: &[u8]) -> Finder<'static> {
    Finder::new(needle).into_owned()
}

/// The first occurrence of the finder's needle in `hay`
/// (`Finder::find`).
///
/// Trusted (verus/theorems/PF1.md, S-s3b-1): memchr's `memmem`; a match
/// starts inside the haystack, or at its end for an empty needle.
#[verifier::external_body]
#[inline(always)]
fn finder_find(f: &Finder<'static>, hay: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i <= hay@.len(),
{
    f.find(hay)
}

/// The leftmost-first searcher for a set of prefixes: Teddy, or the
/// automaton where Teddy is unavailable.
///
/// Trusted (verus/theorems/PF1.md, S-s3b-1): aho-corasick's builders.
#[verifier::external_body]
#[inline(always)]
fn set_searcher(set: &[Literal]) -> Option<Prefixes> {
    packed::Config::new()
        .match_kind(packed::MatchKind::LeftmostFirst)
        .builder()
        .extend(set.iter().map(|l| l.as_bytes()))
        .build()
        .map(Prefixes::Packed)
        .or_else(|| {
            AhoCorasick::builder()
                .match_kind(MatchKind::LeftmostFirst)
                .build(set.iter().map(|l| l.as_bytes()))
                .ok()
                .map(Prefixes::Automaton)
        })
}

/// Where the first of a set's prefixes starts in `hay` (Teddy's or the
/// automaton's leftmost-first `find`).
///
/// Trusted (verus/theorems/PF1.md, S-s3b-1): aho-corasick's searchers; a
/// match starts inside the haystack.
#[verifier::external_body]
#[inline(always)]
fn set_find(p: &Prefixes, hay: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i <= hay@.len(),
{
    match p {
        Prefixes::One(f) => f.find(hay),
        Prefixes::Common(f, set) => common_find(f, set, hay),
        Prefixes::Pair(p) => pair_find(p, hay),
        Prefixes::Packed(s) => s.find(hay).map(|m| m.start()),
        Prefixes::Automaton(a) => a.find(hay).map(|m| m.start()),
    }
}

/// `hay` starts with `lit`'s units (`<[u8]>::starts_with`), for
/// [`Prefilter::candidate`]'s compare of its few short prefixes.
// An inline byte loop, not `<[u8]>::starts_with`: that compiles to a `bcmp`
// call, which bought nothing on these few short prefixes in the
// short-subject compare bench (vstd-compare-short).
fn starts_with(hay: &[u8], lit: &[u8]) -> bool {
    if lit.len() > hay.len() {
        return false;
    }
    let mut i = 0;
    while i < lit.len()
        invariant
            lit@.len() <= hay@.len(),
        decreases lit@.len() - i,
    {
        if hay[i] != lit[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// The number of code units at the start of every literal of `set` that
/// are the same in all of them (0 for no literals).
fn common_len(set: &[Literal]) -> (r: usize)
    ensures
        set@.len() > 0 ==> r <= set@[0].spec_len(),
{
    if set.is_empty() {
        return 0;
    }
    let first = set[0].as_bytes();
    let mut n = first.len();
    let mut i = 1;
    while i < set.len()
        invariant
            n <= first@.len(),
            first@.len() == set@[0].spec_len(),
        decreases set@.len() - i,
    {
        let lit = set[i].as_bytes();
        let mut k = 0;
        while k < n && k < lit.len() && first[k] == lit[k]
            invariant
                k <= n,
                n <= first@.len(),
            decreases n - k,
        {
            k += 1;
        }
        n = k;
        i += 1;
    }
    n
}

/// The first `n` code units of `lit` (all of them if it is shorter).
fn head(lit: &[u8], n: usize) -> (r: Vec<u8>)
    ensures
        r@ == lit@.subrange(0, if n < lit@.len() { n as int } else { lit@.len() as int }),
{
    let k = if n < lit.len() { n } else { lit.len() };
    vstd::slice::slice_to_vec(vstd::slice::slice_subrange(lit, 0, k))
}

/// Where the first of `set`'s literals starts in `hay`: the first place
/// `f` finds their common prefix at which one of them starts. Every
/// literal starts with the prefix, so none starts at a place skipped.
fn common_find(f: &Finder<'static>, set: &[Literal], hay: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i <= hay@.len(),
{
    let mut at = 0;
    while at < hay.len()
        invariant
            at <= hay@.len() + 1,
        decreases hay@.len() + 1 - at,
    {
        let i = at.checked_add(finder_find(f, suffix(hay, at)?)?)?;
        let rest = suffix(hay, i)?;
        let mut k = 0;
        while k < set.len()
            invariant
                at <= i <= hay@.len(),
            decreases set@.len() - k,
        {
            if crate::vm::exec::starts_with(rest, set[k].as_bytes()) {
                return Some(i);
            }
            k += 1;
        }
        at = i.checked_add(1)?;
    }
    None
}

/// One unit position of a pair scan: the first `n` (one to four) of four
/// values, each with bit 5 (0x20) set. A code unit `c` is in it when
/// `c | 0x20` is one of them, so a value holds both cases of an ASCII
/// letter, and any other unit together with the one that differs from it
/// in bit 5 only.
#[derive(Clone, Copy, Debug)]
struct PairUnit {
    value: [u8; 4],
    n: usize,
}

impl PairUnit {
    /// One to four values.
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        1 <= self.n <= 4
    }
}

/// `c` is among the first `n` values of `u`.
spec fn unit_upto(u: PairUnit, n: int, c: u8) -> bool
    decreases n,
{
    if n <= 0 {
        false
    } else {
        unit_upto(u, n - 1, c) || (c | 0x20u8) == u.value@[n - 1]
    }
}

/// The pair holds at `i` in `s`: `s[i]` is in `a` and `s[i + 1]` in `b`.
spec fn pair_holds(a: PairUnit, b: PairUnit, s: Seq<u8>, i: int) -> bool {
    0 <= i && i + 1 < s.len() && unit_upto(a, a.n as int, s[i]) && unit_upto(b, b.n as int, s[i + 1])
}

/// `c` is among the first `N` values of `u`. `N` is fixed per instance,
/// so the values are compared without a loop.
#[inline(always)]
fn unit_has<const N: usize>(u: &PairUnit, c: u8) -> (r: bool)
    requires
        N <= 4,
    ensures
        r == unit_upto(*u, N as int, c),
{
    let f = c | 0x20;
    let mut r = false;
    let mut k: usize = 0;
    while k < N
        invariant
            k <= N <= 4,
            f == c | 0x20u8,
            r == unit_upto(*u, k as int, c),
        decreases N - k,
    {
        r |= f == u.value[k];
        k += 1;
    }
    r
}

/// The pair holds at `i` in `hay`.
#[inline(always)]
fn holds_at<const A: usize, const B: usize>(a: &PairUnit, b: &PairUnit, hay: &[u8], i: usize) -> (r: bool)
    requires
        A == a.n,
        B == b.n,
        A <= 4,
        B <= 4,
        i + 1 < hay@.len(),
    ensures
        r == pair_holds(*a, *b, hay@, i as int),
{
    unit_has::<A>(a, hay[i]) & unit_has::<B>(b, hay[i + 1])
}

/// The first `k` in `lo..hi` at which the pair holds in `s`, a block of
/// 33 units, or 255 when it holds at none. The 32 places are compared
/// without a branch and the first found as a minimum, which LLVM turns
/// into vector compares and one reduction; `s`'s length is fixed, so no
/// index is checked.
#[inline(always)]
fn pair_block<const A: usize, const B: usize>(a: &PairUnit, b: &PairUnit, s: &[u8], lo: u8, hi: u8) -> (r: u8)
    requires
        A == a.n,
        B == b.n,
        A <= 4,
        B <= 4,
        s@.len() == 33,
        lo <= hi <= 32,
    ensures
        r == 255 || (lo <= r < hi && pair_holds(*a, *b, s@, r as int)),
        forall|k: int| lo <= k < hi && k < r ==> !#[trigger] pair_holds(*a, *b, s@, k),
{
    let mut first: u8 = 255;
    let mut k: u8 = 0;
    while k < 32
        invariant
            k <= 32,
            A == a.n,
            B == b.n,
            A <= 4,
            B <= 4,
            s@.len() == 33,
            lo <= hi <= 32,
            first == 255 || (lo <= first < hi && first < k && pair_holds(*a, *b, s@, first as int)),
            forall|j: int| lo <= j < hi && j < k && j < first ==> !#[trigger] pair_holds(*a, *b, s@, j),
        decreases 32 - k,
    {
        let h = holds_at::<A, B>(a, b, s, k as usize) & (lo <= k) & (k < hi);
        let v = if h {
            k
        } else {
            255
        };
        if v < first {
            first = v;
        }
        k += 1;
    }
    first
}

/// The block of 33 units of `hay` at `at`.
fn block_at(hay: &[u8], at: usize) -> (s: &[u8])
    requires
        at + 33 <= hay@.len(),
        at + 33 <= usize::MAX,
    ensures
        s@ == hay@.subrange(at as int, at + 33),
{
    vstd::slice::slice_subrange(hay, at, at + 33)
}

/// [`pair_scan`] for `A` and `B` values.
/// The casts to `u8` are of places in a block, below 33.
#[allow(clippy::cast_possible_truncation)]
#[inline(never)]
fn pair_scan_n<const A: usize, const B: usize>(a: &PairUnit, b: &PairUnit, hay: &[u8]) -> (r: Option<usize>)
    requires
        A == a.n,
        B == b.n,
        A <= 4,
        B <= 4,
    ensures
        r matches Some(i) ==> pair_holds(*a, *b, hay@, i as int) && forall|j: int|
            0 <= j < i ==> !#[trigger] pair_holds(*a, *b, hay@, j),
        r is None ==> forall|j: int| 0 <= j < hay@.len() ==> !#[trigger] pair_holds(*a, *b, hay@, j),
{
    let n = hay.len();
    let mut i: usize = 0;
    while n >= 33 && i <= n - 33
        invariant
            i <= n,
            n == hay@.len(),
            A == a.n,
            B == b.n,
            A <= 4,
            B <= 4,
            forall|j: int| 0 <= j < i ==> !#[trigger] pair_holds(*a, *b, hay@, j),
        decreases n - i,
    {
        let s = block_at(hay, i);
        let f = pair_block::<A, B>(a, b, s, 0, 32);
        if f < 32 {
            assert(pair_holds(*a, *b, s@, f as int));
            assert forall|j: int| 0 <= j < i + f implies !#[trigger] pair_holds(*a, *b, hay@, j) by {
                if j >= i {
                    assert(!pair_holds(*a, *b, s@, j - i));
                }
            }
            return Some(i + f as usize);
        }
        assert forall|j: int| 0 <= j < i + 32 implies !#[trigger] pair_holds(*a, *b, hay@, j) by {
            if j >= i {
                assert(!pair_holds(*a, *b, s@, j - i));
            }
        }
        i += 32;
    }
    if n - i <= 1 {
        return None;
    }
    // Fewer than 32 places are left, i to n - 2: the block that ends at
    // the subject's end, or, on a subject shorter than a block, a copy
    // padded to one.
    if n >= 33 {
        let j = n - 33;
        let s = block_at(hay, j);
        let f = pair_block::<A, B>(a, b, s, (i - j) as u8, 32);
        if f < 32 {
            assert(pair_holds(*a, *b, s@, f as int));
            assert forall|m: int| 0 <= m < j + f implies !#[trigger] pair_holds(*a, *b, hay@, m) by {
                if m >= i {
                    assert(!pair_holds(*a, *b, s@, m - j));
                }
            }
            return Some(j + f as usize);
        }
        assert forall|m: int| 0 <= m < hay@.len() implies !#[trigger] pair_holds(*a, *b, hay@, m) by {
            if m >= i && m + 1 < n {
                assert(!pair_holds(*a, *b, s@, m - j));
            }
        }
        return None;
    }
    let mut buf = [0u8; 33];
    buf[..n].copy_from_slice(hay);
    proof {
        assert forall|m: int| 0 <= m < n implies #[trigger] buf@[m] == hay@[m] by {
            assert(buf@.subrange(0, n as int)[m] == buf@[m]);
        }
    }
    let pad: &[u8] = &buf;
    assert forall|m: int| 0 <= m < n - 1 implies pair_holds(*a, *b, pad@, m) == pair_holds(*a, *b, hay@, m) by {
        assert(pad@[m] == hay@[m] && pad@[m + 1] == hay@[m + 1]);
    }
    let f = pair_block::<A, B>(a, b, pad, 0, (n - 1) as u8);
    if f < 32 {
        assert(pair_holds(*a, *b, pad@, f as int));
        assert forall|m: int| 0 <= m < f implies !#[trigger] pair_holds(*a, *b, hay@, m) by {
            assert(!pair_holds(*a, *b, pad@, m));
        }
        return Some(f as usize);
    }
    assert forall|m: int| 0 <= m < hay@.len() implies !#[trigger] pair_holds(*a, *b, hay@, m) by {
        if m < n - 1 {
            assert(!pair_holds(*a, *b, pad@, m));
        }
    }
    None
}

/// The first place in `hay` where the pair holds: `Some(i)` when it holds
/// at `i` and at no earlier place, `None` when it holds nowhere.
fn pair_scan(a: &PairUnit, b: &PairUnit, hay: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> pair_holds(*a, *b, hay@, i as int) && forall|j: int|
            0 <= j < i ==> !#[trigger] pair_holds(*a, *b, hay@, j),
        r is None ==> forall|j: int| 0 <= j < hay@.len() ==> !#[trigger] pair_holds(*a, *b, hay@, j),
{
    proof {
        use_type_invariant(a);
        use_type_invariant(b);
    }
    match a.n {
        1 => match b.n {
            1 => pair_scan_n::<1, 1>(a, b, hay),
            2 => pair_scan_n::<1, 2>(a, b, hay),
            3 => pair_scan_n::<1, 3>(a, b, hay),
            _ => pair_scan_n::<1, 4>(a, b, hay),
        },
        2 => match b.n {
            1 => pair_scan_n::<2, 1>(a, b, hay),
            2 => pair_scan_n::<2, 2>(a, b, hay),
            3 => pair_scan_n::<2, 3>(a, b, hay),
            _ => pair_scan_n::<2, 4>(a, b, hay),
        },
        3 => match b.n {
            1 => pair_scan_n::<3, 1>(a, b, hay),
            2 => pair_scan_n::<3, 2>(a, b, hay),
            3 => pair_scan_n::<3, 3>(a, b, hay),
            _ => pair_scan_n::<3, 4>(a, b, hay),
        },
        _ => match b.n {
            1 => pair_scan_n::<4, 1>(a, b, hay),
            2 => pair_scan_n::<4, 2>(a, b, hay),
            3 => pair_scan_n::<4, 3>(a, b, hay),
            _ => pair_scan_n::<4, 4>(a, b, hay),
        },
    }
}

/// The searcher for a set of prefixes of two or more units each: the
/// first place their first two units occur, folded, at which one of the
/// set's literals, folded, starts.
#[derive(Debug)]
struct Pair {
    a: PairUnit,
    b: PairUnit,
    /// The set's literals with bit 5 set in every unit, each once.
    heads: Vec<Vec<u8>>,
}

/// The unit of the set's literals' units at `pos`, or `None` when one is
/// too short or they fold to more than four values.
fn pair_unit(set: &[Literal], pos: usize) -> (r: Option<PairUnit>) {
    let mut value = [0u8; 4];
    let mut n: usize = 0;
    let mut i = 0;
    while i < set.len()
        invariant
            n <= 4,
        decreases set@.len() - i,
    {
        let lit = set[i].as_bytes();
        if pos >= lit.len() {
            return None;
        }
        let v = lit[pos] | 0x20;
        let mut k = 0;
        let mut seen = false;
        while k < n
            invariant
                n <= 4,
            decreases n - k,
        {
            if value[k] == v {
                seen = true;
                break;
            }
            k += 1;
        }
        if !seen {
            if n == 4 {
                return None;
            }
            value[n] = v;
            n += 1;
        }
        i += 1;
    }
    if n == 0 {
        return None;
    }
    Some(PairUnit { value, n })
}

/// `lit` with bit 5 set in every unit.
fn fold_head(lit: &[u8]) -> (r: Vec<u8>) {
    let mut v = Vec::new();
    let mut k = 0;
    while k < lit.len()
        decreases lit@.len() - k,
    {
        v.push(lit[k] | 0x20);
        k += 1;
    }
    v
}

/// The pair searcher for `set`, or `None` when a literal is shorter than
/// two units or either unit position folds to more than four values.
fn pair(set: &[Literal]) -> (r: Option<Pair>) {
    let a = pair_unit(set, 0)?;
    let b = pair_unit(set, 1)?;
    let mut heads: Vec<Vec<u8>> = Vec::new();
    let mut i = 0;
    while i < set.len()
        decreases set@.len() - i,
    {
        let h = fold_head(set[i].as_bytes());
        let mut k = 0;
        let mut seen = false;
        while k < heads.len()
            decreases heads@.len() - k,
        {
            if slices_equal(heads[k].as_slice(), h.as_slice()) {
                seen = true;
                break;
            }
            k += 1;
        }
        if !seen {
            heads.push(h);
        }
        i += 1;
    }
    Some(Pair { a, b, heads })
}

/// `rest` starts with `head` folded: `rest[k] | 0x20` is `head[k]` for
/// each `k`. A literal folds to a head it starts with, so one that starts
/// `rest` passes.
fn head_holds(head: &[u8], rest: &[u8]) -> (r: bool) {
    if head.len() > rest.len() {
        return false;
    }
    let mut k = 0;
    while k < head.len()
        invariant
            head@.len() <= rest@.len(),
        decreases head@.len() - k,
    {
        if rest[k] | 0x20 != head[k] {
            return false;
        }
        k += 1;
    }
    true
}

/// Where the first of `p`'s literals can start in `hay`: the first place
/// the pair holds at which a head starts. A literal starts with its first
/// two units, which are in the pair's units, and with its head, so none
/// starts at a place skipped.
fn pair_find(p: &Pair, hay: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i < hay@.len(),
{
    let mut at = 0;
    while at < hay.len()
        invariant
            at <= hay@.len(),
        decreases hay@.len() - at,
    {
        let rest = suffix(hay, at)?;
        let i = pair_scan(&p.a, &p.b, rest)?;
        let c = at + i;
        let tail = suffix(hay, c)?;
        let mut k = 0;
        while k < p.heads.len()
            invariant
                c < hay@.len(),
            decreases p.heads@.len() - k,
        {
            if head_holds(p.heads[k].as_slice(), tail) {
                return Some(c);
            }
            k += 1;
        }
        at = c + 1;
    }
    None
}

/// Every literal of `set` is one code unit long.
fn all_single(set: &[Literal]) -> bool {
    let mut i = 0;
    while i < set.len()
        decreases set@.len() - i,
    {
        if set[i].len() != 1 {
            return false;
        }
        i += 1;
    }
    true
}

/// Every literal of `set` is at least `n` code units long.
fn all_at_least(set: &[Literal], n: usize) -> bool {
    let mut i = 0;
    while i < set.len()
        decreases set@.len() - i,
    {
        if set[i].len() < n {
            return false;
        }
        i += 1;
    }
    true
}

/// [`Prefilter::skips`]'s answer for `p`: a function of the prefilter and
/// `unchecked` alone, so a caller may keep it for the prefilter.
pub(crate) closed spec fn skips_spec(p: &Prefilter, unchecked: bool) -> bool {
    p.prefixes is Some || p.behind is Some || (p.required matches Some(r) && (if unchecked {
        r.max_unchecked
    } else {
        r.max
    }) is Some)
}

impl Prefilter {
    /// Whether [`Prefilter::candidate`] can return a position past `at`
    /// when the required literal is still ahead: a prefix to search for, or
    /// a required literal at a bounded distance (`unchecked` reads
    /// `Required::max_unchecked`: only a fixed one in a pattern with a UTF
    /// dot). Without either, the candidate is `at` itself whenever the
    /// literal is still ahead.
    pub(crate) fn skips(&self, unchecked: bool) -> (r: bool)
        ensures
            r == skips_spec(self, unchecked),
    {
        if self.prefixes.is_some() || self.behind.is_some() {
            return true;
        }
        match &self.required {
            Some(r) => if unchecked {
                r.max_unchecked.is_some()
            } else {
                r.max.is_some()
            },
            None => false,
        }
    }

    /// Whether it searches for prefixes, every one at least two units: a
    /// candidate is then two units that match, where a run's `memchr` stops
    /// at one. A set with a single unit (`a|bcd`) answers no.
    pub(crate) fn long_prefixes(&self) -> bool {
        self.long
    }

    /// Where a search with this prefilter wants the dense walk to stop at a
    /// fresh start state, after `candidate` filled `memory`: everywhere (0)
    /// when it can skip; otherwise only past the last start the literal
    /// found last can belong to, `min` units before it, since asked any
    /// earlier it answers the position it is given. There it finds the next
    /// literal, or none, which ends the search.
    pub(crate) fn restart_from(&self, memory: &Memory, unchecked: bool) -> usize {
        if self.skips(unchecked) {
            return 0;
        }
        match (&self.required, memory.required) {
            (Some(r), Some(f)) if f >= r.min && f - r.min < usize::MAX => f - r.min + 1,
            _ => 0,
        }
    }

    /// The prefilter for these facts, or `None` when they give nothing
    /// the driver's start-of-match scans do not already do: no facts, a
    /// prefix set of single code units where the study found a first
    /// code unit or start bitmap, and a required literal of one code unit
    /// at an unbounded distance (the required code unit's job).
    pub fn new(literals: &Literals, facts: &PatternFacts) -> Option<Prefilter> {
        let set: Option<&[Literal]> = match &literals.prefixes {
            Some(set) => if !(all_single(set.as_slice()) && (facts.first_unit.is_some()
                || facts.start_bitmap.is_some())) {
                Some(set.as_slice())
            } else {
                None
            },
            None => None,
        };
        let prefixes = match set {
            None => None,
            Some(set) => if set.is_empty() {
                None
            } else if set.len() == 1 {
                Some(Prefixes::One(finder(set[0].as_bytes())))
            } else {
                let common = common_len(set);
                if common >= COMMON_MIN && set.len() <= COMPARE_MAX {
                    let needle = head(set[0].as_bytes(), common);
                    Some(Prefixes::Common(finder(needle.as_slice()), set.to_vec()))
                } else {
                    match if set.len() > COMPARE_MAX {
                        pair(set)
                    } else {
                        None
                    } {
                        Some(p) => Some(Prefixes::Pair(p)),
                        None => set_searcher(set),
                    }
                }
            },
        };
        let required = match &literals.required {
            Some(r) => {
                let keep = !r.bytes.is_empty() && (r.bytes.len() > 1 || r.max.is_some())
                    // A literal at the match start no longer than every
                    // prefix is a prefix of each, so they already find it.
                    && !(r.max == Some(0usize) && prefixes.is_some() && match set {
                    Some(set) => all_at_least(set, r.bytes.len()),
                    None => false,
                });
                if keep {
                    Some(
                        RequiredFinder {
                            finder: finder(r.bytes.as_bytes()),
                            min: r.min,
                            max: r.max,
                            max_unchecked: r.max_unchecked,
                        },
                    )
                } else {
                    None
                }
            },
            None => None,
        };
        let behind = match &literals.behind {
            Some(b) => behind_finder(b, &literals.prefixes),
            None => None,
        };
        // The behind searcher finds a lone prefix too.
        let prefixes = if behind.is_some() && one_prefix(&literals.prefixes) {
            None
        } else {
            prefixes
        };
        if prefixes.is_none() && required.is_none() && behind.is_none() {
            return None;
        }
        let compare = match set {
            // No prefilter when memory runs out: the scans the driver
            // does without one find the same matches.
            Some(set) => if prefixes.is_some() && set.len() <= COMPARE_MAX {
                crate::vm::verify::copy_vec(set)?
            } else {
                Vec::new()
            },
            None => Vec::new(),
        };
        let long = prefixes.is_some() && match set {
            Some(set) => all_at_least(set, 2),
            None => false,
        };
        Some(Prefilter { prefixes, long, compare, required, behind })
    }

    /// The first position at or after `at` in `subject` (which ends where
    /// the match's characters end) at which a match can start, or `None`
    /// when none can. A match that starts with a non-empty literal or
    /// contains one never starts at the end; one that only follows the
    /// behind units can (`(?<=ab)` on `xab`), so the end is a candidate
    /// then. The behind searcher reads from before `at`, before the start
    /// offset too, as the lookbehind does. `unchecked`: the
    /// subject is UTF-8 that was not checked, so it may be invalid (the
    /// module comment). A candidate is at or after `at` and inside the
    /// subject.
    pub(crate) fn candidate(
        &self,
        subject: &[u8],
        at: usize,
        unchecked: bool,
        memory: &mut Memory,
    ) -> (r: Option<usize>)
        requires
            at <= subject@.len(),
            memory_within(*old(memory), subject@.len() as int),
        ensures
            r matches Some(c) ==> at <= c <= subject@.len(),
            memory_within(*final(memory), subject@.len() as int),
    {
        let mut next = at;
        if let Some(b) = &self.behind {
            // A match at `p` has the needle at `p - back`: search from
            // `back` units before `at`.
            let found = match memory.behind {
                Some(f) if f >= at => f,
                _ => {
                    let from = at.saturating_sub(b.back);
                    let i = finder_find(&b.finder, subject.get(from..)?)?;
                    let f = from.checked_add(i)?.checked_add(b.back)?;
                    // Past the end only if the finder broke its contract:
                    // attempt at `at`, which skips nothing.
                    if f > subject.len() {
                        return Some(at);
                    }
                    memory.behind = Some(f);
                    f
                },
            };
            next = found;
        }
        if let Some(p) = &self.prefixes {
            let found = match memory.prefix {
                Some(f) if f >= next => f,
                _ => {
                    let hay = subject.get(next..)?;
                    let mut starts = false;
                    let mut k = 0;
                    while k < self.compare.len()
                        decreases self.compare@.len() - k,
                    {
                        if starts_with(hay, self.compare[k].as_bytes()) {
                            starts = true;
                            break;
                        }
                        k += 1;
                    }
                    let i = if starts {
                        0
                    } else {
                        set_find(p, hay)?
                    };
                    let f = next.checked_add(i)?;
                    memory.prefix = Some(f);
                    f
                },
            };
            next = found;
        }
        if let Some(r) = &self.required {
            // A match from `next` on has the literal at `next + min` or
            // later, so the first one found there bounds where the match
            // can start: at most `max` units before it.
            let from = next.checked_add(r.min)?;
            let found = match memory.required {
                Some(f) if f >= from => f,
                _ => {
                    let i = finder_find(&r.finder, subject.get(from..)?)?;
                    let f = from.checked_add(i)?;
                    memory.required = Some(f);
                    f
                },
            };
            // An unchecked subject has its own bound (the module comment).
            let max = if unchecked {
                r.max_unchecked
            } else {
                r.max
            };
            if let Some(max) = max {
                let back = found.saturating_sub(max);
                if back > next {
                    next = back;
                }
            }
        }
        Some(next)
    }
}

/// The set holds one prefix.
fn one_prefix(set: &Option<Vec<Literal>>) -> bool {
    match set {
        Some(set) => set.len() == 1,
        None => false,
    }
}

/// The searcher for `behind` followed by the lone prefix of `set`, if it
/// has one.
fn behind_finder(behind: &Literal, set: &Option<Vec<Literal>>) -> Option<BehindFinder> {
    if behind.is_empty() {
        return None;
    }
    let mut needle = vstd::slice::slice_to_vec(behind.as_bytes());
    match set {
        Some(set) if set.len() == 1 => {
            let p = set[0].as_bytes();
            let mut k = 0;
            while k < p.len()
                decreases p@.len() - k,
            {
                needle.push(p[k]);
                k += 1;
            }
        },
        _ => {},
    }
    Some(BehindFinder { finder: finder(needle.as_slice()), back: behind.len() })
}

/// The prefilters are on: always in a shipped build. A test build's
/// switch, `without_prefilter`, turns them off on its thread.
#[cfg(not(any(test, feature = "test-util")))]
#[inline(always)]
pub(crate) fn enabled() -> bool {
    true
}

} // verus!

#[cfg(any(test, feature = "test-util"))]
thread_local! {
    /// [`without_prefilter`] is running on this thread.
    static OFF: Cell<bool> = const { Cell::new(false) };
}

/// Runs `f` with the prefilters off on this thread, for the tests that
/// compare matches with and without them. Built only with the `test-util`
/// feature.
#[doc(hidden)]
#[cfg(any(test, feature = "test-util"))]
pub fn without_prefilter<R>(f: impl FnOnce() -> R) -> R {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            OFF.with(|off| off.set(self.0));
        }
    }
    let _restore = Restore(OFF.with(|off| off.replace(true)));
    f()
}

/// [`enabled`] in a test build: not inside [`without_prefilter`] on this
/// thread.
#[cfg(any(test, feature = "test-util"))]
pub(crate) fn enabled() -> bool {
    !OFF.with(Cell::get)
}

verus! {

/// Whether `re` has a prefilter: no callout points, no verbs, no recursion
/// or subroutine call, and literal
/// facts that give a searcher. Whether a match uses it depends on the
/// match options too (the module comment).
pub fn has_prefilter(re: &crate::Regex) -> bool {
    // `info` first: it tiers a fast-tier pattern up, so the program is the
    // full compile's.
    let info = re.info();
    re.program().prefilter(info).is_some()
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analysis::literals::Required;

    fn lits(prefixes: &[&[u8]], required: Option<(&[u8], usize, Option<usize>)>) -> Literals {
        Literals {
            prefixes: (!prefixes.is_empty())
                .then(|| prefixes.iter().map(|p| Literal::new(p).unwrap()).collect()),
            // As with a UTF dot: only a fixed distance on an unchecked subject.
            required: required.map(|(b, min, max)| Required {
                bytes: Literal::new(b).unwrap(),
                min,
                max,
                max_unchecked: max.filter(|&m| m == min),
            }),
            behind: None,
        }
    }

    /// [`lits`] for a pattern without a UTF dot: an unchecked subject keeps
    /// the greatest distance, fixed or not.
    fn no_dot(mut l: Literals) -> Literals {
        if let Some(r) = &mut l.required {
            r.max_unchecked = r.max;
        }
        l
    }

    /// Every candidate from each start, with a fresh memory and with one
    /// carried along as the driver does.
    fn candidates(pf: &Prefilter, subject: &[u8]) -> Vec<Option<usize>> {
        let mut memory = Memory::default();
        (0..=subject.len())
            .map(|at| {
                let carried = pf.candidate(subject, at, false, &mut memory);
                assert_eq!(
                    carried,
                    pf.candidate(subject, at, false, &mut Memory::default())
                );
                carried
            })
            .collect()
    }

    #[test]
    fn prefixes_find_the_leftmost_start() {
        let facts = PatternFacts::default();
        for set in [&[&b"bar"[..], b"baz", b"foo"][..], &[b"foo"]] {
            let pf = Prefilter::new(&lits(set, None), &facts).unwrap();
            let subject = b"xfoo bar.baz foo";
            let got = candidates(&pf, subject);
            for (at, c) in got.iter().enumerate() {
                let want = (at..subject.len()).find(|&i| {
                    set.iter()
                        .any(|p| subject.get(i..).is_some_and(|s| s.starts_with(p)))
                });
                assert_eq!(*c, want, "{set:?} at {at}");
            }
        }
    }

    // The units before the match: a candidate is the first position at or
    // after the start that they end at, followed by a lone prefix; with
    // more prefixes, never past the first start.
    #[test]
    fn the_units_before_the_match_find_the_first_start() {
        let facts = PatternFacts::default();
        let subject = b"st=4 status=200 status=5 tatus=503 status=503 xstatus=";
        let sets: [&[&[u8]]; 4] = [&[], &[b"5"], &[b"50"], &[b"2", b"50"]];
        for behind in [&b"status="[..], b"s", b"xstatus="] {
            for set in sets {
                let mut l = lits(set, None);
                l.behind = Some(Literal::new(behind).unwrap());
                let pf = Prefilter::new(&l, &facts).unwrap();
                assert_eq!(pf.prefixes.is_none(), set.len() < 2, "{set:?}");
                let got = candidates(&pf, subject);
                for (at, c) in got.iter().enumerate() {
                    let want = (at..=subject.len()).find(|&i| {
                        i >= behind.len()
                            && subject[..i].ends_with(behind)
                            && (set.is_empty() || set.iter().any(|p| subject[i..].starts_with(p)))
                    });
                    if set.len() < 2 {
                        assert_eq!(*c, want, "{behind:?} {set:?} at {at}");
                    } else {
                        // Each searcher skips only what it rules out.
                        assert!(
                            want.is_none_or(|w| c.is_some_and(|c| at <= c && c <= w)),
                            "{behind:?} {set:?} at {at}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn a_common_prefix_is_found_and_the_rest_compared() {
        let facts = PatternFacts::default();
        let subject = b"EXPORT_SYMBOLS EXPORT_SYMBOL_G EXPORT_SYMBOL_GPL( abcab abcd EXPORT_SYMBOL(x) abcabcd aaaab";
        let sets: [(&[&[u8]], bool); 8] = [
            (&[b"EXPORT_SYMBOL(", b"EXPORT_SYMBOL_GP"], true),
            (&[b"abcd", b"abcab", b"abc("], true),
            // A near miss overlapping the next occurrence (`abcabcd`, `aaaab`).
            (&[b"abcd", b"abc("], true),
            (&[b"aaab", b"aaac"], true),
            // One is a prefix of the other: the common prefix is all of it.
            (&[b"abc", b"abcd"], true),
            // Too short a common prefix, or none: Teddy.
            (&[b"abx", b"aby"], false),
            (&[b"EXPORT", b"abc"], false),
            // More than COMPARE_MAX: Teddy.
            (
                &[
                    b"abc0", b"abc1", b"abc2", b"abc3", b"abc4", b"abc5", b"abc6", b"abc7", b"abc8",
                ],
                false,
            ),
        ];
        for (set, common) in sets {
            let pf = Prefilter::new(&lits(set, None), &facts).unwrap();
            assert_eq!(
                matches!(pf.prefixes, Some(Prefixes::Common(..))),
                common,
                "{set:?}: {:?}",
                pf.prefixes
            );
            let got = candidates(&pf, subject);
            for (at, c) in got.iter().enumerate() {
                let want = (at..subject.len()).find(|&i| {
                    set.iter()
                        .any(|p| subject.get(i..).is_some_and(|s| s.starts_with(p)))
                });
                assert_eq!(*c, want, "{set:?} at {at}");
                // Without the comparison at the start: the searcher alone.
                let hay = &subject[at..];
                let alone = set_find(pf.prefixes.as_ref().unwrap(), hay).map(|i| at + i);
                assert_eq!(alone, want, "{set:?} at {at}, searcher alone");
            }
        }
    }

    /// A small xorshift generator, so the test is the same on every run.
    fn next(seed: &mut u64) -> u64 {
        *seed ^= *seed << 13;
        *seed ^= *seed >> 7;
        *seed ^= *seed << 17;
        *seed
    }

    #[test]
    #[allow(clippy::cast_possible_truncation)]
    fn the_pair_scan_agrees_with_a_naive_scan() {
        let alphabet = b"aAoO_\x7f-\x0d";
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut built = 0;
        let facts = PatternFacts::default();
        for round in 0..400 {
            let n = 9 + (next(&mut seed) % 4) as usize;
            let set: Vec<Vec<u8>> = (0..n)
                .map(|_| {
                    let len = 2 + (next(&mut seed) % 4) as usize;
                    (0..len)
                        .map(|_| alphabet[(next(&mut seed) % alphabet.len() as u64) as usize])
                        .collect()
                })
                .collect();
            let lits: Vec<Literal> = set.iter().map(|l| Literal::new(l).unwrap()).collect();
            let len = (next(&mut seed) % 120) as usize;
            let subject: Vec<u8> = (0..len)
                .map(|_| alphabet[(next(&mut seed) % alphabet.len() as u64) as usize])
                .collect();
            let Some(p) = pair(&lits) else {
                continue;
            };
            built += 1;
            // The scan, from every start, against the pair's definition.
            for at in 0..=subject.len() {
                let hay = &subject[at..];
                let holds = |i: usize| {
                    let has = |u: &PairUnit, c: u8| (0..u.n).any(|k| (c | 0x20) == u.value[k]);
                    i + 1 < hay.len() && has(&p.a, hay[i]) && has(&p.b, hay[i + 1])
                };
                let want = (0..hay.len()).find(|&i| holds(i));
                assert_eq!(
                    pair_scan(&p.a, &p.b, hay),
                    want,
                    "round {round} {set:?} at {at}"
                );
            }
            // The prefilter never skips a literal.
            let pf = Prefilter::new(
                &Literals {
                    prefixes: Some(lits.clone()),
                    required: None,
                    behind: None,
                },
                &facts,
            )
            .unwrap();
            let got = candidates(&pf, &subject);
            for (at, c) in got.iter().enumerate() {
                let want =
                    (at..subject.len()).find(|&i| set.iter().any(|l| subject[i..].starts_with(l)));
                match (c, want) {
                    (None, Some(w)) => panic!("round {round} {set:?} at {at}: skipped {w}"),
                    (Some(c), Some(w)) => {
                        assert!(*c <= w, "round {round} {set:?} at {at}: {c} past {w}")
                    }
                    _ => {}
                }
            }
        }
        assert!(built > 200, "{built} pair searchers built");
    }

    #[test]
    fn common_len_counts_the_shared_units() {
        let set = |s: &[&[u8]]| {
            s.iter()
                .map(|p| Literal::new(p).unwrap())
                .collect::<Vec<_>>()
        };
        assert_eq!(common_len(&[]), 0);
        assert_eq!(common_len(&set(&[b"abc"])), 3);
        assert_eq!(common_len(&set(&[b"abc", b"abd"])), 2);
        assert_eq!(common_len(&set(&[b"abcd", b"ab", b"abc"])), 2);
        assert_eq!(common_len(&set(&[b"x", b"abc"])), 0);
        assert_eq!(head(b"abcdef", 3), b"abc");
        assert_eq!(head(b"ab", 3), b"ab");
    }

    #[test]
    fn required_moves_by_the_greatest_distance_or_stops() {
        let facts = PatternFacts::default();
        let pf = Prefilter::new(&lits(&[], Some((b"xy", 2, Some(3)))), &facts).unwrap();
        //            0123456789
        let subject = b"abcdefgxyz";
        let got = candidates(&pf, subject);
        // "xy" is at 7: a match starts at 4 to 5.
        assert_eq!(
            &got[..6],
            &[Some(4); 5]
                .into_iter()
                .chain([Some(5)])
                .collect::<Vec<_>>()[..]
        );
        // From 6 on, "xy" is not two or more units ahead.
        assert!(got[6..].iter().all(Option::is_none), "{got:?}");
        // Unbounded: only the end of the search.
        let pf = Prefilter::new(&lits(&[], Some((b"xy", 1, None))), &facts).unwrap();
        let got = candidates(&pf, subject);
        assert_eq!(got[..7], (0..7).map(Some).collect::<Vec<_>>()[..]);
        assert!(got[7..].iter().all(Option::is_none), "{got:?}");
    }

    #[test]
    fn an_unchecked_subject_keeps_only_a_fixed_distance_with_a_dot() {
        let facts = PatternFacts::default();
        //            0123456789
        let subject = b"abcdefgxyz";
        // "xy" 2 to 3 units on, with a UTF dot: no bound on an unchecked
        // subject.
        let pf = Prefilter::new(&lits(&[], Some((b"xy", 2, Some(3)))), &facts).unwrap();
        let mut memory = Memory::default();
        assert_eq!(pf.candidate(subject, 0, false, &mut memory), Some(4));
        let mut memory = Memory::default();
        assert_eq!(pf.candidate(subject, 0, true, &mut memory), Some(0));
        assert_eq!(pf.candidate(subject, 6, true, &mut memory), None);
        // Exactly 3 units on: the same on any subject.
        let pf = Prefilter::new(&lits(&[], Some((b"xy", 3, Some(3)))), &facts).unwrap();
        for unchecked in [false, true] {
            let mut memory = Memory::default();
            assert_eq!(pf.candidate(subject, 0, unchecked, &mut memory), Some(4));
        }
        // "xy" 2 to 3 units on, without a UTF dot (#1255): bounded on any
        // subject, so the same candidates as on a checked one.
        let pf = Prefilter::new(&no_dot(lits(&[], Some((b"xy", 2, Some(3))))), &facts).unwrap();
        for at in 0..=subject.len() {
            assert_eq!(
                pf.candidate(subject, at, true, &mut Memory::default()),
                pf.candidate(subject, at, false, &mut Memory::default()),
                "at {at}"
            );
        }
        let mut memory = Memory::default();
        assert_eq!(pf.candidate(subject, 0, true, &mut memory), Some(4));
    }

    // The restart decision after a `candidate` call has found the literal:
    // a prefilter that can skip (`skips`) has the dense walk restart at
    // every fresh start state (0); one that cannot (no prefix, a required
    // literal at an unbounded distance, or, in a pattern with a UTF dot, a
    // bounded one that is not fixed on an unchecked subject) only past the
    // last start the literal found can belong to, `min` units before it.
    #[test]
    fn restart_from_waits_only_where_the_prefilter_cannot_skip() {
        let facts = PatternFacts::default();
        //            0123456789
        let subject = b"abcdefgxyz";
        let after = |pf: &Prefilter, unchecked: bool| {
            let mut memory = Memory::default();
            let _ = pf.candidate(subject, 0, unchecked, &mut memory);
            (pf.skips(unchecked), pf.restart_from(&memory, unchecked))
        };
        // A prefix.
        let pf = Prefilter::new(&lits(&[b"xy"], None), &facts).unwrap();
        assert_eq!(after(&pf, false), (true, 0));
        assert_eq!(after(&pf, true), (true, 0));
        // "xy" 2 to 3 units on: bounded on a checked subject; on an
        // unchecked one, with a UTF dot, not fixed, so from 7 - 2 + 1.
        let pf = Prefilter::new(&lits(&[], Some((b"xy", 2, Some(3)))), &facts).unwrap();
        assert_eq!(after(&pf, false), (true, 0));
        assert_eq!(after(&pf, true), (false, 6));
        // The same without a UTF dot (#1255): bounded on any subject.
        let pf = Prefilter::new(&no_dot(lits(&[], Some((b"xy", 2, Some(3))))), &facts).unwrap();
        assert_eq!(after(&pf, false), (true, 0));
        assert_eq!(after(&pf, true), (true, 0));
        // Exactly 3 units on: fixed, on any subject.
        let pf = Prefilter::new(&lits(&[], Some((b"xy", 3, Some(3)))), &facts).unwrap();
        assert_eq!(after(&pf, false), (true, 0));
        assert_eq!(after(&pf, true), (true, 0));
        // Unbounded, 1 unit on, found at 7: from 7, on any subject.
        let pf = Prefilter::new(&lits(&[], Some((b"xy", 1, None))), &facts).unwrap();
        assert_eq!(after(&pf, false), (false, 7));
        assert_eq!(after(&pf, true), (false, 7));
        // Before a candidate call nothing is remembered: every fresh start.
        assert_eq!(pf.restart_from(&Memory::default(), false), 0);
    }

    #[test]
    fn redundant_facts_build_nothing() {
        let first = PatternFacts {
            first_unit: Some(crate::driver::UnitFact {
                unit: u32::from(b'a'),
                caseless: false,
            }),
            ..PatternFacts::default()
        };
        assert!(Prefilter::new(&Literals::default(), &PatternFacts::default()).is_none());
        assert!(Prefilter::new(&lits(&[b"a"], None), &first).is_none());
        assert!(Prefilter::new(&lits(&[b"a"], None), &PatternFacts::default()).is_some());
        assert!(Prefilter::new(&lits(&[], Some((b"a", 0, None))), &first).is_none());
        // The required literal is the prefix: only the prefix searcher.
        let pf = Prefilter::new(&lits(&[b"abc"], Some((b"abc", 0, Some(0)))), &first).unwrap();
        assert!(pf.required.is_none() && pf.prefixes.is_some());
    }

    #[test]
    fn the_switch_is_per_thread_and_restored() {
        assert!(enabled());
        without_prefilter(|| {
            assert!(!enabled());
            std::thread::spawn(|| assert!(enabled())).join().unwrap();
            without_prefilter(|| assert!(!enabled()));
            assert!(!enabled());
        });
        assert!(enabled());
        let r = std::panic::catch_unwind(|| without_prefilter(|| panic!("x")));
        assert!(r.is_err());
        assert!(enabled());
    }
}
