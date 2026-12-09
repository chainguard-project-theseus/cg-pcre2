//! Character sets: bracketed classes, extended class operations, `\d`-style
//! types, POSIX classes and `\p{..}`, lowered to [`ClassSet`]s (design 4.1,
//! 4.6).
//!
//! The meanings are upstream's, by mode:
//!
//! - `\d`, `\s`, `\w` use the character tables outside UCP mode and under
//!   `PCRE2_EXTRA_ASCII_BSD`/`BSS`/`BSW`: their `ctypes` outside a class
//!   (`OP_DIGIT` and friends), their `cbits` inside one. In UCP mode they
//!   are `\p{Nd}`, `\p{Xsp}` and `\p{Xwd}` (`handle_escdsw()`).
//! - POSIX classes use the tables' `cbits` (upstream's `posix_class_maps`)
//!   outside UCP mode, for `[:ascii:]`, under `PCRE2_EXTRA_ASCII_POSIX`, and
//!   for `[:digit:]`/`[:xdigit:]` under `PCRE2_EXTRA_ASCII_DIGIT`.
//!   Otherwise they become upstream's
//!   `posix_substitutes`: properties, `\h` for `[:blank:]`, and the
//!   `PT_PXGRAPH`/`PXPRINT`/`PXPUNCT`/`PXXDIGIT` tests written out as sets.
//!   Outside UCP mode, a caseless `[:lower:]` or `[:upper:]` is
//!   `[:alpha:]`.
//! - `\p{..}` resolves with `cg_pcre2_unicode::lookup_property`; a caseless
//!   `\p{Lu}`, `\p{Ll}` or `\p{Lt}` is `\p{L&}`.
//! - Literal characters and ranges fold under `PCRE2_CASELESS` (`case`).
//! - Every set is limited to the mode's characters ([`max_char`]): the
//!   width's code units without UTF (0xff, 0xffff or 0xffffffff), Unicode
//!   code points with it. Characters above U+10FFFF (32-bit, no UTF) have
//!   upstream's dummy property record.
//! - In the 8-bit library without UTF, a positive `\p{Any}` is lost where
//!   upstream leaves the class bitmap out (`leaf`, `needs_bitmap`), as
//!   10.49 does. The 16- and 32-bit libraries list it as a range, so it is
//!   never lost there.
//!
//! The tables are the compile context's ([`crate::tables`]), held in the
//! [`Cache`].
//!
//! A [`ClassSet`] is a union of ranges and property tests, possibly
//! complemented. A class's items and a union keep that form. Intersection,
//! difference and symmetric difference (extended class syntax), and a
//! union with a complemented set that has properties, generally cannot be
//! written that way, so their operands are resolved to plain ranges first.
//! Resolving never walks the characters of a large range one by one: a
//! property is expanded from a run-length list of the property records,
//! built once per pattern ([`Cache`]), and only small domains (at most
//! [`SMALL_DOMAIN`] characters) are tested character by character.
//!
//! Class nodes nest (extended syntax). They are evaluated bottom-up with
//! an explicit stack.

#[cfg(verus_keep_ghost)]
use super::{bit, covers, in_range, wf};
use alloc::vec::Vec;
use vstd::pervasive::runtime_assert;
#[cfg(verus_keep_ghost)]
use vstd::pervasive::strictly_cloned;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

use cg_pcre2_unicode::props::{CategoryGroup, GeneralCategory, Record, record_runs};
use cg_pcre2_unicode::{Property, has_property, props};

use super::case::{self, CasedChars};
use super::{ClassSet, ClassShape, PropItem};
use crate::Width;
use crate::ast::{self, Ast, CharType, ClassItem, ClassOperator, NodeId, OptionBits, PosixClass};
use crate::codes;
use crate::parse::{ParseError, opt, xopt};
use crate::sort::Steps;
use crate::tables::{self, Bits, CTYPE_DIGIT, CTYPE_SPACE, CTYPE_WORD, Cbit, Tables};

verus! {

/// The largest character (upstream's `GET_MAX_CHAR_VALUE`): a Unicode
/// scalar value in UTF mode, else the largest code unit of the width. The
/// one definition: the class builder ([`max_char`]) and cg-pcre2's compiler,
/// Study and possessifier all read it (#686).
pub fn max_char_for(utf: bool, width: Width) -> (r: u32)
    ensures
        utf ==> r == 0x10_ffff,
        !utf ==> r == match width {
            Width::W8 => 0xffu32,
            Width::W16 => 0xffffu32,
            Width::W32 => u32::MAX,
        },
{
    if utf {
        0x10_ffff
    } else {
        match width {
            Width::W8 => 0xff,
            Width::W16 => 0xffff,
            Width::W32 => u32::MAX,
        }
    }
}

/// [`max_char_for`] for a class with `options`.
pub(crate) fn max_char(options: OptionBits, width: Width) -> (r: u32)
    ensures
        options.compile & opt::UTF != 0 ==> r == 0x10_ffff,
        options.compile & opt::UTF == 0 ==> r == match width {
            Width::W8 => 0xffu32,
            Width::W16 => 0xffffu32,
            Width::W32 => u32::MAX,
        },
{
    max_char_for(options.compile & opt::UTF != 0, width)
}

/// The first code point above Unicode's. From here on every character has
/// upstream's dummy property record (32-bit library without UTF).
const ABOVE_UNICODE: u32 = 0x11_0000;

/// Inclusive code-point ranges, sorted and disjoint once normalized.
type Ranges = Vec<(u32, u32)>;

/// `\h`: horizontal white space (upstream's `HSPACE_LIST`).
#[allow(clippy::redundant_static_lifetimes)]
exec const HSPACE: &'static [(u32, u32)]
    ensures
        HSPACE@.len() == 9,
        wf(HSPACE@),
{
    &[
        (0x09, 0x09),
        (0x20, 0x20),
        (0xa0, 0xa0),
        (0x1680, 0x1680),
        (0x180e, 0x180e),
        (0x2000, 0x200a),
        (0x202f, 0x202f),
        (0x205f, 0x205f),
        (0x3000, 0x3000),
    ]
}
/// `\v`: vertical white space (upstream's `VSPACE_LIST`).
#[allow(clippy::redundant_static_lifetimes)]
exec const VSPACE: &'static [(u32, u32)]
    ensures
        VSPACE@.len() == 3,
        wf(VSPACE@),
{
    &[(0x0a, 0x0d), (0x85, 0x85), (0x2028, 0x2029)]
}
/// `[:xdigit:]` in UCP mode (`PT_PXXDIGIT`): Perl's two sets of hex digits.
#[allow(clippy::redundant_static_lifetimes)]
exec const XDIGIT_UCP: &'static [(u32, u32)]
    ensures
        XDIGIT_UCP@.len() == 6,
{
    &[
        (0x30, 0x39),
        (0x41, 0x46),
        (0x61, 0x66),
        (0xff10, 0xff19),
        (0xff21, 0xff26),
        (0xff41, 0xff46),
    ]
}
/// `\p{Xuc}` (`PT_UCNC`), which depends on the code point, not its record.
const XUC: [(u32, u32); 5] = [
    (0x24, 0x24),
    (0x40, 0x40),
    (0x60, 0x60),
    (0xa0, 0xd7ff),
    (0xe000, u32::MAX),
];

/// `\d`, `\s` and `\w` in the default tables, whose `ctypes` and `cbits`
/// agree on them (the test `default_type_sets` checks both).
#[allow(clippy::redundant_static_lifetimes)]
exec const DEFAULT_DIGIT: &'static [(u32, u32)]
    ensures
        DEFAULT_DIGIT@ == seq![(0x30u32, 0x39u32)],
{
    &[(0x30, 0x39)]
}
#[allow(clippy::redundant_static_lifetimes)]
exec const DEFAULT_SPACE: &'static [(u32, u32)]
    ensures
        DEFAULT_SPACE@.len() == 2,
        wf(DEFAULT_SPACE@),
{
    &[(0x09, 0x0d), (0x20, 0x20)]
}
#[allow(clippy::redundant_static_lifetimes)]
exec const DEFAULT_WORD: &'static [(u32, u32)]
    ensures
        DEFAULT_WORD@.len() == 4,
        wf(DEFAULT_WORD@),
{
    &[(0x30, 0x39), (0x41, 0x5a), (0x5f, 0x5f), (0x61, 0x7a)]
}

/// Domains up to this many characters are tested character by character
/// when a set is resolved within them.
const SMALL_DOMAIN: u64 = 4096;

fn ucp(options: OptionBits) -> (r: bool)
    ensures
        r == (options.compile & opt::UCP != 0),
{
    options.compile & opt::UCP != 0
}

/// A type escape is a Unicode property test: under UCP, unless the
/// `ASCII_BS*` bit `bit` keeps it ASCII.
fn unicode_type(options: OptionBits, bit: u32) -> (r: bool)
    ensures
        r == (options.compile & opt::UCP != 0 && options.extra & bit == 0),
{
    ucp(options) && options.extra & bit == 0
}


/// The error a failed allocation reports.
pub open spec fn heap_error(offset: usize) -> ParseError {
    ParseError { code: codes::ERROR_HEAP_FAILED, offset }
}

pub(crate) fn heap(offset: usize) -> (e: ParseError)
    ensures
        e == heap_error(offset),
{
    ParseError {
        code: codes::ERROR_HEAP_FAILED,
        offset,
    }
}

/// Pushes `x` onto `v` into room `reserve_one` made, so the push cannot
/// abort on an allocation failure (verus/theorems/HL5.md); the heap error
/// at `offset` when there is no room.
fn push_one<T>(v: &mut Vec<T>, x: T, offset: usize) -> (r: Result<(), ParseError>)
    ensures
        r is Ok ==> final(v)@ == old(v)@.push(x),
        r matches Err(e) ==> e == heap_error(offset) && final(v)@ == old(v)@,
{
    if crate::room::reserve_one(v).is_err() {
        return Err(heap(offset));
    }
    crate::room::push_within(v, x);
    Ok(())
}

/// Moves `v[at..]` into a new vector, in order, and truncates `v` to `at`
/// (`Vec::split_off`, whose new vector is allocated infallibly). The
/// elements need not be `Copy`, so they move twice, through a vector in
/// reverse, each into room reserved first; the heap error at `offset`
/// when there is none.
fn take_tail<T>(v: &mut Vec<T>, at: usize, offset: usize, Tracked(st): Tracked<&mut Steps>) -> (r: Result<Vec<T>, ParseError>)
    requires
        at <= old(v)@.len(),
    ensures
        r matches Ok(t) ==> t@.len() == old(v)@.len() - at && final(v)@.len() == at,
        r matches Ok(t) ==> t@ == old(v)@.subrange(at as int, old(v)@.len() as int) && final(v)@ == old(v)@.take(at as int),
        r matches Err(e) ==> e == heap_error(offset),
        final(st).n <= old(st).n + 2 * (old(v)@.len() - at) + 2,
{
    let ghost o = v@;
    let n = v.len() - at;
    let mut rev: Vec<T> = Vec::new();
    if crate::room::try_reserve_exact(&mut rev, n).is_err() {
        return Err(heap(offset));
    }
    let mut out: Vec<T> = Vec::new();
    if crate::room::try_reserve_exact(&mut out, n).is_err() {
        return Err(heap(offset));
    }
    loop
        invariant
            at <= v@.len(),
            v@.len() + rev@.len() == at + n,
            crate::room::spec_capacity(&rev) >= n,
            n == o.len() - at,
            crate::room::spec_capacity(&out) >= n,
            out@.len() == 0,
            v@ == o.take(v@.len() as int),
            forall|k: int| 0 <= k < rev@.len() ==> #[trigger] rev@[k] == o[o.len() - 1 - k],
            st.n <= old(st).n + rev@.len(),
        ensures
            v@.len() == at,
            rev@.len() == n,
            v@ == o.take(at as int),
            forall|k: int| 0 <= k < rev@.len() ==> #[trigger] rev@[k] == o[o.len() - 1 - k],
            st.n <= old(st).n + n,
        decreases v@.len(),
    {
        if v.len() <= at {
            break;
        }
        let ghost v0 = v@;
        let Some(x) = v.pop() else { break };
        proof {
            st.n = st.n + 1;
            assert(v@ =~= o.take(v@.len() as int));
            assert(x == o[v0.len() - 1]);
        }
        crate::room::push_within(&mut rev, x);
    }
    loop
        invariant_except_break
            st.n <= old(st).n + n + out@.len(),
        invariant
            out@.len() + rev@.len() == n,
            crate::room::spec_capacity(&out) >= n,
            n == o.len() - at,
            v@.len() == at,
            forall|k: int| 0 <= k < rev@.len() ==> #[trigger] rev@[k] == o[o.len() - 1 - k],
            forall|k: int| 0 <= k < out@.len() ==> #[trigger] out@[k] == o[at + k],
        ensures
            out@.len() == n,
            forall|k: int| 0 <= k < out@.len() ==> #[trigger] out@[k] == o[at + k],
            st.n <= old(st).n + 2 * n + 1,
        decreases rev@.len(),
    {
        let ghost r0 = rev@;
        let Some(x) = rev.pop() else {
            proof {
                st.n = st.n + 1;
            }
            break
        };
        proof {
            st.n = st.n + 1;
            assert(x == o[o.len() - 1 - (r0.len() - 1)]);
        }
        crate::room::push_within(&mut out, x);
    }
    proof {
        assert(out@ =~= o.subrange(at as int, o.len() as int));
    }
    Ok(out)
}

/// An AST that breaks its own invariants. The parser never builds one.
fn internal(offset: usize) -> (e: ParseError)
    ensures
        e.code == codes::ERROR_INTERNAL_BAD_CODE && e.offset == offset,
{
    ParseError {
        code: codes::ERROR_INTERNAL_BAD_CODE,
        offset,
    }
}

// ---- Range lists ----

// The meaning of a range list: `covers`, `in_range` and `wf` (ir/mod.rs).

/// PW6 (#1168): the most ranges a normalized list has. Each range starts
/// at least two past the start of the one before, and every start is a
/// `u32`, so at most `2^31` ([`lemma_wf_len`]); in UTF mode (code points)
/// at most `0x88000`, which the bound does not use.
#[verifier::inline]
pub(crate) open spec fn lcap() -> nat {
    0x8000_0000
}

/// The `i`th range of a normalized list starts at `2 i` or later.
proof fn lemma_wf_start(s: Seq<(u32, u32)>, i: int)
    requires
        wf(s),
        0 <= i < s.len(),
    ensures
        s[i].0 >= 2 * i,
    decreases i,
{
    if i > 0 {
        lemma_wf_start(s, i - 1);
        assert(s[i - 1].1 + 1 < s[i].0);
    }
}

/// A normalized list has at most [`lcap`] ranges.
pub(crate) proof fn lemma_wf_len(s: Seq<(u32, u32)>)
    requires
        wf(s),
    ensures
        s.len() <= lcap(),
{
    if s.len() > 0 {
        lemma_wf_start(s, s.len() - 1);
    }
}

/// A heap sort of a vector's elements, at most `usize::MAX` of them, takes
/// at most `132 n` rounds: `lg(n) <= 64`.
pub(crate) proof fn lemma_sort_lin(n: int)
    requires
        0 <= n <= usize::MAX,
    ensures
        0 <= crate::sort::sort_bound(n) <= 132 * n,
{
    vstd::arithmetic::power2::lemma2_to64();
    vstd::arithmetic::power2::lemma_pow2(64);
    vstd::arithmetic::logarithm::lemma_log_pow(2, 64);
    let top = vstd::arithmetic::power::pow(2, 64);
    vstd::arithmetic::logarithm::lemma_log_is_ordered(2, n, top);
    crate::sort::lemma_lg_mono(0, n);
    let l = crate::sort::lg(n);
    assert(0 <= l <= 64);
    assert(2 * n * (l + 2) <= 132 * n) by (nonlinear_arith)
        requires
            0 <= l <= 64,
            0 <= n,
    ;
    assert(0 <= 2 * n * (l + 2)) by (nonlinear_arith)
        requires
            0 <= l,
            0 <= n,
    ;
}

/// [`normalize_counted`] of a vector, its rounds within `134` per range
/// ([`lemma_sort_lin`]).
pub(crate) fn norm(v: &mut Ranges, max: u32, Tracked(st): Tracked<&mut Steps>)
    ensures
        normal(final(v)@, max),
        forall|c: int| #[trigger] covers(final(v)@, c) == (covers(old(v)@, c) && c <= max),
        final(v)@.len() <= old(v)@.len(),
        final(st).n <= old(st).n + 134 * old(v)@.len(),
{
    // (Read for the proof: a vector's length is a `usize`.)
    let _n = v.len();
    proof {
        lemma_sort_lin(_n as int);
    }
    normalize_counted(v, max, Tracked(st));
}

/// Every range of `s` ends at or below `max`.
pub open spec fn bounded(s: Seq<(u32, u32)>, max: u32) -> bool {
    forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).1 <= max
}

/// A normalized list within `0..=max`.
pub open spec fn normal(s: Seq<(u32, u32)>, max: u32) -> bool {
    wf(s) && bounded(s, max)
}

/// Sorted by start, then by end (the order of `(u32, u32)`).
pub(crate) open spec fn sorted(s: Seq<(u32, u32)>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < s.len() ==> (#[trigger] s[i]).0 < (#[trigger] s[j]).0 || (s[i].0 == s[j].0
            && s[i].1 <= s[j].1)
}

/// `s` with `r` pushed covers `c` just when `s` or `r` does.
pub proof fn lemma_covers_push(s: Seq<(u32, u32)>, r: (u32, u32))
    ensures
        forall|c: int| #[trigger] covers(s.push(r), c) == (covers(s, c) || in_range(r, c)),
{
    assert forall|c: int| #[trigger] covers(s.push(r), c) == (covers(s, c) || in_range(r, c)) by {
        if covers(s, c) {
            let i = choose|i: int| 0 <= i < s.len() && #[trigger] in_range(s[i], c);
            assert(s.push(r)[i] == s[i]);
        }
        if in_range(r, c) {
            assert(s.push(r)[s.len() as int] == r);
        }
        if covers(s.push(r), c) {
            let i = choose|i: int| 0 <= i < s.push(r).len() && #[trigger] in_range(s.push(r)[i], c);
            if i < s.len() {
                assert(s.push(r)[i] == s[i]);
            }
        }
    }
}

/// `s.take(n + 1)` is `s.take(n)` and `s[n]`.
pub(crate) proof fn lemma_covers_take(s: Seq<(u32, u32)>, n: int)
    requires
        0 <= n < s.len(),
    ensures
        forall|c: int|
            #[trigger] covers(s.take(n + 1), c) == (covers(s.take(n), c) || in_range(s[n], c)),
{
    assert(s.take(n + 1) =~= s.take(n).push(s[n]));
    lemma_covers_push(s.take(n), s[n]);
}

/// A permutation covers the same characters.
proof fn lemma_covers_perm(s: Seq<(u32, u32)>, t: Seq<(u32, u32)>)
    requires
        s.to_multiset() == t.to_multiset(),
    ensures
        forall|c: int| #[trigger] covers(s, c) == covers(t, c),
{
    s.to_multiset_ensures();
    t.to_multiset_ensures();
    assert forall|c: int| #[trigger] covers(s, c) == covers(t, c) by {
        if covers(s, c) {
            let i = choose|i: int| 0 <= i < s.len() && #[trigger] in_range(s[i], c);
            assert(s.contains(s[i]));
            assert(t.to_multiset().count(s[i]) > 0);
            assert(t.contains(s[i]));
            let j = choose|j: int| 0 <= j < t.len() && t[j] == s[i];
            assert(in_range(t[j], c));
        }
        if covers(t, c) {
            let i = choose|i: int| 0 <= i < t.len() && #[trigger] in_range(t[i], c);
            assert(t.contains(t[i]));
            assert(s.to_multiset().count(t[i]) > 0);
            assert(s.contains(t[i]));
            let j = choose|j: int| 0 <= j < s.len() && s[j] == t[i];
            assert(in_range(s[j], c));
        }
    }
}

/// Cloning a `(u32, u32)` copies it: the standard library's tuple `Clone`
/// impl clones each field, and `u32`'s clone is a copy. Verus takes tuple
/// `Clone` as built in and accepts no `assume_specification` for it, so
/// this is an axiom (SEAMS.md). vstd specifies `Vec::extend_from_slice`
/// with `cloned`.
#[cfg_attr(any(), discharged_by = "kani")]
broadcast axiom fn axiom_u32_pair_clone(x: (u32, u32), y: (u32, u32))
    ensures
        #[trigger] strictly_cloned(x, y) ==> y == x,
;

/// Sorts `v`: a permutation, in `(start, end)` order (`sort_unstable`'s
/// result, since ranges tie only when they are equal). PW10: at most
/// `n` steps for the check that it is sorted and the heap sort's
/// [`sort_bound`](crate::sort::sort_bound)`(n)`, `n` its length.
fn sort(v: &mut Ranges, Tracked(st): Tracked<&mut Steps>)
    ensures
        final(v)@.to_multiset() == old(v)@.to_multiset(),
        final(v)@.len() == old(v)@.len(),
        sorted(final(v)@),
        final(st).n <= old(st).n + old(v)@.len() + crate::sort::sort_bound(old(v)@.len() as int),
{
    proof {
        crate::sort::lemma_sort_bound_mono(0, v@.len() as int);
    }
    // A property's ranges, and sets built from pieces in order, are
    // sorted already: one pass instead of a heap sort.
    if is_sorted(v.as_slice(), Tracked(st)) {
        return;
    }
    crate::sort::heap_sort_counted(&crate::sort::PairOrder, v.as_mut_slice(), Tracked(st));
}

/// Whether `v` is in `(start, end)` order, each range against the next.
/// PW10: one step per pair looked at, fewer than its length.
fn is_sorted(v: &[(u32, u32)], Tracked(st): Tracked<&mut Steps>) -> (r: bool)
    ensures
        r ==> sorted(v@),
        final(st).n <= old(st).n + v@.len(),
{
    let mut i: usize = 1;
    while i < v.len()
        invariant
            1 <= i,
            forall|a: int, b: int|
                0 <= a < b < i && b < v@.len() ==> (#[trigger] v@[a]).0 < (#[trigger] v@[b]).0
                    || (v@[a].0 == v@[b].0 && v@[a].1 <= v@[b].1),
            i <= v@.len() || i == 1,
            st.n + 1 <= old(st).n + i,
        decreases v@.len() - i,
    {
        proof {
            st.n = st.n + 1;
        }
        let (p, q) = (v[i - 1], v[i]);
        if p.0 > q.0 || (p.0 == q.0 && p.1 > q.1) {
            return false;
        }
        proof {
            assert forall|a: int, b: int|
                0 <= a < b < i + 1 && b < v@.len() implies (#[trigger] v@[a]).0 < (#[trigger] v@[b]).0
                    || (v@[a].0 == v@[b].0 && v@[a].1 <= v@[b].1) by {
                if b == i && a < i - 1 {
                    assert(v@[a].0 < v@[i - 1].0 || (v@[a].0 == v@[i - 1].0 && v@[a].1 <= v@[i - 1].1));
                }
            }
        }
        i += 1;
    }
    true
}

/// An empty list with room for `n` ranges.
fn with_capacity(n: usize, offset: usize) -> (r: Result<Ranges, ParseError>)
    ensures
        r matches Ok(v) ==> v@ == Seq::<(u32, u32)>::empty() && crate::room::spec_capacity(&v) >= n,
        r matches Err(e) ==> e == heap_error(offset),
{
    let mut v = Vec::new();
    if crate::room::try_reserve(&mut v, n).is_err() {
        return Err(heap(offset));
    }
    Ok(v)
}

/// `ranges` as a list (clipped to `max`).
#[inline(always)]
// No caller since PW6 (#1168), which calls `ranges_of_counted`; kept,
// verified, because IC1's statement 3 is its contract.
#[allow(dead_code)]
fn ranges_of(ranges: &[(u32, u32)], max: u32, offset: usize) -> (r: Result<Ranges, ParseError>)
    ensures
        r matches Ok(v) ==> {
            &&& bounded(v@, max)
            &&& forall|c: int| #[trigger] covers(v@, c) == (covers(ranges@, c) && c <= max)
            &&& wf(ranges@) ==> wf(v@)
            &&& (forall|k: int| 0 <= k < ranges@.len() ==> (#[trigger] ranges@[k]).0 <= ranges@[k].1 <= max) ==> v@ == ranges@
        },
        r matches Err(e) ==> e == heap_error(offset),
{
    let tracked mut st = Steps { n: 0 };
    ranges_of_counted(ranges, max, offset, Tracked(&mut st))
}

/// [`ranges_of`], its rounds counted on `st` (#1168, PW6): one per range.
fn ranges_of_counted(ranges: &[(u32, u32)], max: u32, offset: usize, Tracked(st): Tracked<&mut Steps>) -> (r: Result<
    Ranges,
    ParseError,
>)
    ensures
        r matches Ok(v) ==> {
            &&& bounded(v@, max)
            &&& forall|c: int| #[trigger] covers(v@, c) == (covers(ranges@, c) && c <= max)
            &&& wf(ranges@) ==> wf(v@)
            &&& (forall|k: int| 0 <= k < ranges@.len() ==> (#[trigger] ranges@[k]).0 <= ranges@[k].1 <= max) ==> v@ == ranges@
            &&& v@.len() <= ranges@.len()
        },
        r matches Err(e) ==> e == heap_error(offset),
        final(st).n <= old(st).n + ranges@.len(),
{
    let mut v = with_capacity(ranges.len(), offset)?;
    let mut i: usize = 0;
    let ghost inside = forall|k: int| 0 <= k < ranges@.len() ==> (#[trigger] ranges@[k]).0 <= ranges@[k].1 <= max;
    while i < ranges.len()
        invariant
            i <= ranges@.len(),
            bounded(v@, max),
            forall|c: int| #[trigger] covers(v@, c) == (covers(ranges@.take(i as int), c) && c <= max),
            wf(ranges@) ==> wf(v@),
            wf(ranges@) && v@.len() > 0 ==> forall|k: int|
                i <= k < ranges@.len() ==> v@.last().1 + 1 < (#[trigger] ranges@[k]).0,
            inside == forall|k: int| 0 <= k < ranges@.len() ==> (#[trigger] ranges@[k]).0 <= ranges@[k].1 <= max,
            inside ==> v@ == ranges@.take(i as int),
            v@.len() <= i,
            crate::room::spec_capacity(&v) >= ranges@.len(),
            st.n <= old(st).n + i,
        decreases ranges@.len() - i,
    {
        let (lo, hi) = ranges[i];
        proof {
            st.n = st.n + 1;
            lemma_covers_take(ranges@, i as int);
        }
        if lo <= max {
            let ghost before = v@;
            crate::room::push_within(&mut v, (lo, if hi < max { hi } else { max }));
            proof {
                lemma_covers_push(before, (lo, if hi < max { hi } else { max }));
                if inside {
                    assert(ranges@[i as int].0 <= ranges@[i as int].1 <= max);
                    assert(ranges@.take(i + 1) =~= ranges@.take(i as int).push(ranges@[i as int]));
                }
            }
        } else {
            proof {
                if inside {
                    assert(ranges@[i as int].0 <= ranges@[i as int].1 <= max);
                }
            }
        }
        i += 1;
    }
    assert(ranges@.take(ranges@.len() as int) =~= ranges@);
    Ok(v)
}

/// Sorts `v`, merges overlapping and adjacent ranges, drops reversed ones
/// and clips to `max`. No allocation.
pub fn normalize(v: &mut Ranges, max: u32)
    ensures
        normal(final(v)@, max),
        forall|c: int| #[trigger] covers(final(v)@, c) == (covers(old(v)@, c) && c <= max),
{
    let tracked mut st = Steps { n: 0 };
    normalize_counted(v, max, Tracked(&mut st));
}

/// [`normalize`], its rounds counted (PW10): for `n` ranges, at most the
/// sort's ([`sort`]) and one per range merged, `2 n +
/// sort_bound(n)`, and it does not grow. (No spec function here names
/// that sum: one in this crate that calls `sort_bound` takes
/// `heap_sort_counted`'s proof past its rlimit.)
// Nested `if let`s, not a let chain, which Verus does not support.
#[allow(clippy::collapsible_if)]
pub fn normalize_counted(v: &mut Ranges, max: u32, Tracked(st): Tracked<&mut Steps>)
    ensures
        normal(final(v)@, max),
        forall|c: int| #[trigger] covers(final(v)@, c) == (covers(old(v)@, c) && c <= max),
        final(v)@.len() <= old(v)@.len(),
        final(st).n <= old(st).n + 2 * old(v)@.len() + crate::sort::sort_bound(old(v)@.len() as int),
{
    sort(v, Tracked(st));
    let ghost s = v@;
    proof {
        lemma_covers_perm(s, old(v)@);
    }
    let n = v.len();
    let ghost e = old(st).n + n + crate::sort::sort_bound(n as int);
    // `v[..w]` is the result so far, for `s[..r]`; `v[r..]` is untouched.
    let mut w: usize = 0;
    let mut r: usize = 0;
    while r < n
        invariant
            n == v@.len(),
            s.len() == n,
            sorted(s),
            w <= r <= n,
            forall|k: int| r <= k < n ==> #[trigger] v@[k] == s[k],
            normal(v@.take(w as int), max),
            forall|c: int|
                #[trigger] covers(v@.take(w as int), c) == (covers(s.take(r as int), c) && c <= max),
            w > 0 ==> forall|k: int| r <= k < n ==> v@[w - 1].0 <= (#[trigger] s[k]).0,
            st.n <= e + r,
        decreases n - r,
    {
        proof {
            st.n = st.n + 1;
        }
        if let Some(&(lo, hi)) = v.get(r) {
            proof {
                lemma_covers_take(s, r as int);
                assert(s[r as int] == (lo, hi));
            }
            if lo <= hi && lo <= max {
                let hi = if hi < max { hi } else { max };
                assert forall|c: int| #[trigger] in_range((lo, hi), c) == (in_range(s[r as int], c) && c <= max) by {}
                let ghost before = v@;
                let ghost w0 = w;
                let mut merged = false;
                if w > 0 {
                    if let Some(prev) = v.get_mut(w - 1) {
                        if lo <= prev.1.saturating_add(1) {
                            if prev.1 < hi {
                                prev.1 = hi;
                            }
                            merged = true;
                        }
                    }
                }
                if !merged {
                    if let Some(slot) = v.get_mut(w) {
                        *slot = (lo, hi);
                        w += 1;
                    }
                }
                proof {
                    let ghost new = (lo, hi);
                    if merged {
                        let p = w0 - 1;
                        let last = v@[p];
                        assert(v@.take(w as int) =~= before.take(p).push(last));
                        assert(before.take(w as int) =~= before.take(p).push(before[p]));
                        lemma_covers_push(before.take(p), last);
                        lemma_covers_push(before.take(p), before[p]);
                        assert(before.take(w as int)[p] == before[p]);
                        assert forall|c: int| #[trigger]
                            in_range(last, c) == (in_range(before[p], c) || in_range(new, c)) by {}
                        assert forall|c: int| #[trigger] covers(v@.take(w as int), c) == (covers(s.take(r + 1), c) && c <= max) by {
                            assert(covers(v@.take(w as int), c) == (covers(before.take(p), c) || in_range(last, c)));
                            assert(covers(before.take(w as int), c) == (covers(before.take(p), c) || in_range(before[p], c)));
                        }
                    } else {
                        assert(v@.take(w as int) =~= before.take(w0 as int).push(new));
                        lemma_covers_push(before.take(w0 as int), new);
                        assert forall|c: int| #[trigger] covers(v@.take(w as int), c) == (covers(s.take(r + 1), c) && c <= max) by {
                            assert(covers(v@.take(w as int), c) == (covers(before.take(w0 as int), c) || in_range(new, c)));
                        }
                        if w0 > 0 {
                            assert(before.take(w0 as int)[w0 - 1] == before[w0 - 1]);
                        }
                    }
                }
            } else {
                assert forall|c: int| #[trigger] covers(v@.take(w as int), c) == (covers(s.take(r + 1), c) && c <= max) by {}
            }
        }
        r += 1;
    }
    proof {
        assert(r == n);
        assert(s.take(n as int) =~= s);
    }
    v.truncate(w);
    assert(v@ =~= v@.take(w as int));
}


/// The union of two normalized lists.
// The tests' form (IC1's statement); compile calls `union_counted` (PW6).
#[cfg_attr(not(test), allow(dead_code))]
fn union(
    a: &[(u32, u32)],
    b: &[(u32, u32)],
    max: u32,
    offset: usize,
) -> (r: Result<Ranges, ParseError>)
    ensures
        r matches Ok(v) ==> {
            &&& normal(v@, max)
            &&& forall|c: int| #[trigger] covers(v@, c) == ((covers(a@, c) || covers(b@, c)) && c <= max)
        },
        r matches Err(e) ==> e == heap_error(offset),
{
    let tracked mut st = Steps { n: 0 };
    union_counted(a, b, max, offset, Tracked(&mut st))
}

/// [`union`], its rounds counted (PW6, #1168): the normalize of the two
/// lists' ranges ([`norm`]), the copy one step each (not counted, as
/// allocation is not).
fn union_counted(
    a: &[(u32, u32)],
    b: &[(u32, u32)],
    max: u32,
    offset: usize,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<Ranges, ParseError>)
    ensures
        r matches Ok(v) ==> {
            &&& normal(v@, max)
            &&& forall|c: int| #[trigger] covers(v@, c) == ((covers(a@, c) || covers(b@, c)) && c <= max)
            &&& v@.len() <= a@.len() + b@.len()
        },
        r matches Err(e) ==> e == heap_error(offset),
        final(st).n <= old(st).n + 134 * (a@.len() + b@.len()),
{
    let n = a.len().checked_add(b.len()).ok_or_else(|| -> (e: ParseError)
        ensures
            e == heap_error(offset),
        { heap(offset) })?;
    let mut v = with_capacity(n, offset)?;
    crate::room::extend_within(&mut v, a);
    crate::room::extend_within(&mut v, b);
    proof {
        broadcast use axiom_u32_pair_clone;

        assert(v@ =~= a@ + b@);
        lemma_covers_concat(a@, b@);
    }
    norm(&mut v, max, Tracked(st));
    Ok(v)
}

/// A one-range list covers its range.
proof fn lemma_covers_single(r: (u32, u32))
    ensures
        forall|s: Seq<(u32, u32)>, c: int| s == seq![r] ==> #[trigger] covers(s, c) == in_range(r, c),
{
    assert forall|s: Seq<(u32, u32)>, c: int| s == seq![r] implies #[trigger] covers(s, c) == in_range(r, c) by {
        if in_range(r, c) {
            assert(in_range(s[0], c));
        }
    }
}

/// The concatenation of two lists covers what either does.
proof fn lemma_covers_concat(a: Seq<(u32, u32)>, b: Seq<(u32, u32)>)
    ensures
        forall|c: int| #[trigger] covers(a + b, c) == (covers(a, c) || covers(b, c)),
{
    assert forall|c: int| #[trigger] covers(a + b, c) == (covers(a, c) || covers(b, c)) by {
        if covers(a, c) {
            let i = choose|i: int| 0 <= i < a.len() && #[trigger] in_range(a[i], c);
            assert((a + b)[i] == a[i]);
        }
        if covers(b, c) {
            let i = choose|i: int| 0 <= i < b.len() && #[trigger] in_range(b[i], c);
            assert((a + b)[a.len() + i] == b[i]);
        }
        if covers(a + b, c) {
            let i = choose|i: int| 0 <= i < (a + b).len() && #[trigger] in_range((a + b)[i], c);
            if i < a.len() {
                assert((a + b)[i] == a[i]);
            } else {
                assert((a + b)[i] == b[i - a.len()]);
            }
        }
    }
}

/// In a normalized list, the range that covers `c` is the one at or after
/// index `k` when `c` is at or after the start of `s[k]`.
proof fn lemma_covers_from(s: Seq<(u32, u32)>, k: int, c: int)
    requires
        wf(s),
        0 <= k < s.len(),
        covers(s, c),
        s[k].0 <= c,
    ensures
        exists|i: int| k <= i < s.len() && #[trigger] in_range(s[i], c),
{
    let i = choose|i: int| 0 <= i < s.len() && #[trigger] in_range(s[i], c);
    if i < k {
        assert(s[i].1 + 1 < s[k].0);
    }
}

/// A list's ranges lie within the characters it covers.
proof fn lemma_bounded_from_covers(s: Seq<(u32, u32)>, max: u32)
    requires
        wf(s),
        forall|c: int| #[trigger] covers(s, c) ==> c <= max,
    ensures
        bounded(s, max),
{
    assert forall|i: int| 0 <= i < s.len() implies (#[trigger] s[i]).1 <= max by {
        assert(in_range(s[i], s[i].1 as int));
        assert(covers(s, s[i].1 as int));
    }
}

/// The intersection of two normalized lists.
// A `loop` with `let`-`else`, not `while let`, which Verus does not support.
#[allow(clippy::while_let_loop)]
// The tests' form (IC1's statement); compile calls `intersect_counted` (PW6).
#[cfg_attr(not(test), allow(dead_code))]
fn intersect(a: &[(u32, u32)], b: &[(u32, u32)], offset: usize) -> (r: Result<Ranges, ParseError>)
    requires
        wf(a@),
        wf(b@),
    ensures
        r matches Ok(v) ==> {
            &&& wf(v@)
            &&& forall|c: int| #[trigger] covers(v@, c) == (covers(a@, c) && covers(b@, c))
            &&& forall|max: u32| bounded(a@, max) ==> #[trigger] bounded(v@, max)
        },
        r matches Err(e) ==> e == heap_error(offset),
{
    let tracked mut st = Steps { n: 0 };
    intersect_counted(a, b, offset, Tracked(&mut st))
}

/// [`intersect`], its rounds counted (PW6, #1168): one per range passed,
/// at most both lengths.
#[allow(clippy::while_let_loop)]
fn intersect_counted(a: &[(u32, u32)], b: &[(u32, u32)], offset: usize, Tracked(st): Tracked<&mut Steps>) -> (r: Result<
    Ranges,
    ParseError,
>)
    requires
        wf(a@),
        wf(b@),
    ensures
        r matches Ok(v) ==> {
            &&& wf(v@)
            &&& forall|c: int| #[trigger] covers(v@, c) == (covers(a@, c) && covers(b@, c))
            &&& forall|max: u32| bounded(a@, max) ==> #[trigger] bounded(v@, max)
        },
        r matches Err(e) ==> e == heap_error(offset),
        final(st).n <= old(st).n + a@.len() + b@.len(),
{
    let n = a.len().checked_add(b.len()).ok_or_else(|| -> (e: ParseError)
        ensures
            e == heap_error(offset),
        { heap(offset) })?;
    let mut v = with_capacity(n, offset)?;
    let (mut i, mut j) = (0usize, 0usize);
    loop
        invariant
            wf(a@),
            wf(b@),
            a@.len() <= usize::MAX,
            b@.len() <= usize::MAX,
            i <= a@.len(),
            j <= b@.len(),
            wf(v@),
            forall|c: int| #[trigger] covers(v@, c) ==> covers(a@, c) && covers(b@, c),
            forall|c: int|
                covers(a@, c) && covers(b@, c) && (covers(a@.take(i as int), c) || covers(
                    b@.take(j as int),
                    c,
                )) ==> #[trigger] covers(v@, c),
            v@.len() > 0 ==> ((i < a@.len() ==> v@.last().1 + 1 < a@[i as int].0) || (j < b@.len()
                ==> v@.last().1 + 1 < b@[j as int].0)),
            v@.len() <= i + j,
            crate::room::spec_capacity(&v) >= a@.len() + b@.len(),
            st.n <= old(st).n + i + j,
        ensures
            st.n <= old(st).n + a@.len() + b@.len(),
            i == a@.len() || j == b@.len(),
            wf(v@),
            forall|c: int| #[trigger] covers(v@, c) ==> covers(a@, c) && covers(b@, c),
            forall|c: int|
                covers(a@, c) && covers(b@, c) && (covers(a@.take(i as int), c) || covers(
                    b@.take(j as int),
                    c,
                )) ==> #[trigger] covers(v@, c),
        decreases a@.len() - i + b@.len() - j,
    {
        let Some(&(alo, ahi)) = a.get(i) else { break };
        let Some(&(blo, bhi)) = b.get(j) else { break };
        proof {
            st.n = st.n + 1;
        }
        let lo = if alo < blo { blo } else { alo };
        let hi = if ahi < bhi { ahi } else { bhi };
        let ghost before = v@;
        proof {
            lemma_covers_take(a@, i as int);
            lemma_covers_take(b@, j as int);
        }
        if lo <= hi {
            crate::room::push_within(&mut v, (lo, hi));
            proof {
                lemma_covers_push(before, (lo, hi));
                assert forall|c: int| #[trigger] in_range((lo, hi), c) implies covers(a@, c) && covers(b@, c) by {
                    assert(in_range(a@[i as int], c) && in_range(b@[j as int], c));
                }
            }
        }
        proof {
            // Every character of `a[i]` and `b[j]` in both lists is now
            // covered: the earlier ranges of the other list are done, and
            // its later ones start past the end of this one.
            assert forall|c: int|
                covers(a@, c) && covers(b@, c) && (in_range(a@[i as int], c) || in_range(
                    b@[j as int],
                    c,
                )) && (if ahi < bhi { in_range(a@[i as int], c) } else { in_range(b@[j as int], c) })
                implies #[trigger] covers(v@, c) by {
                if ahi < bhi {
                    if !in_range(b@[j as int], c) {
                        if c >= b@[j as int].0 {
                            lemma_covers_from(b@, j as int, c);
                            let k = choose|k: int| j <= k < b@.len() && #[trigger] in_range(b@[k], c);
                            assert(k != j);
                            assert(b@[j as int].1 + 1 < b@[k].0);
                        } else {
                            let k = choose|k: int| 0 <= k < b@.len() && #[trigger] in_range(b@[k], c);
                            if k >= j {
                                if k > j {
                                    assert(b@[j as int].1 + 1 < b@[k].0);
                                }
                            } else {
                                assert(b@.take(j as int)[k] == b@[k]);
                                assert(covers(b@.take(j as int), c));
                            }
                        }
                    } else {
                        assert(in_range((lo, hi), c));
                    }
                } else {
                    if !in_range(a@[i as int], c) {
                        if c >= a@[i as int].0 {
                            lemma_covers_from(a@, i as int, c);
                            let k = choose|k: int| i <= k < a@.len() && #[trigger] in_range(a@[k], c);
                            assert(k != i);
                            assert(a@[i as int].1 + 1 < a@[k].0);
                        } else {
                            let k = choose|k: int| 0 <= k < a@.len() && #[trigger] in_range(a@[k], c);
                            if k >= i {
                                if k > i {
                                    assert(a@[i as int].1 + 1 < a@[k].0);
                                }
                            } else {
                                assert(a@.take(i as int)[k] == a@[k]);
                                assert(covers(a@.take(i as int), c));
                            }
                        }
                    } else {
                        assert(in_range((lo, hi), c));
                    }
                }
            }
            if lo <= hi {
                assert(in_range(a@[i as int], lo as int) && in_range(b@[j as int], lo as int));
            }
        }
        if ahi < bhi {
            i += 1;
        } else {
            j += 1;
        }
    }
    proof {
        if i == a@.len() {
            assert(a@.take(i as int) =~= a@);
        } else {
            assert(b@.take(j as int) =~= b@);
        }
        assert forall|max: u32| bounded(a@, max) implies #[trigger] bounded(v@, max) by {
            assert forall|c: int| #[trigger] covers(v@, c) implies c <= max by {
                let k = choose|k: int| 0 <= k < a@.len() && #[trigger] in_range(a@[k], c);
            }
            lemma_bounded_from_covers(v@, max);
        }
    }
    Ok(v)
}

/// The complement of a normalized list within `0..=max`.
pub fn complement(ranges: &[(u32, u32)], max: u32, offset: usize) -> (r: Result<Ranges, ParseError>)
    requires
        wf(ranges@),
    ensures
        r matches Ok(v) ==> {
            &&& normal(v@, max)
            &&& forall|c: int| #[trigger] covers(v@, c) == (0 <= c <= max && !covers(ranges@, c))
        },
        r matches Err(e) ==> e == heap_error(offset),
{
    let tracked mut st = Steps { n: 0 };
    complement_counted(ranges, max, offset, Tracked(&mut st))
}

/// [`complement`], its rounds counted (PW10): at most one step per range
/// of `ranges`, and at most one range more than it.
// Nested `if let`s, not a let chain, which Verus does not support.
#[allow(clippy::collapsible_if)]
pub fn complement_counted(
    ranges: &[(u32, u32)],
    max: u32,
    offset: usize,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<Ranges, ParseError>)
    requires
        wf(ranges@),
    ensures
        r matches Ok(v) ==> {
            &&& normal(v@, max)
            &&& forall|c: int| #[trigger] covers(v@, c) == (0 <= c <= max && !covers(ranges@, c))
            &&& v@.len() <= ranges@.len() + 1
        },
        r matches Err(e) ==> e == heap_error(offset),
        final(st).n <= old(st).n + ranges@.len(),
{
    let n = ranges.len().checked_add(1).ok_or_else(|| -> (e: ParseError)
        ensures
            e == heap_error(offset),
        { heap(offset) })?;
    let mut out = with_capacity(n, offset)?;
    let mut next = Some(0u32);
    let mut i: usize = 0;
    // `s` is where the gap after `ranges[..i]` starts (past `u32::MAX`
    // when `next` is `None`).
    let ghost mut s: int = 0;
    while i < ranges.len()
        invariant_except_break
            st.n <= old(st).n + i,
        invariant
            wf(ranges@),
            i <= ranges@.len(),
            s == (if i == 0 { 0 } else { ranges@[i - 1].1 + 1 }),
            next == (if s <= u32::MAX { Some(s as u32) } else { None::<u32> }),
            normal(out@, max),
            out@.len() > 0 ==> out@.last().1 + 1 < s,
            forall|c: int| #[trigger] covers(out@, c) == (0 <= c < s && c <= max && !covers(ranges@, c)),
            out@.len() <= i,
            crate::room::spec_capacity(&out) >= ranges@.len() + 1,
            st.n <= old(st).n + ranges@.len(),
        ensures
            out@.len() <= ranges@.len(),
            crate::room::spec_capacity(&out) >= ranges@.len() + 1,
            normal(out@, max),
            next == (if s <= u32::MAX { Some(s as u32) } else { None::<u32> }),
            out@.len() > 0 ==> out@.last().1 + 1 < s,
            forall|c: int| #[trigger] covers(out@, c) == (0 <= c < s && c <= max && !covers(ranges@, c)),
            forall|c: int| s <= c <= max ==> !#[trigger] covers(ranges@, c),
            st.n <= old(st).n + ranges@.len(),
        decreases ranges@.len() - i,
    {
        proof {
            st.n = st.n + 1;
        }
        let (lo, hi) = ranges[i];
        let Some(start) = next else {
            proof {
                assert forall|c: int| s <= c <= max implies !#[trigger] covers(ranges@, c) by {}
            }
            break;
        };
        // No range of `ranges` covers a character from `s` to `lo - 1`;
        // the earlier ranges end before `s`, the later ones start after
        // `lo`.
        proof {
            assert forall|c: int| s <= c < lo implies !#[trigger] covers(ranges@, c) by {
                if covers(ranges@, c) {
                    let k = choose|k: int| 0 <= k < ranges@.len() && #[trigger] in_range(ranges@[k], c);
                    if k < i {
                        if k < i - 1 {
                            assert(ranges@[k].1 + 1 < ranges@[i - 1].0);
                        }
                    } else if k > i {
                        assert(ranges@[i as int].1 + 1 < ranges@[k].0);
                    }
                }
            }
        }
        if lo > max {
            proof {
                assert forall|c: int| s <= c <= max implies !#[trigger] covers(ranges@, c) by {}
            }
            break;
        }
        if lo > start {
            let ghost before = out@;
            crate::room::push_within(&mut out, (start, lo - 1));
            proof {
                lemma_covers_push(before, (start, (lo - 1) as u32));
            }
        }
        next = hi.checked_add(1);
        proof {
            let s1 = hi + 1;
            assert forall|c: int|
                #[trigger] covers(out@, c) == (0 <= c < s1 && c <= max && !covers(ranges@, c)) by {
                if lo <= c <= hi {
                    assert(in_range(ranges@[i as int], c));
                }
            }
            s = s1;
        }
        i += 1;
    }
    if let Some(start) = next {
        if start <= max {
            let ghost before = out@;
            crate::room::push_within(&mut out, (start, max));
            proof {
                lemma_covers_push(before, (start, max));
            }
        }
    }
    Ok(out)
}

/// The length of the ranges of `s`: for a normalized list, the number of
/// characters it covers.
pub(crate) open spec fn size_of(s: Seq<(u32, u32)>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        size_of(s.drop_last()) + (s.last().1 - s.last().0 + 1)
    }
}

/// A normalized list has at most `end + 1` characters, `end` its last one.
proof fn lemma_size_bound(s: Seq<(u32, u32)>)
    requires
        wf(s),
    ensures
        0 <= size_of(s),
        s.len() > 0 ==> size_of(s) <= s.last().1 + 1,
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        assert forall|i: int, j: int| 0 <= i < j < t.len() implies (#[trigger] t[i]).1 + 1 < (#[trigger] t[j]).0 by {
            assert(t[i] == s[i] && t[j] == s[j]);
        }
        lemma_size_bound(t);
        if t.len() > 0 {
            assert(t.last() == s[s.len() - 2]);
        }
    }
}

/// A prefix of a normalized list has at most its characters.
proof fn lemma_size_prefix(s: Seq<(u32, u32)>, k: int)
    requires
        wf(s),
        0 <= k <= s.len(),
    ensures
        size_of(s.take(k)) <= size_of(s),
    decreases s.len() - k,
{
    if k < s.len() {
        let t = s.take(k + 1);
        assert(t.drop_last() =~= s.take(k));
        assert(t.last() == s[k]);
        lemma_size_prefix(s, k + 1);
    } else {
        assert(s.take(k) =~= s);
    }
}

/// The number of characters in a normalized list.
// The tests' form (IC1's statement); compile calls `size_counted` (PW6).
#[cfg_attr(not(test), allow(dead_code))]
fn size(ranges: &[(u32, u32)]) -> (n: u64)
    requires
        wf(ranges@),
    ensures
        n == size_of(ranges@),
{
    let tracked mut st = Steps { n: 0 };
    size_counted(ranges, Tracked(&mut st))
}

/// [`size`], its rounds counted (PW6, #1168): one per range.
fn size_counted(ranges: &[(u32, u32)], Tracked(st): Tracked<&mut Steps>) -> (n: u64)
    requires
        wf(ranges@),
    ensures
        n == size_of(ranges@),
        final(st).n <= old(st).n + ranges@.len(),
{
    let mut n: u64 = 0;
    let mut i: usize = 0;
    while i < ranges.len()
        invariant
            wf(ranges@),
            i <= ranges@.len(),
            n == size_of(ranges@.take(i as int)),
            st.n <= old(st).n + i,
        decreases ranges@.len() - i,
    {
        proof {
            st.n = st.n + 1;
        }
        let (lo, hi) = ranges[i];
        proof {
            let t = ranges@.take(i as int + 1);
            assert(t.drop_last() =~= ranges@.take(i as int));
            assert forall|x: int, y: int| 0 <= x < y < t.len() implies (#[trigger] t[x]).1 + 1 < (#[trigger] t[y]).0 by {
                assert(t[x] == ranges@[x] && t[y] == ranges@[y]);
            }
            assert forall|x: int| 0 <= x < t.len() implies (#[trigger] t[x]).0 <= t[x].1 by {
                assert(t[x] == ranges@[x]);
            }
            lemma_size_bound(t);
        }
        n += u64::from(hi - lo) + 1;
        i += 1;
    }
    assert(ranges@.take(ranges@.len() as int) =~= ranges@);
    n
}

/// A character test that [`filter_counted`] runs (PW6, #1168): what it
/// answers (`holds`, exact when `ready`, as the closures `filter` took
/// before were) and the most steps one test takes.
pub(crate) trait CharTest {
    spec fn ready(&self) -> bool;

    spec fn holds(&self, c: u32) -> bool;

    spec fn cost(&self) -> nat;

    fn test(&self, c: u32, Tracked(st): Tracked<&mut Steps>) -> (r: bool)
        ensures
            self.ready() ==> r == self.holds(c),
            final(st).n <= old(st).n + self.cost(),
    ;
}

/// A property item's test, a lookup in the Unicode tables (one step).
pub(crate) struct PropTest(pub(crate) PropItem);

impl CharTest for PropTest {
    open spec fn ready(&self) -> bool {
        true
    }

    open spec fn holds(&self, c: u32) -> bool {
        self.0.spec_holds(c)
    }

    open spec fn cost(&self) -> nat {
        1
    }

    #[inline(always)]
    fn test(&self, c: u32, Tracked(st): Tracked<&mut Steps>) -> (r: bool) {
        proof {
            st.n = st.n + 1;
        }
        self.0.contains(c)
    }
}

/// Whether some item of a list of property items passes.
pub(crate) struct PropsTest<'a>(pub(crate) &'a [PropItem]);

impl<'a> CharTest for PropsTest<'a> {
    open spec fn ready(&self) -> bool {
        true
    }

    open spec fn holds(&self, c: u32) -> bool {
        super::props_hold(self.0@, c)
    }

    open spec fn cost(&self) -> nat {
        self.0@.len()
    }

    #[inline(always)]
    fn test(&self, c: u32, Tracked(st): Tracked<&mut Steps>) -> (r: bool) {
        super::props_contain_counted(self.0, c, Tracked(st))
    }
}

/// Membership in a set ([`ClassSet::contains`]), exact when its ranges are
/// normalized.
pub(crate) struct SetTest<'a>(pub(crate) &'a ClassSet);

impl<'a> CharTest for SetTest<'a> {
    open spec fn ready(&self) -> bool {
        wf(self.0.ranges@)
    }

    open spec fn holds(&self, c: u32) -> bool {
        self.0.spec_contains(c)
    }

    open spec fn cost(&self) -> nat {
        self.0.ranges@.len() + self.0.props@.len()
    }

    #[inline(always)]
    fn test(&self, c: u32, Tracked(st): Tracked<&mut Steps>) -> (r: bool) {
        self.0.contains_counted(c, Tracked(st))
    }
}

/// Whether a character is Cf (`cf_among`), a lookup (one step).
pub(crate) struct CfTest;

impl CharTest for CfTest {
    open spec fn ready(&self) -> bool {
        true
    }

    open spec fn holds(&self, c: u32) -> bool {
        cg_pcre2_unicode::props::spec_has_property(c, Property::Category(GeneralCategory::Cf))
    }

    open spec fn cost(&self) -> nat {
        1
    }

    #[inline(always)]
    fn test(&self, c: u32, Tracked(st): Tracked<&mut Steps>) -> (r: bool) {
        proof {
            st.n = st.n + 1;
        }
        has_property(c, Property::Category(GeneralCategory::Cf))
    }
}

/// The characters of `domain` (normalized, small) for which `test` holds.
#[cfg(test)]
fn filter<T: CharTest>(domain: &[(u32, u32)], offset: usize, test: &T) -> (r: Result<Ranges, ParseError>)
    requires
        wf(domain@),
{
    let tracked mut st = Steps { n: 0 };
    filter_counted(domain, offset, test, Tracked(&mut st))
}

/// The characters of `domain` (normalized, small) for which `test` holds.
/// PW6 (#1168): a step per range and, for each character, a step and the
/// test's.
// Nested `if let`s, not a let chain, which Verus does not support.
#[allow(clippy::collapsible_if)]
fn filter_counted<T: CharTest>(
    domain: &[(u32, u32)],
    offset: usize,
    test: &T,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<Ranges, ParseError>)
    requires
        wf(domain@),
    ensures
        r matches Ok(v) ==> {
            &&& wf(v@)
            &&& forall|c: u32| #[trigger] covers(v@, c as int) ==> covers(domain@, c as int)
            &&& test.ready() ==> forall|c: u32| #[trigger] covers(v@, c as int) ==> test.holds(c)
            &&& test.ready() ==> forall|c: u32|
                covers(domain@, c as int) && !#[trigger] covers(v@, c as int) ==> !test.holds(c)
            &&& forall|max: u32| bounded(domain@, max) ==> #[trigger] bounded(v@, max)
        },
        r matches Err(e) ==> e == heap_error(offset),
        final(st).n <= old(st).n + domain@.len() + size_of(domain@) * (1 + test.cost()),
{
    let ghost q: int = (1 + test.cost()) as int;
    let ghost ok = test.ready();
    let mut out: Ranges = Vec::new();
    let mut i: usize = 0;
    while i < domain.len()
        invariant
            wf(domain@),
            i <= domain@.len(),
            wf(out@),
            out@.len() > 0 && i < domain@.len() ==> out@.last().1 < domain@[i as int].0,
            forall|c: u32| #[trigger] covers(out@, c as int) ==> covers(domain@.take(i as int), c as int),
            ok == test.ready(),
            ok ==> forall|c: u32| #[trigger] covers(out@, c as int) ==> test.holds(c),
            ok ==> forall|c: u32|
                covers(domain@.take(i as int), c as int) && !#[trigger] covers(out@, c as int)
                    ==> !test.holds(c),
            q == 1 + test.cost(),
            0 <= size_of(domain@.take(i as int)),
            st.n <= old(st).n + i + size_of(domain@.take(i as int)) * q,
        decreases domain@.len() - i,
    {
        proof {
            st.n = st.n + 1;
        }
        let (lo, hi) = domain[i];
        let mut c = lo;
        let ghost done = size_of(domain@.take(i as int));
        proof {
            lemma_covers_take(domain@, i as int);
            let t = domain@.take(i as int + 1);
            assert(t.drop_last() =~= domain@.take(i as int));
            assert(t.last() == (lo, hi));
            lemma_size_prefix(domain@, i as int + 1);
        }
        loop
            invariant_except_break
                out@.len() > 0 ==> out@.last().1 < c,
                forall|d: u32| #[trigger]
                    covers(out@, d as int) ==> (covers(domain@.take(i as int), d as int) || lo <= d
                        < c),
                ok ==> forall|d: u32| #[trigger] covers(out@, d as int) ==> test.holds(d),
                ok ==> forall|d: u32|
                    (covers(domain@.take(i as int), d as int) || lo <= d < c) && !#[trigger] covers(
                        out@,
                        d as int,
                    ) ==> !test.holds(d),
                st.n <= old(st).n + i + 1 + (done + (c - lo)) * q,
            invariant
                ok == test.ready(),
                wf(domain@),
                i < domain@.len(),
                domain@[i as int] == (lo, hi),
                lo <= c <= hi,
                wf(out@),
                q == 1 + test.cost(),
                0 <= done,
                done + (hi - lo + 1) <= size_of(domain@),
            ensures
                wf(out@),
                out@.len() > 0 ==> out@.last().1 <= hi,
                forall|d: u32| #[trigger]
                    covers(out@, d as int) ==> covers(domain@.take(i as int + 1), d as int),
                ok ==> forall|d: u32| #[trigger] covers(out@, d as int) ==> test.holds(d),
                ok ==> forall|d: u32|
                    covers(domain@.take(i as int + 1), d as int) && !#[trigger] covers(
                        out@,
                        d as int,
                    ) ==> !test.holds(d),
                st.n <= old(st).n + i + 1 + (done + (hi - lo + 1)) * q,
            decreases hi - c,
        {
            let ghost before = out@;
            let ghost s0 = st.n;
            proof {
                st.n = st.n + 1;
            }
            let keep = test.test(c, Tracked(st));
            proof {
                let k = c - lo;
                assert((done + k) * q + q == (done + k + 1) * q) by (nonlinear_arith);
                assert((done + k + 1) * q <= size_of(domain@) * q) by (nonlinear_arith)
                    requires
                        done + k + 1 <= size_of(domain@),
                        q >= 0,
                ;
            }
            if keep {
                let mut extended = false;
                if let Some(last) = out.last_mut() {
                    if last.1.checked_add(1) == Some(c) {
                        last.1 = c;
                        extended = true;
                    }
                }
                if !extended {
                    push_one(&mut out, (c, c), offset)?;
                }
                proof {
                    let n = before.len();
                    if extended {
                        let last = before[n - 1];
                        assert(out@ =~= before.take(n - 1).push((last.0, c)));
                        assert(before =~= before.take(n - 1).push(last));
                        lemma_covers_push(before.take(n - 1), (last.0, c));
                        lemma_covers_push(before.take(n - 1), last);
                        assert forall|d: int| #[trigger] in_range((last.0, c), d) == (in_range(last, d) || d == c) by {}
                        assert forall|d: int| #[trigger] covers(out@, d) == (covers(before, d) || d == c) by {
                            assert(covers(out@, d) == (covers(before.take(n - 1), d) || in_range((last.0, c), d)));
                            assert(covers(before, d) == (covers(before.take(n - 1), d) || in_range(last, d)));
                        }
                    } else {
                        assert(out@ =~= before.push((c, c)));
                        lemma_covers_push(before, (c, c));
                        assert forall|d: int| #[trigger] covers(out@, d) == (covers(before, d) || d == c) by {
                            assert(covers(out@, d) == (covers(before, d) || in_range((c, c), d)));
                        }
                    }
                }
            }
            proof {
                // `c` is done: it is covered exactly when `test` held.
                if keep {
                    assert(covers(out@, c as int));
                }
                assert forall|d: u32| #[trigger]
                    covers(out@, d as int) implies (covers(domain@.take(i as int), d as int) || lo
                        <= d <= c) && (ok ==> test.holds(d)) by {
                    if d != c {
                        assert(covers(before, d as int));
                    }
                }
                assert forall|d: u32|
                    ok && (covers(domain@.take(i as int), d as int) || lo <= d <= c) && !#[trigger] covers(
                        out@,
                        d as int,
                    ) implies !test.holds(d) by {
                    if d != c {
                        assert(!covers(before, d as int));
                    }
                }
                lemma_covers_take(domain@, i as int);
            }
            if c >= hi {
                break;
            }
            c += 1;
        }
        proof {
            let t = domain@.take(i as int + 1);
            assert(t.drop_last() =~= domain@.take(i as int));
            assert(t.last() == (lo, hi));
            assert(size_of(t) == done + (hi - lo + 1));
        }
        i += 1;
    }
    proof {
        assert(domain@.take(domain@.len() as int) =~= domain@);
        assert forall|max: u32| bounded(domain@, max) implies #[trigger] bounded(out@, max) by {
            assert forall|c: int| #[trigger] covers(out@, c) implies c <= max by {
                let k = choose|k: int| 0 <= k < out@.len() && #[trigger] in_range(out@[k], c);
                assert(covers(out@, c as u32 as int));
                let m = choose|m: int| 0 <= m < domain@.len() && #[trigger] in_range(domain@[m], c);
            }
            lemma_bounded_from_covers(out@, max);
        }
    }
    Ok(out)
}

/// A copy of `set`, or `ERROR_HEAP_FAILED`.
fn clone_set(set: &ClassSet, offset: usize) -> (r: Result<ClassSet, ParseError>)
    ensures
        r matches Ok(s) ==> s.ranges@ == set.ranges@ && s.props@.len() == set.props@.len() && s.negated == set.negated,
        r matches Err(e) ==> e == heap_error(offset),
{
    let mut props = Vec::new();
    if crate::room::try_reserve_exact(&mut props, set.props.len()).is_err() {
        return Err(heap(offset));
    }
    crate::room::extend_within(&mut props, set.props.as_slice());
    let mut ranges = Vec::new();
    if crate::room::try_reserve_exact(&mut ranges, set.ranges.len()).is_err() {
        return Err(heap(offset));
    }
    crate::room::extend_within(&mut ranges, set.ranges.as_slice());
    proof {
        broadcast use axiom_u32_pair_clone;

        assert(ranges@ =~= set.ranges@);
    }
    Ok(ClassSet {
        ranges,
        props,
        negated: set.negated,
    })
}


// ---- Property expansion ----

/// What every class of one pattern shares: the character tables, the
/// code-unit width, and data built on first use.
#[derive(Debug)]
pub(crate) struct Cache<'t> {
    /// The character tables in force.
    pub(crate) tables: Tables<'t>,
    /// The width of the library the pattern is compiled for.
    pub(crate) width: Width,
    /// Runs of code points with the same property record: each run's
    /// first code point, in order, from 0, the last one from
    /// [`ABOVE_UNICODE`] (the dummy record) up to `u32::MAX`.
    pub(crate) runs: Option<Vec<(u32, &'static Record)>>,
    /// The characters that have a case (`case::fold_ranges`).
    pub(crate) cased: CasedChars,
    /// The sets of the character types and POSIX classes built so far, by
    /// what they depend on. A pattern has few distinct ones, so a list is
    /// enough.
    pub(crate) sets: Vec<(SetKey, ClassSet)>,
}

/// What the set of a character type or POSIX class depends on besides the
/// tables: the item and the option bits that change its meaning.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SetKey {
    Type {
        t: CharType,
        in_class: bool,
        options: OptionBits,
    },
    Posix {
        class: PosixClass,
        negated: bool,
        options: OptionBits,
    },
}

/// The distinct memo keys there can be (#1168, PW6): [`key_code`] files
/// each under a number below this.
pub(crate) open spec fn keys() -> nat {
    2048
}

/// A memo key's option bits are the ones [`char_type_set`] or
/// [`posix_set`] keeps for it.
pub(crate) open spec fn key_ok(k: SetKey) -> bool {
    match k {
        SetKey::Type { options, .. } => options.compile & !(0x8_0000u32 | 0x2_0000u32) == 0
            && options.extra & !(0x100u32 | 0x200u32 | 0x400u32) == 0,
        SetKey::Posix { options, .. } => options.compile & !(0x8_0000u32 | 0x2_0000u32 | 0x8u32) == 0
            && options.extra & !(0x800u32 | 0x1000u32) == 0,
    }
}

/// The memo's keys are well formed and distinct.
pub(crate) open spec fn memo_ok(s: Seq<(SetKey, ClassSet)>) -> bool {
    &&& forall|i: int| 0 <= i < s.len() ==> key_ok(#[trigger] s[i].0)
    &&& forall|i: int, j: int| 0 <= i < j < s.len() ==> (#[trigger] s[i]).0 != (#[trigger] s[j]).0
    &&& forall|i: int| 0 <= i < s.len() ==> set_small(#[trigger] s[i].1)
    &&& forall|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0 is Type ==> wf(s[i].1.ranges@)
}

/// PW6 (#1168): a character type's or POSIX class's set is small: at most
/// [`lcap`] ranges (it is normalized, or a short list) and six property
/// items.
pub(crate) open spec fn set_small(s: ClassSet) -> bool {
    s.ranges@.len() <= lcap() && s.props@.len() <= 6
}

/// 1 for `true`.
spec fn flag(b: bool) -> u32 {
    if b {
        1
    } else {
        0
    }
}

/// A character type's number.
spec fn type_code(t: CharType) -> u32 {
    match t {
        CharType::Digit => 0,
        CharType::NotDigit => 1,
        CharType::Space => 2,
        CharType::NotSpace => 3,
        CharType::Word => 4,
        CharType::NotWord => 5,
        CharType::HSpace => 6,
        CharType::NotHSpace => 7,
        CharType::VSpace => 8,
        CharType::NotVSpace => 9,
        CharType::Newline => 10,
        CharType::NotNewline => 11,
        CharType::ExtendedGrapheme => 12,
        CharType::CodeUnit => 13,
    }
}

/// [`type_code`], computed.
fn type_num(t: CharType) -> (r: u32)
    ensures
        r == type_code(t),
{
    match t {
        CharType::Digit => 0,
        CharType::NotDigit => 1,
        CharType::Space => 2,
        CharType::NotSpace => 3,
        CharType::Word => 4,
        CharType::NotWord => 5,
        CharType::HSpace => 6,
        CharType::NotHSpace => 7,
        CharType::VSpace => 8,
        CharType::NotVSpace => 9,
        CharType::Newline => 10,
        CharType::NotNewline => 11,
        CharType::ExtendedGrapheme => 12,
        CharType::CodeUnit => 13,
    }
}

/// [`posix_code`], computed.
fn posix_num(c: PosixClass) -> (r: u32)
    ensures
        r == posix_code(c),
{
    match c {
        PosixClass::Alpha => 0,
        PosixClass::Lower => 1,
        PosixClass::Upper => 2,
        PosixClass::Alnum => 3,
        PosixClass::Ascii => 4,
        PosixClass::Blank => 5,
        PosixClass::Cntrl => 6,
        PosixClass::Digit => 7,
        PosixClass::Graph => 8,
        PosixClass::Print => 9,
        PosixClass::Punct => 10,
        PosixClass::Space => 11,
        PosixClass::Word => 12,
        PosixClass::Xdigit => 13,
    }
}

/// `a == b` (the derived `PartialEq`), field by field.
fn key_eq(a: &SetKey, b: &SetKey) -> (r: bool)
    ensures
        r == (*a == *b),
{
    match (a, b) {
        (
            SetKey::Type { t: ta, in_class: ia, options: oa },
            SetKey::Type { t: tb, in_class: ib, options: ob },
        ) => type_num(*ta) == type_num(*tb) && *ia == *ib && oa.compile == ob.compile && oa.extra == ob.extra,
        (
            SetKey::Posix { class: ca, negated: na, options: oa },
            SetKey::Posix { class: cb, negated: nb, options: ob },
        ) => posix_num(*ca) == posix_num(*cb) && *na == *nb && oa.compile == ob.compile && oa.extra == ob.extra,
        _ => false,
    }
}

/// A POSIX class's number.
spec fn posix_code(c: PosixClass) -> u32 {
    match c {
        PosixClass::Alpha => 0,
        PosixClass::Lower => 1,
        PosixClass::Upper => 2,
        PosixClass::Alnum => 3,
        PosixClass::Ascii => 4,
        PosixClass::Blank => 5,
        PosixClass::Cntrl => 6,
        PosixClass::Digit => 7,
        PosixClass::Graph => 8,
        PosixClass::Print => 9,
        PosixClass::Punct => 10,
        PosixClass::Space => 11,
        PosixClass::Word => 12,
        PosixClass::Xdigit => 13,
    }
}

/// Seven fields, the first below 16 and the others bits, in bits 0 to 3
/// and 4 to 9.
spec fn pack(a0: u32, a1: u32, a2: u32, a3: u32, a4: u32, a5: u32, a6: u32) -> u32 {
    a0 | a1 << 4u32 | a2 << 5u32 | a3 << 6u32 | a4 << 7u32 | a5 << 8u32 | a6 << 9u32
}

/// A memo key's number, below [`keys`]: the item in bits 0 to 3, then a
/// bit for `in_class` or `negated` and one for each option bit the key
/// keeps, and 1024 more for a POSIX class.
spec fn key_code(k: SetKey) -> int {
    match k {
        SetKey::Type { t, in_class, options } => pack(
            type_code(t),
            flag(in_class),
            flag(options.compile & 0x8_0000u32 != 0),
            flag(options.compile & 0x2_0000u32 != 0),
            flag(options.extra & 0x100u32 != 0),
            flag(options.extra & 0x200u32 != 0),
            flag(options.extra & 0x400u32 != 0),
        ) as int,
        SetKey::Posix { class, negated, options } => 1024 + pack(
            posix_code(class),
            flag(negated),
            flag(options.compile & 0x8_0000u32 != 0),
            flag(options.compile & 0x2_0000u32 != 0),
            flag(options.compile & 0x8u32 != 0),
            flag(options.extra & 0x800u32 != 0),
            flag(options.extra & 0x1000u32 != 0),
        ) as int,
    }
}

/// [`pack`] is below 1024, and tells its fields apart.
proof fn lemma_pack(
    a0: u32, a1: u32, a2: u32, a3: u32, a4: u32, a5: u32, a6: u32,
    b0: u32, b1: u32, b2: u32, b3: u32, b4: u32, b5: u32, b6: u32,
)
    requires
        a0 < 16 && a1 < 2 && a2 < 2 && a3 < 2 && a4 < 2 && a5 < 2 && a6 < 2,
        b0 < 16 && b1 < 2 && b2 < 2 && b3 < 2 && b4 < 2 && b5 < 2 && b6 < 2,
    ensures
        pack(a0, a1, a2, a3, a4, a5, a6) < 1024,
        pack(a0, a1, a2, a3, a4, a5, a6) == pack(b0, b1, b2, b3, b4, b5, b6) ==> a0 == b0 && a1 == b1 && a2 == b2
            && a3 == b3 && a4 == b4 && a5 == b5 && a6 == b6,
{
    assert(a0 < 16 && a1 < 2 && a2 < 2 && a3 < 2 && a4 < 2 && a5 < 2 && a6 < 2 ==> (a0 | a1 << 4u32 | a2 << 5u32 | a3
        << 6u32 | a4 << 7u32 | a5 << 8u32 | a6 << 9u32) < 1024) by (bit_vector);
    assert(a0 < 16 && a1 < 2 && a2 < 2 && a3 < 2 && a4 < 2 && a5 < 2 && a6 < 2 && b0 < 16 && b1 < 2 && b2 < 2 && b3 < 2
        && b4 < 2 && b5 < 2 && b6 < 2 && (a0 | a1 << 4u32 | a2 << 5u32 | a3 << 6u32 | a4 << 7u32 | a5 << 8u32 | a6
        << 9u32) == (b0 | b1 << 4u32 | b2 << 5u32 | b3 << 6u32 | b4 << 7u32 | b5 << 8u32 | b6 << 9u32) ==> a0 == b0
        && a1 == b1 && a2 == b2 && a3 == b3 && a4 == b4 && a5 == b5 && a6 == b6) by (bit_vector);
}

/// `x` masked by `m` is within `m`.
proof fn lemma_within(x: u32, m: u32)
    ensures
        (x & m) & !m == 0,
{
    assert((x & m) & !m == 0) by (bit_vector);
}

/// One of the option bits a memo key keeps.
spec fn key_bit(x: u32) -> bool {
    x == 0x8 || x == 0x2_0000 || x == 0x8_0000 || x == 0x100 || x == 0x200 || x == 0x400 || x == 0x800 || x == 0x1000
}

/// Two values within the bits `x` and `y` are the same when each bit is.
proof fn lemma_masked2(c: u32, d: u32, x: u32, y: u32)
    requires
        c & !(x | y) == 0,
        d & !(x | y) == 0,
        (c & x != 0) == (d & x != 0),
        (c & y != 0) == (d & y != 0),
        key_bit(x),
        key_bit(y),
    ensures
        c == d,
{
    assert(c & !(x | y) == 0 && d & !(x | y) == 0 && (c & x != 0) == (d & x != 0) && (c & y != 0) == (d & y != 0) && (x
        == 0x8 || x == 0x2_0000 || x == 0x8_0000 || x == 0x100 || x == 0x200 || x == 0x400 || x == 0x800 || x
        == 0x1000) && (y == 0x8 || y == 0x2_0000 || y == 0x8_0000 || y == 0x100 || y == 0x200 || y == 0x400 || y
        == 0x800 || y == 0x1000) ==> c == d) by (bit_vector);
}

/// Two values within the bits `x`, `y` and `z` are the same when each bit
/// is.
proof fn lemma_masked3(c: u32, d: u32, x: u32, y: u32, z: u32)
    requires
        c & !(x | y | z) == 0,
        d & !(x | y | z) == 0,
        (c & x != 0) == (d & x != 0),
        (c & y != 0) == (d & y != 0),
        (c & z != 0) == (d & z != 0),
        key_bit(x),
        key_bit(y),
        key_bit(z),
    ensures
        c == d,
{
    assert(c & !(x | y | z) == 0 && d & !(x | y | z) == 0 && (c & x != 0) == (d & x != 0) && (c & y != 0) == (d & y
        != 0) && (c & z != 0) == (d & z != 0) && (x == 0x8 || x == 0x2_0000 || x == 0x8_0000 || x == 0x100 || x
        == 0x200 || x == 0x400 || x == 0x800 || x == 0x1000) && (y == 0x8 || y == 0x2_0000 || y == 0x8_0000 || y
        == 0x100 || y == 0x200 || y == 0x400 || y == 0x800 || y == 0x1000) && (z == 0x8 || z == 0x2_0000 || z
        == 0x8_0000 || z == 0x100 || z == 0x200 || z == 0x400 || z == 0x800 || z == 0x1000) ==> c == d)
        by (bit_vector);
}

/// A key's number is in its kind's half: below 1024 for a type, from
/// 1024 up for a POSIX class.
proof fn lemma_code_range(k: SetKey)
    ensures
        k is Type ==> 0 <= key_code(k) < 1024,
        k is Posix ==> 1024 <= key_code(k) < keys(),
{
    match k {
        SetKey::Type { t, in_class, options } => {
            lemma_pack(
                type_code(t), flag(in_class), flag(options.compile & 0x8_0000u32 != 0), flag(options.compile & 0x2_0000u32 != 0),
                flag(options.extra & 0x100u32 != 0), flag(options.extra & 0x200u32 != 0),
                flag(options.extra & 0x400u32 != 0),
                0, 0, 0, 0, 0, 0, 0,
            );
        },
        SetKey::Posix { class, negated, options } => {
            lemma_pack(
                posix_code(class), flag(negated), flag(options.compile & 0x8_0000u32 != 0),
                flag(options.compile & 0x2_0000u32 != 0), flag(options.compile & 0x8u32 != 0),
                flag(options.extra & 0x800u32 != 0), flag(options.extra & 0x1000u32 != 0),
                0, 0, 0, 0, 0, 0, 0,
            );
        },
    }
}

/// Well-formed keys have numbers below [`keys`], distinct for distinct
/// keys.
proof fn lemma_key_code(a: SetKey, b: SetKey)
    requires
        key_ok(a),
        key_ok(b),
    ensures
        0 <= key_code(a) < keys(),
        key_code(a) == key_code(b) ==> a == b,
{
    lemma_code_range(a);
    lemma_code_range(b);
    if a is Type && b is Type {
        lemma_key_code_type(a, b);
    } else if a is Posix && b is Posix {
        lemma_key_code_posix(a, b);
    }
}

/// [`lemma_key_code`] for two types (its own function, for the solver's
/// resource limit).
proof fn lemma_key_code_type(a: SetKey, b: SetKey)
    requires
        key_ok(a),
        key_ok(b),
        a is Type,
        b is Type,
    ensures
        key_code(a) == key_code(b) ==> a == b,
{
    match (a, b) {
        (SetKey::Type { t: ta, in_class: ia, options: oa }, SetKey::Type { t: tb, in_class: ib, options: ob }) => {
            lemma_pack(
                type_code(ta), flag(ia), flag(oa.compile & 0x8_0000u32 != 0), flag(oa.compile & 0x2_0000u32 != 0),
                flag(oa.extra & 0x100u32 != 0), flag(oa.extra & 0x200u32 != 0),
                flag(oa.extra & 0x400u32 != 0),
                type_code(tb), flag(ib), flag(ob.compile & 0x8_0000u32 != 0), flag(ob.compile & 0x2_0000u32 != 0),
                flag(ob.extra & 0x100u32 != 0), flag(ob.extra & 0x200u32 != 0),
                flag(ob.extra & 0x400u32 != 0),
            );
            if key_code(a) == key_code(b) {
                lemma_masked2(oa.compile, ob.compile, 0x8_0000u32, 0x2_0000u32);
                lemma_masked3(oa.extra, ob.extra, 0x100u32, 0x200u32, 0x400u32);
                assert(oa == ob);
                assert(ta == tb);
            }
        },
        _ => {},
    }
}

/// [`lemma_key_code`] for two POSIX classes (its own function, for the
/// solver's resource limit).
proof fn lemma_key_code_posix(a: SetKey, b: SetKey)
    requires
        key_ok(a),
        key_ok(b),
        a is Posix,
        b is Posix,
    ensures
        key_code(a) == key_code(b) ==> a == b,
{
    match (a, b) {
        (SetKey::Posix { class: ca, negated: na, options: oa }, SetKey::Posix { class: cb, negated: nb, options: ob }) => {
            lemma_pack(
                posix_code(ca), flag(na), flag(oa.compile & 0x8_0000u32 != 0), flag(oa.compile & 0x2_0000u32 != 0),
                flag(oa.compile & 0x8u32 != 0), flag(oa.extra & 0x800u32 != 0),
                flag(oa.extra & 0x1000u32 != 0),
                posix_code(cb), flag(nb), flag(ob.compile & 0x8_0000u32 != 0), flag(ob.compile & 0x2_0000u32 != 0),
                flag(ob.compile & 0x8u32 != 0), flag(ob.extra & 0x800u32 != 0),
                flag(ob.extra & 0x1000u32 != 0),
            );
            if key_code(a) == key_code(b) {
                lemma_masked3(oa.compile, ob.compile, 0x8_0000u32, 0x2_0000u32, 0x8u32);
                lemma_masked2(oa.extra, ob.extra, 0x800u32, 0x1000u32);
                assert(oa == ob);
                assert(ca == cb);
            }
        },
        _ => {},
    }
}

/// The memo holds at most [`keys`] sets: its keys are distinct, so their
/// numbers are, each below [`keys`].
proof fn lemma_memo_len(s: Seq<(SetKey, ClassSet)>)
    requires
        memo_ok(s),
    ensures
        s.len() <= keys(),
{
    let c = Seq::new(s.len(), |i: int| key_code(s[i].0) as int);
    assert forall|i: int, j: int| 0 <= i < c.len() && 0 <= j < c.len() && i != j implies c[i] != c[j] by {
        lemma_key_code(s[i].0, s[j].0);
        if i < j {
            assert(s[i].0 != s[j].0);
        } else {
            assert(s[j].0 != s[i].0);
        }
    }
    assert forall|i: int| 0 <= i < c.len() implies 0 <= #[trigger] c[i] < keys() by {
        lemma_key_code(s[i].0, s[i].0);
    }
    lemma_pigeon(c, keys() as int);
}

/// Distinct numbers below `k` are at most `k`.
proof fn lemma_pigeon(c: Seq<int>, k: int)
    requires
        0 <= k,
        forall|i: int| 0 <= i < c.len() ==> 0 <= #[trigger] c[i] < k,
        forall|i: int, j: int| 0 <= i < c.len() && 0 <= j < c.len() && i != j ==> c[i] != c[j],
    ensures
        c.len() <= k,
    decreases k,
{
    if k == 0 {
        if c.len() > 0 {
            assert(0 <= c[0] < k);
        }
    } else if exists|i: int| 0 <= i < c.len() && c[i] == k - 1 {
        let i = choose|i: int| 0 <= i < c.len() && c[i] == k - 1;
        let d = c.remove(i);
        assert forall|x: int| 0 <= x < d.len() implies 0 <= #[trigger] d[x] < k - 1 by {
            let y = if x < i { x } else { x + 1 };
            assert(d[x] == c[y] && y != i);
        }
        assert forall|x: int, y: int| 0 <= x < d.len() && 0 <= y < d.len() && x != y implies d[x] != d[y] by {
            let xx = if x < i { x } else { x + 1 };
            let yy = if y < i { y } else { y + 1 };
            assert(d[x] == c[xx] && d[y] == c[yy]);
        }
        lemma_pigeon(d, k - 1);
    } else {
        assert forall|x: int| 0 <= x < c.len() implies 0 <= #[trigger] c[x] < k - 1 by {
            assert(c[x] != k - 1);
        }
        lemma_pigeon(c, k - 1);
    }
}

/// Run starts in increasing order from 0, each a code point.
pub(crate) open spec fn runs_wf(r: Seq<(u32, &'static Record)>) -> bool {
    &&& r.len() > 0 ==> r[0].0 == 0
    &&& forall|i: int, j: int| 0 <= i < j < r.len() ==> (#[trigger] r[i]).0 < (#[trigger] r[j]).0
    &&& forall|i: int| 0 <= i < r.len() ==> (#[trigger] r[i]).0 <= 0x11_0000
}

/// [`record_runs`] collected into a vector, one `try_reserve` per run;
/// `ERROR_HEAP_FAILED` at `offset` if one fails. The walk's first run
/// starts at 0, and each starts past the one before at a code point
/// (`RecordRuns::next_run`).
#[inline(always)]
fn collect_runs(offset: usize, Tracked(st): Tracked<&mut Steps>) -> (r: Result<Vec<(u32, &'static Record)>, ParseError>)
    ensures
        r matches Ok(v) ==> v@.len() > 0 && runs_wf(v@) && forall|i: int| 0 <= i < v@.len() ==> (#[trigger] v@[i]).0 <= 0x10_ffff,
        r matches Err(e) ==> e == heap_error(offset),
        final(st).n <= old(st).n + 0x11_0080,
{
    let mut runs: Vec<(u32, &'static Record)> = Vec::new();
    // (A `for run in record_runs()` loop.)
    let mut walk = record_runs();
    proof {
        walk.lemma_at_bounded();
    }
    while let Some(run) = walk.next_run()
        invariant_except_break
            walk.wf(),
            runs@.len() == 0 ==> walk.fresh(),
            runs@.len() > 0 ==> runs@.last().0 < walk.at(),
            st.n <= old(st).n + walk.at(),
        invariant
            runs_wf(runs@),
            forall|i: int| 0 <= i < runs@.len() ==> (#[trigger] runs@[i]).0 <= 0x10_ffff,
            st.n <= old(st).n + 0x11_0080,
        ensures
            runs@.len() > 0,
        decreases 0x11_0080 - walk.at(),
    {
        // A step per run: each starts past the one before.
        proof {
            walk.lemma_at_bounded();
            st.n = st.n + 1;
        }
        push_one(&mut runs, run, offset)?;
    }
    Ok(runs)
}

/// A run list has at most `0x11_0001` runs: they start at distinct code
/// points from 0 to `0x11_0000`, in order.
proof fn lemma_runs_len(r: Seq<(u32, &'static Record)>)
    requires
        runs_wf(r),
    ensures
        r.len() <= 0x11_0001,
{
    if r.len() > 0 {
        lemma_runs_start(r, r.len() - 1);
    }
}

/// The `i`th run starts at `i` or later.
proof fn lemma_runs_start(r: Seq<(u32, &'static Record)>, i: int)
    requires
        runs_wf(r),
        0 <= i < r.len(),
    ensures
        r[i].0 >= i,
    decreases i,
{
    if i > 0 {
        lemma_runs_start(r, i - 1);
        assert(r[i - 1].0 < r[i].0);
    }
}

impl<'t> Cache<'t> {
    /// The data built so far is well formed.
    pub(crate) closed spec fn wf(&self) -> bool {
        &&& self.runs matches Some(r) ==> runs_wf(r@)
        &&& self.cased.wf()
        &&& memo_ok(self.sets@)
    }

    pub(crate) fn new(tables: Tables<'t>, width: Width) -> (c: Cache<'t>)
        ensures
            c.wf(),
            c.width == width,
            c.tables == tables,
    {
        Cache {
            tables,
            width,
            runs: None,
            cased: CasedChars::new(),
            sets: Vec::new(),
        }
    }

    /// The largest character in a class with `options` ([`max_char`]).
    pub(crate) fn max_char(&self, options: OptionBits) -> (r: u32)
        ensures
            options.compile & opt::UTF == 0 && self.width == Width::W8 ==> r == 0xff,
    {
        max_char(options, self.width)
    }

    /// A copy of the set memoized for `key`, if there is one. Its scan is
    /// counted on `st` (#1168, PW6): at most [`keys`] rounds, the
    /// distinct keys there can be ([`lemma_memo_len`]).
    fn memo(&self, key: SetKey, offset: usize, Tracked(st): Tracked<&mut Steps>) -> (r: Option<
        Result<ClassSet, ParseError>,
    >)
        requires
            self.wf(),
        ensures
            r is None ==> forall|j: int| 0 <= j < self.sets@.len() ==> (#[trigger] self.sets@[j]).0 != key,
            r matches Some(Ok(s)) ==> set_small(s),
            r matches Some(Ok(s)) ==> (key is Type ==> wf(s.ranges@)),
            final(st).n <= old(st).n + keys(),
    {
        proof {
            lemma_memo_len(self.sets@);
        }
        let mut i: usize = 0;
        while i < self.sets.len()
            invariant
                self.wf(),
                i <= self.sets@.len(),
                self.sets@.len() <= keys(),
                st.n <= old(st).n + i,
                forall|j: int| 0 <= j < i ==> (#[trigger] self.sets@[j]).0 != key,
            decreases self.sets@.len() - i,
        {
            proof {
                st.n = st.n + 1;
            }
            let (k, set) = &self.sets[i];
            if key_eq(k, &key) {
                proof {
                    assert(self.sets@[i as int].0 == key);
                }
                return Some(clone_set(set, offset));
            }
            i += 1;
        }
        None
    }

    /// Memoizes a copy of `set` for `key`, which has none.
    fn memoize(&mut self, key: SetKey, set: &ClassSet, offset: usize) -> (r: Result<(), ParseError>)
        requires
            old(self).wf(),
            key_ok(key),
            forall|j: int| 0 <= j < old(self).sets@.len() ==> (#[trigger] old(self).sets@[j]).0 != key,
            set_small(*set),
            key is Type ==> wf(set.ranges@),
        ensures
            final(self).wf(),
            final(self).tables == old(self).tables,
            final(self).width == old(self).width,
    {
        let copy = clone_set(set, offset)?;
        let ghost before = self.sets@;
        push_one(&mut self.sets, (key, copy), offset)?;
        proof {
            assert forall|i: int, j: int| 0 <= i < j < self.sets@.len() implies (#[trigger] self.sets@[i]).0
                != (#[trigger] self.sets@[j]).0 by {
                if j < before.len() {
                    assert(self.sets@[i] == before[i] && self.sets@[j] == before[j]);
                } else {
                    assert(self.sets@[i] == before[i]);
                }
            }
            assert forall|i: int| 0 <= i < self.sets@.len() implies key_ok((#[trigger] self.sets@[i]).0) by {
                if i < before.len() {
                    assert(self.sets@[i] == before[i]);
                }
            }
            assert forall|i: int| 0 <= i < self.sets@.len() implies set_small((#[trigger] self.sets@[i]).1) by {
                if i < before.len() {
                    assert(self.sets@[i] == before[i]);
                }
            }
            assert forall|i: int| 0 <= i < self.sets@.len() && (#[trigger] self.sets@[i]).0 is Type implies wf(
                self.sets@[i].1.ranges@,
            ) by {
                if i < before.len() {
                    assert(self.sets@[i] == before[i]);
                }
            }
        }
        Ok(())
    }

    /// The runs, collected on first use. PW6 (#1168): a collection's
    /// rounds, one per run, are counted on `st`.
    fn runs(&mut self, offset: usize, Tracked(st): Tracked<&mut Steps>) -> (r: Result<&[(u32, &'static Record)], ParseError>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).tables == old(self).tables,
            final(self).width == old(self).width,
            final(self).sets == old(self).sets,
            r matches Ok(s) ==> runs_wf(s@) && s@.len() <= 0x11_0001,
            r matches Err(e) ==> e == heap_error(offset),
            final(st).n <= old(st).n + 0x11_0080,
    {
        if self.runs.is_none() {
            // A walk of the property table's blocks, not of every code
            // point.
            let mut runs = collect_runs(offset, Tracked(st))?;
            // Every character above Unicode's has the dummy record.
            let ghost walked = runs@;
            push_one(&mut runs, (ABOVE_UNICODE, props(ABOVE_UNICODE)), offset)?;
            proof {
                assert(runs@.len() == walked.len() + 1 && runs@.last().0 == ABOVE_UNICODE);
                assert(forall|k: int| 0 <= k < walked.len() ==> runs@[k] == #[trigger] walked[k]);
                assert forall|i: int, j: int| 0 <= i < j < runs@.len() implies (#[trigger] runs@[i]).0 < (#[trigger] runs@[j]).0 by {
                    if j < walked.len() {
                        assert(walked[i].0 < walked[j].0);
                    } else {
                        assert(walked[i].0 <= 0x10_ffff);
                    }
                }
            }
            self.runs = Some(runs);
        }
        let r: &[(u32, &'static Record)] = match &self.runs {
            Some(runs) => runs.as_slice(),
            None => &[],
        };
        proof {
            lemma_runs_len(r@);
        }
        Ok(r)
    }
}

/// The characters in `0..=max` that pass the property test `p`.
// Nested `if let`s, not a let chain, which Verus does not support.
#[allow(clippy::collapsible_if)]
#[cfg(test)]
fn expand_prop(
    p: PropItem,
    max: u32,
    cache: &mut Cache,
    offset: usize,
) -> (r: Result<Ranges, ParseError>)
    requires
        old(cache).wf(),
{
    let tracked mut st = Steps { n: 0 };
    expand_prop_counted(p, max, cache, offset, Tracked(&mut st))
}

/// PW6 (#1168): the most steps [`expand_prop_counted`] takes, within
/// `140` normalized lists' worth ([`lcap`]): a property of the record is
/// a collection of the runs (once per pattern) and a round per run; `Xps`
/// and `Xsp` add their unions; a negated one, its complement.
#[verifier::inline]
pub(crate) open spec fn exp_bound() -> nat {
    140 * lcap()
}

/// [`expand_prop`], its rounds counted on `st` (PW6, #1168): at most
/// [`exp_bound`].
// Nested `if let`s, not a let chain, which Verus does not support.
#[allow(clippy::collapsible_if)]
fn expand_prop_counted(
    p: PropItem,
    max: u32,
    cache: &mut Cache,
    offset: usize,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<Ranges, ParseError>)
    requires
        old(cache).wf(),
    ensures
        final(cache).wf(),
        final(cache).tables == old(cache).tables,
        final(cache).width == old(cache).width,
        final(cache).sets == old(cache).sets,
        r matches Ok(v) ==> normal(v@, max),
        r matches Err(e) ==> e == heap_error(offset),
        final(st).n <= old(st).n + (if p.prop is Xps || p.prop is Xsp { exp_bound() } else { 4 * lcap() }),
    decreases (if p.prop is Xps || p.prop is Xsp { 1int } else { 0int }),
{
    let ghost s_in = st.n;
    let positive = PropItem {
        negated: false,
        ..p
    };
    let ranges = if max <= 0xff {
        let set = ClassSet {
            ranges: Vec::new(),
            props: crate::parse::try_one(positive, offset)?,
            negated: false,
        };
        let dom = [(0u32, max)];
        proof {
            assert(dom@ =~= seq![(0u32, max)]);
        }
        let r = within_256_counted(&set, &dom, offset, Tracked(st))?;
        proof {
            lemma_covers_single((0u32, max));
            lemma_bounded_from_covers(r@, max);
            assert(st.n + lcap() <= s_in + 4 * lcap());
        }
        r
    } else if u64::from(max) < SMALL_DOMAIN {
        let dom = [(0u32, max)];
        proof {
            assert(dom@ =~= seq![(0u32, max)]);
            assert(wf(seq![(0u32, max)]));
            assert(seq![(0u32, max)].drop_last() =~= Seq::<(u32, u32)>::empty());
            assert(size_of(Seq::<(u32, u32)>::empty()) == 0);
            assert(size_of(seq![(0u32, max)]) == max + 1);
            assert(PropTest(positive).cost() == 1);
            assert(1 + size_of(seq![(0u32, max)]) * (1 + PropTest(positive).cost()) <= 2 * lcap())
                by (nonlinear_arith)
                requires
                    size_of(seq![(0u32, max)]) == max + 1,
                    PropTest(positive).cost() == 1,
                    max < 4096,
            ;
        }
        let r = filter_counted(&dom, offset, &PropTest(positive), Tracked(st))?;
        proof {
            assert(st.n + lcap() <= s_in + 4 * lcap());
        }
        r
    } else {
        match p.prop {
            Property::Any => crate::parse::try_one((0, max), offset)?,
            Property::Xuc => {
                let r = ranges_of_counted(&XUC, max, offset, Tracked(st))?;
                proof {
                    assert(wf(XUC@));
                    assert(XUC@.len() == 5);
                    assert(st.n + lcap() <= s_in + 4 * lcap());
                }
                r
            }
            Property::Xps | Property::Xsp => {
                // Z plus the PCRE white space characters.
                let z = PropItem {
                    prop: Property::Group(CategoryGroup::Z),
                    negated: false,
                };
                let mut space = ranges_of_counted(HSPACE, max, offset, Tracked(st))?;
                let v = ranges_of_counted(VSPACE, max, offset, Tracked(st))?;
                space = union_counted(&space, &v, max, offset, Tracked(st))?;
                proof {
                    assert(space@.len() <= 12);
                    assert(st.n <= s_in + 12 + 134 * 12);
                }
                let z = expand_prop_counted(z, max, cache, offset, Tracked(st))?;
                proof {
                    lemma_wf_len(z@);
                    assert(st.n <= s_in + 12 + 134 * 12 + 4 * lcap());
                }
                let r = union_counted(&z, &space, max, offset, Tracked(st))?;
                proof {
                    assert(st.n <= s_in + 12 + 134 * 12 + 4 * lcap() + 134 * (lcap() + 12));
                }
                r
            }
            // The other tests depend only on the record.
            prop => {
                let runs = cache.runs(offset, Tracked(st))?;
                let mut out: Ranges = Vec::new();
                let mut failed = false;
                let mut i: usize = 0;
                let ghost sr = st.n;
                while i < runs.len()
                    invariant_except_break
                        st.n <= sr + i,
                    invariant
                        runs_wf(runs@),
                        i <= runs@.len(),
                        normal(out@, max),
                        out@.len() > 0 && i < runs@.len() ==> out@.last().1 < runs@[i as int].0,
                        runs@.len() <= 0x11_0001,
                        sr <= old(st).n + 0x11_0080,
                    ensures
                        st.n <= sr + runs@.len() + 1,
                    decreases runs@.len() - i,
                {
                    proof {
                        st.n = st.n + 1;
                    }
                    let (start, _) = runs[i];
                    if start > max {
                        break;
                    }
                    if has_property(start, prop) {
                        let end = match runs.get(i + 1) {
                            Some(&(next, _)) => next - 1,
                            None => u32::MAX,
                        };
                        let end = if end < max { end } else { max };
                        let ghost before = out@;
                        let mut extended = false;
                        if let Some(last) = out.last_mut() {
                            if last.1.checked_add(1) == Some(start) {
                                last.1 = end;
                                extended = true;
                            }
                        }
                        if !extended {
                            // Reported after the loop, which still borrows `cache`.
                            if crate::room::reserve_one(&mut out).is_err() {
                                failed = true;
                                break;
                            }
                            crate::room::push_within(&mut out, (start, end));
                        }
                        proof {
                            if i + 1 < runs@.len() {
                                assert(runs@[i as int].0 < runs@[i + 1].0);
                            }
                            let n = out@.len();
                            assert forall|a: int, b: int|
                                0 <= a < b < n implies (#[trigger] out@[a]).1 + 1 < (
                                #[trigger] out@[b]).0 by {
                                if b == n - 1 && a < n - 1 {
                                    assert(before[a] == out@[a]);
                                    if a < before.len() - 1 && before.len() > 0 {
                                        assert(before[a].1 + 1 < before[before.len() - 1].0);
                                    }
                                }
                                if b < n - 1 {
                                    assert(before[a] == out@[a] && before[b] == out@[b]);
                                }
                            }
                        }
                    }
                    i += 1;
                }
                if failed {
                    return Err(heap(offset));
                }
                proof {
                    assert(st.n <= s_in + 2 * 0x11_0082);
                }
                out
            }
        }
    };
    proof {
        lemma_wf_len(ranges@);
        assert(st.n + lcap() <= s_in + (if p.prop is Xps || p.prop is Xsp { exp_bound() } else { 4 * lcap() }));
    }
    if p.negated {
        complement_counted(&ranges, max, offset, Tracked(st))
    } else {
        Ok(ranges)
    }
}

/// `set` as plain ranges within `0..=max`. Exact for a set without
/// property tests.
fn resolve(
    set: &ClassSet,
    max: u32,
    cache: &mut Cache,
    offset: usize,
) -> (r: Result<Ranges, ParseError>)
    requires
        old(cache).wf(),
    ensures
        final(cache).wf(),
        final(cache).tables == old(cache).tables,
        r matches Ok(v) ==> normal(v@, max),
        r matches Ok(v) ==> (set.props@.len() == 0 ==> forall|c: int|
            #[trigger] covers(v@, c) == (0 <= c <= max && (covers(set.ranges@, c) != set.negated))),
        r matches Err(e) ==> e == heap_error(offset),
{
    let tracked mut st = Steps { n: 0 };
    resolve_counted(set, max, cache, offset, Tracked(&mut st))
}

/// PW6 (#1168): what one property item costs where a set is resolved: a
/// round, its expansion ([`exp_bound`]) and a union of two normalized
/// lists.
#[verifier::inline]
pub(crate) open spec fn prop_bound() -> nat {
    410 * lcap()
}

/// PW6 (#1168): the most steps [`resolve_counted`] takes for a set of `r`
/// ranges and `p` property items: the ranges' copy and normalize, each
/// item's [`prop_bound`], and a complement.
#[verifier::inline]
pub(crate) open spec fn res_bound(r: nat, p: nat) -> nat {
    135 * r + lcap() + p * prop_bound()
}

/// [`resolve`], its rounds counted on `st` (PW6, #1168): at most
/// [`res_bound`].
fn resolve_counted(
    set: &ClassSet,
    max: u32,
    cache: &mut Cache,
    offset: usize,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<Ranges, ParseError>)
    requires
        old(cache).wf(),
    ensures
        final(cache).wf(),
        final(cache).tables == old(cache).tables,
        final(cache).width == old(cache).width,
        final(cache).sets == old(cache).sets,
        r matches Ok(v) ==> normal(v@, max),
        r matches Ok(v) ==> (set.props@.len() == 0 ==> forall|c: int|
            #[trigger] covers(v@, c) == (0 <= c <= max && (covers(set.ranges@, c) != set.negated))),
        r matches Err(e) ==> e == heap_error(offset),
        final(st).n <= old(st).n + res_bound(set.ranges@.len(), set.props@.len()),
{
    let mut ranges = ranges_of_counted(&set.ranges, max, offset, Tracked(st))?;
    norm(&mut ranges, max, Tracked(st));
    let ghost s1 = st.n;
    let mut i: usize = 0;
    while i < set.props.len()
        invariant
            cache.wf(),
            cache.tables == old(cache).tables,
            cache.width == old(cache).width,
            cache.sets == old(cache).sets,
            normal(ranges@, max),
            set.props@.len() == 0 ==> forall|c: int|
                #[trigger] covers(ranges@, c) == (covers(set.ranges@, c) && c <= max),
            i <= set.props@.len(),
            st.n <= s1 + i * prop_bound(),
            s1 <= old(st).n + 135 * set.ranges@.len(),
        decreases set.props@.len() - i,
    {
        let p = set.props[i];
        let ghost si = st.n;
        proof {
            st.n = st.n + 1;
            assert(i * prop_bound() + prop_bound() == (i + 1) * prop_bound()) by (nonlinear_arith);
            assert((i + 1) * prop_bound() <= set.props@.len() * prop_bound()) by (nonlinear_arith)
                requires
                    i + 1 <= set.props@.len(),
            ;
            lemma_wf_len(ranges@);
        }
        let more = expand_prop_counted(p, max, cache, offset, Tracked(st))?;
        proof {
            lemma_wf_len(more@);
        }
        ranges = union_counted(&ranges, &more, max, offset, Tracked(st))?;
        proof {
            assert(st.n <= si + prop_bound());
        }
        i += 1;
    }
    proof {
        assert forall|c: int| #[trigger] covers(ranges@, c) implies 0 <= c by {
            let k = choose|k: int| 0 <= k < ranges@.len() && #[trigger] in_range(ranges@[k], c);
        }
        lemma_wf_len(ranges@);
    }
    if set.negated {
        complement_counted(&ranges, max, offset, Tracked(st))
    } else {
        Ok(ranges)
    }
}

/// Each of `sets` as plain ranges within `0..=max` ([`resolve`], with the
/// default tables and one cache for them all); `None` if memory ran out.
/// For tests that check another expansion of a set against this one.
#[doc(hidden)]
pub fn resolve_sets(sets: &[ClassSet], max: u32) -> (r: Option<Vec<Ranges>>)
    ensures
        r matches Some(v) ==> forall|i: int| 0 <= i < v@.len() ==> normal(#[trigger] v@[i]@, max),
{
    let mut cache = Cache::new(Tables::new(None), Width::W8);
    let mut out: Vec<Ranges> = Vec::new();
    let mut i: usize = 0;
    while i < sets.len()
        invariant
            cache.wf(),
            forall|k: int| 0 <= k < out@.len() ==> normal(#[trigger] out@[k]@, max),
        decreases sets@.len() - i,
    {
        let r = resolve(&sets[i], max, &mut cache, 0).ok()?;
        crate::room::reserve_one(&mut out).ok()?;
        crate::room::push_within(&mut out, r);
        i += 1;
    }
    Some(out)
}

/// PW6 (#1168): the most steps [`resolve_within`] takes for a set of `r`
/// ranges and `p` property items and a domain of `d` ranges: the
/// largest of its four ways ([`res_bound`] and an intersection; the
/// bitmap; a test of each of at most [`SMALL_DOMAIN`] characters, each
/// a search of the ranges and a scan of the items; the ranges' normalize,
/// complement and intersection).
#[verifier::inline]
pub(crate) open spec fn rw_bound(r: nat, p: nat, d: nat) -> nat {
    res_bound(r, p) + 4096 * (r + p + 1) + 2 * lcap() + 6 * d + 1100
}

/// `set` intersected with `domain` (normalized), as plain ranges. Exact
/// for a set without property tests. PW6 (#1168): at most [`rw_bound`]
/// steps on `st`.
fn resolve_within(
    set: &ClassSet,
    domain: &[(u32, u32)],
    max: u32,
    cache: &mut Cache,
    offset: usize,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<Ranges, ParseError>)
    requires
        old(cache).wf(),
        normal(domain@, max),
    ensures
        final(cache).wf(),
        final(cache).tables == old(cache).tables,
        final(cache).width == old(cache).width,
        final(cache).sets == old(cache).sets,
        r matches Ok(v) ==> {
            &&& normal(v@, max)
            &&& forall|c: int| #[trigger] covers(v@, c) ==> covers(domain@, c)
            &&& set.props@.len() == 0 ==> forall|c: int|
                #[trigger] covers(v@, c) == (covers(domain@, c) && (covers(set.ranges@, c)
                    != set.negated))
        },
        r matches Err(e) ==> e == heap_error(offset),
        final(st).n <= old(st).n + rw_bound(set.ranges@.len(), set.props@.len(), domain@.len()),
{
    proof {
        assert forall|c: int| #[trigger] covers(domain@, c) implies 0 <= c <= max by {
            let k = choose|k: int| 0 <= k < domain@.len() && #[trigger] in_range(domain@[k], c);
        }
        lemma_wf_len(domain@);
        lemma_size_bound(domain@);
    }
    let ranges = if set.props.is_empty() {
        let mut r = ranges_of_counted(&set.ranges, max, offset, Tracked(st))?;
        norm(&mut r, max, Tracked(st));
        proof {
            lemma_wf_len(r@);
        }
        if set.negated {
            complement_counted(&r, max, offset, Tracked(st))?
        } else {
            r
        }
    } else if domain.last().is_some_and(|d: &(u32, u32)| d.1 <= 0xff) {
        let r = within_256_counted(set, domain, offset, Tracked(st))?;
        proof {
            lemma_bounded_from_covers(r@, max);
        }
        return Ok(r);
    } else if size_counted(domain, Tracked(st)) <= SMALL_DOMAIN {
        proof {
            let z = size_of(domain@);
            let q = 1 + set.ranges@.len() + set.props@.len();
            assert(SetTest(set).cost() == set.ranges@.len() + set.props@.len());
            assert(z * q <= 4096 * q) by (nonlinear_arith)
                requires
                    0 <= z <= 4096,
                    0 <= q,
            ;
        }
        let r = filter_counted(domain, offset, &SetTest(set), Tracked(st))?;
        return Ok(r);
    } else {
        resolve_counted(set, max, cache, offset, Tracked(st))?
    };
    proof {
        lemma_wf_len(ranges@);
    }
    let r = intersect_counted(&ranges, domain, offset, Tracked(st))?;
    Ok(r)
}

/// The characters of `set` in `domain` (normalized, below 256), from the
/// set's bitmap. Exact for a set without property tests.
#[cfg(test)]
fn within_256(set: &ClassSet, domain: &[(u32, u32)], offset: usize) -> Result<Ranges, ParseError> {
    let tracked mut st = Steps { n: 0 };
    within_256_counted(set, domain, offset, Tracked(&mut st))
}

/// PW6 (#1168): the most steps [`within_256_counted`] takes for a set of
/// `r` ranges and `p` property items and a domain of `d` ranges: the
/// set's bitmap ([`super::bitmap_bound`]), the domain's (five per range)
/// and the bitmap's ranges (`3 * 256`).
#[verifier::inline]
pub(crate) open spec fn w256_bound(r: nat, p: nat, d: nat) -> nat {
    5 * r + 260 + 256 * p + 5 * d + 3 * 256
}

/// [`within_256`], its rounds counted on `st` (PW6, #1168): at most
/// [`w256_bound`]; at most 256 ranges.
fn within_256_counted(set: &ClassSet, domain: &[(u32, u32)], offset: usize, Tracked(st): Tracked<&mut Steps>) -> (r: Result<
    Ranges,
    ParseError,
>)
    ensures
        final(st).n <= old(st).n + w256_bound(set.ranges@.len(), set.props@.len(), domain@.len()),
        r matches Ok(v) ==> v@.len() <= 256,
        r matches Ok(v) ==> {
            &&& normal(v@, 255)
            &&& forall|c: int| #[trigger] covers(v@, c) ==> covers(domain@, c)
            &&& set.props@.len() == 0 ==> forall|c: int|
                #[trigger] covers(v@, c) == (0 <= c < 256 && covers(domain@, c) && (covers(
                    set.ranges@,
                    c,
                ) != set.negated))
        },
        r matches Err(e) ==> e == heap_error(offset),
{
    let mut words = set.bitmap_below_256_counted(Tracked(st));
    let d = super::ranges_bitmap_counted(domain, Tracked(st));
    let ghost w0 = words;
    words[0] &= d[0];
    words[1] &= d[1];
    words[2] &= d[2];
    words[3] &= d[3];
    proof {
        assert forall|c: int| 0 <= c < 256 implies #[trigger] bit(words, c) == (bit(w0, c) && bit(
            d,
            c,
        )) by {
            let s = (c % 64) as u64;
            let a = w0[c / 64];
            let b = d[c / 64];
            assert(s < 64 ==> (((a & b) >> s) & 1u64 == 1u64) == ((a >> s) & 1u64 == 1u64 && (b
                >> s) & 1u64 == 1u64)) by (bit_vector);
        }
    }
    bitmap_ranges_counted(&words, offset, Tracked(st))
}

// ---- Set operations ----


/// A union being built: positive ranges and properties, plus the
/// complemented operands that have properties.
#[derive(Debug, Default)]
struct Union {
    ranges: Ranges,
    props: Vec<PropItem>,
    negated: Vec<ClassSet>,
}

impl Union {
    /// A union of nothing.
    fn new() -> (u: Union)
        ensures
            u.ranges@.len() == 0 && u.props@.len() == 0 && u.negated@.len() == 0,
    {
        Union { ranges: Vec::new(), props: Vec::new(), negated: Vec::new() }
    }

    /// Nothing has been added.
    fn is_empty(&self) -> (r: bool)
        ensures
            r == (self.ranges@.len() == 0 && self.props@.len() == 0 && self.negated@.len() == 0),
    {
        self.ranges.is_empty() && self.props.is_empty() && self.negated.is_empty()
    }

    fn add_ranges(&mut self, ranges: &[(u32, u32)], offset: usize) -> (r: Result<(), ParseError>)
        ensures
            r is Ok ==> final(self).ranges@ == old(self).ranges@ + ranges@,
            r matches Err(e) ==> e == heap_error(offset),
            final(self).props@ == old(self).props@,
            final(self).negated@ == old(self).negated@,
    {
        if crate::room::try_reserve(&mut self.ranges, ranges.len()).is_err() {
            return Err(heap(offset));
        }
        crate::room::extend_within(&mut self.ranges, ranges);
        proof {
            broadcast use axiom_u32_pair_clone;

            assert(self.ranges@ =~= old(self).ranges@ + ranges@);
        }
        Ok(())
    }
}


/// The property items of the sets of `s` (PW6, #1168). Opaque, as
/// [`items_w`] is.
#[verifier::opaque]
pub(crate) open spec fn nsum(s: Seq<ClassSet>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        nsum(s.drop_last()) + s.last().props@.len()
    }
}

/// A prefix one longer adds its last set's items.
proof fn lemma_nsum_take(s: Seq<ClassSet>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        nsum(s.take(i + 1)) == nsum(s.take(i)) + s[i].props@.len(),
{
    reveal(nsum);
    assert(s.take(i + 1).drop_last() =~= s.take(i));
}

/// A set pushed adds its items.
pub(crate) proof fn lemma_nsum_push(s: Seq<ClassSet>, x: ClassSet)
    ensures
        nsum(s.push(x)) == nsum(s) + x.props@.len(),
{
    reveal(nsum);
    assert(s.push(x).drop_last() =~= s);
}

/// [`nsum`] unfolded once.
pub(crate) proof fn lemma_nsum_unfold(s: Seq<ClassSet>)
    ensures
        s.len() > 0 ==> nsum(s) == nsum(s.drop_last()) + s.last().props@.len(),
        s.len() == 0 ==> nsum(s) == 0,
{
    reveal(nsum);
}

/// PW6 (#1168): the most steps a union's property items cost where they
/// are resolved, per item ([`Union::finish`]): an item's [`prop_bound`],
/// and a complemented operand's resolve and union, which has at least
/// one item.
#[verifier::inline]
pub(crate) open spec fn pk() -> nat {
    1000 * lcap()
}

/// PW6 (#1168): the most steps [`Union::add`] takes: a complemented set
/// without property items is normalized and complemented.
#[verifier::inline]
pub(crate) open spec fn add_bound() -> nat {
    136 * lcap()
}

/// PW6 (#1168): what [`Union::finish`] costs besides its ranges'
/// normalize and the items it resolves: the test of a complemented
/// operand's items on a small domain and that operand's ranges' work.
#[verifier::inline]
pub(crate) open spec fn fin_bound() -> nat {
    150 * lcap()
}

impl Union {
    /// PW6 (#1168): the property items of a union: its own and its
    /// complemented operands'.
    spec fn weight(&self) -> nat {
        self.props@.len() + nsum(self.negated@)
    }

    /// Each complemented operand has items, and at most [`lcap`] ranges.
    spec fn ok(&self) -> bool {
        forall|i: int| 0 <= i < self.negated@.len() ==> (#[trigger] self.negated@[i]).props@.len() > 0
            && self.negated@[i].ranges@.len() <= lcap()
    }

    /// PW6 (#1168): at most [`add_bound`] steps; the union gains at most
    /// `lcap() + 1` ranges and the set's property items.
    fn add(&mut self, set: ClassSet, max: u32, offset: usize, Tracked(st): Tracked<&mut Steps>) -> (r: Result<(), ParseError>)
        requires
            old(self).ok(),
            set.ranges@.len() <= lcap(),
        ensures
            r matches Err(e) ==> e == heap_error(offset),
            r is Ok ==> final(self).ok(),
            r is Ok ==> final(self).ranges@.len() <= old(self).ranges@.len() + lcap() + 1,
            r is Ok ==> final(self).weight() <= old(self).weight() + set.props@.len(),
            final(st).n <= old(st).n + add_bound(),
    {
        let ghost u0 = *self;
        if !set.negated {
            self.add_ranges(&set.ranges, offset)?;
            if crate::room::try_reserve(&mut self.props, set.props.len()).is_err() {
                return Err(heap(offset));
            }
            crate::room::extend_within(&mut self.props, set.props.as_slice());
            proof {
                assert(self.props@.len() == u0.props@.len() + set.props@.len());
            }
        } else if set.props.is_empty() {
            let mut r = set.ranges;
            norm(&mut r, max, Tracked(st));
            proof {
                lemma_wf_len(r@);
            }
            let c = complement_counted(&r, max, offset, Tracked(st))?;
            self.add_ranges(&c, offset)?;
        } else {
            push_one(&mut self.negated, set, offset)?;
            proof {
                assert(self.negated@.drop_last() =~= u0.negated@);
                assert(self.negated@ =~= u0.negated@.push(set));
                lemma_nsum_push(u0.negated@, set);
                assert forall|i: int| 0 <= i < self.negated@.len() implies (#[trigger] self.negated@[i]).props@.len() > 0
                    && self.negated@[i].ranges@.len() <= lcap() by {
                    if i < u0.negated@.len() {
                        assert(self.negated@[i] == u0.negated@[i]);
                    }
                }
            }
        }
        Ok(())
    }

    /// PW6 (#1168): its ranges' normalize (`134` per range), at most
    /// [`fin_bound`] and `4096` per item more, and [`pk`] per item it
    /// resolves: whatever items the result keeps are not resolved here.
    // Nested `if`s, not a let chain, which Verus does not support.
    #[allow(clippy::collapsible_if)]
    fn finish(self, max: u32, cache: &mut Cache, offset: usize, Tracked(st): Tracked<&mut Steps>) -> (r: Result<ClassSet, ParseError>)
        requires
            old(cache).wf(),
            self.ok(),
        ensures
            final(cache).wf(),
            final(cache).tables == old(cache).tables,
            final(cache).width == old(cache).width,
            final(cache).sets == old(cache).sets,
            r matches Ok(s) ==> wf(s.ranges@) && s.props@.len() <= self.weight(),
            self.negated@.len() == 0 ==> {
                &&& r matches Ok(s) && s.props@ == self.props@ && !s.negated && normal(s.ranges@, max)
                &&& forall|c: int| #[trigger] covers(r->Ok_0.ranges@, c) == (covers(self.ranges@, c) && c <= max)
                &&& *final(cache) == *old(cache)
            },
            final(st).n + pk() * (if r is Ok { r->Ok_0.props@.len() } else { 0 }) <= old(st).n + 134
                * self.ranges@.len() + fin_bound() + 4096 * self.weight() + pk() * self.weight(),
    {
        let ghost w = self.weight();
        let ghost negs = self.negated@;
        let ghost s0 = st.n;
        let ghost r0 = self.ranges@.len();
        let mut ranges = self.ranges;
        let props = self.props;
        let mut negated = self.negated;
        norm(&mut ranges, max, Tracked(st));
        proof {
            lemma_wf_len(ranges@);
            lemma_nsum_unfold(negs);
            if negs.len() > 0 {
                lemma_nsum_unfold(negs.drop_last());
            }
        }
        if negated.is_empty() {
            return Ok(ClassSet {
                ranges,
                props,
                negated: false,
            });
        }
        proof {
            assert(negs.len() > 0);
            assert(nsum(negs) >= negs.last().props@.len());
            assert(w >= 1);
        }
        // Not-N or R is not-(N minus R). When no character of R passes one
        // of N's property tests, N minus R is N's ranges minus R plus N's
        // properties, so the union stays compact.
        if negated.len() == 1 && props.is_empty() && size_counted(&ranges, Tracked(st)) <= SMALL_DOMAIN {
            if let Some(n) = negated.first() {
                proof {
                    lemma_size_bound(ranges@);
                    assert(negs.drop_last() =~= Seq::<ClassSet>::empty());
                    assert(nsum(negs.drop_last()) == 0);
                    assert(negs.last() == *n);
                    assert(w == n.props@.len());
                    let z = size_of(ranges@);
                    let q = 1 + n.props@.len();
                    assert(z * q <= 4096 * q) by (nonlinear_arith)
                        requires
                            0 <= z <= 4096,
                            0 <= q,
                    ;
                }
                let found = filter_counted(&ranges, offset, &PropsTest(&n.props), Tracked(st))?;
                if found.is_empty() {
                    if let Some(n) = negated.pop() {
                        let mut own = n.ranges;
                        norm(&mut own, max, Tracked(st));
                        proof {
                            lemma_wf_len(own@);
                        }
                        let outside = complement_counted(&ranges, max, offset, Tracked(st))?;
                        proof {
                            lemma_wf_len(outside@);
                        }
                        return Ok(ClassSet {
                            ranges: intersect_counted(&own, &outside, offset, Tracked(st))?,
                            props: n.props,
                            negated: true,
                        });
                    }
                }
            }
        }
        let ghost s2 = st.n;
        proof {
            // The normalize, and `size_counted`'s rounds if it ran.
            // (and the filter's, if it ran and found a character).
            assert(s2 <= s0 + 134 * r0 + 2 * lcap() + 4096 + 4096 * w);
            assert(negated@ == negs);
            assert(negs.take(0) =~= Seq::<ClassSet>::empty());
            assert(w == props@.len() + nsum(negs));
        }
        // What the rest may cost, within the bound.
        let ghost top = s0 + 134 * r0 + fin_bound() + 4096 * w + pk() * w;
        proof {
            assert(s2 + props@.len() * prop_bound() + 815 * lcap() * nsum(negs) + 134 * lcap() <= top)
                by (nonlinear_arith)
                requires
                    s2 <= s0 + 134 * r0 + 2 * lcap() + 4096 + 4096 * w,
                    w == props@.len() + nsum(negs),
                    w >= 1,
                    top == s0 + 134 * r0 + fin_bound() + 4096 * w + pk() * w,
            ;
        }
        let mut all = ranges;
        let mut i: usize = 0;
        while i < props.len()
            invariant
                cache.wf(),
                cache.tables == old(cache).tables,
                cache.width == old(cache).width,
                cache.sets == old(cache).sets,
                self.negated@.len() > 0,
                i <= props@.len(),
                normal(all@, max),
                st.n <= s2 + i * prop_bound(),
                s2 + props@.len() * prop_bound() + 815 * lcap() * nsum(negs) + 134 * lcap() <= top,
                top == s0 + 134 * r0 + fin_bound() + 4096 * w + pk() * w,
                s0 == old(st).n,
                r0 == self.ranges@.len(),
                w == self.weight(),
            decreases props@.len() - i,
        {
            let ghost si = st.n;
            proof {
                st.n = st.n + 1;
                assert(i * prop_bound() + prop_bound() == (i + 1) * prop_bound()) by (nonlinear_arith);
                assert((i + 1) * prop_bound() <= props@.len() * prop_bound()) by (nonlinear_arith)
                    requires
                        i + 1 <= props@.len(),
                ;
            }
            let more = expand_prop_counted(props[i], max, cache, offset, Tracked(st))?;
            proof {
                lemma_wf_len(all@);
                lemma_wf_len(more@);
            }
            all = union_counted(&all, &more, max, offset, Tracked(st))?;
            proof {
                assert(st.n <= si + prop_bound());
            }
            i += 1;
        }
        let ghost s3 = st.n;
        proof {
            assert(s3 + 815 * lcap() * nsum(negs) + 134 * lcap() <= top);
        }
        let mut k: usize = 0;
        while k < negated.len()
            invariant
                cache.wf(),
                cache.tables == old(cache).tables,
                cache.width == old(cache).width,
                cache.sets == old(cache).sets,
                self.negated@.len() > 0,
                k <= negated@.len(),
                negated@ == negs,
                forall|j: int| 0 <= j < negs.len() ==> (#[trigger] negs[j]).props@.len() > 0
                    && negs[j].ranges@.len() <= lcap(),
                normal(all@, max),
                st.n <= s3 + 815 * lcap() * nsum(negs.take(k as int)),
                s3 + 815 * lcap() * nsum(negs) + 134 * lcap() <= top,
                top == s0 + 134 * r0 + fin_bound() + 4096 * w + pk() * w,
                s0 == old(st).n,
                r0 == self.ranges@.len(),
                w == self.weight(),
            decreases negated@.len() - k,
        {
            let ghost sk = st.n;
            proof {
                st.n = st.n + 1;
                lemma_nsum_take(negs, k as int);
                lemma_nsum_prefix(negs, k + 1);
            }
            let ghost np = negs[k as int].props@.len();
            proof {
                assert(sk + 815 * lcap() * np <= top) by (nonlinear_arith)
                    requires
                        sk <= s3 + 815 * lcap() * nsum(negs.take(k as int)),
                        nsum(negs.take(k + 1)) == nsum(negs.take(k as int)) + np,
                        nsum(negs.take(k + 1)) <= nsum(negs),
                        s3 + 815 * lcap() * nsum(negs) + 134 * lcap() <= top,
                ;
                assert(1 + 136 * lcap() + np * (410 * lcap()) + 268 * lcap() <= 815 * lcap() * np) by (nonlinear_arith)
                    requires
                        np >= 1,
                ;
                assert(negs[k as int].ranges@.len() <= lcap());
            }
            let more = resolve_counted(&negated[k], max, cache, offset, Tracked(st))?;
            proof {
                lemma_wf_len(all@);
                lemma_wf_len(more@);
            }
            all = union_counted(&all, &more, max, offset, Tracked(st))?;
            proof {
                assert(st.n <= sk + 815 * lcap() * np) by (nonlinear_arith)
                    requires
                        st.n <= sk + 1 + 135 * lcap() + lcap() + np * (410 * lcap()) + 268 * lcap(),
                        np >= 1,
                ;
                assert(815 * lcap() * nsum(negs.take(k as int)) + 815 * lcap() * np == 815 * lcap() * nsum(
                    negs.take(k + 1),
                )) by (nonlinear_arith)
                    requires
                        nsum(negs.take(k + 1)) == nsum(negs.take(k as int)) + np,
                ;
            }
            k += 1;
        }
        proof {
            assert(negs.take(negs.len() as int) =~= negs);
            lemma_wf_len(all@);
            assert(st.n + 134 * all@.len() <= top);
        }
        Ok(ClassSet::from_ranges_counted(all, Tracked(st)))
    }
}

/// PW6 (#1168): what one term of an intersection costs besides its
/// property items: a round, and [`rw_bound`] of at most [`lcap`] ranges
/// and a domain of at most as many.
#[verifier::inline]
pub(crate) open spec fn term_bound() -> nat {
    4300 * lcap()
}

/// Every set of `s` has at most [`lcap`] ranges.
pub(crate) open spec fn sets_ok(s: Seq<ClassSet>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).ranges@.len() <= lcap()
}

/// The intersection of `terms`, as plain ranges. PW6 (#1168): two
/// rounds per term, each at most [`term_bound`] and [`pk`] per property
/// item, and the result's normalize.
fn intersect_all(
    terms: Vec<ClassSet>,
    max: u32,
    cache: &mut Cache,
    offset: usize,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<ClassSet, ParseError>)
    requires
        old(cache).wf(),
        sets_ok(terms@),
    ensures
        final(cache).wf(),
        final(cache).tables == old(cache).tables,
        final(cache).width == old(cache).width,
        final(cache).sets == old(cache).sets,
        r matches Ok(s) ==> wf(s.ranges@) && !s.negated && s.props@.len() == 0,
        final(st).n <= old(st).n + 135 * lcap() + 2 * terms@.len() * term_bound() + pk() * nsum(terms@),
{
    let mut domain = crate::parse::try_one((0, max), offset)?;
    proof {
        assert(domain@ =~= seq![(0u32, max)]);
        lemma_covers_single((0u32, max));
    }
    let ghost s0 = st.n;
    // The range-only terms first, then the rest, each in their order (a
    // stable sort by whether a term has property tests): range-only terms
    // are cheap and narrow the domain in which the property tests must be
    // resolved.
    let mut i: usize = 0;
    while i < terms.len()
        invariant
            cache.wf(),
            cache.tables == old(cache).tables,
            cache.width == old(cache).width,
            cache.sets == old(cache).sets,
            normal(domain@, max),
            sets_ok(terms@),
            i <= terms@.len(),
            st.n <= s0 + i * term_bound(),
            s0 == old(st).n,
        decreases terms@.len() - i,
    {
        // (The round that finds the domain empty is counted after the
        // loop.)
        if domain.is_empty() {
            break;
        }
        let ghost si = st.n;
        proof {
            st.n = st.n + 1;
            assert(terms@[i as int].ranges@.len() <= lcap());
            assert(i * term_bound() + term_bound() == (i + 1) * term_bound()) by (nonlinear_arith);
            assert((i + 1) * term_bound() <= terms@.len() * term_bound()) by (nonlinear_arith)
                requires
                    i + 1 <= terms@.len(),
            ;
        }
        if terms[i].props.is_empty() {
            proof {
                lemma_wf_len(domain@);
            }
            domain = resolve_within(&terms[i], &domain, max, cache, offset, Tracked(st))?;
        }
        proof {
            assert(st.n <= si + term_bound());
        }
        i += 1;
    }
    proof {
        st.n = st.n + 1;
        assert(i * term_bound() <= terms@.len() * term_bound()) by (nonlinear_arith)
            requires
                i <= terms@.len(),
        ;
    }
    let ghost s1 = st.n;
    let mut i: usize = 0;
    while i < terms.len()
        invariant
            cache.wf(),
            cache.tables == old(cache).tables,
            cache.width == old(cache).width,
            cache.sets == old(cache).sets,
            normal(domain@, max),
            sets_ok(terms@),
            i <= terms@.len(),
            st.n <= s1 + i * term_bound() + pk() * nsum(terms@.take(i as int)),
            s0 == old(st).n,
            s1 <= s0 + terms@.len() * term_bound() + 1,
        decreases terms@.len() - i,
    {
        if domain.is_empty() {
            break;
        }
        let ghost si = st.n;
        proof {
            st.n = st.n + 1;
            lemma_nsum_take(terms@, i as int);
            lemma_nsum_prefix(terms@, i + 1);
            assert(terms@[i as int].ranges@.len() <= lcap());
            assert(i * term_bound() + term_bound() == (i + 1) * term_bound()) by (nonlinear_arith);
            assert((i + 1) * term_bound() <= terms@.len() * term_bound()) by (nonlinear_arith)
                requires
                    i + 1 <= terms@.len(),
            ;
        }
        let ghost np = terms@[i as int].props@.len();
        let ghost rr = terms@[i as int].ranges@.len();
        if !terms[i].props.is_empty() {
            let ghost dd = domain@.len();
            proof {
                lemma_wf_len(domain@);
                assert(1 + rw_bound(rr, np, dd) <= term_bound() + pk() * np) by (nonlinear_arith)
                    requires
                        rr <= lcap(),
                        dd <= lcap(),
                ;
                assert(si + term_bound() + pk() * np <= s0 + 2 * terms@.len() * term_bound() + 1 + pk() * nsum(terms@))
                    by (nonlinear_arith)
                    requires
                        si <= s1 + i * term_bound() + pk() * nsum(terms@.take(i as int)),
                        s1 <= s0 + terms@.len() * term_bound() + 1,
                        nsum(terms@.take(i + 1)) == nsum(terms@.take(i as int)) + np,
                        nsum(terms@.take(i + 1)) <= nsum(terms@),
                        i + 1 <= terms@.len(),
                ;
            }
            domain = resolve_within(&terms[i], &domain, max, cache, offset, Tracked(st))?;
        }
        proof {
            assert(st.n <= si + term_bound() + pk() * np);
            assert(pk() * nsum(terms@.take(i as int)) + pk() * np == pk() * nsum(terms@.take(i + 1))) by (nonlinear_arith)
                requires
                    nsum(terms@.take(i + 1)) == nsum(terms@.take(i as int)) + np,
            ;
        }
        i += 1;
    }
    proof {
        st.n = st.n + 1;
        lemma_wf_len(domain@);
        lemma_nsum_prefix(terms@, i as int);
        assert(i * term_bound() <= terms@.len() * term_bound()) by (nonlinear_arith)
            requires
                i <= terms@.len(),
        ;
        assert(2 * terms@.len() * term_bound() == terms@.len() * term_bound() + terms@.len() * term_bound())
            by (nonlinear_arith);
        assert(pk() * nsum(terms@.take(i as int)) <= pk() * nsum(terms@)) by (nonlinear_arith)
            requires
                nsum(terms@.take(i as int)) <= nsum(terms@),
        ;
    }
    Ok(ClassSet::from_ranges_counted(domain, Tracked(st)))
}

/// A prefix's items are at most the whole's.
proof fn lemma_nsum_prefix(s: Seq<ClassSet>, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        nsum(s.take(i)) <= nsum(s),
    decreases s.len() - i,
{
    if i < s.len() {
        lemma_nsum_take(s, i);
        lemma_nsum_prefix(s, i + 1);
    } else {
        assert(s.take(i) =~= s);
    }
}

/// PW6 (#1168): what one operand of an operation costs besides its
/// property items: two [`term_bound`]s (an intersection's), or an add
/// and its share of the union's normalize, or a symmetric difference's
/// resolve, complements, intersections and union.
#[verifier::inline]
pub(crate) open spec fn opd_bound() -> nat {
    9000 * lcap()
}

/// One extended-class operation on lowered operands. PW6 (#1168): at
/// most [`fin_bound`] and `135` lists' worth, [`opd_bound`] per operand,
/// and `4096` and [`pk`] per property item, less [`pk`] per item the
/// result keeps.
// A `match` for the accumulated ranges, not `unwrap_or_default`, whose
// result's length Verus does not know.
#[allow(clippy::manual_unwrap_or_default)]
fn operation(
    op: ClassOperator,
    operands: Vec<ClassSet>,
    max: u32,
    cache: &mut Cache,
    offset: usize,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<ClassSet, ParseError>)
    requires
        old(cache).wf(),
        sets_ok(operands@),
    ensures
        final(cache).wf(),
        final(cache).tables == old(cache).tables,
        final(cache).width == old(cache).width,
        final(cache).sets == old(cache).sets,
        r matches Ok(s) ==> s.ranges@.len() <= lcap() && s.props@.len() <= nsum(operands@),
        final(st).n + pk() * (if r is Ok { r->Ok_0.props@.len() } else { 0 }) <= old(st).n + fin_bound() + 135
            * lcap() + operands@.len() * opd_bound() + (4096 + pk()) * nsum(operands@),
{
    let ghost ops = operands@;
    let ghost top = st.n + fin_bound() + 135 * lcap() + ops.len() * opd_bound() + (4096 + pk()) * nsum(ops);
    proof {
        assert(pk() * nsum(ops) <= (4096 + pk()) * nsum(ops)) by (nonlinear_arith);
    }
    let r = match op {
        ClassOperator::Not => {
            // Exactly one operand.
            let mut operands = operands;
            if operands.len() != 1 {
                return Err(internal(offset));
            }
            let Some(mut set) = operands.pop() else {
                return Err(internal(offset));
            };
            proof {
                assert(ops.drop_last() =~= Seq::<ClassSet>::empty());
                lemma_nsum_unfold(ops);
                lemma_nsum_unfold(ops.drop_last());
                assert(set == ops[0]);
                assert(nsum(ops) == set.props@.len());
                assert(set.ranges@.len() <= lcap());
                assert(pk() * set.props@.len() <= (4096 + pk()) * nsum(ops)) by (nonlinear_arith)
                    requires
                        nsum(ops) == set.props@.len(),
                ;
            }
            set.negated = !set.negated;
            Ok(set)
        }
        ClassOperator::Union => {
            let mut u = Union::new();
            let ghost s0 = st.n;
            proof {
                lemma_nsum_unfold(u.negated@);
                lemma_nsum_unfold(ops.take(0));
            }
            for set in it: operands
                invariant
                    cache.wf(),
                    cache.tables == old(cache).tables,
                    cache.width == old(cache).width,
                    cache.sets == old(cache).sets,
                    it.seq() == ops,
                    sets_ok(ops),
                    u.ok(),
                    u.ranges@.len() <= it.index() * (lcap() + 1),
                    u.weight() <= nsum(ops.take(it.index() as int)),
                    st.n <= s0 + it.index() * (add_bound() + 1),
                    s0 == old(st).n,
            {
                let ghost k = it.index();
                // The round's step, charged before its add (which may fail),
                // and pinned: the bounds alone cannot see a step left out.
                let ghost sr = st.n;
                proof {
                    st.n = st.n + 1;
                    assert(st.n == sr + 1);
                }
                proof {
                    lemma_nsum_take(ops, k as int);
                    assert(set == ops[k as int]);
                    assert(k * (add_bound() + 1) + (add_bound() + 1) == (k + 1) * (add_bound() + 1))
                        by (nonlinear_arith);
                    assert((k + 1) * (add_bound() + 1) <= ops.len() * opd_bound()) by (nonlinear_arith)
                        requires
                            k + 1 <= ops.len(),
                    ;
                    assert(k * (lcap() + 1) + (lcap() + 1) == (k + 1) * (lcap() + 1)) by (nonlinear_arith);
                }
                u.add(set, max, offset, Tracked(st))?;
                proof {
                    assert(u.ranges@.len() <= (k + 1) * (lcap() + 1));
                    assert(st.n <= s0 + (k + 1) * (add_bound() + 1));
                }
            }
            proof {
                assert(ops.take(ops.len() as int) =~= ops);
                assert(ops.len() * (add_bound() + 1) + 134 * u.ranges@.len() <= ops.len() * opd_bound())
                    by (nonlinear_arith)
                    requires
                        u.ranges@.len() <= ops.len() * (lcap() + 1),
                ;
            }
            let ghost uw = u.weight();
            proof {
                assert(st.n <= s0 + ops.len() * (add_bound() + 1));
                assert(uw <= nsum(ops));
                assert(4096 * uw + pk() * uw <= (4096 + pk()) * nsum(ops)) by (nonlinear_arith)
                    requires
                        uw <= nsum(ops),
                ;
            }
            let r = u.finish(max, cache, offset, Tracked(st));
            proof {
                if r is Ok {
                    lemma_wf_len(r->Ok_0.ranges@);
                }
                assert(st.n + pk() * (if r is Ok { r->Ok_0.props@.len() } else { 0 }) <= top);
            }
            r
        }
        ClassOperator::Intersection => {
            let r = intersect_all(operands, max, cache, offset, Tracked(st));
            proof {
                if r is Ok {
                    lemma_wf_len(r->Ok_0.ranges@);
                }
                assert(2 * ops.len() * term_bound() <= ops.len() * opd_bound()) by (nonlinear_arith);
                assert(st.n + pk() * (if r is Ok { r->Ok_0.props@.len() } else { 0 }) <= top);
            }
            r
        }
        ClassOperator::Difference => {
            // A minus B minus C is A and not-B and not-C.
            let mut terms = operands;
            let ghost s0 = st.n;
            let mut i: usize = 1;
            while i < terms.len()
                invariant
                    terms@.len() == ops.len(),
                    forall|j: int| 0 <= j < ops.len() ==> (#[trigger] terms@[j]).ranges@ == ops[j].ranges@
                        && terms@[j].props@ == ops[j].props@,
                    st.n <= s0 + i,
                    1 <= i,
                    i <= ops.len() || i == 1,
                decreases terms@.len() - i,
            {
                proof {
                    st.n = st.n + 1;
                }
                if let Some(set) = terms.get_mut(i) {
                    set.negated = !set.negated;
                }
                i += 1;
            }
            proof {
                lemma_nsum_same(terms@, ops);
                assert(sets_ok(terms@)) by {
                    assert forall|j: int| 0 <= j < terms@.len() implies (#[trigger] terms@[j]).ranges@.len() <= lcap() by {
                        assert(terms@[j].ranges@ == ops[j].ranges@);
                    }
                }
                assert(ops.len() + 1 + 2 * ops.len() * term_bound() <= fin_bound() + ops.len() * opd_bound())
                    by (nonlinear_arith);
            }
            let r = intersect_all(terms, max, cache, offset, Tracked(st));
            proof {
                if r is Ok {
                    lemma_wf_len(r->Ok_0.ranges@);
                }
                assert(st.n + pk() * (if r is Ok { r->Ok_0.props@.len() } else { 0 }) <= top);
            }
            r
        }
        ClassOperator::SymmetricDifference => {
            let mut acc: Option<Ranges> = None;
            let ghost s0 = st.n;
            let mut i: usize = 0;
            while i < operands.len()
                invariant
                    cache.wf(),
                    cache.tables == old(cache).tables,
                    cache.width == old(cache).width,
                    cache.sets == old(cache).sets,
                    acc matches Some(a) ==> normal(a@, max),
                    operands@ == ops,
                    sets_ok(ops),
                    i <= ops.len(),
                    st.n <= s0 + i * (500 * lcap()) + 410 * lcap() * nsum(ops.take(i as int)),
                    s0 == old(st).n,
                decreases ops.len() - i,
            {
                let ghost si = st.n;
                let ghost np = ops[i as int].props@.len();
                proof {
                    st.n = st.n + 1;
                    lemma_nsum_take(ops, i as int);
                    lemma_nsum_prefix(ops, i + 1);
                    assert(ops[i as int].ranges@.len() <= lcap());
                    assert(i * (500 * lcap()) + 500 * lcap() == (i + 1) * (500 * lcap())) by (nonlinear_arith);
                    assert((i + 1) * (500 * lcap()) <= ops.len() * (500 * lcap())) by (nonlinear_arith)
                        requires
                            i + 1 <= ops.len(),
                    ;
                    assert(si + 500 * lcap() + 410 * lcap() * np <= s0 + fin_bound() + 135 * lcap() + ops.len()
                        * opd_bound() + (4096 + pk()) * nsum(ops)) by (nonlinear_arith)
                        requires
                            si <= s0 + i * (500 * lcap()) + 410 * lcap() * nsum(ops.take(i as int)),
                            nsum(ops.take(i + 1)) == nsum(ops.take(i as int)) + np,
                            nsum(ops.take(i + 1)) <= nsum(ops),
                            i + 1 <= ops.len(),
                    ;
                }
                let r = resolve_counted(&operands[i], max, cache, offset, Tracked(st))?;
                proof {
                    lemma_wf_len(r@);
                }
                acc = Some(match acc {
                    None => r,
                    Some(a) => {
                        proof {
                            lemma_wf_len(a@);
                        }
                        let not_r = complement_counted(&r, max, offset, Tracked(st))?;
                        let not_a = complement_counted(&a, max, offset, Tracked(st))?;
                        proof {
                            lemma_wf_len(not_r@);
                            lemma_wf_len(not_a@);
                        }
                        let left = intersect_counted(&a, &not_r, offset, Tracked(st))?;
                        let right = intersect_counted(&r, &not_a, offset, Tracked(st))?;
                        proof {
                            lemma_wf_len(left@);
                            lemma_wf_len(right@);
                        }
                        union_counted(&left, &right, max, offset, Tracked(st))?
                    }
                });
                proof {
                    assert(st.n <= si + 500 * lcap() + 410 * lcap() * np);
                    assert(410 * lcap() * nsum(ops.take(i as int)) + 410 * lcap() * np == 410 * lcap() * nsum(
                        ops.take(i + 1),
                    )) by (nonlinear_arith)
                        requires
                            nsum(ops.take(i + 1)) == nsum(ops.take(i as int)) + np,
                    ;
                }
                i += 1;
            }
            proof {
                assert(ops.take(ops.len() as int) =~= ops);
                if acc is Some {
                    lemma_wf_len(acc->Some_0@);
                }
                assert(i * (500 * lcap()) <= ops.len() * opd_bound()) by (nonlinear_arith)
                    requires
                        i <= ops.len(),
                ;
                assert(410 * lcap() * nsum(ops) <= (4096 + pk()) * nsum(ops)) by (nonlinear_arith);
            }
            let all = match acc {
                Some(a) => a,
                None => Vec::new(),
            };
            let res = ClassSet::from_ranges_counted(all, Tracked(st));
            proof {
                lemma_wf_len(res.ranges@);
                assert(st.n + pk() * res.props@.len() <= top);
            }
            Ok(res)
        }
    };
    proof {
        assert(st.n + pk() * (if r is Ok { r->Ok_0.props@.len() } else { 0 }) <= top);
    }
    r
}

/// Sets with the same items have the same [`nsum`].
proof fn lemma_nsum_same(a: Seq<ClassSet>, b: Seq<ClassSet>)
    requires
        a.len() == b.len(),
        forall|j: int| 0 <= j < b.len() ==> (#[trigger] a[j]).props@ == b[j].props@,
    ensures
        nsum(a) == nsum(b),
    decreases a.len(),
{
    reveal(nsum);
    if a.len() > 0 {
        lemma_nsum_same(a.drop_last(), b.drop_last());
    }
}

// ---- Items ----

/// A set of ranges, or its complement.
fn ranges_set(
    ranges: &[(u32, u32)],
    negated: bool,
    max: u32,
    offset: usize,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<ClassSet, ParseError>)
    ensures
        r matches Ok(s) ==> s.props@.len() == 0 && s.negated == negated && bounded(s.ranges@, max)
            && (forall|c: int| #[trigger] covers(s.ranges@, c) == (covers(ranges@, c) && c <= max))
            && (wf(ranges@) ==> wf(s.ranges@))
            && ((forall|k: int| 0 <= k < ranges@.len() ==> (#[trigger] ranges@[k]).0 <= ranges@[k].1 <= max) ==> s.ranges@
            == ranges@) && s.ranges@.len() <= ranges@.len(),
        r matches Err(e) ==> e == heap_error(offset),
        final(st).n <= old(st).n + ranges@.len(),
{
    Ok(ClassSet {
        ranges: ranges_of_counted(ranges, max, offset, Tracked(st))?,
        props: Vec::new(),
        negated,
    })
}

/// A set of one property test.
fn prop_set(prop: Property, negated: bool, offset: usize) -> (r: Result<ClassSet, ParseError>)
    ensures
        r matches Ok(s) ==> s.ranges@.len() == 0 && s.props@ == seq![PropItem { prop, negated }] && !s.negated,
        r matches Err(e) ==> e == heap_error(offset),
{
    Ok(ClassSet {
        ranges: Vec::new(),
        props: crate::parse::try_one(PropItem { prop, negated }, offset)?,
        negated: false,
    })
}

/// Each of `props` as a test that is not negated (a `map` and `collect`).
fn props_of(props: &[Property], offset: usize, Tracked(st): Tracked<&mut Steps>) -> (r: Result<Vec<PropItem>, ParseError>)
    ensures
        r matches Ok(v) ==> v@.len() == props@.len(),
        r matches Err(e) ==> e == heap_error(offset),
        final(st).n <= old(st).n + props@.len(),
{
    let mut v = Vec::new();
    if crate::room::try_reserve_exact(&mut v, props.len()).is_err() {
        return Err(heap(offset));
    }
    let mut k: usize = 0;
    while k < props.len()
        invariant
            k <= props@.len(),
            v@.len() == k,
            crate::room::spec_capacity(&v) >= props@.len(),
            st.n <= old(st).n + k,
        decreases props@.len() - k,
    {
        proof {
            st.n = st.n + 1;
        }
        crate::room::push_within(&mut v, PropItem { prop: props[k], negated: false });
        k += 1;
    }
    Ok(v)
}

/// `bits` as a bitmap in [`ClassSet::bitmap_below_256`]'s layout:
/// `cbits` keeps `c` in bit `c & 7` of byte `c >> 3`, so its 64-bit
/// little-endian words are that bitmap.
fn bits_words(bits: &Bits) -> (words: [u64; 4])
    ensures
        forall|c: int| 0 <= c < 256 ==> #[trigger] bit(words, c) == tables::has(bits@, c as u8),
{
    let words = [tables::le_word_at(bits, 0), tables::le_word_at(bits, 1), tables::le_word_at(bits, 2), tables::le_word_at(bits, 3)];
    proof {
        assert forall|c: int| 0 <= c < 256 implies #[trigger] bit(words, c) == tables::has(bits@, c as u8) by {
            let k = c / 64;
            assert(0 <= k < 4 && 64 * k <= c < 64 * (k + 1)) by (nonlinear_arith)
                requires
                    0 <= c < 256,
                    k == c / 64,
            ;
        }
    }
    words
}

/// In debug builds, checks that both ends of each of `ranges` are in
/// `bits`. The precondition proves that they are.
/// Its rounds are counted on `st` (#1168, PW6): one per range.
fn debug_check_bits(bits: &Bits, ranges: &[(u32, u32)], Tracked(st): Tracked<&mut Steps>)
    requires
        normal(ranges@, 255),
        forall|c: int| 0 <= c < 256 ==> #[trigger] covers(ranges@, c) == tables::has(bits@, c as u8),
    ensures
        final(st).n <= old(st).n + ranges@.len(),
{
    if cfg!(debug_assertions) {
        let mut i: usize = 0;
        while i < ranges.len()
            invariant
                i <= ranges@.len(),
                normal(ranges@, 255),
                forall|c: int|
                    0 <= c < 256 ==> #[trigger] covers(ranges@, c) == tables::has(bits@, c as u8),
                st.n <= old(st).n + i,
            decreases ranges@.len() - i,
        {
            proof {
                st.n = st.n + 1;
            }
            let (lo, hi) = ranges[i];
            assert(lo <= hi <= 255);
            assert(in_range(ranges@[i as int], lo as int) && in_range(ranges@[i as int], hi as int));
            assert(covers(ranges@, lo as int) && covers(ranges@, hi as int));
            runtime_assert(byte_in(bits, lo) && byte_in(bits, hi));
            i += 1;
        }
    }
}

/// `m` is a byte, and in `bits`.
fn byte_in(bits: &Bits, m: u32) -> (r: bool)
    ensures
        r == (m < 256 && tables::has(bits@, m as u8)),
{
    match u8::try_from(m) {
        Ok(b) => tables::contains(bits, b),
        Err(_) => false,
    }
}

/// The characters in `bits`, as sorted ranges.
#[inline(always)]
// The tests' form; compile calls `bits_ranges_counted` (PW6, #1168).
#[cfg_attr(not(test), allow(dead_code))]
fn bits_ranges(bits: &Bits, offset: usize) -> (r: Result<Ranges, ParseError>)
    ensures
        r matches Ok(v) ==> {
            &&& normal(v@, 255)
            &&& forall|c: int|
                0 <= c < 256 ==> #[trigger] covers(v@, c) == tables::has(bits@, c as u8)
        },
        r matches Err(e) ==> e == heap_error(offset),
{
    let tracked mut st = Steps { n: 0 };
    bits_ranges_counted(bits, offset, Tracked(&mut st))
}

/// The rounds of [`bits_ranges_counted`]: a step for each of its two
/// calls, [`bitmap_ranges_counted`]'s and [`debug_check_bits`]' rounds.
pub(crate) open spec fn bits_bound() -> nat {
    2 + 3 * 256 + 256
}

/// [`bits_ranges`], its rounds counted on `st` (#1168, PW6): at most
/// [`bits_bound`].
fn bits_ranges_counted(bits: &Bits, offset: usize, Tracked(st): Tracked<&mut Steps>) -> (r: Result<
    Ranges,
    ParseError,
>)
    ensures
        r matches Ok(v) ==> {
            &&& normal(v@, 255)
            &&& forall|c: int|
                0 <= c < 256 ==> #[trigger] covers(v@, c) == tables::has(bits@, c as u8)
            &&& v@.len() <= 256
        },
        r matches Err(e) ==> e == heap_error(offset),
        final(st).n <= old(st).n + bits_bound(),
{
    let words = bits_words(bits);
    proof {
        st.n = st.n + 1;
    }
    let ranges = bitmap_ranges_counted(&words, offset, Tracked(st))?;
    proof {
        st.n = st.n + 1;
    }
    debug_check_bits(bits, &ranges, Tracked(st));
    Ok(ranges)
}

/// Bit `j` of `w >> s` is bit `s + j` of `w`, or 0 past the top.
pub proof fn lemma_shift_bit(w: u64, s: u64, j: u64)
    requires
        s < 64,
        j < 64,
    ensures
        s + j < 64 ==> ((w >> s) >> j) & 1u64 == (w >> ((s + j) as u64)) & 1u64,
        s + j >= 64 ==> ((w >> s) >> j) & 1u64 == 0u64,
{
    assert(s < 64 && j < 64 && s + j < 64 ==> ((w >> s) >> j) & 1u64 == (w >> add(s, j)) & 1u64)
        by (bit_vector);
    assert(s < 64 && j < 64 && s + j >= 64 ==> ((w >> s) >> j) & 1u64 == 0u64) by (bit_vector);
}

/// For `c` below 256 and `rest` the bits of its word from `c` on, bit `j`
/// of `rest` is member `c + j`, or 0 past the end of the word.
proof fn lemma_rest_bit(words: [u64; 4], c: u32, rest: u64, j: u64)
    requires
        c < 256,
        rest == words[(c / 64) as int] >> ((c % 64) as u64),
        j < 64,
    ensures
        (c % 64) as int + j < 64 ==> ((rest >> j) & 1u64 == 1u64) == bit(words, c as int + j),
        (c % 64) as int + j >= 64 ==> (rest >> j) & 1u64 == 0u64,
{
    lemma_shift_bit(words[(c / 64) as int], (c % 64) as u64, j);
    if (c % 64) as int + j < 64 {
        assert((c as int + j) / 64 == c / 64 && (c as int + j) % 64 == (c % 64) as int + j);
    }
}

/// The characters of a bitmap below 256 (bit `c % 64` of word `c / 64`),
/// as sorted ranges. Each run of members is found with a count of trailing
/// zeros or ones, not bit by bit.
#[inline(always)]
// The tests' form; compile calls `bitmap_ranges_counted` (PW6, #1168).
#[cfg_attr(not(test), allow(dead_code))]
fn bitmap_ranges(words: &[u64; 4], offset: usize) -> (r: Result<Ranges, ParseError>)
    ensures
        r matches Ok(v) ==> {
            &&& normal(v@, 255)
            &&& forall|c: int| #[trigger] covers(v@, c) == bit(*words, c)
        },
        r matches Err(e) ==> e == heap_error(offset),
{
    let tracked mut st = Steps { n: 0 };
    bitmap_ranges_counted(words, offset, Tracked(&mut st))
}

/// [`bitmap_ranges`], its rounds counted on `st` (#1168, PW6): at most
/// three per character below 256, as each round of the outer loop, with
/// the rounds of the inner loop in it but its last, passes a character;
/// and at most 256 ranges, one per round.
fn bitmap_ranges_counted(words: &[u64; 4], offset: usize, Tracked(st): Tracked<&mut Steps>) -> (r: Result<
    Ranges,
    ParseError,
>)
    ensures
        r matches Ok(v) ==> {
            &&& normal(v@, 255)
            &&& forall|c: int| #[trigger] covers(v@, c) == bit(*words, c)
            &&& v@.len() <= 256
        },
        r matches Err(e) ==> e == heap_error(offset),
        final(st).n <= old(st).n + 3 * 256,
{
    broadcast use vstd::std_specs::bits::axiom_u64_trailing_zeros,
        vstd::std_specs::bits::axiom_u64_trailing_ones;

    // The bits from `c` on, in the low bits (0 past the end).
    let from = |c: u32| -> (r: u64)
        ensures
            c < 256 ==> r == words[(c / 64) as int] >> ((c % 64) as u64),
        {
            let word = usize::try_from(c / 64)
                .ok()
                .and_then(|i: usize| -> (r: Option<&u64>)
                    ensures
                        r == (if i < 4 { Some(&words[i as int]) } else { None::<&u64> }),
                    { words.get(i) })
                .copied()
                .unwrap_or(0);
            word >> (c % 64)
        };
    let mut out = Vec::new();
    let mut c: u32 = 0;
    while c < 256
        invariant
            c <= 256,
            forall|x: u32| from.requires((x,)),
            forall|x: u32, r: u64|
                from.ensures((x,), r) ==> (x < 256 ==> r == words[(x / 64) as int] >> ((x % 64) as u64)),
            normal(out@, 255),
            forall|d: int| #[trigger] covers(out@, d) == (d < c && bit(*words, d)),
            out@.len() > 0 ==> out@.last().1 + 1 < c || (out@.last().1 + 1 == c && !bit(
                *words,
                c as int,
            )),
            out@.len() <= c,
            st.n <= old(st).n + 3 * c,
        decreases 256 - c,
    {
        proof {
            st.n = st.n + 1;
        }
        let rest = from(c);
        if rest == 0 {
            // No member in the rest of this word.
            proof {
                assert(forall|x: u64| #[trigger] (0u64 >> x) & 1u64 == 0u64) by (bit_vector);
                assert forall|d: int| c <= d < (c / 64 + 1) * 64 implies !bit(*words, d) by {
                    lemma_rest_bit(*words, c, rest, (d - c) as u64);
                }
                assert((c / 64 + 1) * 64 > c) by (nonlinear_arith);
            }
            c = (c / 64 + 1) * 64;
            continue;
        }
        let ghost c0 = c;
        let ghost sb = st.n;
        proof {
            let t = rest.trailing_zeros();
            lemma_rest_bit(*words, c, rest, t as u64);
            assert forall|d: int| c <= d < c + t implies !bit(*words, d) by {
                lemma_rest_bit(*words, c, rest, (d - c) as u64);
            }
        }
        c += rest.trailing_zeros();
        let first = c;
        // The run may go on into the next words.
        loop
            invariant_except_break
                c < 256,
                st.n <= sb + (c - first),
            invariant
                forall|x: u32| from.requires((x,)),
                forall|x: u32, r: u64|
                    from.ensures((x,), r) ==> (x < 256 ==> r == words[(x / 64) as int] >> ((x % 64) as u64)),
                c0 <= first <= c <= 256,
                first < 256,
                bit(*words, first as int),
                forall|d: int| c0 <= d < first ==> !bit(*words, d),
                forall|d: int| first <= d < c ==> bit(*words, d),
            ensures
                first < c <= 256,
                forall|d: int| first <= d < c ==> bit(*words, d),
                c == 256 || !bit(*words, c as int),
                st.n <= sb + (c - first) + 1,
            decreases 256 - c,
        {
            proof {
                st.n = st.n + 1;
            }
            let ghost cb = c;
            let rest = from(c);
            let ones = rest.trailing_ones();
            proof {
                assert forall|d: int| cb <= d < cb + ones implies bit(*words, d) by {
                    lemma_rest_bit(*words, cb, rest, (d - cb) as u64);
                }
                if cb % 64 > 0 {
                    lemma_rest_bit(*words, cb, rest, (64 - cb % 64) as u64);
                }
                if ones < 64 {
                    lemma_rest_bit(*words, cb, rest, ones as u64);
                }
                lemma_rest_bit(*words, cb, rest, 0);
            }
            c += ones;
            if ones == 0 || !c.is_multiple_of(64) || c >= 256 {
                break;
            }
        }
        let ghost before = out@;
        push_one(&mut out, (first, c - 1), offset)?;
        proof {
            lemma_covers_push(before, (first, (c - 1) as u32));
        }
    }
    Ok(out)
}


/// The set of a character type, or `None` for the types that are not
/// one-character sets (`\R`, `\N`, `\X`, `\C`). Without UCP, `\d`, `\s`
/// and `\w` come from the tables: their `cbits` in a class (`in_class`),
/// their `ctypes` outside one. Each set is built once per pattern
/// ([`Cache`]).
#[inline(always)]
// The tests' form; compile calls `char_type_set_counted` (PW6, #1168).
#[cfg_attr(not(test), allow(dead_code))]
fn char_type_set(
    t: CharType,
    options: OptionBits,
    cache: &mut Cache,
    in_class: bool,
    offset: usize,
) -> (r: Result<Option<ClassSet>, ParseError>)
    requires
        old(cache).wf(),
    ensures
        final(cache).wf(),
        final(cache).tables == old(cache).tables,
        final(cache).width == old(cache).width,
        t == CharType::Digit && options.compile & opt::UTF == 0 && options.compile & opt::UCP == 0
            && old(cache).tables.block() is None && old(cache).width == Width::W8 ==> {
            &&& r matches Ok(o) ==> (o matches Some(s) && crate::subset::dig_ranges(&s))
            &&& r matches Err(e) ==> e == heap_error(offset)
            &&& *final(cache) == *old(cache)
        },
{
    let tracked mut st = Steps { n: 0 };
    char_type_set_counted(t, options, cache, in_class, offset, Tracked(&mut st))
}

/// The rounds of [`char_type_set_counted`]: a step for each of its three
/// calls, the memo's scan ([`keys`]) and a build ([`build_bound`]).
pub(crate) open spec fn type_bound() -> nat {
    3 + keys() + build_bound()
}

/// [`char_type_set`], its rounds counted on `st` (#1168, PW6): at most
/// [`type_bound`].
fn char_type_set_counted(
    t: CharType,
    options: OptionBits,
    cache: &mut Cache,
    in_class: bool,
    offset: usize,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<Option<ClassSet>, ParseError>)
    requires
        old(cache).wf(),
    ensures
        final(cache).wf(),
        final(cache).tables == old(cache).tables,
        final(cache).width == old(cache).width,
        t == CharType::Digit && options.compile & opt::UTF == 0 && options.compile & opt::UCP == 0
            && old(cache).tables.block() is None && old(cache).width == Width::W8 ==> {
            &&& r matches Ok(o) ==> (o matches Some(s) && crate::subset::dig_ranges(&s))
            &&& r matches Err(e) ==> e == heap_error(offset)
            &&& *final(cache) == *old(cache)
        },
        r matches Ok(Some(s)) ==> set_small(s) && wf(s.ranges@),
        final(st).n <= old(st).n + type_bound(),
{
    if matches!(
        t,
        CharType::Newline | CharType::NotNewline | CharType::ExtendedGrapheme | CharType::CodeUnit
    ) {
        return Ok(None);
    }
    // Only the mode and the ASCII_BS* bits change a type's set, and the
    // tables only `\d`, `\s` and `\w`.
    let from_tables = matches!(
        t,
        CharType::Digit
            | CharType::NotDigit
            | CharType::Space
            | CharType::NotSpace
            | CharType::Word
            | CharType::NotWord
    );
    let key = SetKey::Type {
        t,
        in_class: in_class && from_tables,
        options: OptionBits {
            compile: options.compile & (opt::UTF | opt::UCP),
            extra: options.extra & (xopt::ASCII_BSD | xopt::ASCII_BSS | xopt::ASCII_BSW),
        },
    };
    proof {
        lemma_within(options.compile, opt::UTF | opt::UCP);
        lemma_within(options.extra, xopt::ASCII_BSD | xopt::ASCII_BSS | xopt::ASCII_BSW);
    }
    // `\d` with the default tables is one range, built at once: a lookup
    // in the cache would cost as much as the copy it saves.
    if matches!(t, CharType::Digit) && options.compile & opt::UTF == 0 && options.compile & opt::UCP == 0
        && cache.tables.is_default() && matches!(cache.width, Width::W8)
    {
        proof {
            st.n = st.n + 1;
        }
        return Ok(
            Some(build_char_type_set_counted(t, options, cache.tables, cache.width, in_class, offset, Tracked(st))?),
        );
    }
    // The memoized set, or one built and memoized (`Cache::set`, its
    // steps counted).
    proof {
        st.n = st.n + 1;
    }
    if let Some(r) = cache.memo(key, offset, Tracked(st)) {
        return Ok(Some(r?));
    }
    proof {
        st.n = st.n + 1;
    }
    let set = build_char_type_set_counted(t, options, cache.tables, cache.width, in_class, offset, Tracked(st))?;
    proof {
        st.n = st.n + 1;
    }
    cache.memoize(key, &set, offset)?;
    Ok(Some(set))
}

/// [`char_type_set`] for a type that is a one-character set, built.
#[cfg(test)]
fn build_char_type_set(
    t: CharType,
    options: OptionBits,
    tables: Tables<'_>,
    width: Width,
    in_class: bool,
    offset: usize,
) -> Result<ClassSet, ParseError> {
    let tracked mut st = Steps { n: 0 };
    build_char_type_set_counted(t, options, tables, width, in_class, offset, Tracked(&mut st))
}

/// The rounds of [`build_char_type_set_counted`]: at most a step and a
/// table's 256 characters ([`Tables::cbits_counted`],
/// [`Tables::ctype_bits_counted`]), then a step and [`bits_bound`]; a
/// list of ranges is shorter.
pub(crate) open spec fn build_bound() -> nat {
    1 + 256 + 1 + bits_bound()
}

/// [`build_char_type_set`], its rounds counted on `st` (#1168, PW6): at
/// most [`build_bound`].
fn build_char_type_set_counted(
    t: CharType,
    options: OptionBits,
    tables: Tables<'_>,
    width: Width,
    in_class: bool,
    offset: usize,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<ClassSet, ParseError>)
    ensures
        t == CharType::Digit && options.compile & opt::UTF == 0 && options.compile & opt::UCP == 0 && tables.block() is None
            && width == Width::W8 ==> {
            &&& r matches Ok(s) ==> crate::subset::dig_ranges(&s)
            &&& r matches Err(e) ==> e == heap_error(offset)
        },
        r matches Ok(s) ==> set_small(s) && wf(s.ranges@),
        final(st).n <= old(st).n + build_bound(),
{
    let max = max_char(options, width);
    let (map, bit, default, prop, negated) = match t {
        CharType::Digit | CharType::NotDigit => (
            Cbit::Digit,
            CTYPE_DIGIT,
            DEFAULT_DIGIT,
            if unicode_type(options, xopt::ASCII_BSD) {
                Some(Property::Category(GeneralCategory::Nd))
            } else {
                None
            },
            matches!(t, CharType::NotDigit),
        ),
        CharType::Space | CharType::NotSpace => (
            Cbit::Space,
            CTYPE_SPACE,
            DEFAULT_SPACE,
            if unicode_type(options, xopt::ASCII_BSS) {
                Some(Property::Xsp)
            } else {
                None
            },
            t == CharType::NotSpace,
        ),
        CharType::Word | CharType::NotWord => (
            Cbit::Word,
            CTYPE_WORD,
            DEFAULT_WORD,
            if unicode_type(options, xopt::ASCII_BSW) {
                Some(Property::Xwd)
            } else {
                None
            },
            t == CharType::NotWord,
        ),
        // A step for the call, and a round per range.
        CharType::HSpace => {
            proof {
                st.n = st.n + 1;
            }
            return ranges_set(HSPACE, false, max, offset, Tracked(st));
        },
        CharType::NotHSpace => {
            proof {
                st.n = st.n + 1;
            }
            return ranges_set(HSPACE, true, max, offset, Tracked(st));
        },
        CharType::VSpace => {
            proof {
                st.n = st.n + 1;
            }
            return ranges_set(VSPACE, false, max, offset, Tracked(st));
        },
        CharType::NotVSpace => {
            proof {
                st.n = st.n + 1;
            }
            return ranges_set(VSPACE, true, max, offset, Tracked(st));
        },
        CharType::Newline
        | CharType::NotNewline
        | CharType::ExtendedGrapheme
        | CharType::CodeUnit => return Err(internal(offset)),
    };
    if let Some(prop) = prop {
        return prop_set(prop, negated, offset);
    }
    // Below 256, so within the mode's characters.
    if tables.is_default() {
        proof {
            if t == CharType::Digit && options.compile & opt::UTF == 0 && width == Width::W8 {
                assert(default@ == seq![(0x30u32, 0x39u32)]);
                assert(max == 0xff);
                assert(default@[0].0 <= default@[0].1 <= max);
                assert(forall|k: int| 0 <= k < default@.len() ==> (#[trigger] default@[k]).0 <= default@[k].1 <= max);
            }
        }
        proof {
            st.n = st.n + 1;
        }
        return ranges_set(default, negated, max, offset, Tracked(st));
    }
    proof {
        st.n = st.n + 1;
    }
    let bits = if in_class {
        tables.cbits_counted(map, Tracked(st))
    } else {
        tables.ctype_bits_counted(bit, Tracked(st))
    };
    proof {
        st.n = st.n + 1;
    }
    Ok(ClassSet {
        ranges: bits_ranges_counted(&bits, offset, Tracked(st))?,
        props: Vec::new(),
        negated,
    })
}

/// The second map of a POSIX class (`posix_bits`).
enum Second {
    None,
    Add(Cbit),
    Remove(Cbit),
}

/// A POSIX class's characters in the tables (upstream's
/// `posix_class_maps`): a base map, with a second map added or removed,
/// then vertical space (LF, VT, FF, CR) removed for `[:blank:]` and the
/// underscore for `[:alpha:]` and `[:alnum:]`. PW6 (#1168): at most two
/// maps' 256 characters ([`Tables::cbits_counted`]) and 32 rounds.
fn posix_bits(class: PosixClass, tables: Tables<'_>, Tracked(st): Tracked<&mut Steps>) -> (r: Bits)
    ensures
        final(st).n <= old(st).n + 2 * 256 + 32,
{
    let (base, second) = match class {
        PosixClass::Alpha => (Cbit::Word, Second::Remove(Cbit::Digit)),
        PosixClass::Lower => (Cbit::Lower, Second::None),
        PosixClass::Upper => (Cbit::Upper, Second::None),
        PosixClass::Alnum => (Cbit::Word, Second::None),
        PosixClass::Ascii => (Cbit::Print, Second::Add(Cbit::Cntrl)),
        PosixClass::Blank | PosixClass::Space => (Cbit::Space, Second::None),
        PosixClass::Cntrl => (Cbit::Cntrl, Second::None),
        PosixClass::Digit => (Cbit::Digit, Second::None),
        PosixClass::Graph => (Cbit::Graph, Second::None),
        PosixClass::Print => (Cbit::Print, Second::None),
        PosixClass::Punct => (Cbit::Punct, Second::None),
        PosixClass::Word => (Cbit::Word, Second::None),
        PosixClass::Xdigit => (Cbit::Xdigit, Second::None),
    };
    let mut bits = tables.cbits_counted(base, Tracked(st));
    let ghost s1 = st.n;
    match second {
        Second::None => {}
        Second::Add(map) => {
            let other = tables.cbits_counted(map, Tracked(st));
            let ghost s2 = st.n;
            let mut i: usize = 0;
            while i < 32
                invariant
                    i <= 32,
                    st.n <= s2 + i,
                    s2 <= old(st).n + 2 * 256,
                decreases 32 - i,
            {
                proof {
                    st.n = st.n + 1;
                }
                bits[i] |= other[i];
                i += 1;
            }
        }
        Second::Remove(map) => {
            let other = tables.cbits_counted(map, Tracked(st));
            let ghost s2 = st.n;
            let mut i: usize = 0;
            while i < 32
                invariant
                    i <= 32,
                    st.n <= s2 + i,
                    s2 <= old(st).n + 2 * 256,
                decreases 32 - i,
            {
                proof {
                    st.n = st.n + 1;
                }
                bits[i] &= !other[i];
                i += 1;
            }
        }
    }
    match class {
        // LF, VT, FF and CR: bits 2 to 5 of byte 1.
        PosixClass::Blank => bits[1] &= !0x3c,
        // The underscore: bit 7 of byte 11.
        PosixClass::Alpha | PosixClass::Alnum => bits[11] &= 0x7f,
        _ => {}
    }
    bits
}


/// The characters of `list` that are Cf: those `PT_PXGRAPH` and
/// `PT_PXPRINT` exclude from Cf.
/// PW6 (#1168): at most `135` per range of `list` (its copy and
/// normalize), a step per range of the domain and two per character,
/// all below U+206A.
fn cf_among(list: &[(u32, u32)], max: u32, offset: usize, Tracked(st): Tracked<&mut Steps>) -> (r: Result<Ranges, ParseError>)
    requires
        list@.len() <= 3,
        forall|k: int| 0 <= k < list@.len() ==> (#[trigger] list@[k]).1 <= 0x2069,
    ensures
        r matches Ok(v) ==> {
            &&& normal(v@, max)
            &&& forall|c: u32| #[trigger] covers(v@, c as int) ==> covers(list@, c as int) && c <= max
        },
        r matches Err(e) ==> e == heap_error(offset),
        final(st).n <= old(st).n + 3 * 135 + 3 + 2 * 0x206a,
{
    let mut domain = ranges_of_counted(list, max, offset, Tracked(st))?;
    norm(&mut domain, max, Tracked(st));
    proof {
        lemma_size_bound(domain@);
        if domain@.len() > 0 {
            let last = domain@.last().1 as int;
            assert(in_range(domain@[domain@.len() - 1], last));
            assert(covers(domain@, last));
            let k = choose|k: int| 0 <= k < list@.len() && #[trigger] in_range(list@[k], last);
        }
        assert(size_of(domain@) <= 0x206a);
        assert(CfTest.cost() == 1);
        assert(size_of(domain@) * (1 + CfTest.cost()) <= 2 * 0x206a) by (nonlinear_arith)
            requires
                size_of(domain@) <= 0x206a,
                CfTest.cost() == 1,
        ;
    }
    filter_counted(&domain, offset, &CfTest, Tracked(st))
}


/// Whether a POSIX class takes its UCP form (`posix_substitutes`).
fn posix_unicode(class: PosixClass, options: OptionBits) -> bool {
    let ascii_digit = options.extra & xopt::ASCII_DIGIT != 0
        && matches!(class, PosixClass::Digit | PosixClass::Xdigit);
    ucp(options)
        && options.extra & xopt::ASCII_POSIX == 0
        && !ascii_digit
        && class != PosixClass::Ascii
}

/// The set of a POSIX class (`negated` for `[:^name:]`), built once per
/// pattern ([`Cache`]).
#[cfg(test)]
fn posix_set(
    class: PosixClass,
    negated: bool,
    options: OptionBits,
    cache: &mut Cache,
    offset: usize,
) -> (r: Result<ClassSet, ParseError>)
    requires
        old(cache).wf(),
{
    let tracked mut st = Steps { n: 0 };
    posix_set_counted(class, negated, options, cache, offset, Tracked(&mut st))
}

/// PW6 (#1168): the most steps [`build_posix_set_counted`] takes.
#[verifier::inline]
pub(crate) open spec fn posix_build_bound() -> nat {
    20000
}

/// PW6 (#1168): the most steps [`posix_set_counted`] takes: a step for
/// each of its three calls, the memo's scan ([`keys`]) and a build.
pub(crate) open spec fn posix_bound() -> nat {
    3 + keys() + posix_build_bound()
}

/// [`posix_set`], its rounds counted on `st` (PW6, #1168): the memoized
/// set, or one built and memoized, at most [`posix_bound`].
fn posix_set_counted(
    class: PosixClass,
    negated: bool,
    options: OptionBits,
    cache: &mut Cache,
    offset: usize,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<ClassSet, ParseError>)
    requires
        old(cache).wf(),
    ensures
        final(cache).wf(),
        final(cache).tables == old(cache).tables,
        final(cache).width == old(cache).width,
        r matches Ok(s) ==> set_small(s),
        final(st).n <= old(st).n + posix_bound(),
{
    // The mode, caselessness and the ASCII_POSIX and ASCII_DIGIT bits.
    let key = SetKey::Posix {
        class,
        negated,
        options: OptionBits {
            compile: options.compile & (opt::UTF | opt::UCP | opt::CASELESS),
            extra: options.extra & (xopt::ASCII_POSIX | xopt::ASCII_DIGIT),
        },
    };
    proof {
        lemma_within(options.compile, opt::UTF | opt::UCP | opt::CASELESS);
        lemma_within(options.extra, xopt::ASCII_POSIX | xopt::ASCII_DIGIT);
    }
    // The memoized set, or one built and memoized.
    proof {
        st.n = st.n + 1;
    }
    if let Some(r) = cache.memo(key, offset, Tracked(st)) {
        return r;
    }
    proof {
        st.n = st.n + 1;
    }
    let set = build_posix_set_counted(class, negated, options, cache.tables, cache.width, offset, Tracked(st))?;
    proof {
        st.n = st.n + 1;
    }
    cache.memoize(key, &set, offset)?;
    Ok(set)
}

/// A general category as a property.
fn gc(c: GeneralCategory) -> Property {
    Property::Category(c)
}

/// [`posix_set`], built.
#[cfg(test)]
fn build_posix_set(
    class: PosixClass,
    negated: bool,
    options: OptionBits,
    tables: Tables<'_>,
    width: Width,
    offset: usize,
) -> Result<ClassSet, ParseError> {
    let tracked mut st = Steps { n: 0 };
    build_posix_set_counted(class, negated, options, tables, width, offset, Tracked(&mut st))
}

/// [`build_posix_set`], its rounds counted on `st` (PW6, #1168): at most
/// [`posix_build_bound`].
fn build_posix_set_counted(
    class: PosixClass,
    negated: bool,
    options: OptionBits,
    tables: Tables<'_>,
    width: Width,
    offset: usize,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<ClassSet, ParseError>)
    ensures
        r matches Ok(s) ==> set_small(s),
        final(st).n <= old(st).n + posix_build_bound(),
{
    let max = max_char(options, width);
    if !posix_unicode(class, options) {
        let caseless = options.compile & opt::CASELESS != 0;
        let class = match class {
            PosixClass::Lower if caseless => PosixClass::Alpha,
            PosixClass::Upper if caseless => PosixClass::Alpha,
            c => c,
        };
        let bits = posix_bits(class, tables, Tracked(st));
        let ranges = bits_ranges_counted(&bits, offset, Tracked(st))?;
        return ranges_set(&ranges, negated, max, offset, Tracked(st));
    }
    let c_but_cf = [
        gc(GeneralCategory::Cc),
        gc(GeneralCategory::Cn),
        gc(GeneralCategory::Co),
        gc(GeneralCategory::Cs),
    ];
    // A test that is not a single property, as its complement or not:
    // `ClassSet { ranges, props, negated: complemented != negated }`.
    Ok(match class {
        PosixClass::Alpha => prop_set(Property::Group(CategoryGroup::L), negated, offset)?,
        PosixClass::Lower => prop_set(gc(GeneralCategory::Ll), negated, offset)?,
        PosixClass::Upper => prop_set(gc(GeneralCategory::Lu), negated, offset)?,
        PosixClass::Alnum => prop_set(Property::Xan, negated, offset)?,
        PosixClass::Cntrl => prop_set(gc(GeneralCategory::Cc), negated, offset)?,
        PosixClass::Digit => prop_set(gc(GeneralCategory::Nd), negated, offset)?,
        PosixClass::Space => prop_set(Property::Xps, negated, offset)?,
        PosixClass::Word => prop_set(Property::Xwd, negated, offset)?,
        PosixClass::Blank => ranges_set(HSPACE, negated, max, offset, Tracked(st))?,
        PosixClass::Xdigit => ranges_set(XDIGIT_UCP, negated, max, offset, Tracked(st))?,
        // PT_PXGRAPH: not Z, and not C except Cf other than U+061C,
        // U+180E and U+2066..U+2069.
        PosixClass::Graph => {
            let excluded = cf_among(
                &[(0x61c, 0x61c), (0x180e, 0x180e), (0x2066, 0x2069)],
                max,
                offset,
                Tracked(st),
            )?;
            proof {
                lemma_wf_len(excluded@);
            }
            let props = [Property::Group(CategoryGroup::Z), c_but_cf[0], c_but_cf[1], c_but_cf[2], c_but_cf[3]];
            ClassSet { ranges: excluded, props: props_of(&props, offset, Tracked(st))?, negated: !negated }
        }
        // PT_PXPRINT: not Zl or Zp, and not C except Cf other than U+061C
        // and U+2066..U+2069.
        PosixClass::Print => {
            let excluded = cf_among(&[(0x61c, 0x61c), (0x2066, 0x2069)], max, offset, Tracked(st))?;
            proof {
                lemma_wf_len(excluded@);
            }
            let props = [gc(GeneralCategory::Zl), gc(GeneralCategory::Zp), c_but_cf[0], c_but_cf[1], c_but_cf[2], c_but_cf[3]];
            ClassSet { ranges: excluded, props: props_of(&props, offset, Tracked(st))?, negated: !negated }
        }
        // PT_PXPUNCT: P, and the ASCII characters that are S.
        PosixClass::Punct => {
            let s = PropItem {
                prop: Property::Group(CategoryGroup::S),
                negated: false,
            };
            proof {
                assert(wf(seq![(0u32, 0x7fu32)]));
                assert(seq![(0u32, 0x7fu32)].drop_last() =~= Seq::<(u32, u32)>::empty());
                assert(size_of(Seq::<(u32, u32)>::empty()) == 0);
                assert(size_of(seq![(0u32, 0x7fu32)]) == 0x80);
                assert(PropTest(s).cost() == 1);
            }
            let ascii = [(0u32, 0x7fu32)];
            proof {
                assert(ascii@ =~= seq![(0u32, 0x7fu32)]);
            }
            let symbols = filter_counted(&ascii, offset, &PropTest(s), Tracked(st))?;
            proof {
                lemma_wf_len(symbols@);
            }
            let punct = [Property::Group(CategoryGroup::P)];
            ClassSet {
                ranges: symbols,
                props: props_of(&punct, offset, Tracked(st))?,
                negated,
            }
        }
        PosixClass::Ascii => {
            let bits = posix_bits(class, tables, Tracked(st));
            let ranges = bits_ranges_counted(&bits, offset, Tracked(st))?;
            ranges_set(&ranges, negated, max, offset, Tracked(st))?
        }
    })
}

/// A character type such as `\d` or `\H` outside a class, or `None` for a
/// type that is not a one-character set. Its work is counted on `st`
/// (#1168, PW6): at most [`type_bound`].
pub(crate) fn char_type(
    t: CharType,
    options: OptionBits,
    cache: &mut Cache,
    offset: usize,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<Option<ClassSet>, ParseError>)
    requires
        old(cache).wf(),
    ensures
        final(cache).wf(),
        final(cache).tables == old(cache).tables,
        final(cache).width == old(cache).width,
        t == CharType::Digit && options.compile & opt::UTF == 0 && options.compile & opt::UCP == 0
            && old(cache).tables.block() is None && old(cache).width == Width::W8 ==> {
            &&& r matches Ok(o) ==> (o matches Some(s) && crate::subset::dig_ranges(&s))
            &&& r matches Err(e) ==> e == heap_error(offset)
            &&& *final(cache) == *old(cache)
        },
        r matches Ok(Some(s)) ==> wf(s.ranges@),
        final(st).n <= old(st).n + type_bound(),
{
    char_type_set_counted(t, options, cache, false, offset, Tracked(st))
}

/// A `\p{..}` item. Errors are at `offset`. The name's lookup is counted
/// on `st` (#1168, PW6): a step for the call and its rounds.
pub(crate) fn property(
    p: &ast::Property,
    options: OptionBits,
    offset: usize,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<PropItem, ParseError>)
    ensures
        final(st).n <= old(st).n + 1 + cg_pcre2_unicode::props::lookup_bound(p.name@.len() as nat),
{
    let tracked mut w = cg_pcre2_unicode::props::Rounds { n: 0 };
    let found = cg_pcre2_unicode::props::lookup_property_counted(&p.name, Tracked(&mut w));
    proof {
        st.n = st.n + 1 + w.n;
    }
    let Some(mut prop) = found else {
        return Err(ParseError {
            code: codes::ERROR_UNKNOWN_UNICODE_PROPERTY,
            offset,
        });
    };
    // Caseless Lu, Ll and Lt are all L& (upstream converts them as it
    // parses `\p`, in a class or not).
    if options.compile & opt::CASELESS != 0
        && matches!(
            prop,
            Property::Category(GeneralCategory::Lu | GeneralCategory::Ll | GeneralCategory::Lt)
        )
    {
        prop = Property::LAmp;
    }
    Ok(PropItem {
        prop,
        negated: p.negated,
    })
}

// ---- Classes ----

/// A lowered class and what it tells about the pattern.
#[derive(Debug)]
pub(crate) struct Lowered {
    /// The set.
    pub(crate) set: ClassSet,
    /// It holds a `\p` or `\P` item (`PCRE2_HASBKPORX`).
    pub(crate) has_property: bool,
    /// A literal or range end is CR or LF (`PCRE2_HASCRORLF`).
    pub(crate) has_cr_or_lf: bool,
    /// What upstream compiles the class from, where the set does not say.
    pub(crate) shape: Option<ClassShape>,
}

/// What upstream does with a positive `\p{Any}` in a leaf (below).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AnyRule {
    /// It matches every character.
    Keep,
    /// The leaf is the whole class: `\p{Any}` is lost when the leaf has
    /// property tests but no item that sets bitmap bits.
    Whole,
    /// The leaf is an operand of an extended class that has no bitmap:
    /// `\p{Any}` is lost when the leaf has property tests.
    NoBitmap,
}

/// How upstream compiles a leaf: the facts its `\p{Any}` handling and its
/// extended-class bitmap decision depend on.
#[derive(Clone, Copy, Debug, Default)]
struct LeafKind {
    /// An item is a property test (`XCL_PROP`): `\p`, `\P` other than
    /// `\p{Any}`/`\P{Any}`, or a UCP form of a type or POSIX class.
    prop_test: bool,
    /// An item sets bitmap bits itself (`XCLASS_HAS_8BIT_CHARS`).
    bitmap: bool,
    /// An item is a negated type or POSIX class without UCP, which makes
    /// upstream flip the class's opcode (`should_flip_negation`).
    flip: bool,
    /// `XCLASS_HAS_8BIT_CHARS` in UTF mode, where upstream lists the
    /// literals as ranges: a type or POSIX class that sets bitmap bits, or
    /// a literal below 256 once case folding has added the other cases.
    eight_bit: bool,
    /// `XCLASS_HIGH_ANY` (UTF mode, and every mode of the 16- and 32-bit
    /// libraries): the items other than property tests cover every
    /// character from 256 up, as `compile_optimize_class()` lists them.
    /// Upstream then leaves out the property tests, which decide only
    /// the bitmap, and compiles an `OP_CLASS` or `OP_NCLASS` (#357).
    high_any: bool,
}

/// Whether the normalized `ranges` hold every character from 256 to `max`.
fn covers_high(ranges: &[(u32, u32)], max: u32, Tracked(st): Tracked<&mut Steps>) -> (r: bool)
    ensures
        final(st).n <= old(st).n + ranges@.len(),
{
    max > 0xff && reaches_from_256(ranges, max, Tracked(st))
}

/// The plain ranges of a set without property tests.
/// PW6 (#1168): `135` per range and a complement, at most `136` lists'
/// worth for a small set.
fn plain_ranges(set: &ClassSet, max: u32, offset: usize, Tracked(st): Tracked<&mut Steps>) -> (r: Result<Ranges, ParseError>)
    requires
        set.ranges@.len() <= lcap(),
    ensures
        r matches Ok(v) ==> normal(v@, max),
        r matches Err(e) ==> e == heap_error(offset),
        final(st).n <= old(st).n + 136 * lcap(),
{
    let mut r = ranges_of_counted(&set.ranges, max, offset, Tracked(st))?;
    norm(&mut r, max, Tracked(st));
    proof {
        lemma_wf_len(r@);
    }
    if set.negated {
        complement_counted(&r, max, offset, Tracked(st))
    } else {
        Ok(r)
    }
}

/// PW6 (#1168): what an item of a class costs where its leaf is lowered:
/// one for each item, and one more for each byte of a property's name.
pub(crate) open spec fn item_w(it: ClassItem) -> nat {
    match it {
        ClassItem::Property(p) => 1 + p.name@.len(),
        _ => 1,
    }
}

/// [`item_w`] of each of `s`. Opaque: unfolded only by the lemmas below,
/// which keep the solver's sequence work out of the callers.
#[verifier::opaque]
pub(crate) open spec fn items_w(s: Seq<ClassItem>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        items_w(s.drop_last()) + item_w(s.last())
    }
}

/// A prefix one longer adds its last item's weight.
proof fn lemma_items_w_take(s: Seq<ClassItem>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        items_w(s.take(i + 1)) == items_w(s.take(i)) + item_w(s[i]),
        item_w(s[i]) >= 1,
{
    reveal(items_w);
    assert(s.take(i + 1).drop_last() =~= s.take(i));
}

/// Every item weighs at least one, and no items weigh nothing.
proof fn lemma_items_w_len(s: Seq<ClassItem>)
    ensures
        items_w(s) >= s.len(),
        s.len() == 0 ==> items_w(s) == 0,
        items_w(s.take(0)) == 0,
    decreases s.len(),
{
    reveal(items_w);
    assert(s.take(0) =~= Seq::<ClassItem>::empty());
    if s.len() > 0 {
        lemma_items_w_len(s.drop_last());
    }
}

/// PW6 (#1168): the most steps [`leaf`] takes for items of weight `w`
/// ([`items_w`]): per item, its set ([`type_bound`], [`posix_bound`] or a
/// name's lookup), its plain ranges and their union with the listed
/// ones, its add, and its share of the literals' fold
/// ([`case::fold_per`]), of the unions with them and of the union's
/// finish ([`Union::finish`], six property items at most); and the
/// finish's own work.
#[verifier::inline]
pub(crate) open spec fn leaf_bound(w: nat) -> nat {
    1000 * lcap() + w * (8000 * lcap())
}

/// `i c + c = (i + 1) c`.
pub(crate) proof fn lemma_mul_succ(i: nat, c: nat)
    ensures
        i * c + c == (i + 1) * c,
{
    assert(i * c + c == (i + 1) * c) by (nonlinear_arith);
}

/// [`leaf`]'s round for an item of weight `iw`, the items before it
/// weighing `a` and with it `b`, of `w` in all: its work is within its
/// share, `600` lists' worth per unit of weight, and the shares so far
/// are within [`leaf_bound`].
proof fn lemma_leaf_round(a: nat, b: nat, iw: nat, w: nat)
    requires
        b == a + iw,
        b <= w,
        iw >= 1,
    ensures
        1 + 560 * lcap() + 18 * iw + 73 <= iw * (600 * lcap()),
        a * (600 * lcap()) + iw * (600 * lcap()) == b * (600 * lcap()),
        a * (600 * lcap()) + 1 + 560 * lcap() + 18 * iw + 73 <= leaf_bound(w),
{
    assert(1 + 560 * lcap() + 18 * iw + 73 <= iw * (600 * lcap())) by (nonlinear_arith)
        requires
            iw >= 1,
    ;
    assert(a * (600 * lcap()) + iw * (600 * lcap()) == b * (600 * lcap())) by (nonlinear_arith)
        requires
            b == a + iw,
    ;
    assert(b * (600 * lcap()) <= w * (8000 * lcap())) by (nonlinear_arith)
        requires
            b <= w,
    ;
}

/// [`leaf_scan`]'s rounds are within [`leaf_bound`].
proof fn lemma_leaf_scan_fits(w: nat)
    ensures
        w * (600 * lcap()) <= leaf_bound(w),
{
    assert(w * (600 * lcap()) <= leaf_bound(w)) by (nonlinear_arith);
}

/// What [`leaf`] does after its items' rounds, for `n` items of weight
/// `w`, `m0` literals and `mm` once folded, is within [`leaf_bound`].
proof fn lemma_leaf_tail(s0: nat, s1: nat, s2: nat, mm: nat, m0: nat, n: nat, w: nat)
    requires
        s2 <= s1 + m0 * 134 + m0 * 0xbb_0001,
        s1 <= s0 + w * (600 * lcap()),
        mm <= m0 * 0x44_0001,
        m0 <= n,
        n <= w,
    ensures
        s2 + leaf_end_bound(n, mm) <= s0 + leaf_bound(w),
{
    assert(s2 + mm + 1 + 134 * (lcap() + 1) + 134 * (lcap() + mm) + lcap() + 2 + 134 * (n * (lcap() + 1) + mm + 1)
        + fin_bound() + 4096 * (6 * n) + pk() * (6 * n) <= s0 + leaf_bound(w)) by (nonlinear_arith)
        requires
            s2 <= s1 + m0 * 134 + m0 * 0xbb_0001,
            s1 <= s0 + w * (600 * lcap()),
            mm <= m0 * 0x44_0001,
            m0 <= n,
            n <= w,
    ;
}

/// PW6 (#1168): the most steps [`class_items`] takes for items of weight
/// `w`, besides its nested sets' property items: per unit of weight a
/// piece's [`leaf_bound`], its search and adds, a share of the union's
/// normalize and six items resolved; and the finish's own work.
#[verifier::inline]
pub(crate) open spec fn ci_bound(w: nat) -> nat {
    1000 * lcap() + w * (16000 * lcap())
}

/// The weight of a prefix, split.
proof fn lemma_items_w_split(s: Seq<ClassItem>, d: int, e: int)
    requires
        0 <= d <= e <= s.len(),
    ensures
        items_w(s.take(e)) == items_w(s.take(d)) + items_w(s.subrange(d, e)),
    decreases e - d,
{
    reveal(items_w);
    if e == d {
        assert(s.subrange(d, e) =~= Seq::<ClassItem>::empty());
    } else {
        lemma_items_w_split(s, d, e - 1);
        assert(s.take(e).drop_last() =~= s.take(e - 1));
        assert(s.subrange(d, e).drop_last() =~= s.subrange(d, e - 1));
        assert(s.take(e).last() == s.subrange(d, e).last());
    }
}

/// Records a CR or LF literal or range end in `found`.
fn note(found: &mut Lowered, c: u32)
    ensures
        c != 0x0a && c != 0x0d ==> *final(found) == *old(found),
{
    if c == 0x0a || c == 0x0d {
        found.has_cr_or_lf = true;
    }
}

/// A literal character below 0x80 other than CR and LF, or an ordered
/// range of them whose ends are not CR or LF.
pub(crate) open spec fn plain_item(it: ClassItem) -> bool {
    ||| (it matches ClassItem::Literal(ch) && ch < 0x80 && ch != 0x0a && ch != 0x0d)
    ||| (it matches ClassItem::Range { first, last } && first <= last && last < 0x80 && first != 0x0a && first != 0x0d
        && last != 0x0a && last != 0x0d)
}

/// Every item is a [`plain_item`].
pub(crate) open spec fn plain_items(items: Seq<ClassItem>) -> bool {
    forall|k: int| 0 <= k < items.len() ==> plain_item(#[trigger] items[k])
}

/// Node `root` of `ast` is a class of one or more literal characters and
/// ranges below 0x80 ([`plain_items`]), not one positive character alone,
/// outside UTF and caseless mode, lowered in the 8-bit library: the
/// direct emit's class items (`crate::subset::ast_class`, and `[^c]`,
/// `crate::subset::ast_not`).
pub(crate) open spec fn lit_class(ast: &Ast, root: NodeId, width: Width) -> bool {
    &&& root.spec_index() < ast.nodes@.len()
    &&& ast.nodes@[root.spec_index() as int].kind matches ast::NodeKind::Class(c) && c.items@.len() >= 1 && !(c.items@.len()
        == 1 && c.items@[0] is Literal && !c.negated) && plain_items(c.items@)
    &&& ast.nodes@[root.spec_index() as int].options.compile & opt::UTF == 0
    &&& ast.nodes@[root.spec_index() as int].options.compile & opt::CASELESS == 0
    &&& width == Width::W8
}

/// The characters of the class node `root`'s literal items.
pub(crate) open spec fn lit_class_members(ast: &Ast, root: NodeId) -> ISet<u32> {
    match ast.nodes@[root.spec_index() as int].kind {
        ast::NodeKind::Class(c) => crate::subset::class_view_of(c.items@, c.negated),
        _ => ISet::empty(),
    }
}

/// What [`class`] makes of a [`lit_class`] node: a set of its characters
/// below 256, negated as the class is, with no property test, and
/// nothing else found.
pub(crate) open spec fn lit_lowered(l: Lowered, ast: &Ast, root: NodeId) -> bool {
    &&& crate::subset::low_set(&l.set)
    &&& wf(l.set.ranges@)
    &&& ast.nodes@[root.spec_index() as int].kind matches ast::NodeKind::Class(c) && l.set.negated == c.negated && forall|ch: int|
        #[trigger] covers(l.set.ranges@, ch) == crate::subset::class_has(c.items@, c.items@.len() as int, ch)
    &&& !l.has_property
    &&& !l.has_cr_or_lf
    &&& l.shape == lit_shape(ast, root)
}

/// The shape upstream records for a [`lit_class`] node: a positive class
/// of two literal characters, or a negated one of one, is
/// `ClassShape::Literals` (`compile_branch()` looks at a class of one or
/// two before it compiles it), any other none.
pub(crate) open spec fn lit_shape(ast: &Ast, root: NodeId) -> Option<ClassShape> {
    match ast.nodes@[root.spec_index() as int].kind {
        ast::NodeKind::Class(c) => if !c.negated && c.items@.len() == 2 && c.items@[0] is Literal && c.items@[1] is Literal {
            Some(ClassShape::Literals {
                first: crate::subset::item_char(c.items@[0]),
                second: Some(crate::subset::item_char(c.items@[1])),
            })
        } else if crate::subset::not_class(c) {
            Some(ClassShape::Literals { first: crate::subset::item_char(c.items@[0]), second: None })
        } else {
            None
        },
        _ => None,
    }
}

/// A character of [`plain_items`] is below 0x80.
proof fn lemma_class_has_low(items: Seq<ClassItem>, n: int, c: int)
    requires
        plain_items(items),
        n <= items.len(),
        crate::subset::class_has(items, n, c),
    ensures
        0 <= c < 0x80,
{
    let j = choose|j: int| 0 <= j < n && #[trigger] crate::subset::item_has(items[j], c);
    assert(plain_item(items[j]));
}

/// A set whose ranges cover exactly a class node's characters holds its
/// members ([`lit_class_members`]).
pub(crate) proof fn lemma_lit_class_chars(set: &ClassSet, ast: &Ast, root: NodeId)
    requires
        ast.nodes@[root.spec_index() as int].kind matches ast::NodeKind::Class(c) && set.negated == c.negated && forall|ch: int|
            #[trigger] covers(set.ranges@, ch) == crate::subset::class_has(c.items@, c.items@.len() as int, ch),
    ensures
        crate::subset::set_chars(set) == lit_class_members(ast, root),
{
    broadcast use vstd::iset::lemma_iset_new;

    if let ast::NodeKind::Class(c) = ast.nodes@[root.spec_index() as int].kind {
        assert forall|ch: u32| #[trigger] crate::subset::set_chars(set).contains(ch) == lit_class_members(ast, root).contains(ch) by {
            assert(crate::subset::set_chars(set).contains(ch) == (covers(set.ranges@, ch as int) != set.negated));
            assert(crate::subset::class_view_of(c.items@, c.negated).contains(ch) == (crate::subset::class_has(
                c.items@,
                c.items@.len() as int,
                ch as int,
            ) != c.negated));
        }
        assert(crate::subset::set_chars(set) =~= lit_class_members(ast, root));
    }
}

/// The set of a [`lit_class`] node, normalized, whose ranges cover exactly
/// its items' characters, is a sequence's class set
/// ([`crate::subset::ascii_set`]): its items are not none, and each is
/// below 0x80.
pub(crate) proof fn lemma_lit_ascii(set: &ClassSet, ast: &Ast, root: NodeId, width: Width)
    requires
        lit_class(ast, root, width),
        set.props@.len() == 0,
        wf(set.ranges@),
        ast.nodes@[root.spec_index() as int].kind matches ast::NodeKind::Class(c) && forall|ch: int|
            #[trigger] covers(set.ranges@, ch) == crate::subset::class_has(c.items@, c.items@.len() as int, ch),
    ensures
        crate::subset::ascii_set(set),
{
    if let ast::NodeKind::Class(c) = ast.nodes@[root.spec_index() as int].kind {
        let items = c.items@;
        let n = items.len() as int;
        let ch: int = match items[0] {
            ClassItem::Literal(x) => x as int,
            ClassItem::Range { first, .. } => first as int,
            _ => 0,
        };
        assert(plain_item(items[0]));
        assert(crate::subset::item_has(items[0], ch));
        assert(crate::subset::class_has(items, n, ch));
        assert(covers(set.ranges@, ch));
        assert forall|k: int| 0 <= k < set.ranges@.len() implies (#[trigger] set.ranges@[k]).1 < 0x80 by {
            let hi = set.ranges@[k].1 as int;
            assert(in_range(set.ranges@[k], hi));
            assert(covers(set.ranges@, hi));
            lemma_class_has_low(items, n, hi);
        }
    }
}

/// A subset class item ([`crate::subset::ast_class`]) lowered in the 8-bit
/// library is a [`lit_class`].
pub(crate) proof fn lemma_item_lit_class(ast: &Ast, root: NodeId, width: Width)
    requires
        root.spec_index() < ast.nodes@.len(),
        crate::subset::ast_item(&ast.nodes@[root.spec_index() as int]),
        crate::subset::ast_class(&ast.nodes@[root.spec_index() as int]),
        width == Width::W8,
    ensures
        lit_class(ast, root, width),
{
    if let ast::NodeKind::Class(c) = ast.nodes@[root.spec_index() as int].kind {
        assert forall|k: int| 0 <= k < c.items@.len() implies plain_item(#[trigger] c.items@[k]) by {
            assert(crate::subset::good_item(c.items@[k]));
        }
    }
}

/// `[^c]`'s node ([`crate::subset::ast_not`]) is a [`lit_class`] node.
pub(crate) proof fn lemma_not_lit_class(ast: &Ast, root: NodeId, width: Width)
    requires
        root.spec_index() < ast.nodes@.len(),
        crate::subset::ast_not(&ast.nodes@[root.spec_index() as int]),
        width == Width::W8,
    ensures
        lit_class(ast, root, width),
{
    crate::subset::lemma_ast_not(&ast.nodes@[root.spec_index() as int]);
    if let ast::NodeKind::Class(c) = ast.nodes@[root.spec_index() as int].kind {
        crate::subset::lemma_cls_char(crate::subset::item_char(c.items@[0]));
        assert(plain_item(c.items@[0]));
        assert forall|k: int| 0 <= k < c.items@.len() implies plain_item(#[trigger] c.items@[k]) by {
            assert(k == 0);
        }
    }
}

/// One item of a [`leaf`] other than a literal or a range: a type, a
/// POSIX class or a property, added to `set` (or noted in `any`), with
/// the ranges `compile_optimize_class()` lists for it added to `listed`;
/// a nested class is an error. PW6 (#1168): at most a set's
/// [`type_bound`] or [`posix_bound`], or a name's lookup, its plain
/// ranges and their union with `listed`, and the add.
#[allow(clippy::too_many_arguments)]
fn leaf_item(
    item: &ClassItem,
    options: OptionBits,
    max: u32,
    cache: &mut Cache,
    set: &mut Union,
    kind: &mut LeafKind,
    any: &mut bool,
    listed: &mut Ranges,
    found: &mut Lowered,
    offset: usize,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<(), ParseError>)
    requires
        old(cache).wf(),
        old(set).ok(),
        normal(old(listed)@, max),
    ensures
        final(cache).wf(),
        final(cache).tables == old(cache).tables,
        final(cache).width == old(cache).width,
        r is Ok ==> final(set).ok(),
        normal(final(listed)@, max),
        r is Ok ==> final(set).ranges@.len() <= old(set).ranges@.len() + lcap() + 1,
        r is Ok ==> final(set).weight() <= old(set).weight() + 6,
        final(st).n <= old(st).n + 560 * lcap() + 18 * item_w(*item) + 72,
{
    match item {
        ClassItem::CharType(t) => {
            // The parser does not put the other types in a class.
            let s = char_type_set_counted(*t, options, cache, true, offset, Tracked(st))?
                .ok_or_else(|| internal(offset))?;
            if !s.props.is_empty() {
                kind.prop_test = true;
            } else {
                kind.bitmap = true;
                kind.eight_bit = true;
                kind.flip = kind.flip || matches!(
                    t,
                    CharType::NotDigit | CharType::NotSpace | CharType::NotWord
                );
                if max > 0xff {
                    let r = plain_ranges(&s, max, offset, Tracked(st))?;
                    proof {
                        lemma_wf_len(listed@);
                        lemma_wf_len(r@);
                    }
                    *listed = union_counted(listed, &r, max, offset, Tracked(st))?;
                }
            }
            set.add(s, max, offset, Tracked(st))?;
        }
        ClassItem::Posix { negated, class } => {
            // `[:blank:]` is `\h` in UCP mode; the other UCP forms are
            // property tests.
            if !posix_unicode(*class, options) {
                kind.bitmap = true;
                kind.eight_bit = true;
                kind.flip = kind.flip || *negated;
            } else if *class == PosixClass::Blank {
                kind.bitmap = true;
                kind.eight_bit = true;
            } else {
                kind.prop_test = true;
            }
            let s = posix_set_counted(*class, *negated, options, cache, offset, Tracked(st))?;
            if max > 0xff && s.props.is_empty() {
                let r = plain_ranges(&s, max, offset, Tracked(st))?;
                proof {
                    lemma_wf_len(listed@);
                    lemma_wf_len(r@);
                }
                *listed = union_counted(listed, &r, max, offset, Tracked(st))?;
            }
            set.add(s, max, offset, Tracked(st))?;
        }
        ClassItem::Property(p) => {
            found.has_property = true;
            // The name's lookup (`18 len + 73` steps).
            let p = property(p, options, offset, Tracked(st))?;
            match (p.prop, p.negated) {
                (Property::Any, false) => *any = true,
                // `\P{Any}` adds nothing.
                (Property::Any, true) => {}
                _ => {
                    kind.prop_test = true;
                    set.add(prop_set(p.prop, p.negated, offset)?, max, offset, Tracked(st))?;
                }
            }
        }
        _ => return Err(internal(offset)),
    }
    Ok(())
}

/// [`leaf`]'s kind from its literals (folded): whether one is below 256
/// (`literals.iter().any(|r| r.0 <= 0xff)`), and whether the ranges
/// `compile_optimize_class()` lists, with them and a positive `\p{Any}`,
/// cover every character from 256 up. PW6 (#1168): a round per literal
/// and the one that ends the scan, two unions and a scan of the result.
fn leaf_listed(
    literals: &[(u32, u32)],
    listed: &mut Ranges,
    kind: &mut LeafKind,
    any: bool,
    max: u32,
    offset: usize,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<(), ParseError>)
    requires
        normal(old(listed)@, max),
    ensures
        final(st).n <= old(st).n + literals@.len() + 1 + 134 * (lcap() + 1) + 134 * (lcap() + literals@.len()) + lcap(),
        !any && max <= 0xff ==> r is Ok,
{
    let ghost s2 = st.n;
    let mut k: usize = 0;
    while k < literals.len()
        invariant
            k <= literals@.len(),
            st.n <= s2 + k,
        decreases literals@.len() - k,
    {
        if literals[k].0 <= 0xff {
            kind.eight_bit = true;
            break;
        }
        proof {
            st.n = st.n + 1;
        }
        k += 1;
    }
    proof {
        // The round that found one.
        st.n = st.n + 1;
        lemma_wf_len(listed@);
    }
    if any {
        let all = [(0u32, max)];
        *listed = union_counted(listed, &all, max, offset, Tracked(st))?;
        proof {
            lemma_wf_len(listed@);
        }
    }
    if max > 0xff {
        *listed = union_counted(listed, literals, max, offset, Tracked(st))?;
        proof {
            lemma_wf_len(listed@);
        }
        kind.high_any = covers_high(listed, max, Tracked(st));
    }
    Ok(())
}

/// [`leaf`]'s rounds over its items: the literals and ranges listed in
/// `literals`, the other items added to `set` ([`leaf_item`]). PW6
/// (#1168): `600` lists' worth per unit of the items' weight.
#[allow(clippy::too_many_arguments)]
fn leaf_scan(
    items: &[ClassItem],
    options: OptionBits,
    max: u32,
    cache: &mut Cache,
    literals: &mut Ranges,
    set: &mut Union,
    kind: &mut LeafKind,
    any: &mut bool,
    listed: &mut Ranges,
    found: &mut Lowered,
    offset: usize,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<(), ParseError>)
    requires
        old(cache).wf(),
        old(literals)@.len() == 0,
        old(set).ok(),
        old(set).ranges@.len() == 0 && old(set).props@.len() == 0 && old(set).negated@.len() == 0,
        old(set).weight() == 0,
        !*old(any),
        normal(old(listed)@, max),
        plain_items(items@) && options.compile & opt::UTF == 0 && options.compile & opt::CASELESS == 0
            && old(cache).width == Width::W8 ==> max == 0xff,
    ensures
        final(cache).wf(),
        final(cache).tables == old(cache).tables,
        final(cache).width == old(cache).width,
        normal(final(listed)@, max),
        r is Ok ==> {
            &&& final(set).ok()
            &&& final(literals)@.len() <= items@.len()
            &&& final(set).ranges@.len() <= items@.len() * (lcap() + 1)
            &&& final(set).weight() <= 6 * items@.len()
        },
        final(st).n <= old(st).n + items_w(items@) * (600 * lcap()),
        plain_items(items@) && options.compile & opt::UTF == 0 && options.compile & opt::CASELESS == 0
            && old(cache).width == Width::W8 ==> {
            &&& r matches Err(e) ==> e == heap_error(offset)
            &&& *final(cache) == *old(cache) && *final(found) == *old(found)
            &&& final(set).ranges@.len() == 0 && final(set).props@.len() == 0 && final(set).negated@.len() == 0 && !*final(any)
            &&& r is Ok ==> forall|ch: int| #[trigger] covers(final(literals)@, ch) == crate::subset::class_has(
                items@,
                items@.len() as int,
                ch,
            )
        },
{
    let ghost lit = plain_items(items@) && options.compile & opt::UTF == 0 && options.compile & opt::CASELESS == 0
        && cache.width == Width::W8;
    let ghost s0 = st.n;
    proof {
        lemma_items_w_len(items@);
        assert(items@.take(items@.len() as int) =~= items@);
    }
    let mut i: usize = 0;
    while i < items.len()
        invariant
            cache.wf(),
            cache.tables == old(cache).tables,
            cache.width == old(cache).width,
            i <= items@.len(),
            set.ok(),
            normal(listed@, max),
            literals@.len() <= i,
            set.ranges@.len() <= i * (lcap() + 1),
            set.weight() <= 6 * i,
            st.n <= s0 + items_w(items@.take(i as int)) * (600 * lcap()),
            s0 == old(st).n,
            items_w(items@.take(items@.len() as int)) == items_w(items@),
            lit == (plain_items(items@) && options.compile & opt::UTF == 0 && options.compile & opt::CASELESS == 0
                && old(cache).width == Width::W8),
            lit ==> max == 0xff,
            lit ==> *cache == *old(cache) && *found == *old(found),
            lit ==> set.ranges@.len() == 0 && set.props@.len() == 0 && set.negated@.len() == 0 && !*any,
            lit ==> forall|ch: int| #[trigger] covers(literals@, ch) == crate::subset::class_has(items@, i as int, ch),
        decreases items@.len() - i,
    {
        let ghost l0 = literals@;
        let ghost si = st.n;
        proof {
            st.n = st.n + 1;
            lemma_items_w_take(items@, i as int);
            lemma_items_w_split(items@, i + 1, items@.len() as int);
            lemma_leaf_round(
                items_w(items@.take(i as int)),
                items_w(items@.take(i + 1)),
                item_w(items@[i as int]),
                items_w(items@),
            );
            assert(items_w(items@.take(i + 1)) * (600 * lcap()) <= items_w(items@) * (600 * lcap())) by (nonlinear_arith)
                requires
                    items_w(items@.take(i + 1)) <= items_w(items@),
            ;
        }
        match &items[i] {
            ClassItem::Literal(ch) => {
                kind.bitmap = true;
                note(found, *ch);
                push_one(literals, (*ch, *ch), offset)?;
                proof {
                    if lit {
                        lemma_covers_push(l0, (*ch, *ch));
                        assert(literals@ == l0.push((*ch, *ch)));
                        assert forall|c: int| #[trigger] covers(literals@, c) == crate::subset::class_has(items@, i + 1, c) by {
                            crate::subset::lemma_class_has_step(items@, i as int, c);
                        }
                    }
                }
            }
            ClassItem::Range { first, last } => {
                kind.bitmap = true;
                note(found, *first);
                note(found, *last);
                push_one(literals, (*first, *last), offset)?;
                proof {
                    if lit {
                        lemma_covers_push(l0, (*first, *last));
                        assert(literals@ == l0.push((*first, *last)));
                        assert forall|c: int| #[trigger] covers(literals@, c) == crate::subset::class_has(items@, i + 1, c) by {
                            crate::subset::lemma_class_has_step(items@, i as int, c);
                        }
                    }
                }
            }
            item => {
                proof {
                    assert(!plain_item(items@[i as int]));
                }
                leaf_item(item, options, max, cache, set, kind, any, listed, found, offset, Tracked(st))?;
            },
        }
        proof {
            assert(st.n <= si + 1 + 560 * lcap() + 18 * item_w(items@[i as int]) + 73);
            lemma_mul_succ(i as nat, lcap() + 1);
        }
        i += 1;
    }
    Ok(())
}

/// One leaf: a run of a class's items with no nested class between them,
/// which upstream compiles with `compile_class_not_nested()`. Returns the
/// leaf's set (not negated) and its kind. A leaf of [`plain_items`] in the
/// 8-bit library outside UTF and caseless mode is the set of its
/// characters, found and the cache untouched.
fn leaf(
    items: &[ClassItem],
    options: OptionBits,
    rule: AnyRule,
    cache: &mut Cache,
    found: &mut Lowered,
    offset: usize,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<(ClassSet, LeafKind), ParseError>)
    requires
        old(cache).wf(),
    ensures
        final(cache).wf(),
        final(cache).tables == old(cache).tables,
        final(cache).width == old(cache).width,
        r matches Ok((s, _)) ==> wf(s.ranges@) && s.props@.len() <= 6 * items@.len(),
        final(st).n <= old(st).n + leaf_bound(items_w(items@)),
        plain_items(items@) && options.compile & opt::UTF == 0 && options.compile & opt::CASELESS == 0
            && old(cache).width == Width::W8 ==> {
            &&& r matches Err(e) ==> e == heap_error(offset)
            &&& r matches Ok((s, _)) ==> s.props@.len() == 0 && !s.negated && forall|ch: int|
                #[trigger] covers(s.ranges@, ch) == (crate::subset::class_has(items@, items@.len() as int, ch) && ch <= 0xff)
            &&& r is Ok ==> *final(found) == *old(found) && *final(cache) == *old(cache)
        },
{
    let ghost lit = plain_items(items@) && options.compile & opt::UTF == 0 && options.compile & opt::CASELESS == 0
        && cache.width == Width::W8;
    let max = cache.max_char(options);
    let mut literals: Ranges = Vec::new();
    let mut set = Union::new();
    proof {
        lemma_nsum_unfold(set.negated@);
        lemma_items_w_len(items@);
    }
    let mut kind = LeafKind::default();
    let mut any = false;
    // The ranges `compile_optimize_class()` lists for the items other than
    // property tests (for `high_any`): the types and POSIX classes that
    // are not property tests here, `\p{Any}` and the literals below.
    let mut listed: Ranges = Vec::new();
    let ghost s0 = st.n;
    proof {
        lemma_leaf_scan_fits(items_w(items@));
    }
    leaf_scan(items, options, max, cache, &mut literals, &mut set, &mut kind, &mut any, &mut listed, found, offset, Tracked(st))?;
    let ghost l1 = literals@;
    let ghost n = items@.len();
    let ghost w = items_w(items@);
    let ghost m0 = literals@.len();
    proof {
        assert(items@.take(n as int) =~= items@);
        lemma_items_w_len(items@);
    }
    let ghost s1 = st.n;
    norm(&mut literals, max, Tracked(st));
    let ghost mn = literals@.len();
    let ghost sn = st.n;
    proof {
        assert(s1 <= s0 + w * (600 * lcap()));
        assert(sn + mn * 0xbb_0001 <= s0 + leaf_bound(w)) by (nonlinear_arith)
            requires
                sn <= s1 + 134 * m0,
                s1 <= s0 + w * (600 * lcap()),
                mn <= m0,
                m0 <= n,
                n <= w,
        ;
    }
    if options.compile & opt::CASELESS != 0 {
        case::fold_ranges(
            &mut literals,
            options,
            cache.tables,
            cache.width,
            &mut cache.cased,
            offset,
            Tracked(st),
        )?;
    }
    let ghost mm = literals@.len();
    proof {
        assert(mm <= mn * (1 + 0x44_0000) || mm <= mn);
        assert(mm <= m0 * 0x44_0001) by (nonlinear_arith)
            requires
                mm <= mn * (1 + 0x44_0000) || mm <= mn,
                mn <= m0,
        ;
        assert(st.n <= sn + mn * 0xbb_0001);
        assert(st.n <= s1 + m0 * 134 + m0 * 0xbb_0001) by (nonlinear_arith)
            requires
                st.n <= sn + mn * 0xbb_0001,
                sn <= s1 + 134 * m0,
                mn <= m0,
        ;
    }
    let ghost s2 = st.n;
    proof {
        // What the rest may cost, within the bound.
        lemma_leaf_tail(s0, s1, s2, mm, m0, n, w);
    }
    let out = leaf_end(&literals, &mut listed, &mut kind, any, rule, set, max, cache, offset, Ghost(n), Ghost(lit), Tracked(st))?;
    Ok((out, kind))
}

/// What [`leaf_end`] may spend, for `n` items and `mm` literals.
pub(crate) open spec fn leaf_end_bound(n: nat, mm: nat) -> nat {
    mm + 1 + 134 * (lcap() + 1) + 134 * (lcap() + mm) + lcap() + 2 + 134 * (n * (lcap() + 1) + mm + 1) + fin_bound()
        + 4096 * (6 * n) + pk() * (6 * n)
}

/// The end of [`leaf`], once its `n` items are scanned and the literals
/// folded: the listed ranges, the literals and `\p{Any}` added to the
/// union, and its finish. (Split from `leaf`, the same code, to keep
/// each within its resource limit.) `lit` is `leaf`'s literal case.
#[allow(clippy::too_many_arguments)]
fn leaf_end(
    literals: &[(u32, u32)],
    listed: &mut Ranges,
    kind: &mut LeafKind,
    any: bool,
    rule: AnyRule,
    set: Union,
    max: u32,
    cache: &mut Cache,
    offset: usize,
    Ghost(n): Ghost<nat>,
    Ghost(lit): Ghost<bool>,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<ClassSet, ParseError>)
    requires
        old(cache).wf(),
        set.ok(),
        normal(old(listed)@, max),
        set.ranges@.len() <= n * (lcap() + 1),
        set.weight() <= 6 * n,
        lit ==> set.ranges@.len() == 0 && set.props@.len() == 0 && set.negated@.len() == 0 && !any && max <= 0xff,
    ensures
        final(cache).wf(),
        final(cache).tables == old(cache).tables,
        final(cache).width == old(cache).width,
        r matches Ok(s) ==> wf(s.ranges@) && s.props@.len() <= 6 * n,
        final(st).n <= old(st).n + leaf_end_bound(n, literals@.len()),
        lit ==> {
            &&& r matches Err(e) ==> e == heap_error(offset)
            &&& r matches Ok(s) ==> s.props@.len() == 0 && !s.negated && forall|ch: int|
                #[trigger] covers(s.ranges@, ch) == (covers(literals@, ch) && ch <= max)
            &&& *final(cache) == *old(cache)
        },
{
    let mut set = set;
    let ghost mm = literals@.len();
    let ghost s2 = st.n;
    leaf_listed(literals, listed, kind, any, max, offset, Tracked(st))?;
    let ghost s3 = st.n;
    proof {
        assert(s3 <= s2 + mm + 1 + 134 * (lcap() + 1) + 134 * (lcap() + mm) + lcap());
    }
    let ghost l2 = literals@;
    set.add_ranges(literals, offset)?;
    proof {
        if lit {
            assert(set.ranges@ =~= l2);
        }
    }
    // In the 8-bit library without UTF, upstream keeps a positive
    // `\p{Any}` only in the leaf's bitmap (`compile_class_not_nested()`),
    // and a class with property tests leaves its bitmap out when no item
    // sets bits in it: `[\p{Any}\p{Nd}]` is `[\p{Nd}]`. (`class` chooses
    // the rule.)
    let lost = match rule {
        AnyRule::Keep => false,
        AnyRule::Whole => kind.prop_test && !kind.bitmap,
        AnyRule::NoBitmap => kind.prop_test,
    };
    if any && !lost {
        set.add_ranges(&[(0, max)], offset)?;
    }
    proof {
        assert(set.ranges@.len() <= n * (lcap() + 1) + mm + 1);
        assert(set.weight() <= 6 * n);
    }
    let ghost s4 = st.n;
    proof {
        // The finish: its normalize, at most 6 items per item resolved.
        let rl = set.ranges@.len();
        let sw = set.weight();
        assert(s4 + 134 * rl + fin_bound() + 4096 * sw + pk() * sw <= s2 + leaf_end_bound(n, mm)) by (nonlinear_arith)
            requires
                s4 == s3,
                s3 <= s2 + mm + 1 + 134 * (lcap() + 1) + 134 * (lcap() + mm) + lcap(),
                rl <= n * (lcap() + 1) + mm + 1,
                sw <= 6 * n,
        ;
    }
    set.finish(max, cache, offset, Tracked(st))
}

/// The runs of `items` between nested classes, and the nested classes.
enum Piece<'a> {
    Leaf(&'a [ClassItem]),
    Nested(NodeId),
}

/// The first piece of `rest` and the items after it: a nested class, or
/// the run up to the next one.
fn next_piece<'a>(rest: &'a [ClassItem], Tracked(st): Tracked<&mut Steps>) -> (r: Option<(Piece<'a>, &'a [ClassItem])>)
    ensures
        final(st).n <= old(st).n + 1 + rest@.len() - (match r {
            Some(p) => p.1@.len(),
            None => 0,
        }),
        r matches Some(p) ==> p.1@.len() < rest@.len() && p.1@ == rest@.subrange(
            rest@.len() - p.1@.len(),
            rest@.len() as int,
        ),
        r is None ==> rest@.len() == 0,
        r matches Some((Piece::Leaf(run), tail)) ==> {
            &&& run@.len() > 0
            &&& run@ + tail@ == rest@
            &&& forall|i: int| 0 <= i < run@.len() ==> !(#[trigger] run@[i] is Nested)
            &&& tail@.len() > 0 ==> tail@[0] is Nested
        },
        r matches Some((Piece::Nested(id), tail)) ==> rest@[0] == ClassItem::Nested(id) && tail@ == rest@.drop_first(),
{
    let (first, tail) = rest.split_first()?;
    if let ClassItem::Nested(id) = first {
        proof {
            assert(tail@ =~= rest@.subrange(rest@.len() - tail@.len(), rest@.len() as int));
        }
        return Some((Piece::Nested(*id), tail));
    }
    let mut n: usize = 0;
    while n < rest.len()
        invariant
            n <= rest@.len(),
            rest@.len() > 0,
            !(rest@[0] is Nested),
            forall|i: int| 0 <= i < n ==> !(#[trigger] rest@[i] is Nested),
            st.n <= old(st).n + n,
        ensures
            n <= rest@.len(),
            forall|i: int| 0 <= i < n ==> !(#[trigger] rest@[i] is Nested),
            n == rest@.len() || rest@[n as int] is Nested,
            n > 0,
            st.n <= old(st).n + n,
        decreases rest@.len() - n,
    {
        if matches!(rest[n], ClassItem::Nested(_)) {
            break;
        }
        proof {
            st.n = st.n + 1;
        }
        n += 1;
    }
    proof {
        // The round that ends the run.
        st.n = st.n + 1;
    }
    // `first` is not nested, so the run is not empty.
    proof {
        if n == 0 {
            assert(!(rest@[0] is Nested));
        }
        assert(rest@.subrange(0, n as int) + rest@.subrange(n as int, rest@.len() as int) =~= rest@);
    }
    let (run, tail) = rest.split_at(n);
    proof {
        assert(tail@ =~= rest@.subrange(rest@.len() - tail@.len(), rest@.len() as int));
    }
    Some((Piece::Leaf(run), tail))
}

/// Whether some item is a nested class.
fn has_nested(items: &[ClassItem], Tracked(st): Tracked<&mut Steps>) -> (r: bool)
    ensures
        !r <==> forall|k: int| 0 <= k < items@.len() ==> !(#[trigger] items@[k] is Nested),
        final(st).n <= old(st).n + items@.len(),
{
    let mut k: usize = 0;
    while k < items.len()
        invariant
            k <= items@.len(),
            forall|j: int| 0 <= j < k ==> !(#[trigger] items@[j] is Nested),
            st.n <= old(st).n + k,
        decreases items@.len() - k,
    {
        proof {
            st.n = st.n + 1;
        }
        if matches!(items[k], ClassItem::Nested(_)) {
            return true;
        }
        k += 1;
    }
    false
}

/// A positive set of the characters of the [`plain_items`] `items`, below
/// 256, with no property test.
spec fn plain_set(s: ClassSet, items: Seq<ClassItem>) -> bool {
    &&& s.props@.len() == 0
    &&& !s.negated
    &&& forall|ch: int| #[trigger] covers(s.ranges@, ch) == (crate::subset::class_has(items, items.len() as int, ch) && ch <= 0xff)
}

/// The property items of a held-back first piece, if any.
spec fn first_props(first: Option<ClassSet>) -> nat {
    match first {
        Some(f) => f.props@.len(),
        None => 0,
    }
}

/// Lowers one `[...]` class's own items, given the sets of its nested
/// classes in order. A positive class of [`plain_items`] with no nested
/// class, in the 8-bit library outside UTF and caseless mode, is the set
/// of its characters, found and the cache untouched.
// `loop` with `let`-`else` and nested `if`s, not `while let` or let
// chains, which Verus does not support.
#[allow(clippy::while_let_loop, clippy::collapsible_if, clippy::too_many_arguments)]
fn class_items(
    c: &ast::Class,
    options: OptionBits,
    rule: AnyRule,
    nested: Vec<ClassSet>,
    cache: &mut Cache,
    found: &mut Lowered,
    offset: usize,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<ClassSet, ParseError>)
    requires
        old(cache).wf(),
        sets_ok(nested@),
    ensures
        final(cache).wf(),
        final(cache).tables == old(cache).tables,
        final(cache).width == old(cache).width,
        plain_items(c.items@) && c.items@.len() > 0 && options.compile & opt::UTF == 0
            && options.compile & opt::CASELESS == 0 && old(cache).width == Width::W8 ==> {
            &&& r matches Err(e) ==> e == heap_error(offset)
            &&& r matches Ok(s) ==> plain_set((ClassSet { negated: false, ..s }), c.items@) && s.negated == c.negated
            &&& r is Ok ==> *final(found) == *old(found) && *final(cache) == *old(cache)
        },
        r matches Ok(s) ==> s.ranges@.len() <= lcap() && s.props@.len() <= 6 * items_w(c.items@) + nsum(nested@),
        final(st).n + pk() * (if r is Ok { r->Ok_0.props@.len() } else { 0 }) <= old(st).n + ci_bound(items_w(c.items@))
            + (4096 + pk()) * nsum(nested@),
{
    let ghost lit = plain_items(c.items@) && c.items@.len() > 0 && options.compile & opt::UTF == 0
        && options.compile & opt::CASELESS == 0 && cache.width == Width::W8;
    let ghost all = c.items@;
    let ghost nested0 = nested@;
    let ghost s0 = st.n;
    let max = cache.max_char(options);
    let mut set = Union::new();
    let mut nested_it = nested.into_iter();
    // The first piece is held back: the union of one positive set is that
    // set (normalized, as every piece is), so it need not be rebuilt.
    let mut first: Option<ClassSet> = None;
    let mut rest: &[ClassItem] = &c.items;
    proof {
        assert(all.subrange(0, all.len() as int) =~= all);
        assert(all.take(all.len() as int) =~= all);
        assert(all.take(0) =~= Seq::<ClassItem>::empty());
        assert(nested0.take(0) =~= Seq::<ClassSet>::empty());
        lemma_nsum_unfold(set.negated@);
        lemma_nsum_unfold(nested0.take(0));
        lemma_items_w_len(all);
    }
    loop
        invariant_except_break
            st.n <= s0 + items_w(all.take(all.len() - rest@.len())) * (9600 * lcap()),
        invariant
            cache.wf(),
            cache.tables == old(cache).tables,
            cache.width == old(cache).width,
            all == c.items@,
            all.take(all.len() as int) == all,
            rest@.len() <= all.len(),
            rest@ == all.subrange(all.len() - rest@.len(), all.len() as int),
            nested_it.obeys_prophetic_iter_laws(),
            s0 == old(st).n,
            nested0 == nested@,
            nested_it.remaining().len() <= nested0.len(),
            nested_it.remaining() == nested0.subrange(nested0.len() - nested_it.remaining().len(), nested0.len() as int),
            sets_ok(nested0),
            set.ok(),
            first is Some ==> set.ranges@.len() == 0 && set.negated@.len() == 0 && set.props@.len() == 0
                && all.len() - rest@.len() >= 1,
            first matches Some(f) ==> f.ranges@.len() <= lcap(),
            set.ranges@.len() <= (all.len() - rest@.len()) * (lcap() + 1),
            set.weight() + first_props(first) <= 6 * items_w(
                all.take(all.len() - rest@.len()),
            ) + nsum(nested0.take(nested0.len() - nested_it.remaining().len())),
            lit == (plain_items(c.items@) && c.items@.len() > 0 && options.compile & opt::UTF == 0
                && options.compile & opt::CASELESS == 0 && old(cache).width == Width::W8),
            lit ==> max == 0xff,
            lit ==> *cache == *old(cache) && *found == *old(found),
            lit ==> set.ranges@.len() == 0 && set.props@.len() == 0 && set.negated@.len() == 0,
            lit ==> (first is None && rest@ == c.items@) || (first matches Some(s) && rest@.len() == 0 && plain_set(
                s,
                c.items@,
            )),
        ensures
            cache.wf(),
            cache.tables == old(cache).tables,
            lit ==> max == 0xff && *cache == *old(cache) && *found == *old(found),
            lit ==> (first matches Some(s) && plain_set(s, c.items@)),
            rest@.len() == 0,
            // (The round that finds no piece is the `+ 1`.)
            st.n <= s0 + 1 + items_w(all) * (9600 * lcap()),
        decreases rest@.len(),
    {
        let ghost rest0 = rest@;
        let ghost d0 = (all.len() - rest@.len()) as int;
        let ghost sp = st.n;
        let ghost nr0 = nested_it.remaining();
        let Some((piece, tail)) = next_piece(rest, Tracked(st)) else { break };
        proof {
            if lit {
                assert(rest0 == c.items@);
                if let Piece::Leaf(run) = piece {
                    if tail@.len() > 0 {
                        assert(rest0[run@.len() as int] == tail@[0]);
                    }
                    assert(tail@.len() == 0);
                    assert(run@ =~= c.items@);
                } else {
                    assert(rest0[0] is Nested);
                }
            }
        }
        rest = tail;
        let ghost d1 = (all.len() - rest@.len()) as int;
        // The piece's items and weight.
        proof {
            assert(tail@ =~= all.subrange(d1, all.len() as int));
            lemma_items_w_split(all, d0, d1);
            lemma_items_w_len(all.subrange(d0, d1));
            match piece {
                Piece::Leaf(run) => {
                    assert(run@ =~= all.subrange(d0, d1));
                },
                Piece::Nested(_) => {
                    assert(d1 == d0 + 1);
                },
            }
        }
        let ghost pw = items_w(all.subrange(d0, d1));
        let ghost sl = st.n;
        proof {
            lemma_items_w_split(all, d1, all.len() as int);
            assert(sp + 1 + (d1 - d0) + leaf_bound(pw) + 2 * add_bound() <= s0 + ci_bound(items_w(all)))
                by (nonlinear_arith)
                requires
                    sp <= s0 + items_w(all.take(d0)) * (9600 * lcap()),
                    items_w(all.take(d1)) == items_w(all.take(d0)) + pw,
                    items_w(all.take(d1)) <= items_w(all),
                    d1 - d0 <= pw,
                    pw >= 1,
            ;
        }
        let s = match piece {
            Piece::Leaf(items) => leaf(items, options, rule, cache, found, offset, Tracked(st))?.0,
            Piece::Nested(_) => {
                proof {
                    st.n = st.n + 1;
                }
                nested_it.next().ok_or_else(|| internal(offset))?
            },
        };
        proof {
            if nr0.len() > nested_it.remaining().len() {
                let k = nested0.len() - nr0.len();
                assert(s == nested0[k]);
                lemma_nsum_take(nested0, k);
                assert(nested0.take(nested0.len() - nested_it.remaining().len()) =~= nested0.take(k + 1));
                assert(nested_it.remaining() =~= nested0.subrange(k + 1, nested0.len() as int));
            }
            match piece {
                Piece::Leaf(_) => {
                    lemma_wf_len(s.ranges@);
                },
                Piece::Nested(_) => {
                    assert(s.ranges@.len() <= lcap());
                },
            }
        }
        let ghost sa = st.n;
        if let Some(f) = first.take() {
            set.add(f, max, offset, Tracked(st))?;
            set.add(s, max, offset, Tracked(st))?;
        } else if set.is_empty() {
            first = Some(s);
        } else {
            set.add(s, max, offset, Tracked(st))?;
        }
        proof {
            assert(st.n <= sp + 1 + (d1 - d0) + leaf_bound(pw) + 2 * add_bound());
            assert(st.n <= sp + pw * (9600 * lcap())) by (nonlinear_arith)
                requires
                    st.n <= sp + 1 + (d1 - d0) + leaf_bound(pw) + 2 * add_bound(),
                    d1 - d0 <= pw,
                    pw >= 1,
            ;
            assert(items_w(all.take(d0)) * (9600 * lcap()) + pw * (9600 * lcap()) == items_w(all.take(d1)) * (9600
                * lcap())) by (nonlinear_arith)
                requires
                    items_w(all.take(d1)) == items_w(all.take(d0)) + pw,
            ;
            assert(d0 * (lcap() + 1) + (lcap() + 1) <= d1 * (lcap() + 1)) by (nonlinear_arith)
                requires
                    d1 >= d0 + 1,
            ;
            assert(d1 >= 2 ==> 2 * (lcap() + 1) <= d1 * (lcap() + 1)) by (nonlinear_arith);
        }
    }
    proof {
        if lit {
            assert(first is Some);
        }
    }
    let ghost first0 = first;
    let ghost w = items_w(all);
    let ghost nn = nsum(nested0);
    let ghost s1 = st.n;
    proof {
        lemma_items_w_len(all);
        lemma_nsum_prefix(nested0, nested0.len() - nested_it.remaining().len());
        assert(set.ranges@.len() <= all.len() * (lcap() + 1));
        assert(set.weight() + first_props(first) <= 6 * w + nn);
    }
    // What the rest may cost, within the bound.
    let ghost lim = s0 + ci_bound(w) + (4096 + pk()) * nn;
    proof {
        assert(s1 + add_bound() + 134 * ((all.len() + 1) * (lcap() + 1)) + fin_bound() + (4096 + pk()) * (6 * w + nn)
            <= lim) by (nonlinear_arith)
            requires
                s1 <= s0 + 1 + w * (9600 * lcap()),
                all.len() <= w,
                lim == s0 + ci_bound(w) + (4096 + pk()) * nn,
        ;
    }
    let mut out = match first {
        Some(only) => if !only.negated {
            proof {
                assert(pk() * only.props@.len() <= (4096 + pk()) * (6 * w + nn)) by (nonlinear_arith)
                    requires
                        only.props@.len() <= 6 * w + nn,
                ;
            }
            only
        } else {
            set.add(only, max, offset, Tracked(st))?;
            proof {
                let r1 = set.ranges@.len();
                let k1 = set.weight();
                assert(r1 <= all.len() * (lcap() + 1) + lcap() + 1);
                assert(k1 <= 6 * w + nn);
                assert(134 * r1 + 4096 * k1 + pk() * k1 <= 134 * ((all.len() + 1) * (lcap() + 1)) + (4096 + pk()) * (6
                    * w + nn)) by (nonlinear_arith)
                    requires
                        r1 <= all.len() * (lcap() + 1) + lcap() + 1,
                        k1 <= 6 * w + nn,
                ;
            }
            set.finish(max, cache, offset, Tracked(st))?
        },
        None => {
            proof {
                let r1 = set.ranges@.len();
                let k1 = set.weight();
                assert(134 * r1 + 4096 * k1 + pk() * k1 <= 134 * ((all.len() + 1) * (lcap() + 1)) + (4096 + pk()) * (6
                    * w + nn)) by (nonlinear_arith)
                    requires
                        r1 <= all.len() * (lcap() + 1),
                        k1 <= 6 * w + nn,
                ;
            }
            set.finish(max, cache, offset, Tracked(st))?
        },
    };
    proof {
        assert(out.props@.len() <= 6 * w + nn);
        assert(st.n + pk() * out.props@.len() <= lim);
        assert(st.n + pk() * out.props@.len() <= s0 + ci_bound(w) + (4096 + pk()) * nn);
        if wf(out.ranges@) {
            lemma_wf_len(out.ranges@);
        }
        assert(out.ranges@.len() <= lcap());
    }
    proof {
        if lit {
            assert(out == first0->Some_0);
            assert(plain_set(out, c.items@));
            assert(*found == *old(found));
            assert(*cache == *old(cache));
        }
    }
    let ghost out0 = out;
    if c.negated {
        out.negated = !out.negated;
    }
    proof {
        if lit {
            assert((ClassSet { negated: false, ..out }) == out0);
        }
    }
    Ok(out)
}

/// The nested class nodes of a class or class operation: its nested
/// items, then its operands.
fn class_children(node: &ast::Node) -> (r: Option<(&[ClassItem], &[NodeId])>)
    ensures
        r matches Some((i, o)) ==> i@ == kid_items(*node) && o@ == kid_ops(*node),
{
    match &node.kind {
        ast::NodeKind::Class(c) => Some((&c.items, &[])),
        ast::NodeKind::ClassSetOp(op) => Some((&[], &op.operands)),
        _ => None,
    }
}

/// The number of [`class_children`].
fn child_count(items: &[ClassItem], operands: &[NodeId], Tracked(st): Tracked<&mut Steps>) -> (r: usize)
    ensures
        final(st).n <= old(st).n + items@.len(),
        r <= items@.len() + operands@.len(),
{
    let mut n: usize = 0;
    let mut i: usize = 0;
    while i < items.len()
        invariant
            n <= i <= items@.len(),
            st.n <= old(st).n + i,
        decreases items@.len() - i,
    {
        proof {
            st.n = st.n + 1;
        }
        if matches!(items[i], ClassItem::Nested(_)) {
            n += 1;
        }
        i += 1;
    }
    n.saturating_add(operands.len())
}

/// Pushes `child` of `id` onto `work`: an error unless it comes before
/// `id`.
fn push_child<T>(work: &mut Vec<T>, item: T, child: NodeId, id: NodeId, offset: usize) -> (r: Result<(), ParseError>)
    ensures
        r is Ok ==> final(work)@ == old(work)@.push(item) && child.spec_index() < id.spec_index(),
{
    if child.index() >= id.index() {
        return Err(internal(offset));
    }
    push_one(work, item, offset)
}

/// Whether upstream gives the extended class `root` a bitmap
/// (`context.needs_bitmap` in `compile_class_nested()`), which decides
/// what a positive `\p{Any}` means in the 8-bit library without UTF
/// ([`AnyRule::NoBitmap`]).
///
/// Upstream pushes negations down to the leaves as it compiles. A leaf
/// with property tests needs the bitmap when an item sets bits in it; one
/// without needs it unless, with the pushed negation applied, it matches
/// every character (`OP_ALLANY`) or none with an unflipped opcode.
// `loop` with `let`-`else` and nested `if`s, not `while let` or let
// chains, which Verus does not support.
#[allow(clippy::while_let_loop, clippy::collapsible_if)]
fn needs_bitmap(
    ast: &Ast,
    root: NodeId,
    cache: &mut Cache,
    offset: usize,
    Ghost(p): Ghost<nat>,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<bool, ParseError>)
    requires
        old(cache).wf(),
    ensures
        final(cache).wf(),
        final(cache).tables == old(cache).tables,
        final(cache).width == old(cache).width,
        final(st).n <= old(st).n + tsum(ast.nodes@, root.spec_index(), ncf(p)),
{
    let ghost nodes = ast.nodes@;
    let ghost f = ncf(p);
    let ghost start = st.n + tsum(nodes, root.spec_index(), f);
    let mut found = Lowered {
        set: ClassSet::default(),
        has_property: false,
        has_cr_or_lf: false,
        shape: None,
    };
    let mut work = crate::parse::try_one((root, false), offset)?;
    proof {
        lemma_wsum2_pop(nodes, work@, f);
        assert(wsum2(nodes, work@, f) == tsum(nodes, root.spec_index(), f));
    }
    let mut budget = root.index().saturating_add(1);
    loop
        invariant
            cache.wf(),
            cache.tables == old(cache).tables,
            cache.width == old(cache).width,
            nodes == ast.nodes@,
            f == ncf(p),
            start == old(st).n + tsum(ast.nodes@, root.spec_index(), f),
            st.n + wsum2(nodes, work@, f) <= start,
        decreases budget,
    {
        let ghost w0 = work@;
        let Some((id, pushed)) = work.pop() else { break };
        let ghost rest = work@;
        proof {
            assert(w0.drop_last() =~= rest);
            lemma_wsum2_pop(ast.nodes@, w0, ncf(p));
        }
        budget = budget.checked_sub(1).ok_or_else(|| internal(offset))?;
        let n = ast.get(id).ok_or_else(|| internal(offset))?;
        let ghost sn = st.n;
        let ghost i = id.spec_index();
        let ghost items0 = kid_items(*n);
        let ghost ops0 = kid_ops(*n);
        proof {
            lemma_tsum_unfold(nodes, i, *n, i, f);
            assert(tsum(nodes, i, f) == node_cost(*n, p) + isum(nodes, items0, i, f) + osum(nodes, ops0, i, f));
            assert(sn + node_cost(*n, p) + isum(nodes, items0, i, f) + osum(nodes, ops0, i, f) + wsum2(nodes, rest, f) <= start);
            lemma_node_cost_ow(*n, p);
            st.n = st.n + 1;
            lemma_sums_take0(nodes, items0, ops0, i, f);
        }
        match &n.kind {
            ast::NodeKind::Class(c) => {
                proof {
                    lemma_items_w_len(items0);
                    assert(1 + 2 * items0.len() + (1 + items_w(items0)) * (12000 * lcap()) <= node_cost(*n, p))
                        by (nonlinear_arith)
                        requires
                            ow(*n) >= 1 + items_w(items0),
                            items_w(items0) >= items0.len(),
                            node_cost(*n, p) >= (ow(*n) + 1) * (100_000 * lcap()),
                    ;
                }
                let nested = has_nested(&c.items, Tracked(st));
                // A class with nested classes (or the root) is itself an
                // extended class: its negation is pushed to its pieces.
                let (own, pushed) = if nested || id == root {
                    (false, pushed != c.negated)
                } else {
                    (c.negated, pushed)
                };
                if pieces_need_bitmap(&c.items, n.options, own, pushed, cache, &mut found, offset, Tracked(st))? {
                    return Ok(true);
                }
                proof {
                    assert(st.n + items0.len() + isum(nodes, items0, i, f) + wsum2(nodes, rest, f) <= start);
                }
                push_kids(n, id, pushed, pushed, &mut work, offset, Ghost(nodes), Ghost(f), Tracked(st))?;
            }
            ast::NodeKind::ClassSetOp(_) => {
                proof {
                    lemma_class_enter_cost(*n, p, items0.len(), ops0.len());
                    assert(st.n + ops0.len() + osum(nodes, ops0, i, f) + wsum2(nodes, rest, f) <= start);
                }
                push_kids(n, id, pushed, pushed, &mut work, offset, Ghost(nodes), Ghost(f), Tracked(st))?;
            }
            _ => return Err(internal(offset)),
        }
    }
    Ok(false)
}

/// Pushes the nested classes of class `n` (node `id`), each with
/// `item_flag`, or the operands of class operation `n`, each with the
/// negation `pushed` puts on it as upstream folds the operation, onto a
/// walk's `work`: an error unless each comes before `id`. PW6 (#1168): a
/// round per item or operand, and the children's trees ([`isum`],
/// [`osum`] under `f`) on `work`.
#[allow(clippy::too_many_arguments)]
fn push_kids(
    n: &ast::Node,
    id: NodeId,
    item_flag: bool,
    pushed: bool,
    work: &mut Vec<(NodeId, bool)>,
    offset: usize,
    Ghost(nodes): Ghost<Seq<ast::Node>>,
    Ghost(f): Ghost<spec_fn(ast::Node) -> nat>,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<(), ParseError>)
    ensures
        final(st).n <= old(st).n + kid_items(*n).len() + kid_ops(*n).len(),
        r is Ok ==> wsum2(nodes, final(work)@, f) == wsum2(nodes, old(work)@, f) + isum(nodes, kid_items(*n), id.spec_index(), f)
            + osum(nodes, kid_ops(*n), id.spec_index(), f),
{
    let ghost i = id.spec_index();
    let ghost items0 = kid_items(*n);
    let ghost ops0 = kid_ops(*n);
    let ghost w0 = work@;
    let ghost s0 = st.n;
    proof {
        lemma_sums_take0(nodes, items0, ops0, i, f);
        assert(isum(nodes, Seq::<ClassItem>::empty(), i, f) == 0);
        assert(osum(nodes, Seq::<NodeId>::empty(), i, f) == 0);
    }
    match &n.kind {
        ast::NodeKind::Class(c) => {
            let mut k: usize = 0;
            while k < c.items.len()
                invariant
                    c.items@ == items0,
                    items0 == kid_items(*n),
                    ops0 == kid_ops(*n),
                    ops0.len() == 0,
                    k <= items0.len(),
                    i == id.spec_index(),
                    s0 == old(st).n,
                    w0 == old(work)@,
                    st.n <= s0 + k,
                    wsum2(nodes, work@, f) == wsum2(nodes, w0, f) + isum(nodes, items0.take(k as int), i, f),
                decreases items0.len() - k,
            {
                proof {
                    st.n = st.n + 1;
                    lemma_isum_take(nodes, items0, k as int, i, f);
                    assert(st.n <= s0 + items0.len());
                    assert(items0 == kid_items(*n));
                }
                if let ClassItem::Nested(child) = &c.items[k] {
                    let ghost w1 = work@;
                    push_child(work, (*child, item_flag), *child, id, offset)?;
                    proof {
                        lemma_wsum2_push(nodes, w1, (*child, item_flag), f);
                    }
                }
                k += 1;
            }
            proof {
                assert(items0.take(items0.len() as int) =~= items0);
            }
        }
        ast::NodeKind::ClassSetOp(op) => {
            let mut j: usize = 0;
            while j < op.operands.len()
                invariant
                    op.operands@ == ops0,
                    items0 == kid_items(*n),
                    ops0 == kid_ops(*n),
                    items0.len() == 0,
                    j <= ops0.len(),
                    i == id.spec_index(),
                    s0 == old(st).n,
                    w0 == old(work)@,
                    st.n <= s0 + j,
                    wsum2(nodes, work@, f) == wsum2(nodes, w0, f) + osum(nodes, ops0.take(j as int), i, f),
                decreases op.operands@.len() - j,
            {
                proof {
                    st.n = st.n + 1;
                    lemma_osum_take(nodes, ops0, j as int, i, f);
                    assert(st.n <= s0 + ops0.len());
                    assert(ops0 == kid_ops(*n));
                }
                let operand = op.operands[j];
                let negated = match op.op {
                    ClassOperator::Not => !pushed,
                    // A minus B is A and not-B; not-(A minus B) is
                    // not-A or B.
                    ClassOperator::Difference if j > 0 => !pushed,
                    _ => pushed,
                };
                let ghost w1 = work@;
                push_child(work, (operand, negated), operand, id, offset)?;
                proof {
                    lemma_wsum2_push(nodes, w1, (operand, negated), f);
                }
                j += 1;
            }
            proof {
                assert(ops0.take(ops0.len() as int) =~= ops0);
            }
        }
        _ => {},
    }
    Ok(())
}

/// The leaves of a class's items (`needs_bitmap`): whether one makes the
/// extended class need a bitmap. PW6 (#1168): at most `12000` lists' worth
/// per unit of the items' weight, and as much once.
// `loop` with `let`-`else`, not `while let`, which Verus does not support.
#[allow(clippy::while_let_loop, clippy::too_many_arguments)]
#[verifier::spinoff_prover]
fn pieces_need_bitmap(
    items: &[ClassItem],
    options: OptionBits,
    own: bool,
    pushed: bool,
    cache: &mut Cache,
    found: &mut Lowered,
    offset: usize,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<bool, ParseError>)
    requires
        old(cache).wf(),
    ensures
        final(cache).wf(),
        final(cache).tables == old(cache).tables,
        final(cache).width == old(cache).width,
        final(st).n <= old(st).n + (1 + items_w(items@)) * (12000 * lcap()),
{
    let ghost all = items@;
    let ghost s0 = st.n;
    let mut rest: &[ClassItem] = items;
    proof {
        assert(all.subrange(0, all.len() as int) =~= all);
        assert(all.take(all.len() as int) =~= all);
        assert(all.take(0) =~= Seq::<ClassItem>::empty());
    }
    loop
        invariant_except_break
            st.n <= s0 + items_w(all.take(all.len() - rest@.len())) * (12000 * lcap()),
        invariant
            cache.wf(),
            cache.tables == old(cache).tables,
            cache.width == old(cache).width,
            all == items@,
            all.take(all.len() as int) == all,
            rest@.len() <= all.len(),
            rest@ == all.subrange(all.len() - rest@.len(), all.len() as int),
            st.n <= s0 + 1 + items_w(all) * (12000 * lcap()),
            s0 == old(st).n,
        ensures
            st.n <= s0 + 1 + items_w(all) * (12000 * lcap()),
        decreases rest@.len(),
    {
        let ghost d0 = (all.len() - rest@.len()) as int;
        let ghost sp = st.n;
        proof {
            lemma_items_w_split(all, d0, all.len() as int);
        }
        let Some((piece, tail)) = next_piece(rest, Tracked(st)) else { break };
        rest = tail;
        let ghost d1 = (all.len() - rest@.len()) as int;
        proof {
            assert(tail@ =~= all.subrange(d1, all.len() as int));
            lemma_items_w_split(all, d0, d1);
            lemma_items_w_split(all, d1, all.len() as int);
            lemma_items_w_len(all.subrange(d0, d1));
            if let Piece::Leaf(run) = piece {
                assert(run@ =~= all.subrange(d0, d1));
            }
        }
        let ghost pw = items_w(all.subrange(d0, d1));
        proof {
            assert(sp + pw * (12000 * lcap()) <= s0 + items_w(all.take(d1)) * (12000 * lcap())) by (nonlinear_arith)
                requires
                    sp <= s0 + items_w(all.take(d0)) * (12000 * lcap()),
                    items_w(all.take(d1)) == items_w(all.take(d0)) + pw,
            ;
            assert(items_w(all.take(d1)) * (12000 * lcap()) <= items_w(all) * (12000 * lcap())) by (nonlinear_arith)
                requires
                    items_w(all.take(d1)) <= items_w(all),
            ;
            assert(1 + items_w(all) * (12000 * lcap()) <= (1 + items_w(all)) * (12000 * lcap())) by (nonlinear_arith);
            assert(1 + (d1 - d0) + leaf_bound(pw) + 136 * lcap() + 6 * pw * (410 * lcap()) <= pw * (12000 * lcap()))
                by (nonlinear_arith)
                requires
                    d1 - d0 <= pw,
                    pw >= 1,
            ;
        }
        let Piece::Leaf(items) = piece else {
            proof {
                assert(st.n <= s0 + items_w(all.take(d1)) * (12000 * lcap()));
            }
            continue
        };
        let ghost sl = st.n;
        let (set, kind) = leaf(items, options, AnyRule::Keep, cache, found, offset, Tracked(st))?;
        proof {
            lemma_items_w_len(items@);
            lemma_wf_len(set.ranges@);
        }
        if kind.prop_test {
            if kind.bitmap {
                return Ok(true);
            }
            proof {
                assert(st.n <= s0 + items_w(all.take(d1)) * (12000 * lcap()));
            }
            continue;
        }
        let negate = own != pushed;
        let ranges = resolve_counted(&set, 0xff, cache, offset, Tracked(st))?;
        proof {
            assert(st.n <= sp + 1 + (d1 - d0) + leaf_bound(pw) + res_bound(set.ranges@.len(), set.props@.len()));
            assert(st.n <= sp + pw * (12000 * lcap())) by (nonlinear_arith)
                requires
                    st.n <= sp + 1 + (d1 - d0) + leaf_bound(pw) + res_bound(set.ranges@.len(), set.props@.len()),
                    set.ranges@.len() <= lcap(),
                    set.props@.len() <= 6 * pw,
                    d1 - d0 <= pw,
                    pw >= 1,
            ;
        }
        let all_chars = ranges.len() == 1 && matches!(ranges.first(), Some(&(0, 0xff)));
        let (full, empty) = if negate {
            (ranges.is_empty(), all_chars)
        } else {
            (all_chars, ranges.is_empty())
        };
        if !full && !(empty && negate == kind.flip) {
            return Ok(true);
        }
    }
    proof {
        assert(1 + items_w(all) * (12000 * lcap()) <= (1 + items_w(all)) * (12000 * lcap())) by (nonlinear_arith);
    }
    Ok(false)
}

/// Whether `item` is a positive `\p{Any}`.
/// PW6 (#1168): a name's lookup, at most `lookup_bound` of its length.
fn is_positive_any(item: &ClassItem, Tracked(st): Tracked<&mut Steps>) -> (r: bool)
    ensures
        final(st).n <= old(st).n + 91 * item_w(*item),
{
    match item {
        ClassItem::Property(p) => {
            if p.negated {
                return false;
            }
            let tracked mut w = cg_pcre2_unicode::props::Rounds { n: 0 };
            let found = cg_pcre2_unicode::props::lookup_property_counted(&p.name, Tracked(&mut w));
            proof {
                st.n = st.n + w.n;
            }
            matches!(found, Some(Property::Any))
        }
        _ => false,
    }
}

/// Whether some item is a positive `\p{Any}`. PW6 (#1168): a round and
/// [`is_positive_any`]'s steps per item.
fn any_positive_any(items: &[ClassItem], Tracked(st): Tracked<&mut Steps>) -> (r: bool)
    ensures
        final(st).n <= old(st).n + 92 * items_w(items@),
{
    let mut i: usize = 0;
    while i < items.len()
        invariant
            i <= items@.len(),
            st.n <= old(st).n + 92 * items_w(items@.take(i as int)),
        decreases items@.len() - i,
    {
        proof {
            st.n = st.n + 1;
            lemma_items_w_take(items@, i as int);
        }
        if is_positive_any(&items[i], Tracked(st)) {
            proof {
                lemma_items_w_split(items@, i + 1, items@.len() as int);
                assert(items@.take(items@.len() as int) =~= items@);
            }
            return true;
        }
        i += 1;
    }
    proof {
        assert(items@.take(items@.len() as int) =~= items@);
    }
    false
}

/// Whether the class tree under `root` has a positive `\p{Any}` item.
// `loop` with `let`-`else` and nested `if`s, not `while let` or let
// chains, which Verus does not support.
#[allow(clippy::while_let_loop, clippy::collapsible_if)]
fn has_any(ast: &Ast, root: NodeId, offset: usize, Ghost(p): Ghost<nat>, Tracked(st): Tracked<&mut Steps>) -> (r: Result<
    bool,
    ParseError,
>)
    ensures
        final(st).n <= old(st).n + tsum(ast.nodes@, root.spec_index(), ncf(p)),
{
    let ghost nodes = ast.nodes@;
    let ghost f = ncf(p);
    let ghost start = st.n + tsum(nodes, root.spec_index(), f);
    let mut work = crate::parse::try_one(root, offset)?;
    proof {
        lemma_wsum1_pop(nodes, work@, f);
        assert(wsum1(nodes, work@, f) == tsum(nodes, root.spec_index(), f));
    }
    let mut budget = root.index().saturating_add(1);
    loop
        invariant
            nodes == ast.nodes@,
            f == ncf(p),
            start == old(st).n + tsum(ast.nodes@, root.spec_index(), f),
            st.n + wsum1(nodes, work@, f) <= start,
        decreases budget,
    {
        let ghost w0 = work@;
        let Some(id) = work.pop() else { break };
        let ghost rest = work@;
        proof {
            assert(w0.drop_last() =~= rest);
            lemma_wsum1_pop(ast.nodes@, w0, ncf(p));
        }
        budget = budget.checked_sub(1).ok_or_else(|| internal(offset))?;
        let n = ast.get(id).ok_or_else(|| internal(offset))?;
        let ghost sn = st.n;
        let ghost i = id.spec_index();
        let ghost items0 = kid_items(*n);
        let ghost ops0 = kid_ops(*n);
        proof {
            lemma_tsum_unfold(nodes, i, *n, i, f);
            assert(tsum(nodes, i, f) == node_cost(*n, p) + isum(nodes, items0, i, f) + osum(nodes, ops0, i, f));
            assert(sn + node_cost(*n, p) + isum(nodes, items0, i, f) + osum(nodes, ops0, i, f) + wsum1(nodes, rest, f) <= start);
            st.n = st.n + 1;
        }
        if let ast::NodeKind::Class(c) = &n.kind {
            if any_positive_any(&c.items, Tracked(st)) {
                proof {
                    lemma_node_cost_ow(*n, p);
                }
                return Ok(true);
            }
        }
        let (items, operands) = class_children(n).ok_or_else(|| internal(offset))?;
        let ghost sc = st.n;
        let ghost wb = work@;
        proof {
            lemma_node_cost_ow(*n, p);
            assert(items@ == items0 && operands@ == ops0);
            lemma_sums_take0(nodes, items0, ops0, i, f);
            assert(sc + items0.len() + ops0.len() + isum(nodes, items0, i, f) + osum(nodes, ops0, i, f) + wsum1(nodes, wb, f)
                <= start);
        }
        let mut k: usize = 0;
        while k < items.len()
            invariant
                nodes == ast.nodes@,
                f == ncf(p),
                start == old(st).n + tsum(ast.nodes@, root.spec_index(), f),
                items@ == items0,
                operands@ == ops0,
                k <= items@.len(),
                i == id.spec_index(),
                st.n <= sc + k,
                sc + items0.len() + ops0.len() + isum(nodes, items0, i, f) + osum(nodes, ops0, i, f) + wsum1(nodes, wb, f)
                    <= start,
                isum(nodes, items0.take(k as int), i, f) <= isum(nodes, items0, i, f),
                wsum1(nodes, work@, f) == wsum1(nodes, wb, f) + isum(nodes, items0.take(k as int), i, f),
            decreases items@.len() - k,
        {
            proof {
                st.n = st.n + 1;
                lemma_isum_take(nodes, items0, k as int, i, f);
            }
            proof {
                lemma_isum_prefix(nodes, items0, k + 1, i, f);
            }
            if let ClassItem::Nested(child) = &items[k] {
                let ghost w1 = work@;
                push_child(&mut work, *child, *child, id, offset)?;
                proof {
                    lemma_wsum1_push(nodes, w1, *child, f);
                }
            }
            k += 1;
        }
        proof {
            assert(items0.take(items0.len() as int) =~= items0);
        }
        let ghost wi = work@;
        let mut j: usize = 0;
        while j < operands.len()
            invariant
                nodes == ast.nodes@,
                f == ncf(p),
                start == old(st).n + tsum(ast.nodes@, root.spec_index(), f),
                operands@ == ops0,
                items@ == items0,
                j <= operands@.len(),
                i == id.spec_index(),
                st.n <= sc + items@.len() + j,
                wsum1(nodes, work@, f) == wsum1(nodes, wi, f) + osum(nodes, ops0.take(j as int), i, f),
                wsum1(nodes, wi, f) == wsum1(nodes, wb, f) + isum(nodes, items0, i, f),
                sc + items0.len() + ops0.len() + isum(nodes, items0, i, f) + osum(nodes, ops0, i, f) + wsum1(nodes, wb, f)
                    <= start,
                osum(nodes, ops0.take(j as int), i, f) <= osum(nodes, ops0, i, f),
            decreases operands@.len() - j,
        {
            proof {
                st.n = st.n + 1;
                lemma_osum_take(nodes, ops0, j as int, i, f);
            }
            proof {
                lemma_osum_prefix(nodes, ops0, j + 1, i, f);
            }
            let child = operands[j];
            let ghost w1 = work@;
            push_child(&mut work, child, child, id, offset)?;
            proof {
                lemma_wsum1_push(nodes, w1, child, f);
            }
            j += 1;
        }
        proof {
            assert(items0.take(items0.len() as int) =~= items0);
            assert(ops0.take(ops0.len() as int) =~= ops0);
        }
    }
    Ok(false)
}

/// The trees of the nodes of a stack (PW6, #1168). Opaque, as
/// [`items_w`] is.
#[verifier::opaque]
pub(crate) open spec fn wsum1(nodes: Seq<ast::Node>, s: Seq<NodeId>, f: spec_fn(ast::Node) -> nat) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        wsum1(nodes, s.drop_last(), f) + tsum(nodes, s.last().spec_index(), f)
    }
}

/// Pushing a node adds its tree.
proof fn lemma_wsum1_push(nodes: Seq<ast::Node>, s: Seq<NodeId>, x: NodeId, f: spec_fn(ast::Node) -> nat)
    ensures
        wsum1(nodes, s.push(x), f) == wsum1(nodes, s, f) + tsum(nodes, x.spec_index(), f),
{
    reveal(wsum1);
    assert(s.push(x).drop_last() =~= s);
}

/// Popping a node takes its tree off.
proof fn lemma_wsum1_pop(nodes: Seq<ast::Node>, s: Seq<NodeId>, f: spec_fn(ast::Node) -> nat)
    ensures
        s.len() > 0 ==> wsum1(nodes, s, f) == wsum1(nodes, s.drop_last(), f) + tsum(nodes, s.last().spec_index(), f),
        s.len() == 1 ==> wsum1(nodes, s.drop_last(), f) == 0,
{
    reveal(wsum1);
}

/// The trees of the nodes of a stack of nodes and negations. Opaque.
#[verifier::opaque]
pub(crate) open spec fn wsum2(nodes: Seq<ast::Node>, s: Seq<(NodeId, bool)>, f: spec_fn(ast::Node) -> nat) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        wsum2(nodes, s.drop_last(), f) + tsum(nodes, s.last().0.spec_index(), f)
    }
}

/// Pushing a node adds its tree.
proof fn lemma_wsum2_push(nodes: Seq<ast::Node>, s: Seq<(NodeId, bool)>, x: (NodeId, bool), f: spec_fn(ast::Node) -> nat)
    ensures
        wsum2(nodes, s.push(x), f) == wsum2(nodes, s, f) + tsum(nodes, x.0.spec_index(), f),
{
    reveal(wsum2);
    assert(s.push(x).drop_last() =~= s);
}

/// Popping a node takes its tree off.
proof fn lemma_wsum2_pop(nodes: Seq<ast::Node>, s: Seq<(NodeId, bool)>, f: spec_fn(ast::Node) -> nat)
    ensures
        s.len() > 0 ==> wsum2(nodes, s, f) == wsum2(nodes, s.drop_last(), f) + tsum(nodes, s.last().0.spec_index(), f),
        s.len() == 1 ==> wsum2(nodes, s.drop_last(), f) == 0,
{
    reveal(wsum2);
}

/// A node's [`node_cost`] is at least its weight's share in every pass.
proof fn lemma_node_cost_ow(n: ast::Node, p: nat)
    ensures
        node_cost(n, p) >= (ow(n) + 1) * (100_000 * lcap()),
        ow(n) >= kid_items(n).len() + kid_ops(n).len(),
        ow(n) >= 1 + items_w(kid_items(n)),
{
    lemma_items_w_len(kid_items(n));
}

// ---- The work bound of a class tree (PW6, #1168) ----

/// A class node's own weight: one, its items' ([`items_w`]) and its
/// operands.
pub(crate) open spec fn ow(n: ast::Node) -> nat {
    match n.kind {
        ast::NodeKind::Class(c) => 1 + items_w(c.items@),
        ast::NodeKind::ClassSetOp(op) => 1 + op.operands@.len(),
        _ => 1,
    }
}

/// The items of a class node (none for an operation).
pub(crate) open spec fn kid_items(n: ast::Node) -> Seq<ClassItem> {
    match n.kind {
        ast::NodeKind::Class(c) => c.items@,
        _ => Seq::empty(),
    }
}

/// The operands of an operation node (none for a class).
pub(crate) open spec fn kid_ops(n: ast::Node) -> Seq<NodeId> {
    match n.kind {
        ast::NodeKind::ClassSetOp(op) => op.operands@,
        _ => Seq::empty(),
    }
}

/// The sum of `f` over the class tree under node `i`, each nested class
/// or operand counted where it is one, below its parent (the walks refuse
/// any other): the tree unfolded, so a node shared by two parents counts
/// twice.
pub(crate) open spec fn tsum(nodes: Seq<ast::Node>, i: nat, f: spec_fn(ast::Node) -> nat) -> nat
    decreases i, 2nat, 0nat,
{
    if i < nodes.len() {
        tnode(nodes, nodes[i as int], i, f)
    } else {
        0
    }
}

/// [`tsum`] of node `n`, its children counted below `b`.
pub(crate) open spec fn tnode(nodes: Seq<ast::Node>, n: ast::Node, b: nat, f: spec_fn(ast::Node) -> nat) -> nat
    decreases b, 1nat, 0nat,
{
    f(n) + isum(nodes, kid_items(n), b, f) + osum(nodes, kid_ops(n), b, f)
}

/// [`tsum`] and [`tnode`] unfolded once.
pub(crate) proof fn lemma_tsum_unfold(nodes: Seq<ast::Node>, i: nat, n: ast::Node, b: nat, f: spec_fn(ast::Node) -> nat)
    ensures
        i < nodes.len() ==> tsum(nodes, i, f) == tnode(nodes, nodes[i as int], i, f),
        i < nodes.len() ==> tsum(nodes, i, f) == f(nodes[i as int]) + isum(nodes, kid_items(nodes[i as int]), i, f)
            + osum(nodes, kid_ops(nodes[i as int]), i, f),
        tnode(nodes, n, b, f) == f(n) + isum(nodes, kid_items(n), b, f) + osum(nodes, kid_ops(n), b, f),
{
}

/// The trees of the nested classes of `s` below `b`.
pub(crate) open spec fn isum(nodes: Seq<ast::Node>, s: Seq<ClassItem>, b: nat, f: spec_fn(ast::Node) -> nat) -> nat
    decreases b, 0nat, s.len(),
{
    if s.len() == 0 {
        0
    } else {
        isum(nodes, s.drop_last(), b, f) + match s.last() {
            ClassItem::Nested(id) => if id.spec_index() < b {
                tsum(nodes, id.spec_index(), f)
            } else {
                0
            },
            _ => 0,
        }
    }
}

/// The trees of the operands `s` below `b`.
pub(crate) open spec fn osum(nodes: Seq<ast::Node>, s: Seq<NodeId>, b: nat, f: spec_fn(ast::Node) -> nat) -> nat
    decreases b, 0nat, s.len(),
{
    if s.len() == 0 {
        0
    } else {
        osum(nodes, s.drop_last(), b, f) + if s.last().spec_index() < b {
            tsum(nodes, s.last().spec_index(), f)
        } else {
            0
        }
    }
}

/// The tree of item `it` below `b`, if it is a nested class.
pub(crate) open spec fn iterm(nodes: Seq<ast::Node>, it: ClassItem, b: nat, f: spec_fn(ast::Node) -> nat) -> nat {
    match it {
        ClassItem::Nested(id) => if id.spec_index() < b {
            tsum(nodes, id.spec_index(), f)
        } else {
            0
        },
        _ => 0,
    }
}

/// A prefix one longer adds its last item's tree.
proof fn lemma_isum_take(nodes: Seq<ast::Node>, s: Seq<ClassItem>, k: int, b: nat, f: spec_fn(ast::Node) -> nat)
    requires
        0 <= k < s.len(),
    ensures
        isum(nodes, s.take(k + 1), b, f) == isum(nodes, s.take(k), b, f) + iterm(nodes, s[k], b, f),
{
    assert(s.take(k + 1).drop_last() =~= s.take(k));
    assert(s.take(k + 1).last() == s[k]);
}

/// A prefix one longer adds its last operand's tree.
proof fn lemma_osum_take(nodes: Seq<ast::Node>, s: Seq<NodeId>, k: int, b: nat, f: spec_fn(ast::Node) -> nat)
    requires
        0 <= k < s.len(),
    ensures
        osum(nodes, s.take(k + 1), b, f) == osum(nodes, s.take(k), b, f) + (if s[k].spec_index() < b {
            tsum(nodes, s[k].spec_index(), f)
        } else {
            0
        }),
{
    assert(s.take(k + 1).drop_last() =~= s.take(k));
    assert(s.take(k + 1).last() == s[k]);
}

/// The empty prefixes have no trees.
proof fn lemma_sums_take0(nodes: Seq<ast::Node>, s: Seq<ClassItem>, o: Seq<NodeId>, b: nat, f: spec_fn(ast::Node) -> nat)
    ensures
        isum(nodes, s.take(0), b, f) == 0,
        osum(nodes, o.take(0), b, f) == 0,
{
}

/// A prefix's trees are at most the whole's.
proof fn lemma_isum_prefix(nodes: Seq<ast::Node>, s: Seq<ClassItem>, k: int, b: nat, f: spec_fn(ast::Node) -> nat)
    requires
        0 <= k <= s.len(),
    ensures
        isum(nodes, s.take(k), b, f) <= isum(nodes, s, b, f),
    decreases s.len() - k,
{
    if k < s.len() {
        lemma_isum_take(nodes, s, k, b, f);
        lemma_isum_prefix(nodes, s, k + 1, b, f);
    } else {
        assert(s.take(k) =~= s);
    }
}

/// A prefix's trees are at most the whole's.
proof fn lemma_osum_prefix(nodes: Seq<ast::Node>, s: Seq<NodeId>, k: int, b: nat, f: spec_fn(ast::Node) -> nat)
    requires
        0 <= k <= s.len(),
    ensures
        osum(nodes, s.take(k), b, f) <= osum(nodes, s, b, f),
    decreases s.len() - k,
{
    if k < s.len() {
        lemma_osum_take(nodes, s, k, b, f);
        lemma_osum_prefix(nodes, s, k + 1, b, f);
    } else {
        assert(s.take(k) =~= s);
    }
}

/// More of the children count with a higher bound.
proof fn lemma_isum_mono(nodes: Seq<ast::Node>, s: Seq<ClassItem>, b1: nat, b2: nat, f: spec_fn(ast::Node) -> nat)
    requires
        b1 <= b2,
    ensures
        isum(nodes, s, b1, f) <= isum(nodes, s, b2, f),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_isum_mono(nodes, s.drop_last(), b1, b2, f);
    }
}

/// More of the operands count with a higher bound.
proof fn lemma_osum_mono(nodes: Seq<ast::Node>, s: Seq<NodeId>, b1: nat, b2: nat, f: spec_fn(ast::Node) -> nat)
    requires
        b1 <= b2,
    ensures
        osum(nodes, s, b1, f) <= osum(nodes, s, b2, f),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_osum_mono(nodes, s.drop_last(), b1, b2, f);
    }
}

/// A node's tree grows with the bound on its children.
proof fn lemma_tnode_mono(nodes: Seq<ast::Node>, n: ast::Node, b1: nat, b2: nat, f: spec_fn(ast::Node) -> nat)
    requires
        b1 <= b2,
    ensures
        tnode(nodes, n, b1, f) <= tnode(nodes, n, b2, f),
{
    lemma_isum_mono(nodes, kid_items(n), b1, b2, f);
    lemma_osum_mono(nodes, kid_ops(n), b1, b2, f);
    lemma_tsum_unfold(nodes, 0, n, b1, f);
    lemma_tsum_unfold(nodes, 0, n, b2, f);
}

/// The weight of a node ([`ow`]), as a function.
pub(crate) open spec fn owf() -> spec_fn(ast::Node) -> nat {
    |n: ast::Node| ow(n)
}

/// PW6 (#1168): what each node of a class tree may cost, in every pass
/// over the tree, for `p` the property items its sets can hold: per unit
/// of its weight, a leaf's lowering in each of three passes (the build,
/// [`needs_bitmap`] and [`eclass_fold`], each [`leaf_bound`] and a
/// resolve of its six items per item), an add and a share of a union's
/// normalize per piece, the walks' rounds, a sort's share and the
/// searches of [`fold_of`]; and once, a finish's test of `p` items on a
/// small domain ([`Union::finish`]).
#[verifier::inline]
pub(crate) open spec fn node_cost(n: ast::Node, p: nat) -> nat {
    (ow(n) + 1) * (100_000 * lcap()) + 4096 * p
}

/// [`node_cost`], as a function.
pub(crate) open spec fn ncf(p: nat) -> spec_fn(ast::Node) -> nat {
    |n: ast::Node| node_cost(n, p)
}

/// PW6 (#1168): the most property items the sets of a class tree hold:
/// six per unit of weight ([`owf`]).
pub(crate) open spec fn tree_props(nodes: Seq<ast::Node>, n: ast::Node) -> nat {
    6 * tnode(nodes, n, nodes.len(), owf())
}

/// PW6 (#1168): the most steps [`class`] takes for the class or class
/// operation `n` of `nodes`: six times [`node_cost`] summed over its
/// tree (its walks: [`has_any`], [`needs_bitmap`], the build, and
/// [`shape`]'s two, [`eclass_fold`]'s; and the root's own scans), with
/// [`tree_props`] items, and what it does once (`class_once`).
pub(crate) open spec fn class_bound(nodes: Seq<ast::Node>, n: ast::Node) -> nat {
    match n.kind {
        ast::NodeKind::Class(_) | ast::NodeKind::ClassSetOp(_) => class_once() + 6 * tnode(
            nodes,
            n,
            nodes.len(),
            ncf(tree_props(nodes, n)),
        ),
        _ => 0,
    }
}

/// PW6 (#1168): what lowering a node may spend in [`class`]: for a class
/// or class operation, a step for the call and [`class_bound`]; nothing
/// for any other node.
pub(crate) open spec fn class_cost(nodes: Seq<ast::Node>, n: ast::Node) -> nat {
    match n.kind {
        ast::NodeKind::Class(_) | ast::NodeKind::ClassSetOp(_) => 1 + class_bound(nodes, n),
        _ => 0,
    }
}

/// PW6 (#1168): what [`class`] does once besides its walks of the tree.
#[verifier::inline]
pub(crate) open spec fn class_once() -> nat {
    100_000 * lcap()
}

/// The work of [`class`]: a node to enter (push its children) or leave
/// (combine their sets).
pub(crate) enum Work {
    Enter(NodeId),
    Exit(NodeId),
}

/// Lowers the class or class operation `root` (a [`ast::NodeKind::Class`]
/// or [`ast::NodeKind::ClassSetOp`] node) with its nested classes. Errors
/// are at the start of `root`.
// `loop` with `let`-`else` and nested `if`s, not `while let` or let
// chains, which Verus does not support.
#[allow(clippy::while_let_loop, clippy::collapsible_if)]
#[verifier::spinoff_prover]
pub(crate) fn class(ast: &Ast, root: NodeId, cache: &mut Cache, Tracked(st): Tracked<&mut Steps>) -> (r: Result<
    Lowered,
    ParseError,
>)
    requires
        old(cache).wf(),
        root.spec_index() < ast.nodes@.len(),
        ast.nodes@[root.spec_index() as int].kind is Class || ast.nodes@[root.spec_index() as int].kind is ClassSetOp,
    ensures
        final(cache).wf(),
        r matches Ok(l) ==> wf(l.set.ranges@),
        lit_class(ast, root, old(cache).width) ==> {
            &&& r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED
            &&& r matches Ok(l) ==> lit_lowered(l, ast, root)
            &&& r is Ok ==> *final(cache) == *old(cache)
        },
        final(st).n <= old(st).n + class_bound(ast.nodes@, ast.nodes@[root.spec_index() as int]),
{
    let ghost lit = lit_class(ast, root, cache.width);
    let ghost nodes = ast.nodes@;
    let ghost s0 = st.n;
    let root_node = ast.get(root).ok_or_else(|| internal(0))?;
    let ghost ri = root.spec_index();
    let ghost pp = tree_props(nodes, *root_node);
    let ghost f = ncf(pp);
    let ghost tr = tsum(nodes, ri, f);
    let ghost cb = class_bound(nodes, *root_node);
    let ghost ki = kid_items(*root_node);
    proof {
        lemma_tnode_mono(nodes, *root_node, ri, nodes.len(), f);
        lemma_node_cost_ow(*root_node, pp);
        lemma_tsum_unfold(nodes, ri, *root_node, ri, f);
        assert(tr == tnode(nodes, *root_node, ri, f));
        assert(tr >= node_cost(*root_node, pp));
        lemma_class_bound(nodes, *root_node, ri, tr);
        lemma_items_w_len(ki);
        lemma_class_fits(ow(*root_node), items_w(ki), ki.len(), tr, cb);
    }
    let offset = root_node.span.start;
    // Only the 8-bit library without UTF can lose a `\p{Any}` (`leaf`).
    let any_kept = root_node.options.compile & opt::UTF != 0 || cache.width != Width::W8;
    let whole = match &root_node.kind {
        ast::NodeKind::Class(c) => !has_nested(&c.items, Tracked(st)),
        _ => false,
    };
    // A class with no nested class, the common case, needs no work stack.
    if whole {
        return class_whole(ast, root, root_node, cache, offset, Ghost(pp), Tracked(st));
    }
    proof {
        // A class of plain items has no nested class.
        if lit {
            if let ast::NodeKind::Class(c) = ast.nodes@[root.spec_index() as int].kind {
                assert forall|k: int| 0 <= k < c.items@.len() implies !(#[trigger] c.items@[k] is Nested) by {
                    assert(plain_item(c.items@[k]));
                }
            }
        }
        assert(!lit);
    }
    // `\p{Any}` in the 8-bit library without UTF: see `leaf`.
    let ghost s1 = st.n;
    let rule = if any_kept || !has_any(ast, root, offset, Ghost(pp), Tracked(st))? {
        AnyRule::Keep
    } else if whole {
        AnyRule::Whole
    } else if needs_bitmap(ast, root, cache, offset, Ghost(pp), Tracked(st))? {
        AnyRule::Keep
    } else {
        AnyRule::NoBitmap
    };
    let ghost s2 = st.n;
    proof {
        assert(s1 <= s0 + ki.len());
        assert(s2 <= s1 + 2 * tr);
        assert(s2 + 3 * tr + 2000 * lcap() <= old(st).n + class_bound(ast.nodes@, ast.nodes@[root.spec_index() as int]));
    }
    class_walk(ast, root, root_node, rule, cache, offset, Ghost(pp), Tracked(st))
}

/// [`class`] of a class or class operation `n` (node `root`) with nested
/// classes: a walk of its tree that lowers each node from its children's
/// sets. PW6 (#1168): within the tree's [`tsum`] under [`ncf`], then the
/// normalize and [`shape`].
// `loop` with `let`-`else`, not `while let`, which Verus does not support.
#[allow(clippy::while_let_loop, clippy::too_many_arguments)]
fn class_walk(
    ast: &Ast,
    root: NodeId,
    root_node: &ast::Node,
    rule: AnyRule,
    cache: &mut Cache,
    offset: usize,
    Ghost(pp): Ghost<nat>,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<Lowered, ParseError>)
    requires
        old(cache).wf(),
        root.spec_index() < ast.nodes@.len(),
        *root_node == ast.nodes@[root.spec_index() as int],
        pp == tree_props(ast.nodes@, *root_node),
    ensures
        final(cache).wf(),
        r matches Ok(l) ==> wf(l.set.ranges@),
        final(st).n <= old(st).n + 3 * tsum(ast.nodes@, root.spec_index(), ncf(pp)) + 2000 * lcap(),
{
    let ghost nodes = ast.nodes@;
    let ghost ri = root.spec_index();
    let ghost f = ncf(pp);
    let ghost tr = tsum(nodes, ri, f);
    let ghost s2 = st.n;
    let mut found = Lowered {
        set: ClassSet::default(),
        has_property: false,
        has_cr_or_lf: false,
        shape: None,
    };
    let ghost pt = 6 * tsum(nodes, ri, owf());
    let ghost xf = xcf(pp);
    let mut work = crate::parse::try_one(Work::Enter(root), offset)?;
    let mut values: Vec<ClassSet> = Vec::new();
    proof {
        lemma_tnode_mono(nodes, *root_node, ri, nodes.len(), owf());
        lemma_tsum_unfold(nodes, ri, *root_node, ri, owf());
        assert(pt <= pp);
        assert(work@.drop_last() =~= Seq::<Work>::empty());
        lemma_wsumw_pop(nodes, work@, f, xf);
        lemma_wsumw_pop(nodes, work@, owf(), owf());
        lemma_nsum_unfold(values@);
        assert(wsumw(nodes, work@, f, xf) == tr);
        assert(wsumw(nodes, work@, owf(), owf()) == tsum(nodes, ri, owf()));
    }
    // Children come before their parent, so a tree under `root` has at
    // most `root + 1` nodes; more means shared nodes.
    let mut budget = root.index().saturating_add(1);
    loop
        invariant
            cache.wf(),
            nodes == ast.nodes@,
            f == ncf(pp),
            xf == xcf(pp),
            pt <= pp,
            sets_ok(values@),
            st.n + wsumw(nodes, work@, f, xf) + pk() * nsum(values@) <= s2 + tr,
            nsum(values@) + 6 * wsumw(nodes, work@, owf(), owf()) <= pt,
            s2 == old(st).n,
            tr == tsum(ast.nodes@, root.spec_index(), ncf(pp)),
        decreases budget, work@.len(),
    {
        let ghost w0 = work@;
        let Some(w) = work.pop() else { break };
        let ghost rest = work@;
        proof {
            assert(w0.drop_last() =~= rest);
            lemma_wsumw_pop(ast.nodes@, w0, ncf(pp), xcf(pp));
            lemma_wsumw_pop(ast.nodes@, w0, owf(), owf());
            st.n = st.n + 1;
        }
        match w {
            Work::Enter(id) => {
                budget = budget.checked_sub(1).ok_or_else(|| internal(offset))?;
                proof {
                    assert(wsumw(nodes, w0, f, xf) == wsumw(nodes, rest, f, xf) + tsum(nodes, id.spec_index(), f));
                    assert(wsumw(nodes, w0, owf(), owf()) == wsumw(nodes, rest, owf(), owf()) + tsum(
                        nodes,
                        id.spec_index(),
                        owf(),
                    ));
                }
                class_enter(ast, id, &mut work, offset, Ghost(pp), Tracked(st))?;
            }
            Work::Exit(id) => {
                let n = ast.get(id).ok_or_else(|| internal(offset))?;
                let ghost i = id.spec_index();
                proof {
                    lemma_node_cost_ow(*n, pp);
                    assert(wsumw(nodes, w0, f, xf) == wsumw(nodes, rest, f, xf) + xcost(*n, pp));
                    assert(wsumw(nodes, w0, owf(), owf()) == wsumw(nodes, rest, owf(), owf()) + ow(*n));
                }
                class_exit(n, rule, &mut values, cache, &mut found, offset, Ghost(pp), Tracked(st))?;
            }
        }
    }
    let ghost s3 = st.n;
    let Some(mut set) = values.pop() else {
        return Err(internal(offset));
    };
    if !values.is_empty() {
        return Err(internal(offset));
    }
    proof {
        assert(set.ranges@.len() <= lcap());
    }
    norm(&mut set.ranges, cache.max_char(root_node.options), Tracked(st));
    found.set = set;
    found.shape = shape(ast, root, cache, offset, Ghost(pp), Tracked(st))?;
    Ok(found)
}

/// [`class`] of a class `n` (node `root`) with no nested class, the
/// common case, which needs no work stack. PW6 (#1168): its scan for a
/// positive `\p{Any}`, its [`class_items`], the normalize and its
/// [`shape`].
fn class_whole(
    ast: &Ast,
    root: NodeId,
    n: &ast::Node,
    cache: &mut Cache,
    offset: usize,
    Ghost(pp): Ghost<nat>,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<Lowered, ParseError>)
    requires
        old(cache).wf(),
        root.spec_index() < ast.nodes@.len(),
        *n == ast.nodes@[root.spec_index() as int],
        n.kind is Class,
    ensures
        final(cache).wf(),
        r matches Ok(l) ==> wf(l.set.ranges@),
        lit_class(ast, root, old(cache).width) ==> {
            &&& r matches Err(e) ==> e.code == codes::ERROR_HEAP_FAILED
            &&& r matches Ok(l) ==> lit_lowered(l, ast, root)
            &&& r is Ok ==> *final(cache) == *old(cache)
        },
        final(st).n <= old(st).n + 92 * items_w(kid_items(*n)) + ci_bound(items_w(kid_items(*n))) + 134 * lcap() + 1000
            * lcap() + 2 * tsum(ast.nodes@, root.spec_index(), ncf(pp)),
{
    let ghost lit = lit_class(ast, root, cache.width);
    let mut found = Lowered {
        set: ClassSet::default(),
        has_property: false,
        has_cr_or_lf: false,
        shape: None,
    };
    let ast::NodeKind::Class(c) = &n.kind else {
        return Err(internal(offset));
    };
    // Only the 8-bit library without UTF can lose a `\p{Any}` (`leaf`).
    let any_kept = n.options.compile & opt::UTF != 0 || cache.width != Width::W8;
    let rule = if any_kept || !any_positive_any(&c.items, Tracked(st)) {
        AnyRule::Keep
    } else {
        AnyRule::Whole
    };
    let options = n.options;
    let ghost found0 = found;
    proof {
        lemma_nsum_unfold(Seq::<ClassSet>::empty());
    }
    let mut set = class_items(c, options, rule, Vec::new(), cache, &mut found, offset, Tracked(st))?;
    let ghost r0 = set.ranges@;
    let ghost set0 = set;
    norm(&mut set.ranges, cache.max_char(options), Tracked(st));
    proof {
        if lit {
            let pos = ClassSet { negated: false, ..set0 };
            assert(pos.ranges@ == r0);
            assert(plain_set(pos, c.items@));
            assert forall|ch: int| #[trigger] covers(set.ranges@, ch) == crate::subset::class_has(
                c.items@,
                c.items@.len() as int,
                ch,
            ) by {
                if crate::subset::class_has(c.items@, c.items@.len() as int, ch) {
                    lemma_class_has_low(c.items@, c.items@.len() as int, ch);
                }
                assert(covers(r0, ch) == (crate::subset::class_has(c.items@, c.items@.len() as int, ch) && ch <= 0xff));
            }
        }
    }
    found.set = set;
    found.shape = shape(ast, root, cache, offset, Ghost(pp), Tracked(st))?;
    proof {
        if lit {
            assert(found.has_property == found0.has_property && found.has_cr_or_lf == found0.has_cr_or_lf);
        }
    }
    Ok(found)
}

/// Enters node `id` of [`class`]'s walk: pushes its leaving, then its
/// children in reverse, so that they are entered in order. PW6 (#1168):
/// its tree's share ([`tsum`] under [`ncf`]) pays for the walk's round,
/// the rounds here and the works pushed (the children's trees and the
/// node's [`xcost`]).
fn class_enter(
    ast: &Ast,
    id: NodeId,
    work: &mut Vec<Work>,
    offset: usize,
    Ghost(pp): Ghost<nat>,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<(), ParseError>)
    ensures
        final(st).n + (if r is Ok { 1 + wsumw(ast.nodes@, final(work)@, ncf(pp), xcf(pp)) } else { 0 }) <= old(st).n
            + wsumw(ast.nodes@, old(work)@, ncf(pp), xcf(pp)) + tsum(ast.nodes@, id.spec_index(), ncf(pp)),
        r is Ok ==> wsumw(ast.nodes@, final(work)@, owf(), owf()) == wsumw(ast.nodes@, old(work)@, owf(), owf()) + tsum(
            ast.nodes@,
            id.spec_index(),
            owf(),
        ),
{
    let ghost nodes = ast.nodes@;
    let ghost f = ncf(pp);
    let ghost xf = xcf(pp);
    let ghost w0 = work@;
    let ghost top = st.n + wsumw(nodes, w0, f, xf) + tsum(nodes, id.spec_index(), f);
    let n = ast.get(id).ok_or_else(|| internal(offset))?;
    let ghost i = id.spec_index();
    let ghost items0 = kid_items(*n);
    let ghost ops0 = kid_ops(*n);
    proof {
        lemma_node_cost_ow(*n, pp);
        lemma_tsum_unfold(nodes, i, *n, i, f);
        lemma_tsum_unfold(nodes, i, *n, i, owf());
        lemma_class_enter_cost(*n, pp, items0.len(), ops0.len());
    }
    push_one(work, Work::Exit(id), offset)?;
    proof {
        lemma_wsumw_push(nodes, w0, Work::Exit(id), f, xf);
        lemma_wsumw_push(nodes, w0, Work::Exit(id), owf(), owf());
    }
    let (items, operands) = class_children(n).ok_or_else(|| internal(offset))?;
    let ghost sc = st.n;
    let ghost wb = work@;
    proof {
        assert(items@ == items0 && operands@ == ops0);
        assert(ops0.take(ops0.len() as int) =~= ops0);
        assert(sc + 1 + ops0.len() + items0.len() + wsumw(nodes, wb, f, xf) + isum(nodes, items0, i, f) + osum(nodes, ops0, i, f)
            <= top);
    }
    let mut k = operands.len();
    while k > 0
        invariant
            k <= operands@.len(),
            i == id.spec_index(),
            operands@ == ops0,
            items@ == items0,
            nodes == ast.nodes@,
            f == ncf(pp),
            xf == xcf(pp),
            top == old(st).n + wsumw(ast.nodes@, old(work)@, ncf(pp), xcf(pp)) + tsum(ast.nodes@, id.spec_index(), ncf(pp)),
            st.n + k <= sc + ops0.len(),
            sc + 1 + ops0.len() + items0.len() + wsumw(nodes, wb, f, xf) + isum(nodes, items0, i, f) + osum(nodes, ops0, i, f)
                <= top,
            osum(nodes, ops0.take(k as int), i, f) <= osum(nodes, ops0, i, f),
            wsumw(nodes, work@, f, xf) + osum(nodes, ops0.take(k as int), i, f) == wsumw(nodes, wb, f, xf) + osum(
                nodes,
                ops0,
                i,
                f,
            ),
            wsumw(nodes, work@, owf(), owf()) + osum(nodes, ops0.take(k as int), i, owf()) == wsumw(nodes, wb, owf(), owf())
                + osum(nodes, ops0, i, owf()),
        decreases k,
    {
        k -= 1;
        proof {
            st.n = st.n + 1;
            lemma_osum_take(nodes, ops0, k as int, i, f);
            lemma_osum_take(nodes, ops0, k as int, i, owf());
            lemma_osum_prefix(nodes, ops0, k as int, i, f);
        }
        let child = operands[k];
        let ghost w1 = work@;
        push_child(work, Work::Enter(child), child, id, offset)?;
        proof {
            lemma_wsumw_push(nodes, w1, Work::Enter(child), f, xf);
            lemma_wsumw_push(nodes, w1, Work::Enter(child), owf(), owf());
        }
    }
    let ghost so = st.n;
    let ghost wo = work@;
    proof {
        lemma_sums_take0(nodes, items0, ops0, i, f);
        lemma_sums_take0(nodes, items0, ops0, i, owf());
        assert(items0.take(items0.len() as int) =~= items0);
    }
    let mut k = items.len();
    while k > 0
        invariant
            k <= items@.len(),
            i == id.spec_index(),
            items@ == items0,
            nodes == ast.nodes@,
            f == ncf(pp),
            xf == xcf(pp),
            top == old(st).n + wsumw(ast.nodes@, old(work)@, ncf(pp), xcf(pp)) + tsum(ast.nodes@, id.spec_index(), ncf(pp)),
            st.n + k <= so + items0.len(),
            so + 1 + items0.len() + wsumw(nodes, wo, f, xf) + isum(nodes, items0, i, f) <= top,
            isum(nodes, items0.take(k as int), i, f) <= isum(nodes, items0, i, f),
            wsumw(nodes, work@, f, xf) + isum(nodes, items0.take(k as int), i, f) == wsumw(nodes, wo, f, xf) + isum(
                nodes,
                items0,
                i,
                f,
            ),
            wsumw(nodes, work@, owf(), owf()) + isum(nodes, items0.take(k as int), i, owf()) == wsumw(nodes, wo, owf(), owf())
                + isum(nodes, items0, i, owf()),
        decreases k,
    {
        k -= 1;
        proof {
            st.n = st.n + 1;
            lemma_isum_take(nodes, items0, k as int, i, f);
            lemma_isum_take(nodes, items0, k as int, i, owf());
            lemma_isum_prefix(nodes, items0, k as int, i, f);
        }
        if let ClassItem::Nested(child) = &items[k] {
            let ghost w1 = work@;
            push_child(work, Work::Enter(*child), *child, id, offset)?;
            proof {
                lemma_wsumw_push(nodes, w1, Work::Enter(*child), f, xf);
                lemma_wsumw_push(nodes, w1, Work::Enter(*child), owf(), owf());
            }
        }
    }
    proof {
        lemma_sums_take0(nodes, items0, ops0, i, f);
        lemma_sums_take0(nodes, items0, ops0, i, owf());
    }
    Ok(())
}

/// [`class`]'s bound `cb` covers the root's own scans (its `n` items of
/// weight `w`, its node of weight `o`) with, for a class without nested
/// classes, its build and [`shape`], or else its walks.
proof fn lemma_class_fits(o: nat, w: nat, n: nat, tr: nat, cb: nat)
    requires
        tr >= (o + 1) * (100_000 * lcap()),
        o >= 1 + w,
        w >= n,
        cb >= class_once() + 6 * tr,
    ensures
        n + 92 * w + ci_bound(w) + 134 * lcap() + 1000 * lcap() + 2 * tr <= cb,
        n + 5 * tr + 2000 * lcap() <= cb,
{
    assert(n + 92 * w + ci_bound(w) + 134 * lcap() + 1000 * lcap() + 2 * tr <= cb) by (nonlinear_arith)
        requires
            tr >= (o + 1) * (100_000 * lcap()),
            o >= 1 + w,
            w >= n,
            cb >= class_once() + 6 * tr,
    ;
    assert(n + 5 * tr + 2000 * lcap() <= cb) by (nonlinear_arith)
        requires
            tr >= (o + 1) * (100_000 * lcap()),
            o >= 1 + w,
            w >= n,
            cb >= class_once() + 6 * tr,
    ;
}

/// A node's [`node_cost`] pays for [`class_enter`]'s round, its rounds
/// over the children and the node's [`xcost`].
proof fn lemma_class_enter_cost(n: ast::Node, pp: nat, ni: nat, no: nat)
    requires
        ow(n) >= ni + no,
    ensures
        node_cost(n, pp) >= 1 + xcost(n, pp) + ni + no,
{
    assert(node_cost(n, pp) >= 1 + xcost(n, pp) + ni + no) by (nonlinear_arith)
        requires
            ow(n) >= ni + no,
    ;
}

/// Leaves node `n` of [`class`]'s walk: takes its children's sets off
/// `values` and pushes its own. PW6 (#1168): within [`xcost`], less the
/// walk's round, and [`pk`] per property item the sets taken held, less
/// [`pk`] per item the set pushed holds.
#[allow(clippy::too_many_arguments)]
fn class_exit(
    n: &ast::Node,
    rule: AnyRule,
    values: &mut Vec<ClassSet>,
    cache: &mut Cache,
    found: &mut Lowered,
    offset: usize,
    Ghost(pp): Ghost<nat>,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<(), ParseError>)
    requires
        old(cache).wf(),
        sets_ok(old(values)@),
        nsum(old(values)@) <= pp,
    ensures
        final(cache).wf(),
        final(cache).tables == old(cache).tables,
        final(cache).width == old(cache).width,
        r is Ok ==> sets_ok(final(values)@) && nsum(final(values)@) <= nsum(old(values)@) + 6 * ow(*n),
        final(st).n + 1 + pk() * (if r is Ok { nsum(final(values)@) } else { 0 }) <= old(st).n + xcost(*n, pp) + pk()
            * nsum(old(values)@),
{
    let ghost sx = st.n;
    let ghost ki0 = kid_items(*n);
    proof {
        lemma_node_cost_ow(*n, pp);
        assert(ki0.len() + 2 * ow(*n) + 3 <= xcost(*n, pp)) by (nonlinear_arith)
            requires
                ow(*n) >= ki0.len(),
        ;
    }
    let (items, operands) = class_children(n).ok_or_else(|| internal(offset))?;
    let count = child_count(items, operands, Tracked(st));
    let at = values.len().checked_sub(count).ok_or_else(|| internal(offset))?;
    let ghost v0 = values@;
    let operands = take_tail(values, at, offset, Tracked(st))?;
    let ghost no = nsum(operands@);
    let ghost nv = nsum(values@);
    proof {
        lemma_nsum_split(v0, at as int);
        assert(values@ == v0.take(at as int));
        assert(operands@ == v0.subrange(at as int, v0.len() as int));
        assert(nsum(v0) == nv + no);
        assert(sets_ok(operands@)) by {
            assert forall|j: int| 0 <= j < operands@.len() implies (#[trigger] operands@[j]).ranges@.len() <= lcap() by {
                assert(operands@[j] == v0[at + j]);
            }
        }
        assert(sets_ok(values@)) by {
            assert forall|j: int| 0 <= j < values@.len() implies (#[trigger] values@[j]).ranges@.len() <= lcap() by {
                assert(values@[j] == v0[j]);
            }
        }
        assert(operands@.len() <= ow(*n));
        assert(no <= pp);
        assert(pk() * nsum(v0) == pk() * nv + pk() * no) by (nonlinear_arith)
            requires
                nsum(v0) == nv + no,
        ;
        lemma_items_w_len(ki0);
        // What leaving the node costs, within its share.
        assert(st.n + 1 + ci_bound(items_w(ki0)) + 4096 * no <= sx + xcost(*n, pp)) by (nonlinear_arith)
            requires
                st.n <= sx + ki0.len() + 2 * operands@.len() + 2,
                operands@.len() <= ow(*n),
                ki0.len() <= items_w(ki0),
                ow(*n) >= 1 + items_w(ki0),
                no <= pp,
        ;
        assert(st.n + 1 + fin_bound() + 135 * lcap() + operands@.len() * opd_bound() + 4096 * no <= sx + xcost(*n, pp))
            by (nonlinear_arith)
            requires
                st.n <= sx + ki0.len() + 2 * operands@.len() + 2,
                operands@.len() <= ow(*n),
                ki0.len() <= ow(*n),
                no <= pp,
        ;
    }
    proof {
        assert((4096 + pk()) * no == 4096 * no + pk() * no) by (nonlinear_arith);
    }
    let max = cache.max_char(n.options);
    let set = match &n.kind {
        ast::NodeKind::Class(c) => class_items(c, n.options, rule, operands, cache, found, offset, Tracked(st))?,
        ast::NodeKind::ClassSetOp(op) => operation(op.op, operands, max, cache, offset, Tracked(st))?,
        _ => return Err(internal(offset)),
    };
    let ghost npp = set.props@.len();
    proof {
        assert(st.n + 1 + pk() * npp <= sx + xcost(*n, pp) + pk() * no);
        assert(npp <= 6 * items_w(ki0) + no);
    }
    let ghost vb = values@;
    push_one(values, set, offset)?;
    proof {
        assert(values@.drop_last() =~= vb);
        lemma_nsum_unfold(values@);
        assert(nsum(values@) == nsum(vb) + npp);
        assert(pk() * nsum(values@) == pk() * nsum(vb) + pk() * npp) by (nonlinear_arith)
            requires
                nsum(values@) == nsum(vb) + npp,
        ;
        assert(sets_ok(values@)) by {
            assert forall|j: int| 0 <= j < values@.len() implies (#[trigger] values@[j]).ranges@.len() <= lcap() by {
                if j < vb.len() {
                    assert(values@[j] == vb[j]);
                }
            }
        }
    }
    Ok(())
}

/// PW6 (#1168): what leaving a node of a class tree may cost in
/// [`class`]: its children's count and their sets taken off the stack,
/// its [`class_items`] or [`operation`], and a finish's test of the
/// tree's `p` property items on a small domain.
#[verifier::inline]
pub(crate) open spec fn xcost(n: ast::Node, p: nat) -> nat {
    (ow(n) + 1) * (50_000 * lcap()) + 4096 * p
}

/// [`xcost`], as a function.
pub(crate) open spec fn xcf(p: nat) -> spec_fn(ast::Node) -> nat {
    |n: ast::Node| xcost(n, p)
}

/// The shares of the works of [`class`]'s stack: a node to enter, its
/// tree under `f`; a node to leave, `x` of it. Opaque.
#[verifier::opaque]
pub(crate) open spec fn wsumw(
    nodes: Seq<ast::Node>,
    s: Seq<Work>,
    f: spec_fn(ast::Node) -> nat,
    x: spec_fn(ast::Node) -> nat,
) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        wsumw(nodes, s.drop_last(), f, x) + match s.last() {
            Work::Enter(id) => tsum(nodes, id.spec_index(), f),
            Work::Exit(id) => if id.spec_index() < nodes.len() {
                x(nodes[id.spec_index() as int])
            } else {
                0
            },
        }
    }
}

/// Pushing a work adds its share.
proof fn lemma_wsumw_push(
    nodes: Seq<ast::Node>,
    s: Seq<Work>,
    w: Work,
    f: spec_fn(ast::Node) -> nat,
    x: spec_fn(ast::Node) -> nat,
)
    ensures
        wsumw(nodes, s.push(w), f, x) == wsumw(nodes, s, f, x) + match w {
            Work::Enter(id) => tsum(nodes, id.spec_index(), f),
            Work::Exit(id) => if id.spec_index() < nodes.len() {
                x(nodes[id.spec_index() as int])
            } else {
                0
            },
        },
{
    reveal(wsumw);
    assert(s.push(w).drop_last() =~= s);
}

/// Popping a work takes its share off.
proof fn lemma_wsumw_pop(nodes: Seq<ast::Node>, s: Seq<Work>, f: spec_fn(ast::Node) -> nat, x: spec_fn(ast::Node) -> nat)
    ensures
        s.len() > 0 ==> wsumw(nodes, s, f, x) == wsumw(nodes, s.drop_last(), f, x) + match s.last() {
            Work::Enter(id) => tsum(nodes, id.spec_index(), f),
            Work::Exit(id) => if id.spec_index() < nodes.len() {
                x(nodes[id.spec_index() as int])
            } else {
                0
            },
        },
        s.len() == 1 ==> wsumw(nodes, s.drop_last(), f, x) == 0,
        s.len() == 0 ==> wsumw(nodes, s, f, x) == 0,
{
    reveal(wsumw);
}

/// The items of a list split in two.
proof fn lemma_nsum_split(s: Seq<ClassSet>, at: int)
    requires
        0 <= at <= s.len(),
    ensures
        nsum(s) == nsum(s.take(at)) + nsum(s.subrange(at, s.len() as int)),
    decreases s.len() - at,
{
    reveal(nsum);
    if at == s.len() {
        assert(s.take(at) =~= s);
        assert(s.subrange(at, s.len() as int) =~= Seq::<ClassSet>::empty());
    } else {
        lemma_nsum_split(s.drop_last(), at);
        assert(s.drop_last().take(at) =~= s.take(at));
        assert(s.subrange(at, s.len() as int).drop_last() =~= s.drop_last().subrange(at, s.len() - 1));
        assert(s.subrange(at, s.len() as int).last() == s.last());
    }
}

/// [`class_bound`] covers [`class`]'s four walks of the root's tree and
/// what it does once.
proof fn lemma_class_bound(nodes: Seq<ast::Node>, n: ast::Node, ri: nat, tr: nat)
    requires
        ri < nodes.len(),
        n == nodes[ri as int],
        n.kind is Class || n.kind is ClassSetOp,
        tr == tsum(nodes, ri, ncf(tree_props(nodes, n))),
    ensures
        class_bound(nodes, n) >= class_once() + 6 * tr,
        tr >= node_cost(n, tree_props(nodes, n)),
{
    lemma_tnode_mono(nodes, n, ri, nodes.len(), ncf(tree_props(nodes, n)));
    lemma_node_cost_ow(n, tree_props(nodes, n));
    lemma_tsum_unfold(nodes, ri, n, ri, ncf(tree_props(nodes, n)));
}

/// Upstream's `META_END`: a literal from here on is a `META_BIGVALUE`
/// item in its parsed pattern, which only a 32-bit pattern can hold.
pub(crate) const META_END: u32 = 0x8000_0000;

/// The [`ClassShape`] of the class or class operation `root`.
// Nested `if`s, not a let chain, which Verus does not support.
#[allow(clippy::collapsible_if)]
fn shape(
    ast: &Ast,
    root: NodeId,
    cache: &mut Cache,
    offset: usize,
    Ghost(p): Ghost<nat>,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<Option<ClassShape>, ParseError>)
    requires
        old(cache).wf(),
    ensures
        final(cache).wf(),
        final(cache).tables == old(cache).tables,
        final(cache).width == old(cache).width,
        lit_class(ast, root, old(cache).width) ==> r == Ok::<Option<ClassShape>, ParseError>(lit_shape(ast, root)) && *final(cache) == *old(cache),
        final(st).n <= old(st).n + 1000 * lcap() + 2 * tsum(ast.nodes@, root.spec_index(), ncf(p)),
{
    let ghost lit = lit_class(ast, root, cache.width);
    let n = ast.get(root).ok_or_else(|| internal(offset))?;
    let ghost t = tsum(ast.nodes@, root.spec_index(), ncf(p));
    let ghost ki = kid_items(*n);
    proof {
        lemma_node_cost_ow(*n, p);
        lemma_items_w_len(ki);
        lemma_tsum_unfold(ast.nodes@, root.spec_index(), *n, root.spec_index(), ncf(p));
        assert(t >= node_cost(*n, p));
        assert(3 * ki.len() + 1000 * lcap() + items_w(ki) * (8000 * lcap()) <= 1000 * lcap() + t) by (nonlinear_arith)
            requires
                t >= (ow(*n) + 1) * (100_000 * lcap()),
                ow(*n) >= 1 + items_w(ki),
                items_w(ki) >= ki.len(),
        ;
    }
    if let ast::NodeKind::Class(c) = &n.kind {
        if !has_nested(&c.items, Tracked(st)) {
            // compile_branch(): the one- and two-character optimizations
            // look at the parsed class, before any case folding. They skip a
            // literal from `META_END` (32-bit only), which upstream's parsed
            // pattern holds as `META_BIGVALUE` and the value; the class is
            // then compiled as any other, so the property test check below
            // still applies (#675).
            let items = c.items.as_slice();
            // (`items.iter().any(..)`.)
            let mut big = false;
            let ghost sk = st.n;
            let mut k: usize = 0;
            while k < items.len()
                invariant
                    k <= items@.len(),
                    cache.wf(),
                    cache.tables == old(cache).tables,
                    lit == lit_class(ast, root, old(cache).width),
                    lit ==> *cache == *old(cache) && *n == ast.nodes@[root.spec_index() as int] && n.kind == ast::NodeKind::Class(*c)
                        && items@ == c.items@ && !big,
                    items@ == c.items@,
                    st.n <= sk + k,
                decreases items@.len() - k,
            {
                proof {
                    st.n = st.n + 1;
                }
                if let ClassItem::Literal(ch) = items[k] {
                    if ch >= META_END {
                        big = true;
                    }
                }
                k += 1;
            }
            let literals = if big {
                None
            } else if c.negated && items.len() == 1 {
                match items.first() {
                    Some(ClassItem::Literal(a)) => Some(ClassShape::Literals {
                        first: *a,
                        second: None,
                    }),
                    _ => None,
                }
            } else if !c.negated && items.len() == 2 {
                match (items.first(), items.get(1)) {
                    (Some(ClassItem::Literal(a)), Some(ClassItem::Literal(b))) => Some(
                        ClassShape::Literals {
                            first: *a,
                            second: Some(*b),
                        },
                    ),
                    _ => None,
                }
            } else {
                None
            };
            if literals.is_some() {
                return Ok(literals);
            }
            proof {
                lemma_items_w_len(c.items@);
            }
            return prop_shape(c, n.options, cache, offset, Tracked(st));
        }
    }
    let (fold, map) = eclass_fold(ast, root, cache, offset, Ghost(p), Tracked(st))?;
    Ok(Some(match fold {
        Fold::Compound | Fold::X { props: true, .. } => ClassShape::Eclass,
        Fold::X { props: false, not } => ClassShape::FoldedXclass { negated: not, map },
        Fold::None | Fold::Any => ClassShape::Folded,
    }))
}

/// The shape of the class `c` (no nested classes, not one or two
/// literals) with property tests, where its set does not say what upstream
/// compiles. Where upstream uses `compile_optimize_class()` (UTF mode, and
/// every mode of the 16- and 32-bit libraries) it leaves the property
/// tests out when the other items hold every character from 256 up
/// (`XCLASS_HIGH_ANY`, see [`LeafKind::high_any`]) and compiles a plain
/// `OP_CLASS` or `OP_NCLASS` ([`ClassShape::Folded`]). Otherwise, in every
/// mode, it compiles an `OP_XCLASS` with property tests, which is
/// [`ClassShape::Eclass`] when the set holds no property items, as
/// lowering resolved them (#378).
fn prop_shape(
    c: &ast::Class,
    options: OptionBits,
    cache: &mut Cache,
    offset: usize,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<Option<ClassShape>, ParseError>)
    requires
        old(cache).wf(),
    ensures
        final(cache).wf(),
        final(cache).tables == old(cache).tables,
        final(cache).width == old(cache).width,
        plain_items(c.items@) ==> r == Ok::<Option<ClassShape>, ParseError>(None) && *final(cache) == *old(cache),
        final(st).n <= old(st).n + c.items@.len() + leaf_bound(items_w(c.items@)),
{
    // Only a `\p` or `\P`, or a type or POSIX class under UCP, can be a
    // property test. (`c.items.iter().any(..)`.)
    let items = c.items.as_slice();
    let mut maybe_prop = false;
    let mut k: usize = 0;
    while k < items.len()
        invariant_except_break
            !maybe_prop,
            st.n <= old(st).n + k,
        invariant
            k <= items@.len(),
            items@ == c.items@,
            cache.wf(),
            cache.tables == old(cache).tables,
            *cache == *old(cache),
        ensures
            cache.wf(),
            cache.tables == old(cache).tables,
            *cache == *old(cache),
            maybe_prop ==> !plain_items(c.items@),
            st.n <= old(st).n + items@.len(),
        decreases items@.len() - k,
    {
        // The round's step, charged before the break a property item takes,
        // and pinned: the bounds alone cannot see a step left out.
        let ghost sr = st.n;
        proof {
            st.n = st.n + 1;
            assert(st.n == sr + 1);
        }
        let m = match &items[k] {
            ClassItem::Property(_) => true,
            ClassItem::CharType(_) | ClassItem::Posix { .. } => ucp(options),
            _ => false,
        };
        if m {
            proof {
                // Not a literal or a range: no plain item.
                assert(!plain_item(c.items@[k as int]));
            }
            maybe_prop = true;
            break;
        }
        k += 1;
    }
    if !maybe_prop {
        return Ok(None);
    }
    let mut found = Lowered {
        set: ClassSet::default(),
        has_property: false,
        has_cr_or_lf: false,
        shape: None,
    };
    let (set, kind) = leaf(&c.items, options, AnyRule::Keep, cache, &mut found, offset, Tracked(st))?;
    Ok(if !kind.prop_test {
        None
    } else if kind.high_any {
        Some(ClassShape::Folded)
    } else if set.props.is_empty() {
        Some(ClassShape::Eclass)
    } else {
        None
    })
}

/// What an operand of an extended class compiles to as upstream folds the
/// operations (`op_single_type` in `compile_class_nested()`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Fold {
    /// No character above 255 (`ECL_NONE`: an `OP_CLASS` bitmap).
    None,
    /// Every character above 255 (`ECL_ANY`: `OP_NCLASS` or `OP_ALLANY`).
    Any,
    /// An `OP_XCLASS`, with or without property tests, and with or
    /// without `XCL_NOT`.
    X { props: bool, not: bool },
    /// An operation on two `OP_XCLASS` items or operations, which upstream
    /// leaves to the matcher.
    Compound,
}

impl Fold {
    /// `fold_negation()`: an `OP_XCLASS` toggles `XCL_NOT`.
    fn not(self) -> Fold {
        match self {
            Fold::None => Fold::Any,
            Fold::Any => Fold::None,
            Fold::X { props, not } => Fold::X { props, not: !not },
            Fold::Compound => Fold::Compound,
        }
    }

    /// `fold_binary(ECL_AND)`.
    fn and(self, rhs: Fold) -> Fold {
        match (self, rhs) {
            (l, Fold::Any) => l,
            (Fold::Any, r) => r,
            (Fold::None, _) | (_, Fold::None) => Fold::None,
            _ => Fold::Compound,
        }
    }

    /// `fold_binary(ECL_OR)`.
    fn or(self, rhs: Fold) -> Fold {
        match (self, rhs) {
            (l, Fold::None) => l,
            (Fold::None, r) => r,
            (Fold::Any, _) | (_, Fold::Any) => Fold::Any,
            _ => Fold::Compound,
        }
    }

    /// `fold_binary(ECL_XOR)`.
    fn xor(self, rhs: Fold) -> Fold {
        match (self, rhs) {
            (l, Fold::None) => l,
            (Fold::None, r) => r,
            (l, Fold::Any) => l.not(),
            (Fold::Any, r) => r.not(),
            _ => Fold::Compound,
        }
    }
}



/// How upstream compiles one leaf of an extended class (a run of items
/// that `compile_class_not_nested()` compiles), with the negation pushed
/// down to it. A leaf with property tests is an `OP_XCLASS`; one whose
/// characters above 255 are all in or all out is an `OP_CLASS` or
/// `OP_NCLASS` (by the negation and any negated type, as
/// `should_flip_negation`), or `OP_ALLANY`; any other is an `OP_XCLASS`,
/// with `XCL_NOT` when the leaf is negated.
///
/// The flag is whether the leaf makes the folded class need a bitmap
/// (`context.needs_bitmap`), which only matters where there is an
/// `OP_XCLASS` (UTF mode, and every mode of the 16- and 32-bit
/// libraries): an `OP_XCLASS` leaf does when it has characters below 256
/// (`XCLASS_HAS_8BIT_CHARS`), an `OP_NCLASS` always, an `OP_CLASS` when
/// it matches a character, and `OP_ALLANY` never.
fn leaf_fold(
    items: &[ClassItem],
    options: OptionBits,
    negated: bool,
    cache: &mut Cache,
    offset: usize,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<(Fold, bool), ParseError>)
    requires
        old(cache).wf(),
    ensures
        final(cache).wf(),
        final(cache).tables == old(cache).tables,
        final(cache).width == old(cache).width,
        final(st).n <= old(st).n + 2000 * lcap() + items_w(items@) * (21000 * lcap()),
{
    let mut found = Lowered {
        set: ClassSet::default(),
        has_property: false,
        has_cr_or_lf: false,
        shape: None,
    };
    let ghost s0 = st.n;
    let ghost w = items_w(items@);
    proof {
        assert(leaf_bound(w) <= 2000 * lcap() + w * (21000 * lcap())) by (nonlinear_arith);
    }
    let (set, kind) = leaf(items, options, AnyRule::Keep, cache, &mut found, offset, Tracked(st))?;
    let ghost s1 = st.n;
    proof {
        lemma_items_w_len(items@);
        lemma_wf_len(set.ranges@);
        assert(s1 + 151 * lcap() + set.props@.len() * (2000 * lcap()) <= s0 + 2000 * lcap() + w * (21000 * lcap()))
            by (nonlinear_arith)
            requires
                s1 <= s0 + leaf_bound(w),
                set.props@.len() <= 6 * items@.len(),
                items@.len() <= w,
        ;
    }
    if kind.prop_test && !kind.high_any {
        return Ok((
            Fold::X {
                props: true,
                not: negated,
            },
            kind.eight_bit,
        ));
    }
    let max = cache.max_char(options);
    // With `high_any`, the property tests only decide characters below
    // 256 and the set holds every character above.
    let ranges = if kind.prop_test {
        let low_dom = [(0u32, 0xffu32)];
        proof {
            assert(low_dom@ =~= seq![(0u32, 0xffu32)]);
            assert(wf(low_dom@));
        }
        let low = within_256_counted(&set, &low_dom, offset, Tracked(st))?;
        let high = [(0x100u32, max)];
        proof {
            assert(high@.len() == 1);
            lemma_wf_len(low@);
        }
        union_counted(&low, &high, max, offset, Tracked(st))?
    } else {
        proof {
            assert(res_bound(set.ranges@.len(), set.props@.len()) <= 150 * lcap() + set.props@.len() * (2000 * lcap()))
                by (nonlinear_arith)
                requires
                    set.ranges@.len() <= lcap(),
            ;
        }
        resolve_counted(&set, max, cache, offset, Tracked(st))?
    };
    proof {
        lemma_wf_len(ranges@);
        assert(st.n <= s1 + 150 * lcap() + set.props@.len() * (2000 * lcap()));
    }
    let high_none = match ranges.last() {
        Some(r) => r.1 < 0x100,
        None => true,
    };
    let high_all = max > 0xff && reaches_from_256(&ranges, max, Tracked(st));
    proof {
        assert(st.n <= s0 + 2000 * lcap() + w * (21000 * lcap())) by (nonlinear_arith)
            requires
                st.n <= s1 + 151 * lcap() + set.props@.len() * (2000 * lcap()),
                s1 <= s0 + leaf_bound(w),
                set.props@.len() <= 6 * items@.len(),
                items@.len() <= w,
        ;
    }
    if !high_none && !high_all {
        return Ok((
            Fold::X {
                props: false,
                not: negated,
            },
            kind.eight_bit,
        ));
    }
    let low_all = match ranges.first() {
        Some(r) => r.0 == 0 && r.1 >= 0xff,
        None => false,
    };
    if max == 0xff {
        // In the 8-bit library without UTF (`SELECT_VALUE8(!utf, 0)`), a
        // full bitmap is OP_ALLANY. The test reads the bitmap after the
        // negation, so a negated leaf is OP_ALLANY only when it matches no
        // character (#378). (The bitmap flag does not matter there.)
        let full = if negated {
            ranges.is_empty()
        } else {
            matches!(ranges.first(), Some(&(0, 0xff)))
        };
        if full {
            return Ok((Fold::Any, false));
        }
    }
    // Whether the leaf matches every character below 256, or none, with
    // the negation applied.
    let low_none = match ranges.first() {
        Some(r) => r.0 > 0xff,
        None => true,
    };
    let (full, empty) = if negated {
        (low_none, low_all)
    } else {
        (low_all, low_none)
    };
    Ok(if negated != (kind.flip || high_all) {
        (Fold::Any, !full)
    } else {
        (Fold::None, !empty)
    })
}

/// Whether one of `ranges` covers everything from 256 to `max`.
/// PW6 (#1168): a step per range.
fn reaches_from_256(ranges: &[(u32, u32)], max: u32, Tracked(st): Tracked<&mut Steps>) -> (r: bool)
    ensures
        final(st).n <= old(st).n + ranges@.len(),
{
    let mut i: usize = 0;
    while i < ranges.len()
        invariant
            i <= ranges@.len(),
            st.n <= old(st).n + i,
        decreases ranges@.len() - i,
    {
        proof {
            st.n = st.n + 1;
        }
        let r = ranges[i];
        if r.0 <= 0x100 && r.1 >= max {
            return true;
        }
        i += 1;
    }
    false
}

/// Sorts `nodes` by node (`sort_unstable_by_key`'s result: a node is
/// listed once, so nodes never tie).
fn sort_by_node(nodes: &mut [(NodeId, bool)], Tracked(st): Tracked<&mut Steps>)
    ensures
        final(nodes)@.len() == old(nodes)@.len(),
        final(nodes)@.to_multiset() == old(nodes)@.to_multiset(),
        crate::sort::sorted_by(&NodeOrder, final(nodes)@),
        final(st).n <= old(st).n + 132 * old(nodes)@.len(),
{
    // (Read for the proof: a slice's length is a `usize`.)
    let _n = nodes.len();
    proof {
        lemma_sort_lin(_n as int);
    }
    crate::sort::heap_sort_counted(&NodeOrder, nodes, Tracked(st));
}

/// The order of `(node, negated)` pairs by node, then `negated`.
struct NodeOrder;

impl crate::sort::Order<(NodeId, bool)> for NodeOrder {
    closed spec fn le(&self, a: (NodeId, bool), b: (NodeId, bool)) -> bool {
        a.0.spec_index() < b.0.spec_index() || (a.0.spec_index() == b.0.spec_index() && (!a.1 || b.1))
    }

    proof fn lemma_total(&self, a: (NodeId, bool), b: (NodeId, bool)) {
    }

    proof fn lemma_trans(&self, a: (NodeId, bool), b: (NodeId, bool), c: (NodeId, bool)) {
    }

    #[inline(always)]
    fn lt(&self, a: &(NodeId, bool), b: &(NodeId, bool)) -> bool {
        a.0.index() < b.0.index() || (a.0.index() == b.0.index() && !a.1 && b.1)
    }
}

/// The index of `id` in `nodes` (sorted by node), if it is there: the
/// standard library's `binary_search_by_key` (its search, step for step).
fn find_node(nodes: &[(NodeId, bool)], id: NodeId, Tracked(st): Tracked<&mut Steps>) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i < nodes@.len(),
        final(st).n <= old(st).n + 64,
{
    let mut size = nodes.len();
    if size == 0 {
        return None;
    }
    proof {
        lemma_halves_64(size as nat);
    }
    let mut base: usize = 0;
    while size > 1
        invariant
            0 < size,
            base + size <= nodes@.len(),
            nodes@.len() <= usize::MAX,
            st.n + halves(size as nat) <= old(st).n + 64,
        decreases size,
    {
        proof {
            st.n = st.n + 1;
        }
        let half = size / 2;
        let mid = base + half;
        let &(n, _) = nodes.get(mid)?;
        // Greater: the node comes after `id`.
        base = if n.index() > id.index() { base } else { mid };
        size -= half;
    }
    let &(n, _) = nodes.get(base)?;
    if n.index() == id.index() {
        Some(base)
    } else {
        None
    }
}

/// The rounds of a binary search of `n` elements: each halves what is
/// left, rounding up.
pub(crate) open spec fn halves(n: nat) -> nat
    decreases n,
{
    if n <= 1 {
        0
    } else {
        1 + halves((n - n / 2) as nat)
    }
}

/// `2^k`.
spec fn p2(k: nat) -> nat
    decreases k,
{
    if k == 0 {
        1
    } else {
        2 * p2((k - 1) as nat)
    }
}

/// At most `2^k` elements take at most `k` halvings.
proof fn lemma_halves_le(n: nat, k: nat)
    requires
        n <= p2(k),
    ensures
        halves(n) <= k,
    decreases k,
{
    if n > 1 {
        assert(k > 0);
        lemma_halves_le((n - n / 2) as nat, (k - 1) as nat);
    }
}

/// A slice's length takes at most 64 halvings.
proof fn lemma_halves_64(n: nat)
    requires
        n <= usize::MAX,
    ensures
        halves(n) <= 64,
{
    assert(p2(64) == 0x1_0000_0000_0000_0000) by (compute);
    lemma_halves_le(n, 64);
}

/// The fold of node `child`, from the folds of `nodes` so far. PW6
/// (#1168): [`find_node`]'s search.
fn fold_of(nodes: &[(NodeId, bool)], folds: &[Fold], child: NodeId, offset: usize, Tracked(st): Tracked<&mut Steps>) -> (r: Result<
    Fold,
    ParseError,
>)
    ensures
        final(st).n <= old(st).n + 64,
{
    match find_node(nodes, child, Tracked(st)) {
        Some(i) => folds.get(i).copied().ok_or_else(|| internal(offset)),
        None => Err(internal(offset)),
    }
}

/// Folds the extended class `root` as upstream's `compile_class_nested()`
/// does: negations pushed down to the leaves, then the operations folded
/// bottom-up. The flag is whether a leaf makes it need a bitmap
/// ([`leaf_fold`]).
// `loop` with `let`-`else` and nested `if`s, not `while let` or let
// chains, which Verus does not support.
#[allow(clippy::while_let_loop, clippy::collapsible_if)]
fn eclass_fold(
    ast: &Ast,
    root: NodeId,
    cache: &mut Cache,
    offset: usize,
    Ghost(p): Ghost<nat>,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<(Fold, bool), ParseError>)
    requires
        old(cache).wf(),
    ensures
        final(cache).wf(),
        final(cache).tables == old(cache).tables,
        final(cache).width == old(cache).width,
        final(st).n <= old(st).n + 100 + tsum(ast.nodes@, root.spec_index(), ncf(p)),
{
    let ghost ns = ast.nodes@;
    let ghost f = ncf(p);
    let ghost g = efg();
    let ghost start = st.n + tsum(ns, root.spec_index(), f);
    // Top down: each node with the negation pushed onto it.
    let mut nodes: Vec<(NodeId, bool)> = Vec::new();
    let mut work = crate::parse::try_one((root, false), offset)?;
    proof {
        assert(work@.drop_last() =~= Seq::<(NodeId, bool)>::empty());
        lemma_wsum2_pop(ns, work@, f);
        assert(wsum2(ns, work@, f) == tsum(ns, root.spec_index(), f));
        lemma_esum_unfold(ns, nodes@, g);
    }
    let mut budget = root.index().saturating_add(1);
    loop
        invariant
            cache.wf(),
            cache.tables == old(cache).tables,
            cache.width == old(cache).width,
            ns == ast.nodes@,
            f == ncf(p),
            start == old(st).n + tsum(ast.nodes@, root.spec_index(), f),
            g == efg(),
            st.n + wsum2(ns, work@, f) + 132 * nodes@.len() + esum(ns, nodes@, g) <= start,
        decreases budget,
    {
        let ghost w0 = work@;
        let Some((id, pushed)) = work.pop() else { break };
        let ghost rest = work@;
        proof {
            assert(w0.drop_last() =~= rest);
            lemma_wsum2_pop(ast.nodes@, w0, ncf(p));
        }
        budget = budget.checked_sub(1).ok_or_else(|| internal(offset))?;
        let ghost l0 = nodes@;
        push_one(&mut nodes, (id, pushed), offset)?;
        let n = ast.get(id).ok_or_else(|| internal(offset))?;
        let ghost i = id.spec_index();
        let ghost items0 = kid_items(*n);
        let ghost ops0 = kid_ops(*n);
        proof {
            assert(nodes@.drop_last() =~= l0);
            lemma_esum_unfold(ns, nodes@, g);
            assert(esum(ns, nodes@, g) == esum(ns, l0, g) + g(*n));
            lemma_tsum_unfold(ns, i, *n, i, f);
            assert(tsum(ns, i, f) == node_cost(*n, p) + isum(ns, items0, i, f) + osum(ns, ops0, i, f));
            lemma_node_cost_ow(*n, p);
            lemma_efg(*n, p);
            st.n = st.n + 1;
            lemma_sums_take0(ns, items0, ops0, i, f);
        }
        let item_flag = match &n.kind {
            ast::NodeKind::Class(c) => pushed != c.negated,
            ast::NodeKind::ClassSetOp(_) => pushed,
            _ => return Err(internal(offset)),
        };
        proof {
            assert(st.n + items0.len() + ops0.len() + isum(ns, items0, i, f) + osum(ns, ops0, i, f) + wsum2(ns, rest, f) + 132
                * nodes@.len() + esum(ns, nodes@, g) <= start);
        }
        push_kids(n, id, item_flag, pushed, &mut work, offset, Ghost(ns), Ghost(f), Tracked(st))?;
    }
    // Bottom up: children have smaller ids than their parents.
    let ghost l1 = nodes@;
    sort_by_node(&mut nodes, Tracked(st));
    proof {
        lemma_esum_perm(ns, l1, nodes@, g);
    }
    let ghost s2 = st.n;
    let mut folds: Vec<Fold> = Vec::new();
    if crate::room::try_reserve_exact(&mut folds, nodes.len()).is_err() {
        return Err(heap(offset));
    }
    let mut map = false;
    proof {
        assert(nodes@.take(0) =~= Seq::<(NodeId, bool)>::empty());
        lemma_esum_unfold(ns, nodes@.take(0), g);
    }
    let mut x: usize = 0;
    while x < nodes.len()
        invariant
            cache.wf(),
            cache.tables == old(cache).tables,
            cache.width == old(cache).width,
            ns == ast.nodes@,
            g == efg(),
            x <= nodes@.len(),
            s2 + esum(ns, nodes@, g) <= start,
            start == old(st).n + tsum(ast.nodes@, root.spec_index(), ncf(p)),
            st.n <= s2 + esum(ns, nodes@.take(x as int), g),
        decreases nodes@.len() - x,
    {
        let ghost sx = st.n;
        proof {
            lemma_esum_take(ns, nodes@, x as int, g);
            lemma_esum_prefix(ns, nodes@, x + 1, g);
            st.n = st.n + 1;
        }
        let (id, pushed) = nodes[x];
        x += 1;
        let n = ast.get(id).ok_or_else(|| internal(offset))?;
        proof {
            lemma_efg(*n, p);
            assert(sx + g(*n) <= s2 + esum(ns, nodes@.take(x as int), g));
            assert(esum(ns, nodes@.take(x as int), g) <= esum(ns, nodes@, g));
        }
        let fold = eclass_node(n, pushed, &nodes, &folds, cache, &mut map, offset, Ghost(p), Tracked(st))?;
        // The room for every node is reserved above; the loop does not
        // count the folds, so each push still follows `reserve_one`.
        push_one(&mut folds, fold, offset)?;
    }
    proof {
        assert(nodes@.take(nodes@.len() as int) =~= nodes@);
    }
    let i = find_node(&nodes, root, Tracked(st)).ok_or_else(|| internal(offset))?;
    let fold = folds.get(i).copied().ok_or_else(|| internal(offset))?;
    Ok((fold, map))
}

/// The fold of one node of [`eclass_fold`]'s bottom-up pass, from the
/// folds of `nodes` so far. PW6 (#1168): within the node's [`efg`], less
/// the pass's round: per unit of its weight, a piece's [`leaf_fold`] and
/// its search, or an operand's [`fold_of`].
#[allow(clippy::too_many_arguments)]
fn eclass_node(
    n: &ast::Node,
    pushed: bool,
    nodes: &[(NodeId, bool)],
    folds: &[Fold],
    cache: &mut Cache,
    map: &mut bool,
    offset: usize,
    Ghost(p): Ghost<nat>,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<Fold, ParseError>)
    requires
        old(cache).wf(),
    ensures
        final(cache).wf(),
        final(cache).tables == old(cache).tables,
        final(cache).width == old(cache).width,
        final(st).n + 1 <= old(st).n + efg()(*n),
{
        let ghost sy = st.n;
        let ghost lim = sy + efg()(*n) - 1;
        proof {
            lemma_efg(*n, p);
        }
        let fold = match &n.kind {
            ast::NodeKind::Class(c) => {
                // Juxtaposed operands are a union; under a negation, an
                // intersection of the negated operands.
                let negated = pushed != c.negated;
                let mut acc: Option<Fold> = None;
                let mut rest: &[ClassItem] = &c.items;
                let ghost all = c.items@;
                proof {
                    assert(all.subrange(0, all.len() as int) =~= all);
                    assert(all.take(all.len() as int) =~= all);
                    assert(all.take(0) =~= Seq::<ClassItem>::empty());
                    assert(ow(*n) == 1 + items_w(all));
                    assert(sy + 1 + items_w(all) * (23100 * lcap()) <= lim) by (nonlinear_arith)
                        requires
                            lim == sy + efg()(*n) - 1,
                            efg()(*n) == (ow(*n) + 1) * (30_000 * lcap()),
                            ow(*n) == 1 + items_w(all),
                    ;
                }
                loop
                    invariant_except_break
                        st.n <= sy + items_w(all.take(all.len() - rest@.len())) * (23100 * lcap()),
                    invariant
                        cache.wf(),
                        cache.tables == old(cache).tables,
                        cache.width == old(cache).width,
                        sy + 1 + items_w(all) * (23100 * lcap()) <= lim,
                        lim == old(st).n + efg()(*n) - 1,
                        all == c.items@,
                        all.take(all.len() as int) == all,
                        rest@.len() <= all.len(),
                        rest@ == all.subrange(all.len() - rest@.len(), all.len() as int),
                        st.n <= sy + 1 + items_w(all) * (23100 * lcap()),
                    ensures
                        st.n <= sy + 1 + items_w(all) * (23100 * lcap()),
                    decreases rest@.len(),
                {
                    let ghost d0 = (all.len() - rest@.len()) as int;
                    let ghost sp = st.n;
                    proof {
                        lemma_items_w_split(all, d0, all.len() as int);
                    }
                    let Some((piece, tail)) = next_piece(rest, Tracked(st)) else { break };
                    rest = tail;
                    let ghost d1 = (all.len() - rest@.len()) as int;
                    proof {
                        assert(tail@ =~= all.subrange(d1, all.len() as int));
                        lemma_items_w_split(all, d0, d1);
                        lemma_items_w_split(all, d1, all.len() as int);
                        lemma_items_w_len(all.subrange(d0, d1));
                        if let Piece::Leaf(run) = piece {
                            assert(run@ =~= all.subrange(d0, d1));
                        }
                    }
                    let ghost pw = items_w(all.subrange(d0, d1));
                    proof {
                        assert(sp + 1 + (d1 - d0) + 2000 * lcap() + pw * (21000 * lcap()) <= lim) by (nonlinear_arith)
                            requires
                                sp <= sy + items_w(all.take(d0)) * (23100 * lcap()),
                                items_w(all.take(d1)) == items_w(all.take(d0)) + pw,
                                items_w(all.take(d1)) <= items_w(all),
                                d1 - d0 <= pw,
                                pw >= 1,
                                sy + 1 + items_w(all) * (23100 * lcap()) <= lim,
                        ;
                    }
                    let f = match piece {
                        Piece::Leaf(items) => {
                            let (f, needs) = leaf_fold(items, n.options, negated, cache, offset, Tracked(st))?;
                            *map = *map || needs;
                            f
                        },
                        Piece::Nested(nested) => fold_of(nodes, folds, nested, offset, Tracked(st))?,
                    };
                    proof {
                        assert(st.n <= sp + pw * (23100 * lcap())) by (nonlinear_arith)
                            requires
                                st.n <= sp + 1 + (d1 - d0) + 2000 * lcap() + pw * (21000 * lcap()),
                                d1 - d0 <= pw,
                                pw >= 1,
                        ;
                        assert(items_w(all.take(d0)) * (23100 * lcap()) + pw * (23100 * lcap()) == items_w(all.take(d1))
                            * (23100 * lcap())) by (nonlinear_arith)
                            requires
                                items_w(all.take(d1)) == items_w(all.take(d0)) + pw,
                        ;
                        assert(items_w(all.take(d1)) * (23100 * lcap()) <= items_w(all) * (23100 * lcap())) by (nonlinear_arith)
                            requires
                                items_w(all.take(d1)) <= items_w(all),
                        ;
                    }
                    acc = Some(match acc {
                        None => f,
                        Some(a) => if negated {
                            a.and(f)
                        } else {
                            a.or(f)
                        },
                    });
                }
                // An empty class (`PCRE2_ALLOW_EMPTY_CLASS`) matches
                // nothing, or everything when negated.
                acc.unwrap_or(if negated { Fold::Any } else { Fold::None })
            }
            ast::NodeKind::ClassSetOp(op) => {
                let mut acc: Option<Fold> = None;
                proof {
                    assert(ow(*n) == 1 + op.operands@.len());
                    assert(sy + 65 * op.operands@.len() <= lim) by (nonlinear_arith)
                        requires
                            lim == sy + efg()(*n) - 1,
                            efg()(*n) == (ow(*n) + 1) * (30_000 * lcap()),
                            ow(*n) == 1 + op.operands@.len(),
                    ;
                }
                let mut j: usize = 0;
                while j < op.operands.len()
                    invariant
                        cache.wf(),
                        cache.tables == old(cache).tables,
                        cache.width == old(cache).width,
                        j <= op.operands@.len(),
                        st.n <= sy + 65 * j,
                        sy + 65 * op.operands@.len() <= lim,
                        lim == old(st).n + efg()(*n) - 1,
                    decreases op.operands@.len() - j,
                {
                    proof {
                        st.n = st.n + 1;
                    }
                    let operand = op.operands[j];
                    j += 1;
                    let f = fold_of(nodes, folds, operand, offset, Tracked(st))?;
                    acc = Some(match acc {
                        None => f,
                        Some(a) => match (op.op, pushed) {
                            // A minus B is A and not-B (the operands
                            // carry the pushed negations).
                            (ClassOperator::Intersection | ClassOperator::Difference, false)
                            | (ClassOperator::Union, true) => a.and(f),
                            (ClassOperator::Intersection | ClassOperator::Difference, true)
                            | (ClassOperator::Union, false) => a.or(f),
                            (ClassOperator::SymmetricDifference, false) => a.xor(f),
                            // not-(A xor B) is not-(not-A xor not-B).
                            (ClassOperator::SymmetricDifference, true) => a.xor(f).not(),
                            (ClassOperator::Not, _) => return Err(internal(offset)),
                        },
                    });
                }
                proof {
                    assert(ow(*n) == 1 + op.operands@.len());
                }
                acc.ok_or_else(|| internal(offset))?
            }
            _ => return Err(internal(offset)),
        };
        proof {
            assert(st.n + 1 <= sy + efg()(*n)) by (nonlinear_arith)
                requires
                    st.n <= sy + 1 + items_w(kid_items(*n)) * (23100 * lcap()) || st.n <= sy + 65 * kid_ops(*n).len(),
                    ow(*n) >= 1 + items_w(kid_items(*n)),
                    ow(*n) >= 1 + kid_ops(*n).len(),
                    efg()(*n) == (ow(*n) + 1) * (30_000 * lcap()),
            ;
        }
        Ok(fold)
}

/// PW6 (#1168): what a node of a class tree may cost in [`eclass_fold`]'s
/// bottom-up pass: per unit of its weight, a piece's [`leaf_fold`] and
/// its search, or an operand's [`fold_of`].
pub(crate) open spec fn efg() -> spec_fn(ast::Node) -> nat {
    |n: ast::Node| ((ow(n) + 1) * (30_000 * lcap())) as nat
}

/// A node's [`node_cost`] pays for [`eclass_fold`]'s top-down round, its
/// children's pushes, its share of the sort and its [`efg`].
proof fn lemma_efg(n: ast::Node, p: nat)
    ensures
        efg()(n) == (ow(n) + 1) * (30_000 * lcap()),
        efg()(n) >= 2,
        1 + ow(n) + 132 + efg()(n) <= node_cost(n, p),
        ow(n) >= kid_items(n).len() + kid_ops(n).len(),
        ow(n) >= 1 + items_w(kid_items(n)),
        n.kind is ClassSetOp ==> ow(n) == 1 + kid_ops(n).len(),
{
    lemma_node_cost_ow(n, p);
    let o = ow(n);
    assert(1 + o + 132 + (o + 1) * (30_000 * lcap()) <= (o + 1) * (100_000 * lcap())) by (nonlinear_arith);
    assert((o + 1) * (30_000 * lcap()) >= 2) by (nonlinear_arith);
}

/// The [`efg`] of the nodes of a list of nodes and negations. Opaque.
#[verifier::opaque]
pub(crate) open spec fn esum(nodes: Seq<ast::Node>, s: Seq<(NodeId, bool)>, g: spec_fn(ast::Node) -> nat) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        esum(nodes, s.drop_last(), g) + eterm(nodes, s.last(), g)
    }
}

/// [`esum`] unfolded once.
proof fn lemma_esum_unfold(nodes: Seq<ast::Node>, s: Seq<(NodeId, bool)>, g: spec_fn(ast::Node) -> nat)
    ensures
        s.len() > 0 ==> esum(nodes, s, g) == esum(nodes, s.drop_last(), g) + eterm(nodes, s.last(), g),
        s.len() == 0 ==> esum(nodes, s, g) == 0,
{
    reveal(esum);
}

/// One entry's share of [`esum`].
pub(crate) open spec fn eterm(nodes: Seq<ast::Node>, x: (NodeId, bool), g: spec_fn(ast::Node) -> nat) -> nat {
    if x.0.spec_index() < nodes.len() {
        g(nodes[x.0.spec_index() as int])
    } else {
        0
    }
}

/// A prefix one longer adds its last entry's share.
proof fn lemma_esum_take(nodes: Seq<ast::Node>, s: Seq<(NodeId, bool)>, k: int, g: spec_fn(ast::Node) -> nat)
    requires
        0 <= k < s.len(),
    ensures
        esum(nodes, s.take(k + 1), g) == esum(nodes, s.take(k), g) + eterm(nodes, s[k], g),
        esum(nodes, s.take(0), g) == 0,
{
    reveal(esum);
    assert(s.take(k + 1).drop_last() =~= s.take(k));
}

/// A prefix's shares are at most the whole's.
proof fn lemma_esum_prefix(nodes: Seq<ast::Node>, s: Seq<(NodeId, bool)>, k: int, g: spec_fn(ast::Node) -> nat)
    requires
        0 <= k <= s.len(),
    ensures
        esum(nodes, s.take(k), g) <= esum(nodes, s, g),
    decreases s.len() - k,
{
    if k < s.len() {
        lemma_esum_take(nodes, s, k, g);
        lemma_esum_prefix(nodes, s, k + 1, g);
    } else {
        assert(s.take(k) =~= s);
    }
}

/// Removing an entry takes its share off.
proof fn lemma_esum_remove(nodes: Seq<ast::Node>, s: Seq<(NodeId, bool)>, j: int, g: spec_fn(ast::Node) -> nat)
    requires
        0 <= j < s.len(),
    ensures
        esum(nodes, s, g) == esum(nodes, s.remove(j), g) + eterm(nodes, s[j], g),
    decreases s.len(),
{
    reveal(esum);
    if j == s.len() - 1 {
        assert(s.remove(j) =~= s.drop_last());
    } else {
        lemma_esum_remove(nodes, s.drop_last(), j, g);
        assert(s.remove(j).drop_last() =~= s.drop_last().remove(j));
        assert(s.remove(j).last() == s.last());
    }
}

/// A permutation has the same shares.
proof fn lemma_esum_perm(nodes: Seq<ast::Node>, a: Seq<(NodeId, bool)>, b: Seq<(NodeId, bool)>, g: spec_fn(ast::Node) -> nat)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        esum(nodes, a, g) == esum(nodes, b, g),
    decreases a.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures, vstd::multiset::group_multiset_axioms;

    reveal(esum);

    if a.len() == 0 {
        assert(a.to_multiset().len() == a.len());
        assert(b.to_multiset().len() == b.len());
        assert(b.len() == 0);
    } else {
        let x = a.last();
        let a1 = a.drop_last();
        assert(a1.push(x) =~= a);
        assert(a.to_multiset().count(x) > 0);
        assert(b.contains(x));
        let j = choose|j: int| 0 <= j < b.len() && b[j] == x;
        let b1 = b.remove(j);
        assert(a1.to_multiset() =~= a.to_multiset().remove(x));
        assert(b1.to_multiset() =~= b.to_multiset().remove(x));
        lemma_esum_perm(nodes, a1, b1, g);
        lemma_esum_remove(nodes, b, j, g);
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn complement_edges() {
        let c = |r: &[(u32, u32)], max| complement(r, max, 0).unwrap();
        assert_eq!(c(&[], 0xff), [(0, 0xff)]);
        assert_eq!(c(&[(0, 0xff)], 0xff), []);
        assert_eq!(c(&[(0, 5), (10, 0x10_ffff)], 0x10_ffff), [(6, 9)]);
        assert_eq!(c(&[(0x30, 0x39)], 0xff), [(0, 0x2f), (0x3a, 0xff)]);
        // Ranges past the maximum are ignored.
        assert_eq!(c(&[(0x2000, 0x200a)], 0xff), [(0, 0xff)]);
        assert_eq!(c(&[(0, u32::MAX)], u32::MAX), []);
    }

    #[test]
    fn range_algebra() {
        let a = [(0, 10), (20, 30)];
        let b = [(5, 25)];
        assert_eq!(intersect(&a, &b, 0).unwrap(), [(5, 10), (20, 25)]);
        assert_eq!(union(&a, &b, 0xff, 0).unwrap(), [(0, 30)]);
        let mut v = vec![(9, 3), (5, 7), (0, 4), (300, 400), (8, 8)];
        normalize(&mut v, 0xff);
        assert_eq!(v, [(0, 8)]);
        assert_eq!(size(&[(0, 0x10_ffff)]), 0x11_0000);
    }

    /// The old bit-by-bit reading of a map.
    fn bits_ranges_slow(bits: &Bits) -> Ranges {
        let mut out: Ranges = Vec::new();
        for c in 0..=255u8 {
            if !tables::contains(bits, c) {
                continue;
            }
            match out.last_mut() {
                Some((_, last)) if *last + 1 == u32::from(c) => *last = u32::from(c),
                _ => out.push((u32::from(c), u32::from(c))),
            }
        }
        out
    }

    #[test]
    fn bits_ranges_matches_bit_by_bit() {
        let mut maps: Vec<Bits> = vec![[0; 32], [0xff; 32]];
        // Runs that start, end and cross word boundaries.
        for (lo, hi) in [
            (0, 0),
            (63, 64),
            (0, 127),
            (64, 191),
            (128, 255),
            (255, 255),
            (1, 254),
        ] {
            let mut b = [0u8; 32];
            for c in lo..=hi {
                tables::set(&mut b, c);
            }
            maps.push(b);
        }
        // Pseudo-random maps.
        let mut x: u64 = 0x9e37_79b9_7f4a_7c15;
        for _ in 0..500 {
            let mut b = [0u8; 32];
            for byte in &mut b {
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                *byte = x.to_le_bytes()[3];
            }
            maps.push(b);
        }
        for map in &maps {
            assert_eq!(
                bits_ranges(map, 0).unwrap(),
                bits_ranges_slow(map),
                "{map:x?}"
            );
        }
    }

    #[test]
    fn default_type_sets() {
        let t = Tables::default();
        for (list, map, bit) in [
            (DEFAULT_DIGIT, Cbit::Digit, CTYPE_DIGIT),
            (DEFAULT_SPACE, Cbit::Space, CTYPE_SPACE),
            (DEFAULT_WORD, Cbit::Word, CTYPE_WORD),
        ] {
            assert_eq!(bits_ranges_slow(&t.cbits(map)), list);
            assert_eq!(bits_ranges_slow(&t.ctype_bits(bit)), list);
        }
    }

    /// A set built once is the same set the next time, in either order of
    /// the modes that share it.
    #[test]
    fn memoized_sets_are_the_built_ones() {
        let modes = [
            OptionBits::default(),
            OptionBits {
                compile: opt::UCP,
                extra: 0,
            },
            OptionBits {
                compile: opt::UTF | opt::UCP,
                extra: xopt::ASCII_BSD | xopt::ASCII_POSIX,
            },
            OptionBits {
                compile: opt::UTF | opt::CASELESS,
                extra: xopt::ASCII_DIGIT,
            },
        ];
        let types = [
            CharType::Digit,
            CharType::NotDigit,
            CharType::Space,
            CharType::NotSpace,
            CharType::Word,
            CharType::NotWord,
            CharType::HSpace,
            CharType::NotHSpace,
            CharType::VSpace,
            CharType::NotVSpace,
        ];
        let classes = [
            PosixClass::Alpha,
            PosixClass::Lower,
            PosixClass::Upper,
            PosixClass::Alnum,
            PosixClass::Ascii,
            PosixClass::Blank,
            PosixClass::Cntrl,
            PosixClass::Digit,
            PosixClass::Graph,
            PosixClass::Print,
            PosixClass::Punct,
            PosixClass::Space,
            PosixClass::Word,
            PosixClass::Xdigit,
        ];
        let mut cache = Cache::new(Tables::default(), Width::W8);
        for _ in 0..2 {
            for &o in modes.iter().chain(modes.iter().rev()) {
                for &t in &types {
                    for in_class in [false, true] {
                        let got = char_type_set(t, o, &mut cache, in_class, 0).unwrap();
                        let want =
                            build_char_type_set(t, o, cache.tables, cache.width, in_class, 0)
                                .unwrap();
                        assert_eq!(got, Some(want), "{t:?} {o:?} {in_class}");
                    }
                }
                for &c in &classes {
                    for negated in [false, true] {
                        let got = posix_set(c, negated, o, &mut cache, 0).unwrap();
                        let want =
                            build_posix_set(c, negated, o, cache.tables, cache.width, 0).unwrap();
                        assert_eq!(got, want, "{c:?} {o:?} {negated}");
                    }
                }
            }
        }
        assert_eq!(
            char_type_set(CharType::Newline, modes[0], &mut cache, false, 0),
            Ok(None)
        );
    }

    /// The bitmap agrees with `contains` on every character below 256.
    #[test]
    fn bitmap_below_256_matches_contains() {
        let nd = PropItem {
            prop: Property::Category(GeneralCategory::Nd),
            negated: false,
        };
        let not_l = PropItem {
            prop: Property::Group(CategoryGroup::L),
            negated: true,
        };
        let sets = [
            ClassSet::default(),
            ClassSet::from_ranges(vec![(0, 0x10_ffff)]),
            ClassSet::from_ranges(vec![(0x30, 0x39), (0x41, 0x5a), (0x5f, 0x5f)]),
            ClassSet::from_ranges(vec![(0x3f, 0x40), (0x7f, 0x80), (0xbf, 0x100)]),
            ClassSet::from_ranges(vec![(0x100, 0x2000)]),
            ClassSet {
                ranges: vec![(0x61, 0x7a)],
                props: vec![nd],
                negated: true,
            },
            ClassSet {
                ranges: Vec::new(),
                props: vec![nd, not_l],
                negated: false,
            },
        ];
        for set in &sets {
            let words = set.bitmap_below_256();
            for c in 0..256u32 {
                let bit = words[(c / 64) as usize] >> (c % 64) & 1 == 1;
                assert_eq!(bit, set.contains(c), "{set:?} {c:#x}");
            }
            // And the ranges read back from it are the members.
            let want = filter(&[(0, 0xff)], 0, &SetTest(set)).unwrap();
            assert_eq!(bitmap_ranges(&words, 0).unwrap(), want, "{set:?}");
            let domain = [(0x10, 0x3f), (0x60, 0xff)];
            let want = filter(&domain, 0, &SetTest(set)).unwrap();
            assert_eq!(within_256(set, &domain, 0).unwrap(), want, "{set:?}");
        }
        // The ranges need not be normalized; reversed pairs are empty.
        let raw = vec![(0xf0, 0x1ff), (0x20, 0x10), (3, 3), (0, 5)];
        let set = ClassSet {
            ranges: raw.clone(),
            props: Vec::new(),
            negated: false,
        };
        assert_eq!(
            set.bitmap_below_256(),
            ClassSet::from_ranges(raw).bitmap_below_256()
        );
    }

    // Negative: a reservation that cannot succeed is ERROR_HEAP_FAILED at
    // the item's offset, never a panic or an abort.
    #[test]
    fn allocation_failure_is_heap_failed() {
        let e = with_capacity(usize::MAX, 7).unwrap_err();
        assert_eq!((e.code, e.offset), (codes::ERROR_HEAP_FAILED, 7));
    }

    /// Property expansion through the record runs equals a test of every
    /// code point.
    #[test]
    fn expansion_matches_brute_force() {
        let mut cache = Cache::new(Tables::default(), Width::W8);
        let props = [
            Property::Group(CategoryGroup::L),
            Property::Category(GeneralCategory::Cf),
            Property::LAmp,
            Property::Xsp,
            Property::Xuc,
            Property::Xwd,
            Property::Any,
            cg_pcre2_unicode::lookup_property(b"Greek").unwrap(),
            cg_pcre2_unicode::lookup_property(b"Alphabetic").unwrap(),
        ];
        for prop in props {
            for negated in [false, true] {
                let p = PropItem { prop, negated };
                let got = expand_prop(p, 0x10_ffff, &mut cache, 0).unwrap();
                let want = filter(&[(0, 0x10_ffff)], 0, &PropTest(p)).unwrap();
                assert_eq!(got, want, "{p:?}");
            }
        }
    }
}

// Kani harnesses for this file's seams (`make kani`); never part of a
// build.
#[cfg(kani)]
#[path = "../kani/class.rs"]
mod kani_proofs;
