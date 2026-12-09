//! Case folding for caseless literals and classes (design 4.6).
//!
//! The rules are upstream's, mode by mode:
//!
//! - **UTF or UCP mode, a literal** (`OP_CHARI` or `OP_PROP PT_CLIST`):
//!   under Turkish casing (and not `CASELESS_RESTRICT`), `i`/U+0130 and
//!   `I`/U+0131 pair; else a character in one of PCRE's caseless sets
//!   matches the whole set, unless `CASELESS_RESTRICT` is set and the set
//!   starts with an ASCII character; else a character below 128 has the
//!   character tables' other case (`fcc`) and one above has its Unicode
//!   other case.
//! - **UTF mode, or UCP mode in the 16- and 32-bit libraries, a class**
//!   (`utf_caseless_extend()`): every literal and range item gains the
//!   same partners, from the Unicode tables for every character (the wide
//!   libraries compile every class through `compile_optimize_class()`, and
//!   its ranges reach the bitmap without `fcc`).
//! - **UCP mode without UTF in the 8-bit library, a class**
//!   (`add_to_class()`): characters below 128 use `fcc`, except the four I
//!   characters under Turkish casing; characters from 128 use their Unicode
//!   other case when it is below 256. Caseless sets are not consulted.
//! - **Otherwise**: `fcc` below 256. A character from 256 (16- and 32-bit
//!   libraries without UTF or UCP) has no other case.
//!
//! Only literal characters and ranges fold. `\d`-style types, POSIX
//! classes and `\p{..}` are not case folded, as upstream (a caseless
//! `\p{Lu}` becomes `\p{L&}` instead, `class::property`). Partners above
//! the largest character of the mode (`class::max_char`: the width's
//! largest code unit without UTF) are dropped, as the 16-bit library drops
//! them. A character above U+10FFFF (32-bit, no UTF) has no case.
//!
//! `fcc` is the compile context's tables' ([`crate::tables`]); the default
//! (C locale) tables flip the ASCII letters. Upstream's matcher takes a
//! caseless character it does not repeat (`OP_CHARI`) as every character
//! with the same `lcc`, and a repeated one (`OP_STARI` and the rest) as
//! the character and its `fcc`. The two differ only where `fcc` is not
//! its own inverse, as in el_GR, where `fcc` takes final sigma to capital
//! sigma and `lcc` takes capital sigma to the other small sigma (#947).
//! Under a caller's tables, outside UTF and UCP, a character from 128 to
//! 255 follows upstream ([`locale_char`]): unrepeated, it lowers to its
//! `lcc` partners ([`lcc_others`]), as does a positive class of it and its
//! `fcc` (upstream's `OP_CHARI` for such a class); repeated, it lowers to
//! its `fcc` partner, but the first of a `{1,n}` keeps the `lcc` ones, as
//! upstream's `OP_CHARI` followed by `OP_UPTOI`. ASCII characters keep
//! `fcc`, which the verified subset reads them through: no locale checked
//! in #947 (C, ISO 8859-1, -5, -7, -9 and -15) gives an ASCII `fcc` that
//! is not its own inverse, so only a hand-built block can tell (ABI-041).

use alloc::vec::Vec;

use cg_pcre2_unicode::case::{
    cased_chars, caseless_set, is_turkish_i, other_case, turkish_other_case,
};

use super::class::{heap, max_char};
use crate::Width;
use crate::ast::OptionBits;
use crate::parse::{ParseError, opt, xopt};
use crate::sort::Steps;
use crate::tables::Tables;
use vstd::prelude::*;

verus! {

/// Ranges shorter than this fold character by character; longer ones walk
/// the list of characters that have a case.
const SHORT_RANGE: u32 = 512;

/// The tables' other case of `c` (`fcc`), if it has one: with the default
/// tables, an ASCII letter's flip.
fn fcc(tables: Tables<'_>, c: u32) -> (r: Option<u32>)
    ensures
        r matches Some(o) ==> o != c && c < 256 && o < 256,
        c < 0x80 && tables.block() is None ==> r == if crate::subset::letter(c) {
            Some(crate::subset::ascii_flip(c))
        } else {
            None::<u32>
        },
{
    let o = tables.fcc(c);
    if o != c {
        Some(o)
    } else {
        None
    }
}

fn unicode(options: OptionBits) -> (r: bool)
    ensures
        r == (options.compile & (opt::UTF | opt::UCP) != 0),
{
    options.compile & (opt::UTF | opt::UCP) != 0
}

/// The other cases [`other_cases`] gives an ASCII character outside UTF
/// and UCP, with the default tables: a letter's flip, nothing else's.
pub(crate) open spec fn ascii_others(c: u32) -> Seq<u32> {
    if crate::subset::letter(c) {
        seq![crate::subset::ascii_flip(c)]
    } else {
        Seq::empty()
    }
}

/// A strictly increasing list holding just the values of a list of one
/// or none is that list.
proof fn lemma_increasing_same(a: Seq<u32>, b: Seq<u32>)
    requires
        increasing(a),
        b.len() <= 1,
        forall|x: u32| #[trigger] a.contains(x) <==> b.contains(x),
    ensures
        a == b,
{
    if b.len() == 0 {
        if a.len() > 0 {
            assert(a.contains(a[0]));
        }
    } else {
        assert(b.contains(b[0]));
        assert(a.contains(b[0]));
        assert(a.len() > 0);
        assert(a.contains(a[0]));
        assert(a[0] == b[0]);
        if a.len() > 1 {
            assert(a.contains(a[1]));
            assert(a[0] < a[1]);
        }
    }
    assert(a.len() == b.len());
    assert(a =~= b);
}

fn restrict(options: OptionBits) -> bool {
    options.extra & xopt::CASELESS_RESTRICT != 0
}

/// Turkish casing applies: `PCRE2_EXTRA_TURKISH_CASING` without
/// `CASELESS_RESTRICT`.
fn turkish(options: OptionBits) -> bool {
    options.extra & xopt::TURKISH_CASING != 0 && !restrict(options)
}

/// Calls `f` on each Unicode caseless partner of `c` (not `c` itself),
/// with Turkish casing and `CASELESS_RESTRICT` applied, passing it
/// `state`. `ascii_tables` gives the partner of a character below 128
/// from `fcc`, as a literal does; a UTF class uses the Unicode tables
/// throughout (`None`).
#[inline(always)]
// The tests' form (`unicode_partners`); compile calls
// `for_each_partner_counted` (PW6, #1168).
#[cfg_attr(not(test), allow(dead_code))]
fn for_each_partner<S>(
    c: u32,
    options: OptionBits,
    ascii_tables: Option<Tables<'_>>,
    state: &mut S,
    f: impl Fn(&mut S, u32),
)
    requires
        forall|s: &mut S, x: u32| f.requires((s, x)),
{
    let tracked mut st = Steps { n: 0 };
    for_each_partner_counted(c, options, ascii_tables, state, f, Ghost(|s: S| 0nat), Tracked(&mut st));
}

/// [`for_each_partner`], counted (PW6, #1168): it calls `f` at most four
/// times (a caseless set has at most four members), so a measure `cnt` of
/// the state that each call raises by at most one rises by at most four;
/// its rounds over a caseless set, at most four, are counted on `st`.
// Nested `if`s, not a let chain, which Verus does not support.
#[allow(clippy::collapsible_if)]
fn for_each_partner_counted<S>(
    c: u32,
    options: OptionBits,
    ascii_tables: Option<Tables<'_>>,
    state: &mut S,
    f: impl Fn(&mut S, u32),
    Ghost(cnt): Ghost<spec_fn(S) -> nat>,
    Tracked(st): Tracked<&mut Steps>,
)
    requires
        forall|s: &mut S, x: u32| f.requires((s, x)),
        forall|s: &mut S, x: u32| f.ensures((s, x), ()) ==> cnt(*final(s)) <= cnt(*s) + 1,
    ensures
        cnt(*final(state)) <= cnt(*old(state)) + 4,
        final(st).n <= old(st).n + 4,
{
    if turkish(options) && is_turkish_i(c) {
        if let Some(o) = turkish_other_case(c) {
            f(state, o);
        }
        return;
    }
    if let Some(set) = caseless_set(c) {
        if !(restrict(options) && set.first().is_some_and(|s: &u32| *s < 128)) {
            let mut i: usize = 0;
            while i < set.len()
                invariant
                    i <= set@.len() <= 4,
                    forall|s: &mut S, x: u32| f.requires((s, x)),
                    forall|s: &mut S, x: u32| f.ensures((s, x), ()) ==> cnt(*final(s)) <= cnt(*s) + 1,
                    cnt(*state) <= cnt(*old(state)) + i,
                    st.n <= old(st).n + i,
                decreases set@.len() - i,
            {
                proof {
                    st.n = st.n + 1;
                }
                let o = set[i];
                if o != c {
                    f(state, o);
                }
                i += 1;
            }
            return;
        }
    }
    let other = match ascii_tables {
        Some(tables) if c < 128 => fcc(tables, c),
        _ => other_case(c),
    };
    if let Some(o) = other {
        f(state, o);
    }
}

/// Sorts `v` and removes repeats (`sort_unstable`, then `dedup`): the
/// result holds exactly the values `v` held, each once. PW6 (#1168): the
/// call into the sort, a step, its rounds (at most `sort_bound` of `v`'s
/// length) and a round per value, counted on `st`.
fn sort_dedup(v: &mut Vec<u32>, Tracked(st): Tracked<&mut Steps>)
    ensures
        increasing(final(v)@),
        forall|x: u32| #[trigger] final(v)@.contains(x) <==> old(v)@.contains(x),
        final(st).n <= old(st).n + 1 + crate::sort::sort_bound(old(v)@.len() as int) + old(v)@.len(),
{
    let ghost s0 = v@;
    proof {
        st.n = st.n + 1;
    }
    crate::sort::heap_sort_counted(&crate::sort::ValueOrder, v.as_mut_slice(), Tracked(st));
    let ghost base = st.n;
    let ghost s = v@;
    proof {
        s0.to_multiset_ensures();
        s.to_multiset_ensures();
        assert forall|x: u32| #[trigger] s.contains(x) <==> s0.contains(x) by {
            assert(s.to_multiset().count(x) == s0.to_multiset().count(x));
        }
    }
    let n = v.len();
    // `v[..w]` holds the distinct values of `s[..r]`.
    let mut w: usize = 0;
    let mut r: usize = 0;
    proof {
        reveal(within);
        assert(within(v@, 0, s, 0));
        assert(within(s, 0, v@, 0));
    }
    while r < n
        invariant
            w <= r <= n == v@.len() == s.len(),
            crate::sort::sorted_by(&crate::sort::ValueOrder, s),
            forall|i: int, j: int| 0 <= i < j < w ==> (#[trigger] v@[i]) < (#[trigger] v@[j]),
            w > 0 ==> r > 0 && v@[w - 1] == s[r - 1],
            forall|k: int| r <= k < n ==> #[trigger] v@[k] == s[k],
            within(v@, w as int, s, r as int),
            within(s, r as int, v@, w as int),
            n == s0.len(),
            base <= old(st).n + 1 + crate::sort::sort_bound(s0.len() as int),
            st.n <= base + r,
        decreases n - r,
    {
        proof {
            st.n = st.n + 1;
        }
        let x = v[r];
        let ghost before = v@;
        if w == 0 || v[w - 1] != x {
            proof {
                if w > 0 {
                    assert(s[r - 1] <= s[r as int]);
                    assert forall|i: int| 0 <= i < w implies #[trigger] v@[i] < x by {
                        if i < w - 1 {
                            assert(v@[i] < v@[w - 1]);
                        }
                    }
                }
            }
            v[w] = x;
            proof {
                lemma_within(before, w as int, s, r as int, v@, w + 1, s, r + 1, r as int);
                lemma_within(s, r as int, before, w as int, s, r + 1, v@, w + 1, w as int);
            }
            w += 1;
        } else {
            proof {
                lemma_within(v@, w as int, s, r as int, v@, w as int, s, r + 1, 0);
                lemma_within(s, r as int, v@, w as int, s, r + 1, v@, w as int, w - 1);
            }
        }
        r += 1;
    }
    let ghost pre = v@;
    v.truncate(w);
    proof {
        lemma_within(pre, w as int, s, n as int, v@, w as int, s, n as int, 0);
        lemma_within(s, n as int, pre, w as int, s, n as int, v@, w as int, 0);
        lemma_within_contains(v@, s);
    }
}

/// `x` is one of `b`'s first `m` values.
spec fn found_in(b: Seq<u32>, m: int, x: u32) -> bool {
    exists|k: int| 0 <= k < m && b[k] == x
}

/// Each of `a`'s first `n` values is one of `b`'s first `m`.
#[verifier::opaque]
spec fn within(a: Seq<u32>, n: int, b: Seq<u32>, m: int) -> bool {
    forall|i: int| 0 <= i < n ==> #[trigger] found_in(b, m, a[i])
}

/// [`within`] carried to `a2` and `b2`, which keep `a`'s first `n` and
/// `b`'s first `m` values, with at most one more value of `a2`, found in
/// `b2` at `j`.
proof fn lemma_within(a: Seq<u32>, n: int, b: Seq<u32>, m: int, a2: Seq<u32>, n2: int, b2: Seq<u32>, m2: int, j: int)
    requires
        within(a, n, b, m),
        0 <= n <= n2 <= a2.len(),
        n <= a.len(),
        0 <= m <= m2 <= b2.len(),
        m <= b.len(),
        forall|i: int| 0 <= i < n ==> a2[i] == a[i],
        forall|k: int| 0 <= k < m ==> b2[k] == b[k],
        n2 == n || (n2 == n + 1 && 0 <= j < m2 && b2[j] == a2[n]),
    ensures
        within(a2, n2, b2, m2),
{
    reveal(within);
    assert forall|i: int| 0 <= i < n2 implies #[trigger] found_in(b2, m2, a2[i]) by {
        if i < n {
            assert(found_in(b, m, a[i]));
            let k = choose|k: int| 0 <= k < m && b[k] == a[i];
            assert(b2[k] == a2[i]);
        } else {
            assert(b2[j] == a2[i]);
        }
    }
}

/// Two sequences each [`within`] the other, whole, hold the same values.
proof fn lemma_within_contains(a: Seq<u32>, b: Seq<u32>)
    requires
        within(a, a.len() as int, b, b.len() as int),
        within(b, b.len() as int, a, a.len() as int),
    ensures
        forall|x: u32| #[trigger] a.contains(x) <==> b.contains(x),
{
    reveal(within);
    assert forall|x: u32| #[trigger] a.contains(x) implies b.contains(x) by {
        let i = choose|i: int| 0 <= i < a.len() && a[i] == x;
        assert(found_in(b, b.len() as int, a[i]));
        let k = choose|k: int| 0 <= k < b.len() && b[k] == a[i];
        assert(b[k] == x);
    }
    assert forall|x: u32| #[trigger] b.contains(x) implies a.contains(x) by {
        let k = choose|k: int| 0 <= k < b.len() && b[k] == x;
        assert(found_in(a, a.len() as int, b[k]));
        let i = choose|i: int| 0 <= i < a.len() && a[i] == b[k];
        assert(a[i] == x);
    }
}

/// `sort_bound(4) == 32`: `lg(4) == 2`.
proof fn lemma_sort_bound_four()
    ensures
        crate::sort::sort_bound(4) == 32,
{
    vstd::arithmetic::logarithm::lemma_log_s(2, 4);
    vstd::arithmetic::logarithm::lemma_log_s(2, 2);
    assert(4int / 2 == 2 && 2int / 2 == 1);
    reveal(vstd::arithmetic::logarithm::log);
    assert(vstd::arithmetic::logarithm::log(2, 1) == 0);
    assert(crate::sort::lg(4) == 2);
}

/// The characters other than `c` that match `c` caselessly, sorted. Empty
/// when `c` has no usable other case in this mode. PW6 (#1168): the calls
/// into [`for_each_partner_counted`] and [`sort_dedup`], a step each, and
/// their rounds, counted on `st`: at most four partners (a caseless set
/// has at most four members), so `1 + 4 + 1 + (1 + sort_bound(4) + 4) =
/// 43`.
// Nested `if`s, not a let chain, which Verus does not support.
#[allow(clippy::collapsible_if)]
pub(crate) fn other_cases(
    c: u32,
    options: OptionBits,
    tables: Tables<'_>,
    width: Width,
    offset: usize,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<Vec<u32>, ParseError>)
    ensures
        r matches Ok(v) ==> increasing(v@),
        r matches Err(e) ==> e == super::class::heap_error(offset),
        final(st).n <= old(st).n + 43,
        options.compile & (opt::UTF | opt::UCP) == 0 && c < 0x80 && tables.block() is None ==> (r matches Ok(v) ==> v@
            == ascii_others(c)),
{
    let max = max_char(options, width);
    let mut out = Vec::new();
    let ghost before = out@;
    if unicode(options) {
        // At most the members of `c`'s caseless set, else one.
        let room = match caseless_set(c) {
            Some(set) => set.len(),
            None => 1,
        };
        out.try_reserve(room).map_err(|_| -> (e: ParseError)
            ensures
                e == super::class::heap_error(offset),
            { heap(offset) })?;
        // The partners found, and whether one could not be stored: the
        // reservation above is the caseless set's size, which the proof
        // does not tie to the partners, so each push follows its own.
        let mut found: (Vec<u32>, bool) = (out, false);
        let push = |found: &mut (Vec<u32>, bool), o: u32|
            ensures
                final(found).0@.len() <= old(found).0@.len() + 1,
        {
            if o <= max && o != c && !found.1 {
                if crate::room::reserve_one(&mut found.0).is_ok() {
                    crate::room::push_within(&mut found.0, o);
                } else {
                    found.1 = true;
                }
            }
        };
        proof {
            st.n = st.n + 1;
        }
        for_each_partner_counted(
            c,
            options,
            Some(tables),
            &mut found,
            push,
            Ghost(|s: (Vec<u32>, bool)| s.0@.len()),
            Tracked(st),
        );
        if found.1 {
            return Err(heap(offset));
        }
        out = found.0;
    } else if let Some(o) = fcc(tables, c) {
        if o <= max && o != c {
            // Room for the one other case alone, which the IR keeps boxed.
            if crate::room::try_reserve_exact(&mut out, 1).is_err() {
                return Err(heap(offset));
            }
            crate::room::push_within(&mut out, o);
        }
    }
    let ghost unsorted = out@;
    proof {
        if options.compile & (opt::UTF | opt::UCP) == 0 && c < 0x80 && tables.block() is None {
            assert(before.len() == 0);
            let o = options.compile;
            assert(o & 0x000a_0000u32 == 0 ==> o & 0x0008_0000u32 == 0) by (bit_vector);
            assert(max >= 0xff);
            if crate::subset::letter(c) {
                assert(unsorted =~= ascii_others(c));
            } else {
                assert(unsorted =~= ascii_others(c));
            }
        }
    }
    proof {
        assert(unsorted.len() <= 4);
        crate::sort::lemma_sort_bound_mono(unsorted.len() as int, 4);
        lemma_sort_bound_four();
        st.n = st.n + 1;
    }
    sort_dedup(&mut out, Tracked(st));
    proof {
        if options.compile & (opt::UTF | opt::UCP) == 0 && c < 0x80 && tables.block() is None {
            lemma_increasing_same(out@, ascii_others(c));
        }
    }
    Ok(out)
}

/// Whether a caseless `c` reaches upstream's matcher through `lcc` when it
/// is not repeated and through `fcc` when it is: under a caller's tables,
/// outside UTF and UCP, for a character from 128 to 255. The ASCII
/// characters keep `fcc` throughout (see the module documentation).
// Comparisons, not `Range::contains`, which has no specification.
#[allow(clippy::manual_range_contains)]
pub(crate) fn locale_char(c: u32, options: OptionBits, tables: Tables<'_>) -> (r: bool)
    ensures
        r ==> 0x80 <= c < 0x100 && tables.block() is Some && options.compile & (opt::UTF | opt::UCP) == 0,
{
    !unicode(options) && !tables.is_default() && 0x80 <= c && c < 0x100
}

/// The characters other than `c` that upstream's matcher takes for a
/// caseless `c` it is not repeating (`OP_CHARI` outside UTF and UCP): those
/// below 256 whose `lcc` is `c`'s, sorted. PW6 (#1168): a round per entry
/// of the 256-entry `lcc` table, counted on `st`.
pub(crate) fn lcc_others(c: u32, tables: Tables<'_>, offset: usize, Tracked(st): Tracked<&mut Steps>) -> (r: Result<
    Vec<u32>,
    ParseError,
>)
    ensures
        r matches Ok(v) ==> increasing(v@),
        r matches Err(e) ==> e == super::class::heap_error(offset),
        final(st).n <= old(st).n + 256,
{
    let mut out: Vec<u32> = Vec::new();
    let want = tables.lcc(c);
    let mut s: u32 = 0;
    while s < 256
        invariant
            s <= 256,
            increasing(out@),
            forall|i: int| 0 <= i < out@.len() ==> #[trigger] out@[i] < s,
            st.n <= old(st).n + s,
        decreases 256 - s,
    {
        proof {
            st.n = st.n + 1;
        }
        if s != c && tables.lcc(s) == want {
            if crate::room::reserve_one(&mut out).is_err() {
                return Err(heap(offset));
            }
            let ghost before = out@;
            crate::room::push_within(&mut out, s);
            proof {
                assert forall|i: int, j: int| 0 <= i < j < out@.len() implies (#[trigger] out@[i]) < (#[trigger] out@[j]) by {
                    if j < before.len() {
                        assert(before[i] < before[j]);
                    } else {
                        assert(before[i] < s);
                    }
                }
            }
        }
        s += 1;
    }
    Ok(out)
}

/// Whether a positive class of exactly `c` then `d`, under these options
/// and tables, lowers to a caseless `c` and not to a class: upstream
/// compiles a class of a character with no caseless set and its `fcc` as
/// `OP_CHARI` (`compile_branch()`), which matches `c`'s `lcc` partners
/// ([`lcc_others`]). Only a [`locale_char`] whose `lcc` partners are not
/// just `d` lowers that way; for every other class the two agree. PW6
/// (#1168): the call into [`lcc_others`], a step, and its rounds, counted
/// on `st`.
pub(crate) fn locale_pair(
    c: u32,
    d: u32,
    options: OptionBits,
    tables: Tables<'_>,
    offset: usize,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<bool, ParseError>)
    ensures
        !(r matches Ok(false)) ==> 0x80 <= c < 0x100 && tables.block() is Some && options.compile & (opt::UTF | opt::UCP) == 0,
        r matches Err(e) ==> e == super::class::heap_error(offset),
        final(st).n <= old(st).n + 257,
{
    if !locale_char(c, options, tables) || caseless_set(c).is_some() {
        return Ok(false);
    }
    match fcc(tables, c) {
        Some(o) if o == d => {},
        _ => return Ok(false),
    }
    proof {
        st.n = st.n + 1;
    }
    let others = lcc_others(c, tables, offset, Tracked(st))?;
    Ok(!(others.len() == 1 && others[0] == d))
}

/// The sorted list of characters that have a caseless partner in some mode
/// ([`cased_chars`], a walk of the case table's blocks that have case
/// data), built on first use. Folding a long range walks this list instead
/// of every character in the range.
#[derive(Debug, Default)]
pub(crate) struct CasedChars(Option<Vec<u32>>);

/// Strictly increasing code points.
pub(crate) open spec fn increasing(s: Seq<u32>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> (#[trigger] s[i]) < (#[trigger] s[j])
}

/// [`cased_chars`] collected into a vector, one `try_reserve` per
/// character; `ERROR_HEAP_FAILED` at `offset` if one fails. Each comes
/// past the one before (cg-pcre2-unicode's `CasedChars::next_char`).
#[inline(always)]
fn collect_cased(offset: usize, Tracked(st): Tracked<&mut Steps>) -> (r: Result<Vec<u32>, ParseError>)
    ensures
        r matches Ok(v) ==> increasing(v@) && below(v@),
        r matches Err(e) ==> e == super::class::heap_error(offset),
        final(st).n <= old(st).n + 0x11_0000,
{
    let mut list: Vec<u32> = Vec::new();
    // (A `for c in cased_chars()` loop.)
    let mut walk = cased_chars();
    proof {
        walk.lemma_at_bounded();
    }
    while let Some(c) = walk.next_char()
        invariant_except_break
            walk.wf(),
            list@.len() > 0 ==> list@.last() < walk.at(),
            st.n <= old(st).n + walk.at(),
            forall|i: int| 0 <= i < list@.len() ==> (#[trigger] list@[i]) < walk.at(),
        invariant
            increasing(list@),
            below(list@),
            st.n <= old(st).n + 0x11_0000,
        decreases 0x11_0000 - walk.at(),
    {
        // A step per cased character: each comes past the one before.
        proof {
            walk.lemma_at_bounded();
            st.n = st.n + 1;
        }
        if crate::room::reserve_one(&mut list).is_err() {
            return Err(heap(offset));
        }
        crate::room::push_within(&mut list, c);
    }
    Ok(list)
}

/// Code points (below `0x11_0000`).
pub(crate) open spec fn below(s: Seq<u32>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]) < 0x11_0000
}

/// The `i`th of an increasing list is at least `i`.
proof fn lemma_increasing_at(s: Seq<u32>, i: int)
    requires
        increasing(s),
        0 <= i < s.len(),
    ensures
        s[i] >= i,
    decreases i,
{
    if i > 0 {
        lemma_increasing_at(s, i - 1);
        assert(s[i - 1] < s[i]);
    }
}

/// An increasing list of code points has at most `0x11_0000` of them.
pub(crate) proof fn lemma_cased_len(s: Seq<u32>)
    requires
        increasing(s),
        below(s),
    ensures
        s.len() <= 0x11_0000,
{
    if s.len() > 0 {
        lemma_increasing_at(s, s.len() - 1);
    }
}

impl CasedChars {
    /// The list, when built, is strictly increasing code points.
    pub(crate) closed spec fn wf(&self) -> bool {
        self.0 matches Some(v) ==> increasing(v@) && below(v@)
    }

    /// Nothing built yet.
    pub(crate) fn new() -> (c: CasedChars)
        ensures
            c.wf(),
    {
        CasedChars(None)
    }

    /// The list, collected on first use. PW6 (#1168): a collection's
    /// rounds, one per cased character, are counted on `st`.
    fn get(&mut self, offset: usize, Tracked(st): Tracked<&mut Steps>) -> (r: Result<&[u32], ParseError>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r matches Ok(s) ==> increasing(s@) && s@.len() <= 0x11_0000,
            r matches Err(e) ==> e == super::class::heap_error(offset),
            final(st).n <= old(st).n + 0x11_0000,
    {
        if self.0.is_none() {
            let list = collect_cased(offset, Tracked(st))?;
            self.0 = Some(list);
        }
        let r: &[u32] = match &self.0 {
            Some(list) => list.as_slice(),
            None => &[],
        };
        proof {
            lemma_cased_len(r@);
        }
        Ok(r)
    }
}


/// The number of leading elements of `list` (increasing) below `lo`:
/// `partition_point(|&c| c < lo)`, which is `binary_search_by` step for
/// step.
/// PW6 (#1168): a step per round, fewer than its length, as each round
/// takes at least one element off.
fn count_below(list: &[u32], lo: u32, Tracked(st): Tracked<&mut Steps>) -> (r: usize)
    ensures
        final(st).n <= old(st).n + list@.len(),
        r <= list@.len(),
        increasing(list@) ==> forall|i: int| 0 <= i < list@.len() ==> (i < r <==> #[trigger] list@[i] < lo),
{
    let mut size = list.len();
    if size == 0 {
        return 0;
    }
    let mut base: usize = 0;
    while size > 1
        invariant
            0 < size,
            base + size <= list@.len(),
            list@.len() <= usize::MAX,
            increasing(list@) ==> forall|i: int| 0 <= i < base ==> #[trigger] list@[i] < lo,
            increasing(list@) ==> forall|i: int| base + size <= i < list@.len() ==> #[trigger] list@[i] >= lo,
            st.n + size <= old(st).n + list@.len(),
        decreases size,
    {
        proof {
            st.n = st.n + 1;
        }
        let half = size / 2;
        let mid = base + half;
        let Some(&m) = list.get(mid) else {
            return 0;
        };
        // Greater: not below `lo`.
        proof {
            if increasing(list@) {
                if m < lo {
                    assert forall|i: int| 0 <= i < mid implies #[trigger] list@[i] < lo by {
                        if i >= base {
                            assert(list@[i] < list@[mid as int]);
                        }
                    }
                } else {
                    assert forall|i: int| base + size - half <= i < list@.len() implies #[trigger] list@[i] >= lo by {
                        if i > mid {
                            assert(list@[mid as int] < list@[i]);
                        }
                    }
                }
            }
        }
        base = if m >= lo { base } else { mid };
        size -= half;
    }
    let Some(&b) = list.get(base) else {
        return 0;
    };
    base + if b < lo { 1 } else { 0 }
}

/// Adds the caseless partners of every character in `ranges` (sorted,
/// disjoint, within the mode's largest character), in this mode's class
/// rules (module documentation). The result is not normalized.
///
/// The work is bounded by the number of characters that have a case, not
/// by the size of the ranges: a range of 512 characters or more walks the
/// list of cased characters, and the `fcc` rules only look below 256.
pub(crate) fn fold_ranges(
    ranges: &mut Vec<(u32, u32)>,
    options: OptionBits,
    tables: Tables<'_>,
    width: Width,
    cased: &mut CasedChars,
    offset: usize,
    Tracked(st): Tracked<&mut Steps>,
) -> (r: Result<(), ParseError>)
    requires
        old(cased).wf(),
    ensures
        final(cased).wf(),
        r matches Err(e) ==> e == super::class::heap_error(offset),
        r is Ok ==> final(ranges)@.len() <= old(ranges)@.len() * (1 + fold_extra()),
        final(st).n <= old(st).n + old(ranges)@.len() * fold_per(),
{
    let ghost n0 = ranges@.len();
    let ghost s0 = st.n;
    let ucp = options.compile & opt::UCP != 0;
    // utf_caseless_extend() for every character, or add_to_class()'s rules
    // below 256.
    let unicode_class = options.compile & opt::UTF != 0 || (ucp && width != Width::W8);
    let max = max_char(options, width);
    // The partners found, and whether one could not be stored.
    let mut extra: (Vec<u32>, bool) = (Vec::new(), false);
    let add = |extra: &mut (Vec<u32>, bool), o: u32|
        ensures
            final(extra).0@.len() <= old(extra).0@.len() + 1,
    {
        if o <= max && !extra.1 {
            if crate::room::reserve_one(&mut extra.0).is_ok() {
                crate::room::push_within(&mut extra.0, o);
            } else {
                extra.1 = true;
            }
        }
    };
    let ghost cnt = |s: (Vec<u32>, bool)| s.0@.len();
    let mut k: usize = 0;
    while k < ranges.len()
        invariant
            cased.wf(),
            forall|s: &mut (Vec<u32>, bool), x: u32| add.requires((s, x)),
            forall|s: &mut (Vec<u32>, bool), x: u32| add.ensures((s, x), ()) ==> cnt(*final(s)) <= cnt(*s) + 1,
            cnt == (|s: (Vec<u32>, bool)| s.0@.len()),
            ranges@.len() == n0,
            k <= n0,
            st.n <= s0 + k * 0x77_0001,
            extra.0@.len() <= k * 0x44_0000,
            s0 == old(st).n,
            n0 == old(ranges)@.len(),
        decreases ranges@.len() - k,
    {
        let (lo, hi) = ranges[k];
        k += 1;
        let ghost sr = st.n;
        let ghost er = extra.0@.len();
        proof {
            st.n = st.n + 1;
            // This range's share, within the bound.
            assert((k - 1) * 0x77_0001 + 0x77_0001 == k * 0x77_0001) by (nonlinear_arith);
            assert(k * 0x77_0001 <= n0 * fold_per()) by (nonlinear_arith)
                requires
                    k <= n0,
            ;
        }
        if lo > hi || lo > max {
            continue;
        }
        let hi = if hi < max { hi } else { max };
        if unicode_class {
            if hi - lo < SHORT_RANGE {
                let mut c = lo;
                loop
                    invariant_except_break
                        st.n <= sr + 1 + (c - lo) * 5,
                        extra.0@.len() <= er + (c - lo) * 4,
                    invariant
                        lo <= c <= hi,
                        hi - lo < 512,
                        forall|s: &mut (Vec<u32>, bool), x: u32| add.requires((s, x)),
                        forall|s: &mut (Vec<u32>, bool), x: u32| add.ensures((s, x), ()) ==> cnt(*final(s)) <= cnt(*s) + 1,
                        cnt == (|s: (Vec<u32>, bool)| s.0@.len()),
                    ensures
                        st.n <= sr + 1 + 512 * 5,
                        extra.0@.len() <= er + 512 * 4,
                    decreases hi - c,
                {
                    proof {
                        st.n = st.n + 1;
                    }
                    for_each_partner_counted(c, options, None, &mut extra, add, Ghost(cnt), Tracked(st));
                    if c >= hi {
                        break;
                    }
                    c += 1;
                }
            } else {
                let list = cased.get(offset, Tracked(st))?;
                let start = count_below(list, lo, Tracked(st));
                let ghost sl = st.n;
                let mut i = start;
                while i < list.len()
                    invariant
                        forall|s: &mut (Vec<u32>, bool), x: u32| add.requires((s, x)),
                        forall|s: &mut (Vec<u32>, bool), x: u32| add.ensures((s, x), ()) ==> cnt(*final(s)) <= cnt(*s) + 1,
                        cnt == (|s: (Vec<u32>, bool)| s.0@.len()),
                        start <= i <= list@.len(),
                        list@.len() <= 0x11_0000,
                        st.n <= sl + (i - start) * 5,
                        extra.0@.len() <= er + (i - start) * 4,
                        sl <= sr + 1 + 2 * 0x11_0000,
                    decreases list@.len() - i,
                {
                    let c = list[i];
                    if c > hi {
                        break;
                    }
                    proof {
                        st.n = st.n + 1;
                    }
                    for_each_partner_counted(c, options, None, &mut extra, add, Ghost(cnt), Tracked(st));
                    i += 1;
                }
            }
        } else {
            // add_to_class() folds the part below 256; from 256 there is
            // no other case. At most 256 characters.
            if lo > 0xff {
                continue;
            }
            let top = if hi < 0xff { hi } else { 0xff };
            let mut c = lo;
            loop
                invariant_except_break
                    st.n <= sr + 1 + (c - lo),
                    extra.0@.len() <= er + (c - lo),
                invariant
                    lo <= c <= top,
                    top <= 0xff,
                    forall|s: &mut (Vec<u32>, bool), x: u32| add.requires((s, x)),
                    forall|s: &mut (Vec<u32>, bool), x: u32| add.ensures((s, x), ()) ==> cnt(*final(s)) <= cnt(*s) + 1,
                    cnt == (|s: (Vec<u32>, bool)| s.0@.len()),
                ensures
                    st.n <= sr + 1 + 256,
                    extra.0@.len() <= er + 256,
                decreases top - c,
            {
                proof {
                    st.n = st.n + 1;
                }
                let other = if c < 128 {
                    if ucp && turkish(options) && is_turkish_i(c) {
                        None
                    } else {
                        fcc(tables, c)
                    }
                } else if ucp {
                    other_case(c)
                } else {
                    fcc(tables, c)
                };
                if let Some(o) = other {
                    add(&mut extra, o);
                }
                if c >= top {
                    break;
                }
                c += 1;
            }
        }
    }
    let ghost s1 = st.n;
    let (extra, failed) = extra;
    if failed {
        return Err(heap(offset));
    }
    if crate::room::try_reserve(ranges, extra.len()).is_err() {
        return Err(heap(offset));
    }
    let ghost start = ranges@.len();
    let mut k: usize = 0;
    while k < extra.len()
        invariant
            k <= extra@.len(),
            ranges@.len() == start + k,
            crate::room::spec_capacity(ranges) >= start + extra@.len(),
            cased.wf(),
            st.n <= s1 + k,
        decreases extra@.len() - k,
    {
        proof {
            st.n = st.n + 1;
        }
        let c = extra[k];
        crate::room::push_within(ranges, (c, c));
        k += 1;
    }
    proof {
        assert(n0 * 0x77_0001 + n0 * 0x44_0000 == n0 * fold_per()) by (nonlinear_arith)
            requires
                fold_per() == 0xbb_0001,
        ;
        assert(n0 + n0 * 0x44_0000 == n0 * (1 + fold_extra())) by (nonlinear_arith)
            requires
                fold_extra() == 0x44_0000,
        ;
    }
    Ok(())
}

/// PW6 (#1168): the most partners [`fold_ranges`] adds per range: four
/// per cased character (a caseless set has at most four members), and at
/// most `0x11_0000` cased characters.
#[verifier::inline]
pub(crate) open spec fn fold_extra() -> nat {
    0x44_0000
}

/// PW6 (#1168): the most steps [`fold_ranges`] takes per range: a round,
/// its walk of the cased characters (their collection on first use,
/// [`count_below`]'s search and a round and a partner search of at most
/// four rounds each), and a round per partner it adds.
#[verifier::inline]
pub(crate) open spec fn fold_per() -> nat {
    0xbb_0001
}

/// [`fold_ranges`], its steps not kept, as the tests call it.
#[cfg(test)]
fn fold_ranges_plain(
    ranges: &mut Vec<(u32, u32)>,
    options: OptionBits,
    tables: Tables<'_>,
    width: Width,
    cased: &mut CasedChars,
    offset: usize,
) -> (r: Result<(), ParseError>)
    requires
        old(cased).wf(),
{
    let tracked mut st = Steps { n: 0 };
    fold_ranges(ranges, options, tables, width, cased, offset, Tracked(&mut st))
}

/// [`CasedChars::get`], its steps not kept, as the tests call it.
#[cfg(test)]
fn cased_plain(cased: &mut CasedChars, offset: usize) -> (r: Result<Vec<u32>, ParseError>)
    requires
        old(cased).wf(),
{
    let tracked mut st = Steps { n: 0 };
    let list = cased.get(offset, Tracked(&mut st))?;
    Ok(list.to_vec())
}

} // verus!

/// [`for_each_partner`] with a closure, as the tests call it.
#[cfg(test)]
fn unicode_partners(
    c: u32,
    options: OptionBits,
    ascii_tables: Option<Tables<'_>>,
    mut f: impl FnMut(u32),
) {
    for_each_partner(c, options, ascii_tables, &mut f, |f, o| f(o));
}

#[cfg(test)]
mod tests {
    use super::*;

    fn opts(compile: u32, extra: u32) -> OptionBits {
        OptionBits { compile, extra }
    }

    #[test]
    fn cased_list_is_complete_and_sorted() {
        let mut cased = CasedChars::default();
        let list = cased_plain(&mut cased, 0).unwrap();
        assert!(list.windows(2).all(|w| w[0] < w[1]));
        // Every partner of a listed character is listed too.
        for &c in &list {
            unicode_partners(c, opts(opt::UTF, 0), None, |o| {
                assert!(list.binary_search(&o).is_ok(), "{c:x} -> {o:x}");
            });
        }
        assert!(list.contains(&0x212a) && list.contains(&0x130));
        // The block walk finds what a test of every code point finds.
        let brute: Vec<u32> = (0..=0x10_ffff)
            .filter(|&c| other_case(c).is_some() || caseless_set(c).is_some() || is_turkish_i(c))
            .collect();
        assert_eq!(list, brute);
    }

    #[test]
    fn long_and_short_ranges_agree() {
        let o = opts(opt::UTF | opt::CASELESS, 0);
        let mut cased = CasedChars::default();
        for &(lo, hi) in &[(0x0u32, 0x3ff), (0x1e00, 0x2200), (0x10400, 0x10fff)] {
            let mut long = alloc::vec![(lo, hi)];
            fold_ranges_plain(&mut long, o, Tables::default(), Width::W8, &mut cased, 0).unwrap();
            let mut short = Vec::new();
            let mut c = lo;
            while c <= hi {
                let end = (c + SHORT_RANGE - 2).min(hi);
                short.push((c, end));
                c = end + 1;
            }
            fold_ranges_plain(&mut short, o, Tables::default(), Width::W8, &mut cased, 0).unwrap();
            let norm = |v: Vec<(u32, u32)>| super::super::ClassSet::from_ranges(v).ranges;
            assert_eq!(norm(long), norm(short), "{lo:x}-{hi:x}");
        }
    }
}
