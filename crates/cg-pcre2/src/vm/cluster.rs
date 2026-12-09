//! GB1: a greedy `\X` repeat gives a cluster back at the boundary its
//! forward walk found (verus/theorems/GB1.md).
//!
//! `unicode::ext_grapheme` walks forward from a start over the characters
//! that join it ([`walk_next`], [`walk_last`], [`cluster_end`]); the
//! boundaries of a run from `fl` are the ends of the clusters taken one
//! after another from `fl` ([`is_bnd`]). `unicode::cluster_back` walks back
//! from such a boundary, testing each character boundary on the two
//! characters around it, and returns [`prev_bnd`]: the boundary before it.
//!
//! The link from the backward test to the forward walk, proved here: in a
//! cluster, every character boundary the walk passed joins its two
//! characters under the backward test ([`lemma_interior`]), and every
//! boundary it stopped at breaks ([`lemma_at_boundary`]). The forward walk
//! carries a left property, which is not the left character's only after
//! Extended_Pictographic Extend* (`GB_TABLE`'s Extend and
//! Extended_Pictographic rows are equal, [`gb_row`]), and whether a ZWJ
//! followed Extended_Pictographic Extend*, which the backward test reads
//! back ([`epx`]); [`walk_ok`] is that agreement, kept by every step.
//!
//! The backward walk reads with `char_before`, the forward one with
//! `char_at`: they read the same characters in a window that is valid UTF
//! from its floor (or not UTF), from a run floor that is not inside a
//! character ([`lemma_read_back`]). A window valid only up to the run's
//! end (`PCRE2_MATCH_INVALID_UTF`) gives back the same, from the window
//! cut there (`xrep::lemma_xback_bnd_ok`, #2293). In an unchecked invalid
//! subject, invalid inside the run, they can differ, and `\C` can leave a
//! run's floor inside a character; there the give-back is tested, not
//! proved.

#[cfg(verus_keep_ghost)]
use super::spec::{back_char_spec, char_at_spec, char_before_spec, lemma_char_len};
#[cfg(verus_keep_ghost)]
use super::stack::RiRun;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::units::{CodeUnit, bad_from, first_bad, lemma_valid_char_at};
use cg_pcre2_unicode::props::GraphemeBreak;
#[cfg(verus_keep_ghost)]
use cg_pcre2_unicode::props::spec_props;
use vstd::prelude::*;

verus! {

/// The grapheme break property `unicode::grapheme_break` gives `c`.
pub(crate) open spec fn gb_of(c: u32) -> GraphemeBreak {
    spec_props(c).grapheme_break
}

/// The bit for `g` in a `GB_TABLE` row (`unicode::gb`).
pub(crate) open spec fn gb_bit(g: GraphemeBreak) -> u32 {
    1u32 << (g as u32)
}

/// `GB_ESZ`: Extend, SpacingMark and ZWJ.
pub(crate) open spec fn gb_esz() -> u32 {
    gb_bit(GraphemeBreak::Extend) | gb_bit(GraphemeBreak::SpacingMark) | gb_bit(GraphemeBreak::Zwj)
}

/// `GB_HANGUL_L`: what a Hangul L joins.
pub(crate) open spec fn gb_hangul_l() -> u32 {
    gb_bit(GraphemeBreak::L) | gb_bit(GraphemeBreak::V) | gb_bit(GraphemeBreak::Lv) | gb_bit(GraphemeBreak::Lvt)
}

/// `GB_PREPEND`: what a Prepend joins.
pub(crate) open spec fn gb_prepend() -> u32 {
    gb_esz() | gb_bit(GraphemeBreak::Prepend) | gb_bit(GraphemeBreak::L) | gb_bit(GraphemeBreak::V) | gb_bit(
        GraphemeBreak::T,
    ) | gb_bit(GraphemeBreak::Lv) | gb_bit(GraphemeBreak::Lvt) | gb_bit(GraphemeBreak::Other) | gb_bit(
        GraphemeBreak::RegionalIndicator,
    )
}

/// `GB_TABLE`'s row for a left property `l`: upstream's `ucp_gbtable`.
pub(crate) open spec fn gb_row(l: GraphemeBreak) -> u32 {
    match l {
        GraphemeBreak::Cr => gb_bit(GraphemeBreak::Lf),
        GraphemeBreak::Lf => 0,
        GraphemeBreak::Control => 0,
        GraphemeBreak::Extend => gb_esz(),
        GraphemeBreak::Prepend => gb_prepend(),
        GraphemeBreak::SpacingMark => gb_esz(),
        GraphemeBreak::L => gb_esz() | gb_hangul_l(),
        GraphemeBreak::V => gb_esz() | gb_bit(GraphemeBreak::V) | gb_bit(GraphemeBreak::T),
        GraphemeBreak::T => gb_esz() | gb_bit(GraphemeBreak::T),
        GraphemeBreak::Lv => gb_esz() | gb_bit(GraphemeBreak::V) | gb_bit(GraphemeBreak::T),
        GraphemeBreak::Lvt => gb_esz() | gb_bit(GraphemeBreak::T),
        GraphemeBreak::RegionalIndicator => gb_bit(GraphemeBreak::RegionalIndicator),
        GraphemeBreak::Other => gb_esz(),
        GraphemeBreak::Zwj => gb_esz() | gb_bit(GraphemeBreak::ExtendedPictographic),
        GraphemeBreak::ExtendedPictographic => gb_esz(),
    }
}

/// `GB_TABLE` row `i`, by index.
pub(crate) open spec fn gb_row_at(i: int) -> u32 {
    if i == 0 {
        gb_row(GraphemeBreak::Cr)
    } else if i == 1 {
        gb_row(GraphemeBreak::Lf)
    } else if i == 2 {
        gb_row(GraphemeBreak::Control)
    } else if i == 3 {
        gb_row(GraphemeBreak::Extend)
    } else if i == 4 {
        gb_row(GraphemeBreak::Prepend)
    } else if i == 5 {
        gb_row(GraphemeBreak::SpacingMark)
    } else if i == 6 {
        gb_row(GraphemeBreak::L)
    } else if i == 7 {
        gb_row(GraphemeBreak::V)
    } else if i == 8 {
        gb_row(GraphemeBreak::T)
    } else if i == 9 {
        gb_row(GraphemeBreak::Lv)
    } else if i == 10 {
        gb_row(GraphemeBreak::Lvt)
    } else if i == 11 {
        gb_row(GraphemeBreak::RegionalIndicator)
    } else if i == 12 {
        gb_row(GraphemeBreak::Other)
    } else if i == 13 {
        gb_row(GraphemeBreak::Zwj)
    } else {
        gb_row(GraphemeBreak::ExtendedPictographic)
    }
}

/// `unicode::joins`: no grapheme break between a left character of
/// property `l` and a right one of property `r`.
pub(crate) open spec fn joins_spec(l: GraphemeBreak, r: GraphemeBreak) -> bool {
    gb_row(l) & gb_bit(r) != 0
}

/// The table facts the proof uses: Extend and ZWJ join after Extend and
/// after Extended_Pictographic, two Regional_Indicators join, and the
/// Extend and Extended_Pictographic rows are one.
pub(crate) proof fn lemma_joins_facts()
    ensures
        joins_spec(GraphemeBreak::Extend, GraphemeBreak::Extend),
        joins_spec(GraphemeBreak::Extend, GraphemeBreak::Zwj),
        joins_spec(GraphemeBreak::ExtendedPictographic, GraphemeBreak::Extend),
        joins_spec(GraphemeBreak::ExtendedPictographic, GraphemeBreak::Zwj),
        joins_spec(GraphemeBreak::RegionalIndicator, GraphemeBreak::RegionalIndicator),
        forall|r: GraphemeBreak|
            #![trigger joins_spec(GraphemeBreak::ExtendedPictographic, r)]
            joins_spec(GraphemeBreak::ExtendedPictographic, r) == joins_spec(GraphemeBreak::Extend, r),
{
    assert(GraphemeBreak::Extend as u32 == 3);
    assert(GraphemeBreak::SpacingMark as u32 == 5);
    assert(GraphemeBreak::Zwj as u32 == 13);
    assert(GraphemeBreak::RegionalIndicator as u32 == 11);
    assert(((1u32 << 3u32) | (1u32 << 5u32) | (1u32 << 13u32)) & (1u32 << 3u32) != 0) by (bit_vector);
    assert(((1u32 << 3u32) | (1u32 << 5u32) | (1u32 << 13u32)) & (1u32 << 13u32) != 0) by (bit_vector);
    assert((1u32 << 11u32) & (1u32 << 11u32) != 0) by (bit_vector);
}

/// The number of consecutive Regional_Indicators that end at `p`, read
/// back with `char_before` to the window's floor `wf`
/// (`unicode::regional_indicators_before`'s count).
pub(crate) open spec fn ri_before<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, p: int) -> nat
    decreases p - wf,
{
    match char_before_spec(s, wf, utf, p) {
        Some((c, n)) => if 1 <= n <= p - wf && gb_of(c) == GraphemeBreak::RegionalIndicator {
            1 + ri_before(s, wf, utf, p - n)
        } else {
            0
        },
        None => 0,
    }
}

/// The characters that end at `y` are Extended_Pictographic Extend*, the
/// Extended_Pictographic at or above `fl` (`unicode::ep_extends_before`).
pub(crate) open spec fn epx<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, y: int, fl: int) -> bool
    decreases y - fl,
{
    if y <= fl {
        false
    } else {
        match char_before_spec(s, wf, utf, y) {
            Some((c, n)) => if n < 1 || n > y - fl {
                false
            } else if gb_of(c) == GraphemeBreak::ExtendedPictographic {
                true
            } else if gb_of(c) != GraphemeBreak::Extend {
                false
            } else {
                epx(s, wf, utf, y - n, fl)
            },
            None => false,
        }
    }
}

/// [`epx`] one step back from `y`.
pub(crate) proof fn lemma_epx_unfold<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, y: int, fl: int)
    ensures
        epx(s, wf, utf, y, fl) == if y <= fl {
            false
        } else {
            match char_before_spec(s, wf, utf, y) {
                Some((c, n)) => if n < 1 || n > y - fl {
                    false
                } else if gb_of(c) == GraphemeBreak::ExtendedPictographic {
                    true
                } else if gb_of(c) != GraphemeBreak::Extend {
                    false
                } else {
                    epx(s, wf, utf, y - n, fl)
                },
                None => false,
            }
        },
{
}

/// [`ri_before`] one step back from `p`.
pub(crate) proof fn lemma_ri_unfold<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, p: int)
    ensures
        ri_before(s, wf, utf, p) == match char_before_spec(s, wf, utf, p) {
            Some((c, n)) => if 1 <= n <= p - wf && gb_of(c) == GraphemeBreak::RegionalIndicator {
                1 + ri_before(s, wf, utf, p - n)
            } else {
                0
            },
            None => 0,
        },
{
}

/// A Regional_Indicator run an earlier count read (`MatchState::ri_run`)
/// answers as [`ri_before`] counts in the window `whole` cut at its
/// length, from its floor: none end at its start, and `k` end `k` widths
/// on, up to its end.
pub(crate) open spec fn ri_run_ok<U: CodeUnit>(whole: Seq<U>, utf: bool, r: RiRun) -> bool {
    let s = whole.subrange(0, r.len as int);
    &&& r.len <= whole.len()
    &&& r.start <= r.end <= r.len
    &&& ri_before(s, r.floor as int, utf, r.start as int) == 0
    &&& (r.width == 0 ==> r.start == r.end)
    &&& (r.width > 0 ==> forall|k: int|
        0 < k && r.start + k * r.width <= r.end ==> #[trigger] ri_before(s, r.floor as int, utf, r.start + k * r.width)
            == k)
}

/// Where `ext_grapheme`'s forward walk stands: the last character taken
/// starts at `left`, the cluster so far ends at `end`, `lgb` is the
/// carried left property and `wez` its `was_ep_zwj`.
#[allow(dead_code)]
pub(crate) ghost struct Walk {
    pub(crate) left: int,
    pub(crate) end: int,
    pub(crate) lgb: GraphemeBreak,
    pub(crate) wez: bool,
}

/// The forward walk breaks before a character of property `rgb`, the
/// last one taken starting at `left`: the pair does not join, or a ZWJ
/// meets Extended_Pictographic without one before it, or two
/// Regional_Indicators meet after an odd number of them.
pub(crate) open spec fn breaks<U: CodeUnit>(
    s: Seq<U>,
    wf: int,
    utf: bool,
    left: int,
    lgb: GraphemeBreak,
    rgb: GraphemeBreak,
    wez: bool,
) -> bool {
    ||| !joins_spec(lgb, rgb)
    ||| (lgb == GraphemeBreak::Zwj && rgb == GraphemeBreak::ExtendedPictographic && !wez)
    ||| (lgb == GraphemeBreak::RegionalIndicator && rgb == GraphemeBreak::RegionalIndicator && ri_before(
        s,
        wf,
        utf,
        left,
    ) % 2 != 0)
}

/// The left property the walk carries after taking `rgb`: Extend after
/// Extended_Pictographic keeps it.
pub(crate) open spec fn carry(lgb: GraphemeBreak, rgb: GraphemeBreak) -> GraphemeBreak {
    if rgb != GraphemeBreak::Extend || lgb != GraphemeBreak::ExtendedPictographic {
        rgb
    } else {
        lgb
    }
}

/// The walk's next state from `w`: the character at `w.end` taken, or
/// nothing where it breaks or there is none.
pub(crate) open spec fn walk_next<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, w: Walk) -> Option<Walk> {
    match char_at_spec(s, utf, w.end) {
        Some((c, n)) => if 1 <= n && w.end + n <= s.len() && !breaks(s, wf, utf, w.left, w.lgb, gb_of(c), w.wez) {
            Some(
                Walk {
                    left: w.end,
                    end: w.end + n,
                    lgb: carry(w.lgb, gb_of(c)),
                    wez: w.lgb == GraphemeBreak::ExtendedPictographic && gb_of(c) == GraphemeBreak::Zwj,
                },
            )
        } else {
            None
        },
        None => None,
    }
}

/// The walk's state once it stops, from `w`.
pub(crate) open spec fn walk_last<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, w: Walk) -> Walk
    decreases s.len() - w.end,
{
    match walk_next(s, wf, utf, w) {
        Some(v) => if w.end < v.end <= s.len() {
            walk_last(s, wf, utf, v)
        } else {
            w
        },
        None => w,
    }
}

/// The walk's state from `w` where the cluster so far ends at `x`, if it
/// gets there.
pub(crate) open spec fn walk_to<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, w: Walk, x: int) -> Option<Walk>
    decreases s.len() - w.end,
{
    if w.end == x {
        Some(w)
    } else if w.end > x {
        None
    } else {
        match walk_next(s, wf, utf, w) {
            Some(v) => if w.end < v.end <= s.len() {
                walk_to(s, wf, utf, v, x)
            } else {
                None
            },
            None => None,
        }
    }
}

/// The walk's first state from `x`: the character there taken.
pub(crate) open spec fn walk_start<U: CodeUnit>(s: Seq<U>, utf: bool, x: int) -> Option<Walk> {
    match char_at_spec(s, utf, x) {
        Some((c, n)) => if 1 <= n && x + n <= s.len() {
            Some(Walk { left: x, end: x + n, lgb: gb_of(c), wez: false })
        } else {
            None
        },
        None => None,
    }
}

/// Where the cluster `ext_grapheme` matches at `x` ends; nothing where it
/// fails.
pub(crate) open spec fn cluster_end<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, x: int) -> Option<int> {
    match walk_start(s, utf, x) {
        Some(w) => Some(walk_last(s, wf, utf, w).end),
        None => None,
    }
}

/// `x` is a boundary of the clusters taken one after another from `from`.
pub(crate) open spec fn is_bnd<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, from: int, x: int) -> bool
    decreases x - from,
{
    if x <= from {
        x == from
    } else {
        match cluster_end(s, wf, utf, from) {
            Some(e) => if from < e <= x {
                is_bnd(s, wf, utf, e, x)
            } else {
                false
            },
            None => false,
        }
    }
}

/// The boundary from `from` before `x`, for a boundary `x` above `from`:
/// where the last cluster before `x` starts.
pub(crate) open spec fn prev_bnd<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, from: int, x: int) -> int
    decreases x - from,
{
    if x <= from {
        from
    } else {
        match cluster_end(s, wf, utf, from) {
            Some(e) => if e >= x || e <= from {
                from
            } else {
                prev_bnd(s, wf, utf, e, x)
            },
            None => from,
        }
    }
}

/// The window from its floor `wf` is valid UTF, or the mode is not UTF.
pub(crate) open spec fn valid_from<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool) -> bool {
    !utf || (0 <= wf <= s.len() && first_bad(s.subrange(wf, s.len() as int)) == s.len() - wf)
}

/// `y` is not inside a character: the end, or a unit that continues none.
pub(crate) open spec fn next_ok<U: CodeUnit>(s: Seq<U>, utf: bool, y: int) -> bool {
    !utf || y >= s.len() || !s[y].spec_continuation()
}

/// What `cluster_back(m, pos, fl)` is proved for: a run floor `fl` at or
/// above the window's floor `wf` and not inside a character, a window
/// valid from `wf`, and `pos` a boundary of the clusters from `fl`.
pub(crate) open spec fn cluster_run<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, fl: int, pos: int) -> bool {
    &&& 0 <= wf <= fl < pos <= s.len()
    &&& valid_from(s, wf, utf)
    &&& next_ok(s, utf, fl)
    &&& is_bnd(s, wf, utf, fl, pos)
}

/// A walk state agrees with what reading back sees: the last character
/// taken, at `left`, reads back from `end`; the carried property is its
/// own but after Extended_Pictographic Extend*; that the carried property
/// is Extended_Pictographic, and `was_ep_zwj`, are what [`epx`] reads back.
pub(crate) open spec fn walk_ok<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, fl: int, w: Walk) -> bool {
    &&& 0 <= wf <= fl <= w.left < w.end <= s.len()
    &&& next_ok(s, utf, w.end)
    &&& match char_at_spec(s, utf, w.left) {
        Some((p, n)) => {
            &&& n == w.end - w.left
            &&& char_before_spec(s, wf, utf, w.end) == Some((p, n))
            &&& (w.lgb == gb_of(p) || (w.lgb == GraphemeBreak::ExtendedPictographic && gb_of(p)
                == GraphemeBreak::Extend))
            &&& w.wez == (gb_of(p) == GraphemeBreak::Zwj && epx(s, wf, utf, w.left, fl))
        },
        None => false,
    }
    &&& (w.lgb == GraphemeBreak::ExtendedPictographic) == epx(s, wf, utf, w.end, fl)
}

/// A cluster may start at `b` as far as [`walk_ok`] needs: `b` is not
/// inside a character, and where an Extend or a ZWJ starts there, what
/// ends there is not Extended_Pictographic Extend*.
pub(crate) open spec fn start_ok<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, fl: int, b: int) -> bool {
    &&& 0 <= wf <= fl <= b
    &&& next_ok(s, utf, b)
    &&& (char_at_spec(s, utf, b) matches Some((c, _)) && (gb_of(c) == GraphemeBreak::Extend || gb_of(c)
        == GraphemeBreak::Zwj) ==> !epx(s, wf, utf, b, fl))
}

// ---- Reading forward and back ----

/// In a valid stretch from walk position `i`, the unit after a character
/// that starts at a unit continuing none is the end or continues none.
proof fn lemma_walk_next<U: CodeUnit>(t: Seq<U>, i: int, j: int)
    requires
        0 <= i <= j < t.len(),
        bad_from(t, i) == t.len(),
        !t[j].spec_continuation(),
    ensures
        U::spec_char_at(t, j),
        U::spec_step(t, j) >= t.len() || !t[U::spec_step(t, j)].spec_continuation(),
    decreases t.len() - i,
{
    U::lemma_bad_from_unfold(t, i);
    U::lemma_char_shape(t, i);
    let st = U::spec_step(t, i);
    if j == i {
        if st < t.len() {
            U::lemma_bad_from_unfold(t, st);
            U::lemma_char_shape(t, st);
        }
    } else if j < st {
        assert(t[j].spec_continuation());
    } else {
        lemma_walk_next(t, st, j);
    }
}

/// What `char_at` reads at `y` reads back with `char_before` from its end,
/// in a window valid from `wf`, when `y` is not inside a character; and
/// its end is not inside one either.
pub(crate) proof fn lemma_read_back<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, y: int)
    requires
        0 <= wf <= y,
        valid_from(s, wf, utf),
        next_ok(s, utf, y),
        char_at_spec(s, utf, y) is Some,
    ensures
        char_at_spec(s, utf, y) matches Some((c, n)) && 1 <= n && y + n <= s.len() && char_before_spec(s, wf, utf, y + n)
            == Some((c, n)) && next_ok(s, utf, y + n),
{
    lemma_char_len(s, utf, y);
    reveal(char_at_spec);
    reveal(char_before_spec);
    let (c, n) = char_at_spec(s, utf, y)->0;
    if utf {
        let len = s.len() as int;
        let t = s.subrange(wf, len);
        let j = y - wf;
        assert(t[j] == s[y]);
        lemma_valid_char_at(s, wf, len, y);
        U::lemma_char_shape(s, y);
        let st = U::spec_step(s, y);
        assert(t.subrange(j, j + (st - y)) =~= s.subrange(y, st));
        U::lemma_char_local(s, y, t, j);
        U::lemma_char_ends(s, y);
        U::lemma_char_ends(t, j);
        lemma_walk_next(t, 0, j);
        if st < len {
            assert(t[st - wf] == s[st]);
        }
        if !s[y].spec_single() {
            U::lemma_char_some(s, y);
            assert(t[j + (st - y) - 1] == s[st - 1]);
            assert(s.subrange(wf, s.len() as int) == t);
        }
    }
}

// ---- One cluster ----

/// The walk's first state agrees with reading back, from a start that
/// [`start_ok`] allows.
pub(crate) proof fn lemma_start_ok<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, fl: int, b: int)
    requires
        valid_from(s, wf, utf),
        start_ok(s, wf, utf, fl, b),
        walk_start(s, utf, b) is Some,
    ensures
        walk_ok(s, wf, utf, fl, walk_start(s, utf, b)->0),
{
    lemma_read_back(s, wf, utf, b);
    let w = walk_start(s, utf, b)->0;
    let (c, n) = char_at_spec(s, utf, b)->0;
    assert(epx(s, wf, utf, w.end, fl) == if gb_of(c) == GraphemeBreak::ExtendedPictographic {
        true
    } else if gb_of(c) != GraphemeBreak::Extend {
        false
    } else {
        epx(s, wf, utf, b, fl)
    });
}

/// A step of the walk keeps [`walk_ok`].
pub(crate) proof fn lemma_next_ok<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, fl: int, w: Walk)
    requires
        valid_from(s, wf, utf),
        walk_ok(s, wf, utf, fl, w),
        walk_next(s, wf, utf, w) is Some,
    ensures
        walk_ok(s, wf, utf, fl, walk_next(s, wf, utf, w)->0),
{
    lemma_read_back(s, wf, utf, w.end);
    let v = walk_next(s, wf, utf, w)->0;
    let (c, n) = char_at_spec(s, utf, w.end)->0;
    assert(epx(s, wf, utf, v.end, fl) == if gb_of(c) == GraphemeBreak::ExtendedPictographic {
        true
    } else if gb_of(c) != GraphemeBreak::Extend {
        false
    } else {
        epx(s, wf, utf, w.end, fl)
    });
}

/// The walk's states from `w` keep [`walk_ok`], start at or after `w`'s
/// last character, and end where the walk from `w` ends.
pub(crate) proof fn lemma_walk_to<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, fl: int, w: Walk, x: int)
    requires
        valid_from(s, wf, utf),
        walk_ok(s, wf, utf, fl, w),
        walk_to(s, wf, utf, w, x) is Some,
    ensures
        walk_ok(s, wf, utf, fl, walk_to(s, wf, utf, w, x)->0),
        walk_to(s, wf, utf, w, x)->0.end == x,
        w.end <= x,
        w.left <= walk_to(s, wf, utf, w, x)->0.left,
        walk_last(s, wf, utf, walk_to(s, wf, utf, w, x)->0) == walk_last(s, wf, utf, w),
        walk_to(s, wf, utf, w, x)->0 == w || (walk_to(s, wf, utf, w, walk_to(s, wf, utf, w, x)->0.left) matches Some(y)
            && walk_next(s, wf, utf, y) == Some(walk_to(s, wf, utf, w, x)->0)),
    decreases s.len() - w.end,
{
    if w.end != x {
        lemma_next_ok(s, wf, utf, fl, w);
        let v = walk_next(s, wf, utf, w)->0;
        lemma_walk_to(s, wf, utf, fl, v, x);
        let z = walk_to(s, wf, utf, w, x)->0;
        if z != v {
            lemma_walk_to(s, wf, utf, fl, v, z.left);
        }
    }
}

/// The walk's last state from `w` keeps [`walk_ok`], is a state of the
/// walk, and stops: what starts at its end is nothing, or breaks.
pub(crate) proof fn lemma_walk_last<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, fl: int, w: Walk)
    requires
        valid_from(s, wf, utf),
        walk_ok(s, wf, utf, fl, w),
    ensures
        walk_ok(s, wf, utf, fl, walk_last(s, wf, utf, w)),
        walk_to(s, wf, utf, w, walk_last(s, wf, utf, w).end) == Some(walk_last(s, wf, utf, w)),
        walk_next(s, wf, utf, walk_last(s, wf, utf, w)) is None,
        w.end <= walk_last(s, wf, utf, w).end,
    decreases s.len() - w.end,
{
    if let Some(v) = walk_next(s, wf, utf, w) {
        lemma_next_ok(s, wf, utf, fl, w);
        lemma_walk_last(s, wf, utf, fl, v);
    }
}

/// Where a walk that agrees with reading back stops, a cluster may start.
pub(crate) proof fn lemma_end_starts<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, fl: int, z: Walk)
    requires
        valid_from(s, wf, utf),
        walk_ok(s, wf, utf, fl, z),
        walk_next(s, wf, utf, z) is None,
    ensures
        start_ok(s, wf, utf, fl, z.end),
{
    lemma_joins_facts();
    if let Some((c, n)) = char_at_spec(s, utf, z.end) {
        lemma_char_len(s, utf, z.end);
        if gb_of(c) == GraphemeBreak::Extend || gb_of(c) == GraphemeBreak::Zwj {
            // The walk broke on the pair alone, so what ends at `z.end` is
            // neither Extend nor Extended_Pictographic.
            let (p, pn) = char_at_spec(s, utf, z.left)->0;
            assert(!joins_spec(z.lgb, gb_of(c)));
            assert(!joins_spec(gb_of(p), gb_of(c)));
            assert(epx(s, wf, utf, z.end, fl) == if gb_of(p) == GraphemeBreak::ExtendedPictographic {
                true
            } else if gb_of(p) != GraphemeBreak::Extend {
                false
            } else {
                epx(s, wf, utf, z.left, fl)
            });
        }
    }
}

/// From a start [`start_ok`] allows, every boundary of the clusters from
/// it is one too.
pub(crate) proof fn lemma_bnd_starts<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, fl: int, from: int, x: int)
    requires
        valid_from(s, wf, utf),
        start_ok(s, wf, utf, fl, from),
        is_bnd(s, wf, utf, from, x),
    ensures
        start_ok(s, wf, utf, fl, x),
    decreases x - from,
{
    if x > from {
        let w = walk_start(s, utf, from)->0;
        lemma_start_ok(s, wf, utf, fl, from);
        lemma_walk_last(s, wf, utf, fl, w);
        lemma_end_starts(s, wf, utf, fl, walk_last(s, wf, utf, w));
        let e = walk_last(s, wf, utf, w).end;
        assert(cluster_end(s, wf, utf, from) == Some(e));
        assert(is_bnd(s, wf, utf, e, x));
        reveal_with_fuel(is_bnd, 2);
        assert(e <= x);
        lemma_bnd_starts(s, wf, utf, fl, e, x);
    }
}

/// The boundary before `x` is a boundary, below `x`, whose cluster ends
/// at `x`.
pub(crate) proof fn lemma_prev_bnd<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, from: int, x: int)
    requires
        from < x,
        is_bnd(s, wf, utf, from, x),
    ensures
        is_bnd(s, wf, utf, from, prev_bnd(s, wf, utf, from, x)),
        from <= prev_bnd(s, wf, utf, from, x) < x,
        cluster_end(s, wf, utf, prev_bnd(s, wf, utf, from, x)) == Some(x),
    decreases x - from,
{
    let e = cluster_end(s, wf, utf, from)->0;
    assert(is_bnd(s, wf, utf, e, x));
    reveal_with_fuel(is_bnd, 2);
    assert(e <= x);
    if e < x {
        lemma_prev_bnd(s, wf, utf, e, x);
        let b = prev_bnd(s, wf, utf, e, x);
        assert(is_bnd(s, wf, utf, from, b));
    }
}

/// Inside a cluster: at the end `z.end` of a state the walk goes on from,
/// with `c` the character there, the backward test joins the character
/// that ends there and `c`.
pub(crate) proof fn lemma_interior<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, fl: int, z: Walk, c: u32, n: int)
    requires
        walk_ok(s, wf, utf, fl, z),
        walk_next(s, wf, utf, z) is Some,
        char_at_spec(s, utf, z.end) == Some((c, n)),
    ensures
        char_at_spec(s, utf, z.left) matches Some((p, pn)) && {
            &&& char_before_spec(s, wf, utf, z.end) == Some((p, pn))
            &&& joins_spec(gb_of(p), gb_of(c))
            &&& (gb_of(p) == GraphemeBreak::Zwj && gb_of(c) == GraphemeBreak::ExtendedPictographic ==> epx(
                s,
                wf,
                utf,
                z.left,
                fl,
            ))
            &&& (gb_of(p) == GraphemeBreak::RegionalIndicator && gb_of(c) == GraphemeBreak::RegionalIndicator ==> ri_before(
                s,
                wf,
                utf,
                z.end,
            ) % 2 == 1 && ri_before(s, wf, utf, z.left) % 2 == 0)
        },
{
    lemma_joins_facts();
    let (p, pn) = char_at_spec(s, utf, z.left)->0;
    assert(ri_before(s, wf, utf, z.end) == if gb_of(p) == GraphemeBreak::RegionalIndicator {
        1 + ri_before(s, wf, utf, z.left)
    } else {
        0
    });
}

/// At a boundary: where the walk stopped at `z.end` before the character
/// `c`, the backward test breaks between the character that ends there
/// and `c`.
pub(crate) proof fn lemma_at_boundary<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, fl: int, z: Walk, c: u32, n: int)
    requires
        walk_ok(s, wf, utf, fl, z),
        walk_next(s, wf, utf, z) is None,
        char_at_spec(s, utf, z.end) == Some((c, n)),
    ensures
        char_at_spec(s, utf, z.left) matches Some((p, pn)) && {
            &&& char_before_spec(s, wf, utf, z.end) == Some((p, pn))
            &&& {
                ||| !joins_spec(gb_of(p), gb_of(c))
                ||| (gb_of(p) == GraphemeBreak::Zwj && gb_of(c) == GraphemeBreak::ExtendedPictographic && !epx(
                    s,
                    wf,
                    utf,
                    z.left,
                    fl,
                ))
                ||| (gb_of(p) == GraphemeBreak::RegionalIndicator && gb_of(c) == GraphemeBreak::RegionalIndicator
                    && ri_before(s, wf, utf, z.end) % 2 == 0)
            }
            &&& (gb_of(p) == GraphemeBreak::RegionalIndicator ==> ri_before(s, wf, utf, z.end) == 1 + ri_before(
                s,
                wf,
                utf,
                z.left,
            ))
        },
{
    lemma_joins_facts();
    lemma_char_len(s, utf, z.end);
    let (p, pn) = char_at_spec(s, utf, z.left)->0;
    assert(ri_before(s, wf, utf, z.end) == if gb_of(p) == GraphemeBreak::RegionalIndicator {
        1 + ri_before(s, wf, utf, z.left)
    } else {
        0
    });
}

/// The last cluster before a boundary `pos` of a run from `fl`
/// ([`cluster_run`]): it starts at `b` ([`prev_bnd`]), its walk agrees with
/// reading back and ends at `pos`; and where `b` is above `fl`, the walk
/// of the cluster before it stopped at `b`, agreeing with reading back.
pub(crate) proof fn lemma_last_cluster<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, fl: int, pos: int)
    requires
        cluster_run(s, wf, utf, fl, pos),
    ensures
        ({
            let b = prev_bnd(s, wf, utf, fl, pos);
            &&& fl <= b < pos
            &&& walk_start(s, utf, b) is Some
            &&& walk_ok(s, wf, utf, fl, walk_start(s, utf, b)->0)
            &&& walk_ok(s, wf, utf, fl, walk_last(s, wf, utf, walk_start(s, utf, b)->0))
            &&& walk_last(s, wf, utf, walk_start(s, utf, b)->0).end == pos
            &&& walk_next(s, wf, utf, walk_last(s, wf, utf, walk_start(s, utf, b)->0)) is None
            &&& walk_to(s, wf, utf, walk_start(s, utf, b)->0, pos) == Some(
                walk_last(s, wf, utf, walk_start(s, utf, b)->0),
            )
            &&& b > fl ==> {
                let bp = prev_bnd(s, wf, utf, fl, b);
                &&& walk_start(s, utf, bp) is Some
                &&& walk_ok(s, wf, utf, fl, walk_last(s, wf, utf, walk_start(s, utf, bp)->0))
                &&& walk_last(s, wf, utf, walk_start(s, utf, bp)->0).end == b
                &&& walk_next(s, wf, utf, walk_last(s, wf, utf, walk_start(s, utf, bp)->0)) is None
            }
        }),
{
    let b = prev_bnd(s, wf, utf, fl, pos);
    assert(start_ok(s, wf, utf, fl, fl));
    lemma_prev_bnd(s, wf, utf, fl, pos);
    lemma_bnd_starts(s, wf, utf, fl, fl, b);
    lemma_start_ok(s, wf, utf, fl, b);
    lemma_walk_last(s, wf, utf, fl, walk_start(s, utf, b)->0);
    if b > fl {
        let bp = prev_bnd(s, wf, utf, fl, b);
        lemma_prev_bnd(s, wf, utf, fl, b);
        lemma_bnd_starts(s, wf, utf, fl, fl, bp);
        lemma_start_ok(s, wf, utf, fl, bp);
        lemma_walk_last(s, wf, utf, fl, walk_start(s, utf, bp)->0);
    }
}

// ---- `cluster_back`'s walk ----

/// The character that ends at `x`, as `unicode::cluster_back` reads it
/// (its `char_ending`): [`char_before_spec`]'s, and none past the
/// window's end.
pub(crate) open spec fn char_end<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, x: int) -> Option<(u32, int)> {
    if x > s.len() {
        None
    } else {
        char_before_spec(s, wf, utf, x)
    }
}

/// Where `unicode::cluster_back`'s loop returns from `x`, with `cgb` the
/// property of the character that starts at `x` and `ri_even`, where
/// known, whether the Regional_Indicators that end at `x` are even
/// (GB1 item 15, #1356): the loop's tests, one turn each, over every
/// window, valid or not.
pub(crate) open spec fn xback_loop<U: CodeUnit>(
    s: Seq<U>,
    wf: int,
    utf: bool,
    fl: int,
    x: int,
    cgb: GraphemeBreak,
    ri_even: Option<bool>,
) -> int
    decreases x - fl,
{
    if x <= fl {
        fl
    } else {
        match char_end(s, wf, utf, x) {
            None => x,
            Some((pv, plen)) => {
                let pgb = gb_of(pv);
                let rr = pgb == GraphemeBreak::RegionalIndicator && cgb == GraphemeBreak::RegionalIndicator;
                let even = match ri_even {
                    Some(e) => e,
                    None => ri_before(s, wf, utf, x) % 2 == 0,
                };
                if plen < 1 {
                    x
                } else if !joins_spec(pgb, cgb) {
                    x
                } else if pgb == GraphemeBreak::Zwj && cgb == GraphemeBreak::ExtendedPictographic && !epx(
                    s,
                    wf,
                    utf,
                    x - plen,
                    fl,
                ) {
                    x
                } else if rr && even {
                    x
                } else if plen >= x - fl {
                    fl
                } else {
                    xback_loop(
                        s,
                        wf,
                        utf,
                        fl,
                        x - plen,
                        pgb,
                        if rr {
                            Some(!even)
                        } else {
                            None
                        },
                    )
                }
            },
        }
    }
}

/// Where a greedy `\X` run from `fl` gives back to from `pos`, as
/// `unicode::cluster_back` walks back (GB1 item 15, #1356), in every
/// window: where no character ends at `pos`, one character back as
/// `exec::back_char` steps; else the loop ([`xback_loop`]) from the start
/// of the character that ends there. Where `pos` is a boundary of the
/// clusters from `fl` in a window valid from its floor ([`cluster_run`]),
/// it is [`prev_bnd`] ([`lemma_xback_bnd`]), and so it is where the window
/// is valid only up to `pos` (`xrep::xg_back_ok`,
/// `xrep::lemma_xback_bnd_ok`).
pub(crate) open spec fn xback<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, fl: int, pos: int) -> int {
    match char_end(s, wf, utf, pos) {
        None => {
            let b = back_char_spec(s, pos - 1, fl);
            if b < fl {
                fl
            } else {
                b
            }
        },
        Some((cv, clen)) => if clen >= pos - fl || clen < 1 {
            fl
        } else {
            let cgb = gb_of(cv);
            xback_loop(
                s,
                wf,
                utf,
                fl,
                pos - clen,
                cgb,
                if cgb == GraphemeBreak::RegionalIndicator && (char_at_spec(s, utf, pos) matches Some((c, _)) && gb_of(c)
                    == GraphemeBreak::RegionalIndicator) {
                    Some(false)
                } else {
                    None
                },
            )
        },
    }
}

/// `cluster_back`'s loop invariant at `x`, for a run [`cluster_run`]
/// covers: `x`, at or above the start `b` of the last cluster, is where a
/// character the walk from `b` took starts, `cgb` is that character's
/// property, and `ri_even`, where known, is whether the
/// Regional_Indicators that end at `x` are even.
#[verifier::opaque]
pub(crate) open spec fn back_at<U: CodeUnit>(
    s: Seq<U>,
    wf: int,
    utf: bool,
    fl: int,
    pos: int,
    x: int,
    cgb: GraphemeBreak,
    ri_even: Option<bool>,
) -> bool {
    let b = prev_bnd(s, wf, utf, fl, pos);
    &&& b <= x
    &&& (x == b || walk_to(s, wf, utf, walk_start(s, utf, b)->0, x) is Some)
    &&& char_at_spec(s, utf, x) matches Some((c, _)) && gb_of(c) == cgb
    &&& (ri_even matches Some(e) ==> e == (ri_before(s, wf, utf, x) % 2 == 0))
}

/// `cluster_back`'s first step back from `pos`: the last character, `pn`
/// units long, reads back from `pos`; where it starts at or below `fl`,
/// the last cluster starts at `fl`; else the loop starts at its start,
/// with the Regional_Indicator parity known where `pos` sits between two
/// of them (odd: `pos` is a boundary).
pub(crate) proof fn lemma_back_start<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, fl: int, pos: int)
    requires
        cluster_run(s, wf, utf, fl, pos),
    ensures
        pos <= s.len(),
        char_before_spec(s, wf, utf, pos) matches Some((p, pn)) && {
            &&& 1 <= pn
            &&& (pn >= pos - fl ==> prev_bnd(s, wf, utf, fl, pos) == fl)
            &&& (pn < pos - fl ==> back_at(
                s,
                wf,
                utf,
                fl,
                pos,
                pos - pn,
                gb_of(p),
                if gb_of(p) == GraphemeBreak::RegionalIndicator && (char_at_spec(s, utf, pos) matches Some((c, _))
                    && gb_of(c) == GraphemeBreak::RegionalIndicator) {
                    Some(false)
                } else {
                    None
                },
            ))
        },
{
    reveal(back_at);
    lemma_last_cluster(s, wf, utf, fl, pos);
    let b = prev_bnd(s, wf, utf, fl, pos);
    let w0 = walk_start(s, utf, b)->0;
    let zl = walk_last(s, wf, utf, w0);
    lemma_walk_to(s, wf, utf, fl, w0, pos);
    if let Some((c, n)) = char_at_spec(s, utf, pos) {
        lemma_at_boundary(s, wf, utf, fl, zl, c, n);
        lemma_joins_facts();
    }
}

/// One turn of `cluster_back`'s loop at `x`, from [`back_at`]: the
/// character that ends at `x` reads back, `pn` units long. At the last
/// cluster's start one of the three tests breaks there; above it none
/// does, the Regional_Indicators ending at `x` are odd where both
/// characters are ones, and the loop goes on at `x - pn`, at or above
/// that start.
pub(crate) proof fn lemma_back_turn<U: CodeUnit>(
    s: Seq<U>,
    wf: int,
    utf: bool,
    fl: int,
    pos: int,
    x: int,
    cgb: GraphemeBreak,
    ri_even: Option<bool>,
)
    requires
        cluster_run(s, wf, utf, fl, pos),
        fl < x < pos,
        back_at(s, wf, utf, fl, pos, x, cgb, ri_even),
    ensures
        x <= s.len(),
        ri_even matches Some(e) ==> e == (ri_before(s, wf, utf, x) % 2 == 0),
        char_before_spec(s, wf, utf, x) matches Some((p, pn)) && {
            let rr = gb_of(p) == GraphemeBreak::RegionalIndicator && cgb == GraphemeBreak::RegionalIndicator;
            let b = prev_bnd(s, wf, utf, fl, pos);
            &&& 1 <= pn
            &&& (x == b ==> {
                ||| !joins_spec(gb_of(p), cgb)
                ||| (gb_of(p) == GraphemeBreak::Zwj && cgb == GraphemeBreak::ExtendedPictographic && !epx(
                    s,
                    wf,
                    utf,
                    x - pn,
                    fl,
                ))
                ||| (rr && ri_before(s, wf, utf, x) % 2 == 0)
            })
            &&& (x != b ==> {
                &&& joins_spec(gb_of(p), cgb)
                &&& (gb_of(p) == GraphemeBreak::Zwj && cgb == GraphemeBreak::ExtendedPictographic ==> epx(
                    s,
                    wf,
                    utf,
                    x - pn,
                    fl,
                ))
                &&& (rr ==> ri_before(s, wf, utf, x) % 2 == 1)
                &&& fl <= b <= x - pn
                &&& back_at(
                    s,
                    wf,
                    utf,
                    fl,
                    pos,
                    x - pn,
                    gb_of(p),
                    if rr {
                        Some(true)
                    } else {
                        None
                    },
                )
            })
        },
{
    reveal(back_at);
    lemma_last_cluster(s, wf, utf, fl, pos);
    let b = prev_bnd(s, wf, utf, fl, pos);
    let w0 = walk_start(s, utf, b)->0;
    lemma_walk_to(s, wf, utf, fl, w0, pos);
    let (c, n) = char_at_spec(s, utf, x)->0;
    if x == b {
        let zp = walk_last(s, wf, utf, walk_start(s, utf, prev_bnd(s, wf, utf, fl, b))->0);
        lemma_at_boundary(s, wf, utf, fl, zp, c, n);
    } else {
        let z = walk_to(s, wf, utf, w0, x)->0;
        lemma_walk_to(s, wf, utf, fl, w0, x);
        if walk_next(s, wf, utf, z) is None {
            assert(walk_last(s, wf, utf, z) == z);
        }
        lemma_interior(s, wf, utf, fl, z, c, n);
    }
}

/// [`xback_loop`] from where [`back_at`] holds returns the last
/// cluster's start (GB1 item 15): `cluster_back`'s loop proof, one turn
/// of [`lemma_back_turn`] each.
proof fn lemma_xback_loop_bnd<U: CodeUnit>(
    s: Seq<U>,
    wf: int,
    utf: bool,
    fl: int,
    pos: int,
    x: int,
    cgb: GraphemeBreak,
    ri_even: Option<bool>,
)
    requires
        cluster_run(s, wf, utf, fl, pos),
        fl < x < pos,
        back_at(s, wf, utf, fl, pos, x, cgb, ri_even),
    ensures
        xback_loop(s, wf, utf, fl, x, cgb, ri_even) == prev_bnd(s, wf, utf, fl, pos),
    decreases x,
{
    lemma_back_turn(s, wf, utf, fl, pos, x, cgb, ri_even);
    let b = prev_bnd(s, wf, utf, fl, pos);
    let (p, pn) = char_before_spec(s, wf, utf, x)->0;
    let rr = gb_of(p) == GraphemeBreak::RegionalIndicator && cgb == GraphemeBreak::RegionalIndicator;
    if x != b && pn < x - fl {
        lemma_xback_loop_bnd(s, wf, utf, fl, pos, x - pn, gb_of(p), if rr { Some(true) } else { None });
    }
}

/// Where `pos` is a boundary of the clusters from `fl` in a window valid
/// from its floor ([`cluster_run`]), the backward walk [`xback`] returns
/// the boundary before it, [`prev_bnd`] (GB1 items 4 and 15).
pub(crate) proof fn lemma_xback_bnd<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, fl: int, pos: int)
    requires
        cluster_run(s, wf, utf, fl, pos),
    ensures
        xback(s, wf, utf, fl, pos) == prev_bnd(s, wf, utf, fl, pos),
{
    lemma_back_start(s, wf, utf, fl, pos);
    let (p, pn) = char_before_spec(s, wf, utf, pos)->0;
    if pn < pos - fl {
        let cgb = gb_of(p);
        lemma_xback_loop_bnd(
            s,
            wf,
            utf,
            fl,
            pos,
            pos - pn,
            cgb,
            if cgb == GraphemeBreak::RegionalIndicator && (char_at_spec(s, utf, pos) matches Some((c, _)) && gb_of(c)
                == GraphemeBreak::RegionalIndicator) {
                Some(false)
            } else {
                None
            },
        );
    }
}

/// [`xback`] gives back at or above `fl`, below `pos`: what a greedy
/// repeat's frame keeps (`xrep::give_back_x`).
pub(crate) proof fn lemma_xback_bounds<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, fl: int, pos: int)
    requires
        fl < pos,
    ensures
        fl <= xback(s, wf, utf, fl, pos) < pos,
{
    let r = char_end(s, wf, utf, pos);
    if r is None {
        super::witness::lemma_back_char_le(s, pos - 1, fl);
    } else {
        let (cv, clen) = r->0;
        if !(clen >= pos - fl || clen < 1) {
            let cgb = gb_of(cv);
            lemma_xback_loop_bounds(
                s,
                wf,
                utf,
                fl,
                pos - clen,
                cgb,
                if cgb == GraphemeBreak::RegionalIndicator && (char_at_spec(s, utf, pos) matches Some((c, _)) && gb_of(c)
                    == GraphemeBreak::RegionalIndicator) {
                    Some(false)
                } else {
                    None
                },
            );
        }
    }
}

/// [`xback_loop`] from `x` returns at or above `fl`, at or below `x`.
proof fn lemma_xback_loop_bounds<U: CodeUnit>(
    s: Seq<U>,
    wf: int,
    utf: bool,
    fl: int,
    x: int,
    cgb: GraphemeBreak,
    ri_even: Option<bool>,
)
    requires
        fl < x,
    ensures
        fl <= xback_loop(s, wf, utf, fl, x, cgb, ri_even) <= x,
    decreases x - fl,
{
    if let Some((pv, plen)) = char_end(s, wf, utf, x) {
        if 1 <= plen < x - fl {
            let pgb = gb_of(pv);
            let rr = pgb == GraphemeBreak::RegionalIndicator && cgb == GraphemeBreak::RegionalIndicator;
            let even = match ri_even {
                Some(e) => e,
                None => ri_before(s, wf, utf, x) % 2 == 0,
            };
            lemma_xback_loop_bounds(s, wf, utf, fl, x - plen, pgb, if rr { Some(!even) } else { None });
        }
    }
}

} // verus!
