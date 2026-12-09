//! Subject access for the DFA matcher: characters, newlines, word
//! characters and grapheme clusters (upstream's `GETCHARLENTEST`,
//! `IS_NEWLINE`, `WAS_NEWLINE` and `extuni`), in code units of any width
//! (design 4.9). Outside UTF mode a character is one unit; in UTF mode a
//! character is decoded by the width's `CodeUnit` rules, and moving over
//! characters follows upstream's per-width macros (`ACROSSCHAR`).
//!
//! Decoding is total (design 5.3 rule 6): in UTF mode an invalid sequence
//! is one code unit with no character value, which no character test
//! matches (only `.` and `\C`-like items, which never look at the value,
//! step over it), except where upstream reads a character in an unchecked
//! subject (design 4.6).

use cg_pcre2_unicode::Property as UProp;
use cg_pcre2_unicode::has_property;
use cg_pcre2_unicode::props::GraphemeBreak;
use vstd::prelude::*;

use crate::tables::Tables;
#[cfg(verus_keep_ghost)]
use crate::vm::cluster::{gb_of, lemma_ri_unfold, ri_before};
use crate::vm::exec::{across_char, back_char};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{char_before_spec, opt_len};
use crate::vm::unicode::{self, grapheme_break, joins};
use crate::vm::{CodeUnit, Newline};

verus! {

pub(crate) const CR: u32 = 0x0d;
pub(crate) const LF: u32 = 0x0a;

/// The subject and how to read it, in code units `U` (design 4.9).
#[derive(Debug)]
pub(crate) struct Text<'s, U> {
    pub(crate) s: &'s [U],
    pub(crate) utf: bool,
    pub(crate) newline: Newline,
}

impl<U> Clone for Text<'_, U> {
    fn clone(&self) -> (r: Self)
        ensures
            r == *self,
    {
        *self
    }
}

impl<U> Copy for Text<'_, U> {}

impl<U: CodeUnit> Text<'_, U> {
    pub(crate) fn len(&self) -> (r: usize)
        ensures
            r == self.s@.len(),
    {
        self.s.len()
    }

    /// The value of the unit at `pos`.
    #[inline]
    pub(crate) fn unit(&self, pos: usize) -> (r: Option<u32>)
        ensures
            r is Some <==> pos < self.s@.len(),
            r matches Some(v) ==> v == self.s@[pos as int].spec_value(),
    {
        self.s.get(pos).map(
            |u: &U| -> (v: u32)
                ensures
                    v == u.spec_value(),
                { u.value() },
        )
    }

    /// The character at `pos` and its length in code units: `(None, 0)` at
    /// the end, `(None, 1)` for an invalid UTF sequence. Outside UTF mode
    /// a character is one unit, whatever its value. In an unchecked
    /// subject the units upstream reads as a character
    /// (`CodeUnit::unchecked_char_at`: an encoded surrogate in UTF-8, a
    /// lone surrogate in UTF-16, a surrogate or a value above U+10FFFF in
    /// UTF-32) are that character: the VM's decoder (design 4.6).
    pub(crate) fn char_at(&self, pos: usize) -> (r: (Option<u32>, usize))
        ensures
            pos >= self.s@.len() ==> r == (None::<u32>, 0usize),
            pos < self.s@.len() ==> 1 <= r.1 <= self.s@.len() - pos,
            !self.utf && pos < self.s@.len() ==> r == (Some(self.s@[pos as int].spec_value()), 1usize),
    {
        let Some(&b) = self.s.get(pos) else {
            return (None, 0);
        };
        if !self.utf || b.is_single() {
            return (Some(b.value()), 1);
        }
        match unicode::decode(self.s, pos) {
            Ok(Some((c, len))) => (Some(c), len),
            _ => (None, 1),
        }
    }

    /// The character that ends at `pos` (`None` at the start, or when it
    /// is invalid), read as [`char_at`](Self::char_at) reads it (the VM's
    /// `decode_before`).
    pub(crate) fn char_before(&self, pos: usize) -> (r: Option<u32>)
        ensures
            pos == 0 || pos > self.s@.len() ==> r is None,
    {
        let prev = pos.checked_sub(1)?;
        let b = *self.s.get(prev)?;
        if !self.utf || b.is_single() {
            return Some(b.value());
        }
        let (c, _) = unicode::decode_before(self.s, pos)?;
        Some(c)
    }

    /// Upstream's `ACROSSCHAR`/`FORWARDCHARTEST` in UTF mode: `pos`, just
    /// after a character's first unit, moved past its continuation units
    /// (every one in UTF-8, at most one low surrogate in UTF-16, none in
    /// UTF-32). Unchanged outside UTF mode.
    #[inline]
    pub(crate) fn across(&self, pos: usize) -> (r: usize)
        ensures
            pos <= r,
            r == pos || r <= self.s@.len(),
    {
        if self.utf {
            across_char(self.s, pos)
        } else {
            pos
        }
    }

    /// Upstream's backward `ACROSSCHAR` in UTF mode: `pos`, a unit just
    /// stepped back to, moved back to its character's first unit, never
    /// below `floor`. Unchanged outside UTF mode.
    #[inline]
    pub(crate) fn back_across(&self, pos: usize, floor: usize) -> (r: usize)
        ensures
            r <= pos,
            r == pos || floor <= r,
    {
        if self.utf {
            back_char(self.s, pos, floor)
        } else {
            pos
        }
    }

    /// The number of characters in `from..to` (code units outside UTF
    /// mode).
    pub(crate) fn chars(&self, from: usize, to: usize) -> (r: usize)
        ensures
            r == 0 || r <= to - from,
    {
        let Some(units) = self.s.get(from..to) else {
            return 0;
        };
        if !self.utf {
            return units.len();
        }
        count_starts(units)
    }

    /// The length of the newline that starts at `pos`, if one does
    /// (upstream's `IS_NEWLINE`, whose length upstream keeps in `nllen`).
    pub(crate) fn newline_at(&self, pos: usize) -> (r: Option<usize>)
        ensures
            r matches Some(n) ==> 1 <= n <= self.s@.len() - pos,
    {
        let c = self.unit(pos)?;
        proof {
            assert(pos < self.s@.len());
            assert(vstd::slice::spec_slice_len(self.s) == self.s@.len());
        }
        match self.newline {
            Newline::Lf => (c == LF).then_some(1),
            Newline::Cr => (c == CR).then_some(1),
            Newline::Nul => (c == 0).then_some(1),
            Newline::CrLf => (c == CR && self.unit(pos + 1) == Some(LF)).then_some(2),
            Newline::AnyCrLf | Newline::Any => match c {
                LF => Some(1),
                CR => Some(if self.unit(pos + 1) == Some(LF) { 2 } else { 1 }),
                0x0b if self.newline == Newline::Any => Some(1),
                0x0c if self.newline == Newline::Any => Some(1),
                _ if self.newline == Newline::Any => U::unicode_newline_at(self.s, pos, self.utf),
                _ => None,
            },
        }
    }

    /// A newline ends just before `pos` (upstream's `WAS_NEWLINE`).
    pub(crate) fn was_newline(&self, pos: usize) -> bool {
        let unit = |back: usize| pos.checked_sub(back).and_then(|i: usize| self.unit(i));
        let Some(c) = unit(1) else {
            return false;
        };
        match self.newline {
            Newline::Lf => c == LF,
            Newline::Cr => c == CR,
            Newline::Nul => c == 0,
            Newline::CrLf => c == LF && unit(2) == Some(CR),
            Newline::AnyCrLf => c == LF || c == CR,
            Newline::Any => {
                matches!(c, 0x0a..=0x0d) || U::unicode_newline_before(self.s, pos, self.utf)
            },
        }
    }

    /// The newline convention is a fixed two-unit one (CRLF) and `c` is
    /// its first unit: upstream's partial-newline cases.
    pub(crate) fn is_crlf_first(&self, c: Option<u32>) -> bool {
        self.newline == Newline::CrLf && c == Some(CR)
    }

    /// `\X` starting with character `c` (already decoded at `pos`, `len`
    /// units long): where the cluster ends, and how many characters after
    /// the first it holds. Upstream's `extuni`. `ri` is the match call's
    /// Regional_Indicator run ([`regional_indicators_before`]), kept sound.
    ///
    /// [`regional_indicators_before`]: Self::regional_indicators_before
    pub(crate) fn extuni(&self, c: u32, pos: usize, len: usize, ri: &mut Option<RiKnown>) -> (r: (usize, usize))
        requires
            pos + len <= self.s@.len(),
            self.ri_fits(*old(ri)),
        ensures
            pos + len <= r.0 <= self.s@.len(),
            self.ri_fits(*final(ri)),
    {
        proof {
            assert(vstd::slice::spec_slice_len(self.s) == self.s@.len());
        }
        let mut lgb = grapheme_break(c);
        let mut left = pos;
        let mut end = pos.saturating_add(len);
        let mut extra = 0usize;
        let mut was_ep_zwj = false;
        loop
            invariant
                pos + len <= end <= self.s@.len() <= usize::MAX,
                left <= end,
                self.ri_fits(*ri),
            decreases self.s@.len() - end,
        {
            let (next, nlen) = self.char_at(end);
            let Some(next) = next else {
                break;
            };
            let rgb = grapheme_break(next);
            if !joins(lgb, rgb) {
                break;
            }
            if lgb == GraphemeBreak::Zwj && rgb == GraphemeBreak::ExtendedPictographic
                && !was_ep_zwj {
                break;
            }
            // Two Regional_Indicators join only after an even number of
            // them.
            if lgb == GraphemeBreak::RegionalIndicator && rgb == GraphemeBreak::RegionalIndicator {
                let (count, run) = self.regional_indicators_before(left, *ri);
                *ri = run;
                if !count.is_multiple_of(2) {
                    break;
                }
            }
            was_ep_zwj = lgb == GraphemeBreak::ExtendedPictographic && rgb == GraphemeBreak::Zwj;
            if rgb != GraphemeBreak::Extend || lgb != GraphemeBreak::ExtendedPictographic {
                lgb = rgb;
            }
            left = end;
            end = end.saturating_add(nlen);
            extra = extra.saturating_add(1);
        }
        (end, extra)
    }

    /// The character that ends at `pos` and its length in code units, read
    /// as [`char_before`](Self::char_before) reads it: the VM's
    /// `char_before` over a window whose floor is the subject's start
    /// ([`char_before_spec`]).
    fn char_ending(&self, pos: usize) -> (r: Option<(u32, usize)>)
        requires
            pos <= self.s@.len(),
        ensures
            opt_len(r) == char_before_spec(self.s@, 0, self.utf, pos as int),
            r matches Some((_, n)) ==> 1 <= n <= pos,
    {
        proof {
            reveal(char_before_spec);
            assert(self.s@.subrange(0, self.s@.len() as int) =~= self.s@);
        }
        if pos == 0 {
            return None;
        }
        let b = self.s[pos - 1];
        if !self.utf || b.is_single() {
            return Some((b.value(), 1));
        }
        unicode::decode_before(self.s, pos)
    }

    /// The number of consecutive Regional_Indicators that end at `pos`
    /// (upstream's walk in `extuni`, back to the subject's start), and the
    /// run the count saw, for the next count to start from. Upstream walks
    /// back over the whole run each time, so a `\X` repeat over a run of n
    /// of them, or a search through one, reads about n²/2 characters
    /// (#599). `known` is a run an earlier walk of this match call read
    /// ([`Ctx::ri`](super::exec::Ctx)). Every character boundary in it ends
    /// a known count, so the walk stops at the first one it reaches: at
    /// once when `pos` is inside the run. The VM's walk is the same
    /// (`vm::unicode::regional_indicators_before`, #591); the DFA's has no
    /// floor and records nothing as inspected, as upstream's.
    fn regional_indicators_before(&self, pos: usize, known: Option<RiKnown>) -> (r: (usize, Option<RiKnown>))
        requires
            pos <= self.s@.len(),
            self.ri_fits(known),
        ensures
            r.0 == ri_before(self.s@, 0, self.utf, pos as int),
            self.ri_fits(r.1),
    {
        let ghost s = self.s@;
        let ghost utf = self.utf;
        let top = pos;
        let mut at = pos;
        let mut count = 0usize;
        // The width of the Regional_Indicators read so far, and whether
        // they all had it (a run of valid ones does: each is one width per
        // unit size).
        let mut width = 0usize;
        let mut uniform = true;
        proof {
            lemma_ri_le(s, utf, top as int);
        }
        // (A `while let Some((c, len)) = self.char_ending(at)` loop.)
        loop
            invariant
                s == self.s@ && utf == self.utf,
                top == pos,
                pos <= s.len(),
                self.ri_fits(known),
                at <= top,
                ri_before(s, 0, utf, top as int) <= top,
                ri_before(s, 0, utf, top as int) == count + ri_before(s, 0, utf, at as int),
                uniform ==> (width == 0 <==> count == 0) && top == at + count * width,
                uniform ==> forall|j: int|
                    0 <= j <= count ==> #[trigger] ri_before(s, 0, utf, at + j * width) == ri_before(s, 0, utf, at as int) + j,
            decreases at,
        {
            if let Some(r) = known {
                if let Some(n) = r.count_at(at) {
                    proof {
                        lemma_known_count(s, utf, r, at as int, n as int);
                    }
                    let total = count + n;
                    // The characters read above the run extend it when they
                    // have its width.
                    let run = if uniform && (width == 0 || r.width == 0 || width == r.width) {
                        Some(RiKnown {
                            start: r.start,
                            end: if top > r.end {
                                top
                            } else {
                                r.end
                            },
                            width: if r.width == 0 {
                                width
                            } else {
                                r.width
                            },
                        })
                    } else {
                        None
                    };
                    proof {
                        if let Some(u) = run {
                            lemma_extend_run(s, utf, r, at as int, n as int, count as int, width as int, top as int, u);
                        }
                    }
                    return (total, run);
                }
            }
            let ghost at0 = at;
            proof {
                lemma_ri_unfold(s, 0, utf, at as int);
            }
            let Some((c, len)) = self.char_ending(at) else {
                break;
            };
            if grapheme_break(c) != GraphemeBreak::RegionalIndicator {
                break;
            }
            let ghost w0 = width;
            if width == 0 {
                width = len;
            } else if len != width {
                uniform = false;
            }
            count += 1;
            at -= len;
            proof {
                if uniform {
                    lemma_ri_step(s, 0, utf, at0 as int, len as int, (count - 1) as int, w0 as int, top as int);
                }
            }
        }
        let run = if uniform {
            Some(RiKnown { start: at, end: top, width })
        } else {
            None
        };
        proof {
            if let Some(u) = run {
                lemma_fresh_run(s, utf, at as int, count as int, width as int, top as int, u);
            }
        }
        (count, run)
    }

    /// `known` is a sound Regional_Indicator cache for this subject
    /// ([`ri_known_ok`]).
    pub(crate) open spec fn ri_fits(&self, known: Option<RiKnown>) -> bool {
        known matches Some(r) ==> ri_known_ok(self.s@, self.utf, r)
    }
}

/// A run of Regional_Indicator characters a count read (the DFA's
/// [`Ctx::ri`](super::exec::Ctx)): every unit from `start` to `end` is in
/// one of them, each `width` units long, and the character before `start`
/// is not one (or `start` is 0). A later count in the same run stops at
/// the first character boundary of it that it reaches (#599).
// TODO(#1492): one run type (or one `count_at`) with the VM's `RiRun`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct RiKnown {
    pub(crate) start: usize,
    pub(crate) end: usize,
    /// The units in each of them (0 when the run is empty).
    pub(crate) width: usize,
}

impl RiKnown {
    /// The number of Regional_Indicators that end at `pos`, if `pos` is a
    /// character boundary in the run.
    fn count_at(&self, pos: usize) -> (r: Option<usize>)
        ensures
            r matches Some(n) ==> self.start <= pos <= self.end && (pos == self.start ==> n == 0) && (pos
                > self.start ==> self.width > 0 && pos == self.start + n * self.width),
    {
        if pos < self.start || pos > self.end {
            return None;
        }
        let d = pos - self.start;
        if d == 0 {
            Some(0)
        } else if self.width == 0 || !d.is_multiple_of(self.width) {
            None
        } else {
            proof {
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(d as int, self.width as int);
                vstd::arithmetic::mul::lemma_mul_is_commutative(self.width as int, (d / self.width) as int);
            }
            Some(d / self.width)
        }
    }
}

/// A run an earlier count read answers as [`ri_before`] counts back to
/// the subject's start: none end at its start, and `k` end `k` widths on,
/// up to its end.
pub(crate) open spec fn ri_known_ok<U: CodeUnit>(s: Seq<U>, utf: bool, r: RiKnown) -> bool {
    &&& r.start <= r.end <= s.len()
    &&& ri_before(s, 0, utf, r.start as int) == 0
    &&& (r.width == 0 ==> r.start == r.end)
    &&& (r.width > 0 ==> forall|k: int|
        0 < k && r.start + k * r.width <= r.end ==> #[trigger] ri_before(s, 0, utf, r.start + k * r.width) == k)
}

/// No more Regional_Indicators end at `p` than there are units before it.
proof fn lemma_ri_le<U: CodeUnit>(s: Seq<U>, utf: bool, p: int)
    requires
        0 <= p,
    ensures
        ri_before(s, 0, utf, p) <= p,
    decreases p,
{
    lemma_ri_unfold(s, 0, utf, p);
    if let Some((c, n)) = char_before_spec(s, 0, utf, p) {
        if 1 <= n <= p && gb_of(c) == GraphemeBreak::RegionalIndicator {
            lemma_ri_le(s, utf, p - n);
        }
    }
}

/// What a sound run counts at a boundary in it is [`ri_before`]'s count.
proof fn lemma_known_count<U: CodeUnit>(s: Seq<U>, utf: bool, r: RiKnown, at: int, n: int)
    requires
        ri_known_ok(s, utf, r),
        r.start <= at <= r.end,
        at == r.start ==> n == 0,
        at > r.start ==> r.width > 0 && at == r.start + n * r.width,
    ensures
        ri_before(s, 0, utf, at) == n,
{
    if at > r.start {
        assert(n > 0) by (nonlinear_arith)
            requires
                at > r.start,
                at == r.start + n * r.width,
                r.width > 0,
        ;
    }
}

/// One more Regional_Indicator, `len` units ending at `at`, read back by
/// `regional_indicators_before`: its loop invariant at `at - len`.
// TODO(#1492): a copy of vm/unicode.rs's `lemma_ri_step`; share one.
proof fn lemma_ri_step<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, at: int, len: int, count: int, width: int, top: int)
    requires
        1 <= len <= at,
        ri_before(s, wf, utf, at) == 1 + ri_before(s, wf, utf, at - len),
        0 <= count,
        width == 0 <==> count == 0,
        top == at + count * width,
        width == 0 || width == len,
        forall|j: int| 0 <= j <= count ==> #[trigger] ri_before(s, wf, utf, at + j * width) == ri_before(s, wf, utf, at) + j,
    ensures
        top == (at - len) + (count + 1) * len,
        forall|j: int|
            0 <= j <= count + 1 ==> #[trigger] ri_before(s, wf, utf, (at - len) + j * len) == ri_before(s, wf, utf, at - len) + j,
{
    if count == 0 {
        assert(top == at);
    }
    assert(top == (at - len) + (count + 1) * len) by (nonlinear_arith)
        requires
            top == at + count * width,
            width == 0 ==> count == 0,
            width == 0 || width == len,
    ;
    assert forall|j: int| 0 <= j <= count + 1 implies #[trigger] ri_before(s, wf, utf, (at - len) + j * len) == ri_before(
        s,
        wf,
        utf,
        at - len,
    ) + j by {
        if j >= 1 {
            assert((at - len) + j * len == at + (j - 1) * len) by (nonlinear_arith);
            if count >= 1 {
                assert(ri_before(s, wf, utf, at + (j - 1) * width) == ri_before(s, wf, utf, at) + (j - 1));
            } else {
                assert((j - 1) * len == 0) by (nonlinear_arith)
                    requires
                        j == 1,
                ;
            }
        } else {
            assert(j * len == 0) by (nonlinear_arith)
                requires
                    j == 0,
            ;
        }
    }
}

/// The run `regional_indicators_before` read from scratch, from `at` (where
/// none end) to `top`, is a sound cache.
proof fn lemma_fresh_run<U: CodeUnit>(s: Seq<U>, utf: bool, at: int, count: int, width: int, top: int, u: RiKnown)
    requires
        0 <= at <= top <= s.len(),
        0 <= count,
        ri_before(s, 0, utf, at) == 0,
        width == 0 <==> count == 0,
        top == at + count * width,
        forall|j: int| 0 <= j <= count ==> #[trigger] ri_before(s, 0, utf, at + j * width) == ri_before(s, 0, utf, at) + j,
        u.start == at,
        u.end == top,
        u.width == width,
    ensures
        ri_known_ok(s, utf, u),
{
    if width == 0 {
        assert(top == at);
    }
    if width > 0 {
        assert forall|k: int| 0 < k && u.start + k * u.width <= u.end implies #[trigger] ri_before(
            s,
            0,
            utf,
            u.start + k * u.width,
        ) == k by {
            assert(k <= count) by (nonlinear_arith)
                requires
                    at + k * width <= at + count * width,
                    width > 0,
            ;
        }
    }
}

/// A sound run that `regional_indicators_before` reached at `at`, `n` of
/// them ending there, extended by the `count` it read above, `width` units
/// each, up to `top`: still sound.
proof fn lemma_extend_run<U: CodeUnit>(
    s: Seq<U>,
    utf: bool,
    r: RiKnown,
    at: int,
    n: int,
    count: int,
    width: int,
    top: int,
    u: RiKnown,
)
    requires
        ri_known_ok(s, utf, r),
        r.start <= at <= r.end,
        at == r.start ==> n == 0,
        at > r.start ==> r.width > 0 && at == r.start + n * r.width,
        ri_before(s, 0, utf, at) == n,
        at <= top <= s.len(),
        0 <= count,
        width == 0 <==> count == 0,
        top == at + count * width,
        forall|j: int| 0 <= j <= count ==> #[trigger] ri_before(s, 0, utf, at + j * width) == ri_before(s, 0, utf, at) + j,
        width == 0 || r.width == 0 || width == r.width,
        u.start == r.start,
        u.end as int == if top > r.end {
            top
        } else {
            r.end as int
        },
        u.width as int == if r.width == 0 {
            width
        } else {
            r.width as int
        },
    ensures
        ri_known_ok(s, utf, u),
{
    if count == 0 {
        assert(top == at);
    }
    if u.width == 0 {
        assert(r.width == 0 && width == 0);
    }
    if u.width > 0 {
        assert forall|k: int| 0 < k && u.start + k * u.width <= u.end implies #[trigger] ri_before(
            s,
            0,
            utf,
            u.start + k * u.width,
        ) == k by {
            if r.width == 0 {
                // The run was empty, at `at`; what was read above it is.
                assert(at == r.start && n == 0);
                assert(width > 0);
                assert(k <= count) by (nonlinear_arith)
                    requires
                        at + k * width <= at + count * width,
                        width > 0,
                ;
            } else if r.start + k * r.width > r.end {
                let w = r.width as int;
                assert(at == r.start + n * w) by (nonlinear_arith)
                    requires
                        at == r.start ==> n == 0,
                        at > r.start ==> at == r.start + n * w,
                        at >= r.start,
                ;
                assert(count > 0);
                let j = k - n;
                assert(r.start + k * w == at + j * w) by (nonlinear_arith)
                    requires
                        at == r.start + n * w,
                        j == k - n,
                ;
                assert(0 < j <= count) by (nonlinear_arith)
                    requires
                        at + j * w > r.end,
                        at <= r.end,
                        at + j * w <= at + count * w,
                        w > 0,
                ;
                assert(ri_before(s, 0, utf, at + j * width) == n + j);
            }
        }
    }
}

/// The units of `units` that start a character. The unit's 0 or 1 is
/// added, not branched on. A `wrapping_add` here, which LLVM vectorizes,
/// makes the DFA's UTF paths slower than this checked add does.
#[inline(always)]
fn count_starts<U: CodeUnit>(units: &[U]) -> (r: usize)
    ensures
        r <= units@.len(),
{
    let mut i = 0;
    let mut n: usize = 0;
    while i < units.len()
        invariant
            i <= units@.len(),
            n <= i,
        decreases units@.len() - i,
    {
        let start: usize = if units[i].is_continuation() {
            0
        } else {
            1
        };
        n += start;
        i += 1;
    }
    n
}

/// A word character for `\b`: the tables' word bit, or with UCP letters,
/// numbers, Mn and Pc.
pub(crate) fn is_word(c: u32, ucp: bool, tables: &Tables) -> bool {
    if ucp {
        has_property(c, UProp::Xwd)
    } else {
        u8::try_from(c).is_ok_and(|b: u8| tables.is_word(b))
    }
}

/// Upstream's `HSPACE_CASES`/`VSPACE_CASES` are classes in the IR; `\R`
/// needs the vertical ones by value.
pub(crate) fn is_bsr_unicode_only(c: u32) -> (r: bool)
    ensures
        r <==> (c == 0x0b || c == 0x0c || c == 0x85 || c == 0x2028 || c == 0x2029),
{
    matches!(c, 0x0b | 0x0c | 0x85 | 0x2028 | 0x2029)
}

} // verus!
