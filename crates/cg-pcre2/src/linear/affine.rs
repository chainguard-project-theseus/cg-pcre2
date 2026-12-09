//! Groups at a fixed distance from a match's ends (CAP,
//! verus/theorems/CAP1.md).
//!
//! In `\*\*(.+?)\*\*` group 1 starts two units after the match starts and
//! ends two units before it ends, in every match. When every group of a
//! pattern is like that, a search that wants groups needs only the
//! match's span: the match-only search (the dense DFA, or the lazy DFA
//! forward and reverse) finds it, and each group is arithmetic on it
//! ([`fill`]). No capture engine runs.
//!
//! [`analyse`] decides this from the `Hir` the automaton is built from,
//! and says for each group where its start and end are: a number of units
//! after the match's start ([`Edge::Start`]) or before its end
//! ([`Edge::End`]). The walk tracks, for each node it enters, where the
//! node starts and ends in those terms. A node's position is known from
//! the match's start when everything before it on its path has one width
//! in every match (the `Hir`'s `minimum_len` equals its `maximum_len`),
//! and from the match's end when everything after it does. A concatenation
//! passes positions to its parts through the widths of its other parts; a
//! group passes its own on; a repeat of exactly one passes its own on.
//!
//! It is exact, so it refuses rather than guesses:
//!
//! - a group in an alternation's branch (unset in the other branches) or
//!   in a repeat other than `{1}` (its last iteration's span is not a
//!   fixed distance from the ends), whatever its widths;
//! - a group whose start or end is known from neither end, as the second
//!   of two groups of variable width (`(a+)(b+)`);
//! - a pattern where some group is not set exactly once in every match
//!   ([`every_group_set`](super::every_group_set)), which is also where a
//!   tail `$`'s synthetic group or `(?|`'s shared numbers are.
//!
//! A separator places what a width cannot (#1288). In `(\w+)=(\S+)`
//! nothing before the `=` can match a `=`, so in every match it is the
//! first `=` from the match's start: group 1 ends there and group 2
//! starts one unit after it ([`Edge::Mark`]). A literal is a separator
//! when its first unit is ASCII and no part since a known place (the
//! concatenation's start, or the end of the last separator) can match
//! it; [`fill`]'s caller finds each separator by a scan of the match
//! ([`marks_at`]). A character past ASCII is encoded in units past it,
//! so a class's ASCII ranges say all it can match of ASCII.
//!
//! An alternation or repeat without groups is only a width: `(html|json)`
//! is four units in every match, so what follows it is still placed.
//! Lookaround, backreferences and `\K` never reach the linear engine
//! (`lower.rs`); its looks (`^`, `$`, `\b`) are zero units wide.
//!
//! The widths are the `Hir`'s, in code units, and the engines search the
//! same `Hir`, so a group's place in the span the search reports is where
//! the capture engine would have put it: a concatenation of parts each of
//! one width splits any match at the same offsets, whichever path
//! leftmost-first semantics chose inside a part of variable width, and
//! so does a separator, which every path puts at the same unit. That is
//! the seam S-cap-1 ([`super::cap_places`]); what is proved is the
//! arithmetic and the scans ([`fill`], [`marks_at`]) and that, given the
//! seam, they write the capture path's groups
//! ([`super::lemma_cap_pairs`]).

use regex_syntax::hir::{self, Hir, HirKind};
use vstd::prelude::*;

verus! {

/// Where one end of a group is in a match `begin..end`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Edge {
    /// `begin + k`.
    Start(usize),
    /// `end - k`.
    End(usize),
    /// `k` units after mark `j` ([`Mark`]).
    Mark(usize, usize),
}

/// A separator's place in a match: the first `unit` at or after `from`.
/// Nothing before the separator, back to `from`, can match `unit`, so
/// every path of the match puts it there (`(\w+)=(\S+)`'s `=`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Mark {
    /// Where the scan starts: [`Edge::Start`], or an earlier mark.
    pub(crate) from: Edge,
    /// The separator's first unit, ASCII.
    pub(crate) unit: u8,
}

/// The offset `e` names in a match `b..en`, kept inside it: `b + k`,
/// `en - k` or mark `j`'s offset in `mk` plus `k`, no further than the
/// match's other end. In every match the analysis is right about
/// (S-cap-1) the offset is inside, so the bound changes nothing; it keeps
/// a group inside the match whatever the edge.
pub(crate) open spec fn edge_pos(e: Edge, b: int, en: int, mk: Seq<int>) -> int {
    match e {
        Edge::Start(k) => if b + k <= en { b + k } else { en },
        Edge::End(k) => if en - k >= b { en - k } else { b },
        Edge::Mark(j, k) => if j < mk.len() && b <= mk[j as int] && mk[j as int] + k <= en { mk[j as int] + k } else { en },
    }
}

/// `v`'s offsets as integers.
pub(crate) open spec fn ints(v: Seq<usize>) -> Seq<int> {
    v.map_values(|x: usize| x as int)
}

/// The first `u` of `s` from `q` on, before `en`; `en` without one.
pub(crate) open spec fn scan(s: Seq<u8>, q: int, en: int, u: u8) -> int
    decreases en - q,
{
    if q < 0 || q >= en || q >= s.len() {
        en
    } else if s[q] == u {
        q
    } else {
        scan(s, q + 1, en, u)
    }
}

/// The offsets of `marks` in the match `b..en` of `s`, in order: each
/// mark's scan from its `from`, which may name an earlier mark.
pub(crate) open spec fn mark_offsets(marks: Seq<Mark>, s: Seq<u8>, b: int, en: int) -> Seq<int>
    decreases marks.len(),
{
    if marks.len() == 0 {
        Seq::empty()
    } else {
        let prev = mark_offsets(marks.drop_last(), s, b, en);
        prev.push(scan(s, edge_pos(marks.last().from, b, en, prev), en, marks.last().unit))
    }
}

impl Edge {
    /// [`edge_pos`]: the offset in the match `begin..end`, with the marks'
    /// offsets `mk`.
    #[inline(always)]
    pub(super) fn at(self, begin: usize, end: usize, mk: &[usize]) -> (r: usize)
        requires
            begin <= end,
        ensures
            r == edge_pos(self, begin as int, end as int, ints(mk@)),
            begin <= r <= end,
    {
        match self {
            Edge::Start(k) => if k <= end - begin { begin + k } else { end },
            Edge::End(k) => if k <= end - begin { end - k } else { begin },
            Edge::Mark(j, k) => {
                if j < mk.len() && begin <= mk[j] && mk[j] <= end && k <= end - mk[j] {
                    mk[j] + k
                } else {
                    end
                }
            },
        }
    }
}

/// [`scan`]: the first `u` of `s` from `from` on, before `end`.
#[inline(always)]
fn scan_at(s: &[u8], from: usize, end: usize, u: u8) -> (r: usize)
    requires
        from <= end <= s@.len(),
    ensures
        r as int == scan(s@, from as int, end as int, u),
        from <= r <= end,
{
    let mut q = from;
    while q < end && s[q] != u
        invariant
            from <= q <= end <= s@.len(),
            scan(s@, q as int, end as int, u) == scan(s@, from as int, end as int, u),
        decreases end - q,
    {
        q += 1;
    }
    q
}

/// Writes the offsets of `marks` in the match `begin..end` of `s` to
/// `out` ([`mark_offsets`]).
pub(super) fn marks_at(marks: &[Mark], s: &[u8], begin: usize, end: usize, out: &mut Vec<usize>)
    requires
        begin <= end <= s@.len(),
    ensures
        ints(final(out)@) == mark_offsets(marks@, s@, begin as int, end as int),
{
    out.clear();
    let mut i: usize = 0;
    while i < marks.len()
        invariant
            i <= marks@.len(),
            begin <= end <= s@.len(),
            ints(out@) == mark_offsets(marks@.subrange(0, i as int), s@, begin as int, end as int),
        decreases marks@.len() - i,
    {
        let m = marks[i];
        let from = m.from.at(begin, end, out.as_slice());
        let q = scan_at(s, from, end, m.unit);
        let ghost prev = out@;
        out.push(q);
        proof {
            let head = marks@.subrange(0, i + 1);
            assert(head.drop_last() =~= marks@.subrange(0, i as int));
            assert(head.last() == m);
            assert(ints(out@) =~= ints(prev).push(q as int));
        }
        i += 1;
    }
    assert(marks@.subrange(0, marks@.len() as int) =~= marks@);
}

/// The ovector `new` is `old` with pairs `1..` written from `edges` and
/// the span in pair 0, as many as fit ([`fill`]): pair `g` is
/// `edges[g - 1]`'s offsets ([`edge_pos`]); every other unit is `old`'s.
pub(crate) open spec fn filled(edges: Seq<[Edge; 2]>, mk: Seq<int>, old: Seq<usize>, new: Seq<usize>) -> bool {
    &&& old.len() >= 2
    &&& new.len() == old.len()
    &&& forall|g: int|
        1 <= g <= edges.len() && 2 * g + 1 < new.len() ==> #[trigger] new[2 * g] == edge_pos(
            edges[g - 1][0],
            old[0] as int,
            old[1] as int,
            mk,
        ) && new[2 * g + 1] == edge_pos(edges[g - 1][1], old[0] as int, old[1] as int, mk)
    &&& forall|i: int|
        0 <= i < new.len() && !(2 <= i && i / 2 <= edges.len() && 2 * (i / 2) + 1 < new.len())
            ==> #[trigger] new[i] == old[i]
}

/// Writes groups `1..` of the match in pair 0 (`ovector[0]..ovector[1]`)
/// from `edges`, as many as fit: [`filled`]. Each offset is inside the
/// match.
pub(super) fn fill(edges: &[[Edge; 2]], mk: &[usize], ovector: &mut [usize])
    requires
        old(ovector)@.len() >= 2,
        old(ovector)@[0] <= old(ovector)@[1],
    ensures
        filled(edges@, ints(mk@), old(ovector)@, final(ovector)@),
        forall|i: int|
            2 <= i < final(ovector)@.len() ==> old(ovector)@[0] <= #[trigger] final(ovector)@[i] <= old(
                ovector,
            )@[1] || final(ovector)@[i] == old(ovector)@[i],
{
    let begin = ovector[0];
    let end = ovector[1];
    let ghost before = ovector@;
    let mut g: usize = 0;
    // `at`: pair `g + 1`'s first unit.
    let mut at: usize = 2;
    while g < edges.len() && at < ovector.len() && ovector.len() - at > 1
        invariant
            g <= edges@.len(),
            at == 2 * g + 2,
            at <= ovector@.len(),
            ovector@.len() == before.len(),
            before.len() >= 2,
            begin == before[0],
            end == before[1],
            begin <= end,
            forall|h: int|
                1 <= h <= g && 2 * h + 1 < ovector@.len() ==> #[trigger] ovector@[2 * h] == edge_pos(edges@[h - 1][0], begin as int, end as int, ints(mk@)) && ovector@[2 * h + 1] == edge_pos(edges@[h - 1][1], begin as int, end as int, ints(mk@)),
            forall|i: int|
                0 <= i < ovector@.len() && !(2 <= i && i / 2 <= g && 2 * (i / 2) + 1 < ovector@.len())
                    ==> #[trigger] ovector@[i] == before[i],
            forall|i: int|
                2 <= i < ovector@.len() ==> begin <= #[trigger] ovector@[i] <= end || ovector@[i]
                    == before[i],
        decreases edges@.len() - g,
    {
        let pair = edges[g];
        let a0 = pair[0].at(begin, end, mk);
        let a1 = pair[1].at(begin, end, mk);
        let ghost prev = ovector@;
        ovector[at] = a0;
        ovector[at + 1] = a1;
        proof {
            assert(pair == edges@[g as int]);
            assert forall|i: int|
                0 <= i < ovector@.len() && !(2 <= i && i / 2 <= g + 1 && 2 * (i / 2) + 1 < ovector@.len())
                    implies #[trigger] ovector@[i] == before[i] by {
                if i == at || i == at + 1 {
                    assert(i / 2 == g + 1);
                }
                assert(ovector@[i] == prev[i]);
            }
            assert forall|h: int|
                1 <= h <= g + 1 && 2 * h + 1 < ovector@.len() implies #[trigger] ovector@[2 * h] == edge_pos(edges@[h - 1][0], begin as int, end as int, ints(mk@)) && ovector@[2 * h + 1] == edge_pos(edges@[h - 1][1], begin as int, end as int, ints(mk@)) by {
                if h == g + 1 {
                    assert(2 * h == at);
                } else {
                    assert(ovector@[2 * h] == prev[2 * h] && ovector@[2 * h + 1] == prev[2 * h + 1]);
                }
            }
            assert forall|i: int|
                2 <= i < ovector@.len() implies begin <= #[trigger] ovector@[i] <= end || ovector@[i]
                    == before[i] by {
                if i != at && i != at + 1 {
                    assert(ovector@[i] == prev[i]);
                }
            }
        }
        g += 1;
        at += 2;
    }
    proof {
        assert forall|g2: int|
            1 <= g2 <= edges@.len() && 2 * g2 + 1 < ovector@.len() implies #[trigger] ovector@[2 * g2]
            == edge_pos(edges@[g2 - 1][0], before[0] as int, before[1] as int, ints(mk@)) && ovector@[2 * g2 + 1]
            == edge_pos(edges@[g2 - 1][1], before[0] as int, before[1] as int, ints(mk@)) by {
            // The loop wrote every pair up to the first that does not fit,
            // and no later one fits either.
            if g2 > g as int {
                assert(g < edges@.len());
                assert(at + 1 >= ovector@.len());
                assert(2 * g2 + 1 >= at + 1);
                assert(false);
            } else {
                assert(ovector@[2 * g2] == edge_pos(edges@[g2 - 1][0], begin as int, end as int, ints(mk@)));
                assert(ovector@[2 * g2 + 1] == edge_pos(edges@[g2 - 1][1], begin as int, end as int, ints(mk@)));
            }
        }
        assert forall|i: int|
            0 <= i < ovector@.len() && !(2 <= i && i / 2 <= edges@.len() && 2 * (i / 2) + 1
                < ovector@.len()) implies #[trigger] ovector@[i] == before[i] by {
            if 2 <= i && i / 2 <= g && 2 * (i / 2) + 1 < ovector@.len() {
                assert(i / 2 <= edges@.len());
            }
        }
    }
}

/// A position known from the match's start (`s`: that many units after
/// it), from its end (`e`: that many units before it), from a mark (`m`:
/// that many units after mark `j`), any of them or none.
#[derive(Clone, Copy, Debug, Default)]
struct Pos {
    s: Option<usize>,
    e: Option<usize>,
    m: Option<(usize, usize)>,
}

/// No position known.
const NOWHERE: Pos = Pos { s: None, e: None, m: None };

impl Pos {
    /// `w` units after this position.
    #[allow(clippy::manual_map)] // Verus takes `match`, not a closure.
    fn plus(self, w: usize) -> Pos {
        Pos {
            s: match self.s {
                Some(s) => s.checked_add(w),
                None => None,
            },
            e: match self.e {
                Some(e) => e.checked_sub(w),
                None => None,
            },
            m: match self.m {
                Some((j, k)) => match k.checked_add(w) {
                    Some(x) => Some((j, x)),
                    None => None,
                },
                None => None,
            },
        }
    }

    /// `w` units before this position.
    #[allow(clippy::manual_map)] // Verus takes `match`, not a closure.
    fn minus(self, w: usize) -> Pos {
        Pos {
            s: match self.s {
                Some(s) => s.checked_sub(w),
                None => None,
            },
            e: match self.e {
                Some(e) => e.checked_add(w),
                None => None,
            },
            m: match self.m {
                Some((j, k)) => match k.checked_sub(w) {
                    Some(x) => Some((j, x)),
                    None => None,
                },
                None => None,
            },
        }
    }

    fn or(self, other: Pos) -> Pos {
        Pos {
            s: if self.s.is_some() { self.s } else { other.s },
            e: if self.e.is_some() { self.e } else { other.e },
            m: if self.m.is_some() { self.m } else { other.m },
        }
    }

    fn edge(self) -> Option<Edge> {
        match (self.s, self.e, self.m) {
            (Some(k), _, _) => Some(Edge::Start(k)),
            (None, Some(k), _) => Some(Edge::End(k)),
            (None, None, Some((j, k))) => Some(Edge::Mark(j, k)),
            (None, None, None) => None,
        }
    }
}

/// The units every match of `h` spans, when that is one number.
fn width(h: &Hir) -> Option<usize> {
    let p = h.properties();
    match (p.minimum_len(), p.maximum_len()) {
        (Some(a), Some(b)) => if a == b { Some(a) } else { None },
        _ => None,
    }
}

// regex-syntax's class ranges, read for the units a node may match
// (S-cap-4): callable, with no contract.
#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ hir::ClassBytes::ranges ](c: &hir::ClassBytes) -> &[hir::ClassBytesRange];

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ hir::ClassBytesRange::start ](r: &hir::ClassBytesRange) -> u8;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ hir::ClassBytesRange::end ](r: &hir::ClassBytesRange) -> u8;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ hir::ClassUnicode::ranges ](c: &hir::ClassUnicode) -> &[hir::ClassUnicodeRange];

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ hir::ClassUnicodeRange::start ](r: &hir::ClassUnicodeRange) -> char;

#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification[ hir::ClassUnicodeRange::end ](r: &hir::ClassUnicodeRange) -> char;

/// A literal's units: its one field, which Verus sees as opaque (S-cap-4).
#[verifier::external_body]
pub(super) fn literal_units(lit: &hir::Literal) -> &[u8] {
    &lit.0
}

/// The ASCII units a node may match, as bits: unit `u` is bit `u % 64`
/// of word `u / 64`.
type Ascii = [u64; 2];

/// Whether `a` holds the ASCII unit `u`.
fn has_unit(a: Ascii, u: u8) -> bool {
    if u >= 128 {
        return false;
    }
    let w = if u < 64 { a[0] } else { a[1] };
    w & (1u64 << ((u % 64) as u64)) != 0
}

/// `a` with the ASCII units of `lo..=hi`.
fn add_units(a: Ascii, lo: u32, hi: u32) -> Ascii {
    let (mut w0, mut w1) = (a[0], a[1]);
    let top = if hi < 127 { hi } else { 127 };
    let mut u = lo;
    while u <= top
        invariant
            top <= 127,
        decreases top + 1 - u,
    {
        let bit = 1u64 << ((u % 64) as u64);
        if u < 64 {
            w0 |= bit;
        } else {
            w1 |= bit;
        }
        u += 1;
    }
    [w0, w1]
}

/// The ASCII unit a separator starts with: the first of a literal's,
/// when it is ASCII.
#[allow(clippy::len_zero)] // Verus specifies `len`, not `is_empty`.
fn lead_unit(h: &Hir) -> Option<u8> {
    match h.kind() {
        HirKind::Literal(lit) => {
            let b = literal_units(lit);
            if b.len() != 0 && b[0] < 128 {
                Some(b[0])
            } else {
                None
            }
        },
        _ => None,
    }
}

/// [`units`]' walk: the ASCII units the leaves may match, within `fuel`
/// nodes, literal units and ranges. A literal is its units; a class is its ranges' ASCII
/// part, since a character past ASCII is encoded in units past it.
struct Units {
    bits: Ascii,
    fuel: u64,
}

impl hir::Visitor for Units {
    type Output = (Ascii, u64);

    type Err = ();

    fn finish(self) -> Result<(Ascii, u64), ()> {
        Ok((self.bits, self.fuel))
    }

    fn visit_pre(&mut self, h: &Hir) -> Result<(), ()> {
        if self.fuel == 0 {
            return Err(());
        }
        self.fuel -= 1;
        match h.kind() {
            HirKind::Literal(lit) => {
                let b = literal_units(lit);
                let mut i: usize = 0;
                while i < b.len()
                    invariant
                        i <= b@.len(),
                    decreases b@.len() - i,
                {
                    // Each unit costs fuel, so a literal walked again at
                    // each level of nesting stays within [`FUEL`].
                    if self.fuel == 0 {
                        return Err(());
                    }
                    self.fuel -= 1;
                    self.bits = add_units(self.bits, b[i] as u32, b[i] as u32);
                    i += 1;
                }
            },
            HirKind::Class(hir::Class::Bytes(c)) => {
                let r = c.ranges();
                let mut i: usize = 0;
                while i < r.len()
                    invariant
                        i <= r@.len(),
                    decreases r@.len() - i,
                {
                    if self.fuel == 0 {
                        return Err(());
                    }
                    self.fuel -= 1;
                    self.bits = add_units(self.bits, r[i].start() as u32, r[i].end() as u32);
                    i += 1;
                }
            },
            HirKind::Class(hir::Class::Unicode(c)) => {
                let r = c.ranges();
                let mut i: usize = 0;
                while i < r.len()
                    invariant
                        i <= r@.len(),
                    decreases r@.len() - i,
                {
                    if self.fuel == 0 {
                        return Err(());
                    }
                    self.fuel -= 1;
                    self.bits = add_units(self.bits, r[i].start() as u32, r[i].end() as u32);
                    i += 1;
                }
            },
            _ => {},
        }
        Ok(())
    }
}

/// The ASCII units `h` may match, or `None` once `fuel` (the analysis's,
/// so that it stays linear in the pattern) runs out.
fn units(h: &Hir, fuel: &mut u64) -> Option<Ascii> {
    match hir::visit(h, Units { bits: [0, 0], fuel: *fuel }) {
        Ok((bits, left)) => {
            *fuel = left;
            Some(bits)
        },
        Err(_) => {
            *fuel = 0;
            None
        },
    }
}

/// The nodes, literal units and ranges the analysis reads to find
/// separators, in all: each costs at most 128 steps (`add_units`).
pub(super) const FUEL: u64 = 1 << 20;

/// Where each part of a concatenation of `parts` starts and ends, from
/// the concatenation's `start` and `end`, through the widths of the
/// parts around it. A literal part whose place neither end gives, and
/// whose first unit no part before it can match back to a known place
/// (the concatenation's start, or an earlier separator's end), is a
/// separator: a new [`Mark`] in `marks` places it and what follows it.
#[allow(clippy::ptr_arg)] // Verus reads `HirKind::Concat`'s `Vec`.
#[allow(clippy::manual_map, clippy::match_like_matches_macro)] // Verus takes `match`, not a closure or `matches!`.
fn part_places(parts: &Vec<Hir>, start: Pos, end: Pos, marks: &mut Vec<Mark>, fuel: &mut u64) -> (r: Vec<(Pos, Pos)>)
    ensures
        r@.len() == parts@.len(),
{
    let n = parts.len();
    // after[k]: the width of parts k.. (after[n] is 0).
    let mut after: Vec<Option<usize>> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            after@.len() == k,
        decreases n - k,
    {
        after.push(None);
        k += 1;
    }
    after.push(None);
    after.set(n, Some(0));
    let mut k = n;
    // Whether some part could be a separator.
    let mut leads = false;
    while k > 0
        invariant
            k <= n,
            after@.len() == n + 1,
            parts@.len() == n,
        decreases k,
    {
        k -= 1;
        let w = match (width(&parts[k]), after[k + 1]) {
            (Some(w), Some(a)) => w.checked_add(a),
            _ => None,
        };
        after.set(k, w);
        if lead_unit(&parts[k]).is_some() {
            leads = true;
        }
    }
    let mut out: Vec<(Pos, Pos)> = Vec::new();
    let mut before: Option<usize> = Some(0);
    // Where the scan for the next separator starts, and the ASCII units
    // the parts since then may match.
    let mut base: Option<Edge> = if !leads {
        None
    } else {
        match (start.s, start.m) {
            (Some(k), _) => Some(Edge::Start(k)),
            (None, Some((j, k))) => Some(Edge::Mark(j, k)),
            (None, None) => None,
        }
    };
    let mut seen: Ascii = [0, 0];
    // The part's start from a mark.
    let mut cur: Option<(usize, usize)> = start.m;
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            out@.len() == k,
            after@.len() == n + 1,
            parts@.len() == n,
        decreases n - k,
    {
        let w = width(&parts[k]);
        let a = after[k + 1];
        let mut s = NOWHERE;
        let mut e = NOWHERE;
        if let Some(b) = before {
            s = s.or(start.plus(b));
            if let Some(w) = w {
                if let Some(bw) = b.checked_add(w) {
                    e = e.or(start.plus(bw));
                }
            }
        }
        if let Some(a) = a {
            e = e.or(end.minus(a));
            if let Some(w) = w {
                if let Some(aw) = a.checked_add(w) {
                    s = s.or(end.minus(aw));
                }
            }
        }
        let mut made = false;
        if s.s.is_none() && s.e.is_none() && s.m.is_none() && cur.is_none() {
            if let Some(from) = base {
                if let Some(u) = lead_unit(&parts[k]) {
                    if !has_unit(seen, u) {
                        let j = marks.len();
                        cur = Some((j, 0));
                        marks.push(Mark { from, unit: u });
                        made = true;
                        // The parts before it end there, back over those
                        // of no width. (A group of no width also starts
                        // there: its node places its start from its end.)
                        let mut i = k;
                        while i > 0
                            invariant
                                i <= k < n,
                                out@.len() == k,
                                parts@.len() == n,
                            decreases i,
                        {
                            i -= 1;
                            let (ps, mut pe) = out[i];
                            if pe.m.is_none() {
                                pe.m = Some((j, 0));
                            }
                            out.set(i, (ps, pe));
                            let zero = match width(&parts[i]) {
                                Some(0) => true,
                                _ => false,
                            };
                            if !zero {
                                break;
                            }
                        }
                    }
                }
            }
        }
        if s.m.is_none() {
            s.m = cur;
        }
        let next = match (s.m, w) {
            (Some((j, o)), Some(w)) => match o.checked_add(w) {
                Some(x) => Some((j, x)),
                None => None,
            },
            _ => None,
        };
        if e.m.is_none() {
            e.m = next;
        }
        out.push((s, e));
        if made {
            // The scan for the next separator starts past this one.
            base = match next {
                Some((j, o)) => Some(Edge::Mark(j, o)),
                None => None,
            };
            seen = [0, 0];
        } else if base.is_some() {
            match units(&parts[k], fuel) {
                Some(u) => {
                    seen = [seen[0] | u[0], seen[1] | u[1]];
                },
                None => {
                    base = None;
                },
            }
        }
        cur = e.m;
        before = match (before, w) {
            (Some(b), Some(w)) => b.checked_add(w),
            _ => None,
        };
        k += 1;
    }
    out
}

/// A node [`Walk`] has entered: where its children start and end (one
/// per child, in order; none for a node whose children hold no group),
/// and which child it is in.
struct Frame {
    kids: Vec<(Pos, Pos)>,
    at: usize,
}

/// [`analyse`]'s walk, over regex-syntax's `visit` (its own heap stack,
/// so a deep `Hir` does not recurse): `out[i]` is group `i + 1`'s edges
/// once its node is entered, `marks` the separators they name, and
/// `fuel` what is left for finding them ([`FUEL`]). It fails (and the
/// analysis refuses) on a group it cannot place.
struct Walk {
    out: Vec<Option<[Edge; 2]>>,
    frames: Vec<Frame>,
    marks: Vec<Mark>,
    fuel: u64,
}

impl Walk {
    /// Where the node being entered starts and ends: its parent's
    /// [`Frame`] says, or it is the whole match.
    fn place(&self) -> (Pos, Pos) {
        let n = self.frames.len();
        if n == 0 {
            return (Pos { s: Some(0), e: None, m: None }, Pos { s: None, e: Some(0), m: None });
        }
        let top = &self.frames[n - 1];
        if top.at < top.kids.len() {
            top.kids[top.at]
        } else {
            (NOWHERE, NOWHERE)
        }
    }
}

impl hir::Visitor for Walk {
    type Output = (Vec<Option<[Edge; 2]>>, Vec<Mark>);

    type Err = ();

    fn finish(self) -> Result<(Vec<Option<[Edge; 2]>>, Vec<Mark>), ()> {
        Ok((self.out, self.marks))
    }

    fn visit_pre(&mut self, h: &Hir) -> Result<(), ()> {
        let (start, end) = self.place();
        let mut kids: Vec<(Pos, Pos)> = Vec::new();
        // A part with no groups is only its width, which its parent read.
        if h.properties().explicit_captures_len() != 0 {
            match h.kind() {
                HirKind::Capture(c) => {
                    // A group of one width is placed by either of its ends.
                    let (start, end) = match width(&c.sub) {
                        Some(w) => (start.or(end.minus(w)), end.or(start.plus(w))),
                        None => (start, end),
                    };
                    let i = c.index as usize;
                    if i == 0 || i > self.out.len() {
                        return Err(());
                    }
                    if self.out[i - 1].is_some() {
                        return Err(());
                    }
                    let edges = match (start.edge(), end.edge()) {
                        (Some(a), Some(b)) => [a, b],
                        _ => return Err(()),
                    };
                    self.out.set(i - 1, Some(edges));
                    kids.push((start, end));
                },
                HirKind::Concat(parts) => {
                    kids = part_places(parts, start, end, &mut self.marks, &mut self.fuel);
                },
                HirKind::Repetition(r) => {
                    if r.min == 1 && r.max == Some(1) {
                        kids.push((start, end));
                    } else {
                        return Err(());
                    }
                },
                // A group in a branch.
                _ => return Err(()),
            }
        }
        self.frames.push(Frame { kids, at: 0 });
        Ok(())
    }

    fn visit_post(&mut self, _h: &Hir) -> Result<(), ()> {
        self.frames.pop();
        Ok(())
    }

    fn visit_concat_in(&mut self) -> Result<(), ()> {
        if let Some(mut top) = self.frames.pop() {
            top.at = top.at.saturating_add(1);
            self.frames.push(top);
        }
        Ok(())
    }
}

/// For each group `1..=captures` of `hir`, where its start and end are
/// in every match, with the separators those name, or `None` when some
/// group's are not placed (see the module's documentation).
/// `every_group_set` is [`every_group_set`](super::every_group_set)'s
/// answer for `hir`.
#[allow(clippy::question_mark)] // Verus takes `match`, not `?`.
pub(super) fn analyse(hir: &Hir, captures: u32, every_group_set: bool) -> Option<(Vec<[Edge; 2]>, Vec<Mark>)> {
    if captures == 0 || !every_group_set {
        return None;
    }
    let n = captures as usize;
    let mut out: Vec<Option<[Edge; 2]>> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            out@.len() == k,
        decreases n - k,
    {
        out.push(None);
        k += 1;
    }
    let (placed, marks) = match hir::visit(hir, Walk { out, frames: Vec::new(), marks: Vec::new(), fuel: FUEL }) {
        Ok(p) => p,
        Err(_) => return None,
    };
    let mut edges: Vec<[Edge; 2]> = Vec::new();
    let mut k: usize = 0;
    while k < placed.len()
        invariant
            k <= placed@.len(),
        decreases placed@.len() - k,
    {
        match placed[k] {
            Some(e) => edges.push(e),
            None => return None,
        }
        k += 1;
    }
    // Separators no edge names cost a scan and place nothing.
    let mut named = false;
    let mut k: usize = 0;
    while k < edges.len()
        invariant
            k <= edges@.len(),
        decreases edges@.len() - k,
    {
        let pair = edges[k];
        if let Edge::Mark(_, _) = pair[0] {
            named = true;
        }
        if let Edge::Mark(_, _) = pair[1] {
            named = true;
        }
        k += 1;
    }
    if !named {
        return Some((edges, Vec::new()));
    }
    Some((edges, marks))
}

} // verus!
