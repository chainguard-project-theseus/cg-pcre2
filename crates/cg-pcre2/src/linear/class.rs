//! Character sets for the linear engine: an IR [`ClassSet`] as the plain
//! ranges a `regex-syntax` class needs (design 4.4).
//!
//! The set's meaning is the IR's ([`ClassSet::contains`]), so the ranges
//! are exact. Without UTF the domain is 0..=0xff, read from the set's
//! bitmap of those characters. In UTF mode a property is expanded from
//! runs of code points that share a property record, built once per
//! process, as the IR's own class algebra does (`cg-pcre2-syntax`
//! `ir/class.rs`); the three properties that depend on the code point
//! itself (`Any`, `Xuc`, `Xsp`/`Xps`) have their own ranges.

// Verus does not support `while let` or let chains, so the verified code
// here writes them as `loop` with `let`-`else` and as nested `if`s.
#![allow(clippy::while_let_loop, clippy::collapsible_if)]

use std::sync::OnceLock;

use super::lower::Build;
#[cfg(verus_keep_ghost)]
use super::lower::{hir_depth, hirs_le};
use crate::compile::work::Meter;
use crate::vm::callout::boxed;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::normal;
use cg_pcre2_syntax::ir::{
    ClassSet, Ir, NodeKind, PropItem, Property, complement_counted, normalize, normalize_counted,
};
use cg_pcre2_unicode::has_property;
use cg_pcre2_unicode::props::{self, CategoryGroup, GeneralCategory, Record};
use regex_syntax::hir::{ClassBytes, ClassBytesRange, ClassUnicode, ClassUnicodeRange, Hir};
use vstd::prelude::*;

verus! {

/// Inclusive ranges, sorted and merged.
type Ranges = Vec<(u32, u32)>;

pub(crate) const MAX_UNICODE: u32 = 0x10_ffff;

/// The characters `Xuc` adds outside the record tests (`has_property`).
const XUC: [(u32, u32); 5] = [
    (0x24, 0x24),
    (0x40, 0x40),
    (0x60, 0x60),
    (0xa0, 0xd7ff),
    (0xe000, MAX_UNICODE),
];

/// The white space `Xsp` and `Xps` add to the Z group (upstream's
/// `HSPACE_CASES` and `VSPACE_CASES`).
const SPACE: [(u32, u32); 11] = [
    (0x09, 0x0d),
    (0x20, 0x20),
    (0x85, 0x85),
    (0xa0, 0xa0),
    (0x1680, 0x1680),
    (0x180e, 0x180e),
    (0x2000, 0x200a),
    (0x2028, 0x2029),
    (0x202f, 0x202f),
    (0x205f, 0x205f),
    (0x3000, 0x3000),
];

/// Every range is non-empty.
pub(super) open spec fn ok(s: Seq<(u32, u32)>) -> bool {
    forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k].0 <= s[k].1
}

/// PW10: the most ranges a normalized list of code points has
/// ([`lemma_normal_len`]): each range starts at least two past the start
/// of the one before, so at most `0x10FFFF / 2 + 1`. Every property's
/// ranges ([`prop_ranges`]) and every list [`ranges`] makes are within it.
pub(crate) open spec fn list_max() -> nat {
    0x8_8000
}

/// The `i`th range of a normalized list starts at `2 i` or later.
proof fn lemma_normal_start(s: Seq<(u32, u32)>, max: u32, i: int)
    requires
        normal(s, max),
        0 <= i < s.len(),
    ensures
        s[i].0 >= 2 * i,
    decreases i,
{
    if i > 0 {
        lemma_normal_start(s, max, i - 1);
        assert(s[i - 1].1 + 1 < s[i].0);
    }
}

/// A normalized list within the code points has at most [`list_max`]
/// ranges.
proof fn lemma_normal_len(s: Seq<(u32, u32)>)
    requires
        normal(s, MAX_UNICODE),
    ensures
        s.len() <= list_max(),
{
    if s.len() > 0 {
        lemma_normal_start(s, MAX_UNICODE, s.len() - 1);
        assert(s[s.len() - 1].1 <= MAX_UNICODE);
    }
}

/// PW10: the most steps `normalize_counted` (`cg-pcre2-syntax`) takes
/// for `n` ranges: its check that they are sorted and its merge, one per
/// range each, and PW8's heap sort.
pub(crate) open spec fn norm_bound(n: int) -> int {
    2 * n + cg_pcre2_syntax::sort::sort_bound(n)
}

/// PW10: the most steps [`ranges_counted`] takes for a set of `r` ranges
/// and `p` property items. Without UTF: the bitmap's
/// ([`ClassSet::bitmap_below_256_counted`]) and the scan's 256 rounds.
/// In UTF mode: one per range copied, for each property item its round,
/// a complement and an append of its ranges ([`list_max`] each, and one
/// more for the complement), then a normalize and a complement of the
/// at most [`ranges_len`] ranges collected.
pub(crate) open spec fn ranges_cost(r: int, p: int, utf: bool) -> int {
    if utf {
        r + p * (2 * list_max() + 2) + norm_bound(ranges_len(r, p)) + ranges_len(r, p)
    } else {
        cg_pcre2_syntax::ir::bitmap_bound(r, p) + 256
    }
}

/// The terms of [`ranges_cost`] are not negative.
pub(crate) proof fn lemma_ranges_cost(r: int, p: int)
    requires
        0 <= r,
        0 <= p,
    ensures
        0 <= p * (2 * list_max() + 2),
        0 <= p * (list_max() + 1),
        0 <= cg_pcre2_syntax::sort::sort_bound(ranges_len(r, p)),
        0 <= ranges_cost(r, p, true),
        0 <= ranges_cost(r, p, false),
{
    let l = list_max() as int;
    assert(0 <= p * (2 * l + 2) && 0 <= p * (l + 1)) by (nonlinear_arith)
        requires
            0 <= p,
            0 <= l,
    ;
    cg_pcre2_syntax::sort::lemma_sort_bound_mono(0, ranges_len(r, p));
}

/// PW10: the most ranges [`ranges_counted`] collects in UTF mode before
/// it normalizes: the set's ranges, and for each property item at most
/// [`list_max`] and one.
pub(crate) open spec fn ranges_len(r: int, p: int) -> int {
    r + p * (list_max() + 1)
}

/// A run of code points with the same property record: its first code
/// point and the record.
type Run = (u32, &'static Record);

/// The runs' starts go up strictly from 0, within the code points.
spec fn runs_ok(s: Seq<Run>) -> bool {
    &&& s.len() <= MAX_UNICODE + 1
    &&& s.len() > 0 ==> s[0].0 == 0
    &&& forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k].0 <= MAX_UNICODE
    &&& forall|k: int| 0 < k < s.len() ==> s[k - 1].0 < #[trigger] s[k].0
}

/// Where run `k` of `s` ends (exclusive): the next run's first code point,
/// or past the last code point.
spec fn run_end(s: Seq<Run>, k: int) -> int {
    if k + 1 < s.len() {
        s[k + 1].0 as int
    } else {
        MAX_UNICODE + 1
    }
}

/// Every code point of run `k` of `s` has the run's record.
spec fn run_exact(s: Seq<Run>, k: int) -> bool {
    forall|x: int| s[k].0 <= x < run_end(s, k) ==> #[trigger] props::spec_props(x as u32) == *s[k].1
}

/// There is a run, and every run of `s` is [`run_exact`]: the runs give
/// every code point's record.
spec fn runs_exact(s: Seq<Run>) -> bool {
    &&& s.len() > 0
    &&& forall|k: int| 0 <= k < s.len() ==> #[trigger] run_exact(s, k)
}

/// The runs from 0 to 0x10FFFF, from the property table's block walk
/// ([`props::record_runs`]: one look per distinct block, not one per code
/// point), each with the record of every code point it spans. `None` if
/// memory ran out.
fn build_runs() -> (r: Option<Box<[Run]>>)
    ensures
        r matches Some(rs) ==> runs_ok(rs@) && runs_exact(rs@),
{
    let mut runs: Vec<Run> = Vec::new();
    // (A `for run in record_runs()` loop.)
    let mut walk = props::record_runs();
    while let Some(run) = walk.next_run()
        invariant_except_break
            walk.wf(),
            runs@.len() == 0 ==> walk.fresh(),
            runs@.len() > 0 ==> runs@.last().0 < walk.at(),
            runs@.len() > 0 ==> walk.start() == runs@.last().0 && *runs@.last().1 == props::spec_props(
                runs@.last().0,
            ),
        invariant
            runs@.len() > 0 ==> runs@[0].0 == 0,
            runs@.len() > 0 ==> runs@.len() <= runs@.last().0 + 1,
            forall|k: int| 0 <= k < runs@.len() ==> #[trigger] runs@[k].0 <= MAX_UNICODE,
            forall|k: int| 0 < k < runs@.len() ==> runs@[k - 1].0 < #[trigger] runs@[k].0,
            forall|k: int| 0 <= k < runs@.len() - 1 ==> #[trigger] run_exact(runs@, k),
        ensures
            runs@.len() > 0,
            runs_exact(runs@),
        decreases 0x11_0080 - walk.at(),
    {
        proof {
            walk.lemma_at_bounded();
        }
        runs.try_reserve(1).ok()?;
        let ghost before = runs@;
        runs.push(run);
        proof {
            // The run before this one ends where this one starts.
            assert forall|k: int| 0 <= k < runs@.len() - 1 implies #[trigger] run_exact(runs@, k) by {
                assert(runs@[k] == before[k]);
                if k + 1 < before.len() {
                    assert(run_end(runs@, k) == run_end(before, k));
                    assert(run_exact(before, k));
                } else {
                    assert(run_end(runs@, k) == run.0);
                    assert forall|x: int| runs@[k].0 <= x < run_end(runs@, k) implies #[trigger] props::spec_props(
                        x as u32,
                    ) == *runs@[k].1 by {
                        assert(props::spec_props(x as u32) == props::spec_props(before.last().0));
                    }
                }
            }
        }
    }
    Some(boxed(runs))
}

/// The runs, built once per process ([`build_runs`]).
///
/// Trusted (verus/theorems/CS2.md, S-s4-6): `OnceLock::get_or_init` returns
/// what `build_runs` built.
#[verifier::external_body]
fn runs() -> (r: Option<&'static [Run]>)
    ensures
        r matches Some(rs) ==> runs_ok(rs@) && runs_exact(rs@),
{
    static RUNS: OnceLock<Option<Box<[Run]>>> = OnceLock::new();
    crate::lazy::get_or_init(&RUNS, build_runs).as_deref()
}

/// The code points with `prop`, normalized. `None` if memory ran out.
pub(crate) fn build_prop(prop: Property) -> (r: Option<Box<[(u32, u32)]>>)
    ensures
        r matches Some(v) ==> normal(v@, MAX_UNICODE) && exact_for(v@, prop),
{
    let mut v: Ranges = Vec::new();
    let ghost e = v@;
    expand_prop(prop, &mut v)?;
    let ghost u = v@;
    normalize(&mut v, MAX_UNICODE);
    proof {
        assert forall|x: int| 0 <= x <= MAX_UNICODE implies #[trigger] cg_pcre2_syntax::ir::covers(v@, x)
            == props::spec_has_property(x as u32, prop) by {
            assert(cg_pcre2_syntax::ir::covers(u, x) == (cg_pcre2_syntax::ir::covers(e, x) || props::spec_has_property(
                x as u32,
                prop,
            )));
            assert(!cg_pcre2_syntax::ir::covers(e, x));
        }
    }
    Some(boxed(v))
}

/// Up to the last code point, `v` covers exactly the code points with
/// `prop`.
pub(crate) open spec fn exact_for(v: Seq<(u32, u32)>, prop: Property) -> bool {
    forall|x: int| 0 <= x <= MAX_UNICODE ==> #[trigger] cg_pcre2_syntax::ir::covers(v, x) == props::spec_has_property(x as u32, prop)
}

/// Normalized ranges that cover exactly the code points with `prop` hold
/// exactly its ASCII code points ([`ascii_in`]).
proof fn lemma_ascii_in_of_exact(v: Seq<(u32, u32)>, prop: Property)
    requires
        normal(v, MAX_UNICODE),
        exact_for(v, prop),
    ensures
        ascii_in(v, prop),
{
    assert forall|y: u32| y < 0x80 implies (#[trigger] cg_pcre2_syntax::ir::covers(v, y as int)) == props::spec_has_property(
        y,
        prop,
    ) by {
        assert((y as int) as u32 == y);
    }
    lemma_ascii_in_of_covers(v, prop);
}

/// How many values each property enum has (its `from_u8` gives `Some`
/// exactly below this; `cells_cover_every_property` checks it).
const GROUPS: usize = 7;
const CATEGORIES: usize = 30;
const SCRIPTS: usize = 175;
const BIDI_CLASSES: usize = 23;
const BOOL_PROPS: usize = 57;

/// The seven properties without a value, then each kind's values in turn.
const CELLS_LEN: usize = 7 + GROUPS + CATEGORIES + 2 * SCRIPTS + BIDI_CLASSES + BOOL_PROPS;

/// `base + v`, if `v` is below the kind's count `n`.
fn slot(base: usize, v: u8, n: usize) -> Option<usize> {
    let v = usize::from(v);
    if v < n { base.checked_add(v) } else { None }
}

/// `prop`'s cell in [`prop_ranges`]: one-to-one, below `CELLS_LEN`.
fn cell_of(prop: Property) -> Option<usize> {
    let groups = 7;
    let categories = groups + GROUPS;
    let scripts = categories + CATEGORIES;
    let extensions = scripts + SCRIPTS;
    let bidi = extensions + SCRIPTS;
    let bools = bidi + BIDI_CLASSES;
    match prop {
        Property::Any => Some(0),
        Property::LAmp => Some(1),
        Property::Xan => Some(2),
        Property::Xps => Some(3),
        Property::Xsp => Some(4),
        Property::Xuc => Some(5),
        Property::Xwd => Some(6),
        Property::Group(g) => slot(groups, g as u8, GROUPS),
        Property::Category(c) => slot(categories, c as u8, CATEGORIES),
        Property::Script(s) => slot(scripts, s as u8, SCRIPTS),
        Property::ScriptExtensions(s) => slot(extensions, s as u8, SCRIPTS),
        Property::Bidi(b) => slot(bidi, b as u8, BIDI_CLASSES),
        Property::Bool(b) => slot(bools, b as u8, BOOL_PROPS),
    }
}

/// [`category_in`], in specifications.
pub(super) open spec fn spec_category_in(prop: Property, c: GeneralCategory) -> bool {
    match prop {
        Property::Group(g) => c.spec_group() == g,
        Property::LAmp => c == GeneralCategory::Lu || c == GeneralCategory::Ll || c == GeneralCategory::Lt,
        Property::Xan => c.spec_group() == CategoryGroup::L || c.spec_group() == CategoryGroup::N,
        Property::Xwd => c.spec_group() == CategoryGroup::L || c.spec_group() == CategoryGroup::N || c
            == GeneralCategory::Mn || c == GeneralCategory::Pc,
        _ => false,
    }
}

/// On the properties that are unions of categories, [`spec_category_in`]
/// at a code point's category is `cg_pcre2_unicode`'s definition of the
/// property there, so the categories [`category_in`] picks are the
/// property's by that definition, not by a copy of it.
pub(super) proof fn lemma_category_in_def(cp: u32, prop: Property)
    requires
        prop is Group || prop is LAmp || prop is Xan || prop is Xwd,
    ensures
        props::spec_has_property_def(cp, prop) == spec_category_in(prop, props::spec_props(cp).category),
{
}

/// Category `c`'s discriminant, its table's index in
/// `prop_static::category_tables` (`category_table`).
pub(super) open spec fn category_index(c: GeneralCategory) -> int {
    match c {
        GeneralCategory::Cc => 0,
        GeneralCategory::Cf => 1,
        GeneralCategory::Cn => 2,
        GeneralCategory::Co => 3,
        GeneralCategory::Cs => 4,
        GeneralCategory::Ll => 5,
        GeneralCategory::Lm => 6,
        GeneralCategory::Lo => 7,
        GeneralCategory::Lt => 8,
        GeneralCategory::Lu => 9,
        GeneralCategory::Mc => 10,
        GeneralCategory::Me => 11,
        GeneralCategory::Mn => 12,
        GeneralCategory::Nd => 13,
        GeneralCategory::Nl => 14,
        GeneralCategory::No => 15,
        GeneralCategory::Pc => 16,
        GeneralCategory::Pd => 17,
        GeneralCategory::Pe => 18,
        GeneralCategory::Pf => 19,
        GeneralCategory::Pi => 20,
        GeneralCategory::Po => 21,
        GeneralCategory::Ps => 22,
        GeneralCategory::Sc => 23,
        GeneralCategory::Sk => 24,
        GeneralCategory::Sm => 25,
        GeneralCategory::So => 26,
        GeneralCategory::Zl => 27,
        GeneralCategory::Zp => 28,
        GeneralCategory::Zs => 29,
    }
}

/// [`category_index`] names `c`'s table.
pub(super) proof fn lemma_category_index(c: GeneralCategory)
    ensures
        0 <= category_index(c) < 30,
        GeneralCategory::spec_from_u8(category_index(c) as u8) == Some(c),
{
    match c {
        GeneralCategory::Cc => {},
        GeneralCategory::Cf => {},
        GeneralCategory::Cn => {},
        GeneralCategory::Co => {},
        GeneralCategory::Cs => {},
        GeneralCategory::Ll => {},
        GeneralCategory::Lm => {},
        GeneralCategory::Lo => {},
        GeneralCategory::Lt => {},
        GeneralCategory::Lu => {},
        GeneralCategory::Mc => {},
        GeneralCategory::Me => {},
        GeneralCategory::Mn => {},
        GeneralCategory::Nd => {},
        GeneralCategory::Nl => {},
        GeneralCategory::No => {},
        GeneralCategory::Pc => {},
        GeneralCategory::Pd => {},
        GeneralCategory::Pe => {},
        GeneralCategory::Pf => {},
        GeneralCategory::Pi => {},
        GeneralCategory::Po => {},
        GeneralCategory::Ps => {},
        GeneralCategory::Sc => {},
        GeneralCategory::Sk => {},
        GeneralCategory::Sm => {},
        GeneralCategory::So => {},
        GeneralCategory::Zl => {},
        GeneralCategory::Zp => {},
        GeneralCategory::Zs => {},
    }
}

/// For a union of categories, over the category tables, an ASCII code
/// point is in the union just when it has the property: exactly one table
/// holds it, its own category's (each table holds exactly the ASCII code
/// points of its category, `lemma_category_ascii`), and that category is
/// picked just when the code point has the property
/// ([`lemma_category_in_def`]). `t` is `prop_static::category_tables`',
/// proved to be the consts.
pub(super) proof fn lemma_union_ascii(prop: Property, t: Seq<&[(u32, u32)]>, x: u32)
    requires
        prop is Group || prop is LAmp || prop is Xan || prop is Xwd,
        t.len() == 30,
        forall|i: int| 0 <= i < 30 ==> (#[trigger] t[i])@ == super::prop_static::category_table(i),
        x < 0x80,
    ensures
        categories_cover(prop, t, x as int) == props::spec_has_property(x, prop),
{
    let c = props::spec_props(x).category;
    let ci = category_index(c);
    lemma_category_index(c);
    props::lemma_has_property_def(x, prop);
    props::lemma_has_property_def(x, Property::Category(c));
    lemma_category_in_def(x, prop);
    // The code point's own category's table holds it.
    super::prop_static::lemma_category_ascii(ci);
    assert(t[ci]@ == super::prop_static::category_table(ci));
    lemma_ascii_in(t[ci]@, Property::Category(c), x);
    if props::spec_has_property(x, prop) {
        assert(picked(prop, ci));
        assert(cg_pcre2_syntax::ir::covers(t[ci]@, x as int));
        assert(picked_cover(prop, t, 256, x as int));
    }
    if categories_cover(prop, t, x as int) {
        // A picked table that holds it is its own category's.
        let i = choose|i: int|
            0 <= i < 256 && i < t.len() && picked(prop, i) && #[trigger] cg_pcre2_syntax::ir::covers(t[i]@, x as int);
        let d = GeneralCategory::spec_from_u8(i as u8)->0;
        super::prop_static::lemma_category_ascii(i);
        assert(t[i]@ == super::prop_static::category_table(i));
        lemma_ascii_out(t[i]@, Property::Category(d), x);
        props::lemma_has_property_def(x, Property::Category(d));
        assert(d == c);
        assert(spec_category_in(prop, c));
    }
}

/// Ranges that cover exactly a union's tables ([`build_from_categories`]'
/// contract, over `category_tables`) cover an ASCII code point just when it has
/// the property.
proof fn lemma_union_ranges_ascii(prop: Property, t: Seq<&[(u32, u32)]>, v: Seq<(u32, u32)>, x: u32)
    requires
        prop is Group || prop is LAmp || prop is Xan || prop is Xwd,
        t.len() == 30,
        forall|i: int| 0 <= i < 30 ==> (#[trigger] t[i])@ == super::prop_static::category_table(i),
        forall|y: int| 0 <= y <= MAX_UNICODE ==> (#[trigger] cg_pcre2_syntax::ir::covers(v, y) == categories_cover(prop, t, y)),
        x < 0x80,
    ensures
        cg_pcre2_syntax::ir::covers(v, x as int) == props::spec_has_property(x, prop),
{
    lemma_union_ascii(prop, t, x);
    assert(cg_pcre2_syntax::ir::covers(v, x as int) == categories_cover(prop, t, x as int));
}

/// Category `i` (by its discriminant) is one of `prop`'s.
pub(super) open spec fn picked(prop: Property, i: int) -> bool {
    &&& 0 <= i < 256
    &&& GeneralCategory::spec_from_u8(i as u8) matches Some(c) && spec_category_in(prop, c)
}

/// Some table among the first `n` of `t` (`t[i]`, category `i`'s ranges)
/// whose category is one of `prop`'s holds `x`.
pub(super) open spec fn picked_cover(prop: Property, t: Seq<&[(u32, u32)]>, n: int, x: int) -> bool {
    exists|i: int| 0 <= i < n && i < t.len() && picked(prop, i) && #[trigger] cg_pcre2_syntax::ir::covers(t[i]@, x)
}

/// The code points of `prop`, a union of categories, by the categories'
/// tables `t`: some table whose category is one of `prop`'s holds `x`.
pub(super) open spec fn categories_cover(prop: Property, t: Seq<&[(u32, u32)]>, x: int) -> bool {
    picked_cover(prop, t, 256, x)
}

/// Some table of `h` holds `x`.
spec fn heads_cover(h: Seq<&[(u32, u32)]>, x: int) -> bool {
    exists|k: int| 0 <= k < h.len() && #[trigger] cg_pcre2_syntax::ir::covers(h[k]@, x)
}

/// Some table of `h` holds `x` in the ranges taken from it (`p[k]` of
/// table `k`).
spec fn taken_cover(h: Seq<&[(u32, u32)]>, p: Seq<usize>, x: int) -> bool {
    exists|k: int| 0 <= k < h.len() && k < p.len() && #[trigger] cg_pcre2_syntax::ir::covers(h[k]@.take(p[k] as int), x)
}

/// How many ranges of the tables `h` are not yet taken (`p[k]` of table
/// `k` are).
spec fn left(h: Seq<&[(u32, u32)]>, p: Seq<usize>) -> int
    decreases h.len(),
{
    if h.len() == 0 || p.len() != h.len() {
        0
    } else {
        left(h.drop_last(), p.drop_last()) + (h.last()@.len() - p.last())
    }
}

/// Taking one more range of table `b` leaves one fewer.
proof fn lemma_left_step(h: Seq<&[(u32, u32)]>, p: Seq<usize>, b: int)
    requires
        p.len() == h.len(),
        0 <= b < h.len(),
        p[b] < h[b]@.len() <= usize::MAX,
    ensures
        left(h, p.update(b, (p[b] + 1) as usize)) == left(h, p) - 1,
    decreases h.len(),
{
    let q = p.update(b, (p[b] + 1) as usize);
    if b == h.len() - 1 {
        assert(q.drop_last() =~= p.drop_last());
        assert(q.last() == p[b] + 1);
    } else {
        assert(q.drop_last() =~= p.drop_last().update(b, (p[b] + 1) as usize));
        assert(q.last() == p.last());
        assert(h.drop_last()[b] == h[b]);
        lemma_left_step(h.drop_last(), p.drop_last(), b);
    }
}

/// With nothing taken past a table's end, none are left below zero, and
/// none left means every table is taken to its end.
proof fn lemma_left_zero(h: Seq<&[(u32, u32)]>, p: Seq<usize>)
    requires
        p.len() == h.len(),
        forall|k: int| 0 <= k < p.len() ==> #[trigger] p[k] <= h[k]@.len(),
    ensures
        left(h, p) >= 0,
        left(h, p) == 0 ==> forall|k: int| 0 <= k < p.len() ==> #[trigger] p[k] == h[k]@.len(),
    decreases h.len(),
{
    if h.len() > 0 {
        let (h0, p0) = (h.drop_last(), p.drop_last());
        assert forall|k: int| 0 <= k < p0.len() implies #[trigger] p0[k] <= h0[k]@.len() by {
            assert(p0[k] == p[k] && h0[k] == h[k]);
        }
        lemma_left_zero(h0, p0);
        if left(h, p) == 0 {
            assert forall|k: int| 0 <= k < p.len() implies #[trigger] p[k] == h[k]@.len() by {
                if k < p0.len() {
                    assert(p0[k] == p[k] && h0[k] == h[k]);
                }
            }
        }
    }
}

/// A table pushed with nothing taken adds its ranges to those left.
proof fn lemma_left_push(h: Seq<&[(u32, u32)]>, p: Seq<usize>, t: &[(u32, u32)])
    requires
        p.len() == h.len(),
    ensures
        left(h.push(t), p.push(0usize)) == left(h, p) + t@.len(),
{
    assert(h.push(t).drop_last() =~= h);
    assert(p.push(0usize).drop_last() =~= p);
}

/// Category `n` considered: the heads hold the picked tables' code points
/// below `n + 1`.
proof fn lemma_pick_step(prop: Property, t: Seq<&[(u32, u32)]>, h: Seq<&[(u32, u32)]>, h2: Seq<&[(u32, u32)]>, n: int)
    requires
        0 <= n,
        forall|x: int| #[trigger] heads_cover(h, x) == picked_cover(prop, t, n, x),
        picked(prop, n) ==> n < t.len() && h2 == h.push(t[n]),
        !picked(prop, n) ==> h2 == h,
    ensures
        forall|x: int| #[trigger] heads_cover(h2, x) == picked_cover(prop, t, n + 1, x),
{
    assert forall|x: int| #[trigger] heads_cover(h2, x) == picked_cover(prop, t, n + 1, x) by {
        assert(heads_cover(h, x) == picked_cover(prop, t, n, x));
        if heads_cover(h2, x) {
            let k = choose|k: int| 0 <= k < h2.len() && #[trigger] cg_pcre2_syntax::ir::covers(h2[k]@, x);
            if k < h.len() {
                assert(h2[k] == h[k]);
                assert(heads_cover(h, x));
                let i = choose|i: int|
                    0 <= i < n && i < t.len() && picked(prop, i) && #[trigger] cg_pcre2_syntax::ir::covers(t[i]@, x);
                assert(cg_pcre2_syntax::ir::covers(t[i]@, x));
            } else {
                assert(h2[k] == t[n]);
                assert(cg_pcre2_syntax::ir::covers(t[n]@, x));
            }
        }
        if picked_cover(prop, t, n + 1, x) {
            let i = choose|i: int|
                0 <= i < n + 1 && i < t.len() && picked(prop, i) && #[trigger] cg_pcre2_syntax::ir::covers(t[i]@, x);
            if i < n {
                assert(picked_cover(prop, t, n, x));
                let k = choose|k: int| 0 <= k < h.len() && #[trigger] cg_pcre2_syntax::ir::covers(h[k]@, x);
                assert(h2[k] == h[k]);
                assert(cg_pcre2_syntax::ir::covers(h2[k]@, x));
            } else {
                assert(h2[h.len() as int] == t[n]);
                assert(cg_pcre2_syntax::ir::covers(h2[h.len() as int]@, x));
            }
        }
    }
}

/// No category from the 30th on is one of `prop`'s: its tables below 30
/// are all of them.
proof fn lemma_picked_all(prop: Property, t: Seq<&[(u32, u32)]>, h: Seq<&[(u32, u32)]>)
    requires
        forall|x: int| #[trigger] heads_cover(h, x) == picked_cover(prop, t, 30, x),
    ensures
        forall|x: int| #[trigger] heads_cover(h, x) == categories_cover(prop, t, x),
{
    assert forall|x: int| #[trigger] heads_cover(h, x) == categories_cover(prop, t, x) by {
        assert(heads_cover(h, x) == picked_cover(prop, t, 30, x));
        if picked_cover(prop, t, 256, x) {
            let i = choose|i: int|
                0 <= i < 256 && i < t.len() && picked(prop, i) && #[trigger] cg_pcre2_syntax::ir::covers(t[i]@, x);
            assert(i < 30);
            assert(picked_cover(prop, t, 30, x));
        }
        if picked_cover(prop, t, 30, x) {
            let i = choose|i: int|
                0 <= i < 30 && i < t.len() && picked(prop, i) && #[trigger] cg_pcre2_syntax::ir::covers(t[i]@, x);
            assert(picked_cover(prop, t, 256, x));
        }
    }
}

/// One more range of table `b` taken, pushed onto `out`.
proof fn lemma_take_step(h: Seq<&[(u32, u32)]>, p: Seq<usize>, out: Seq<(u32, u32)>, b: int)
    requires
        p.len() == h.len(),
        0 <= b < h.len(),
        p[b] < h[b]@.len() <= usize::MAX,
        forall|x: int| #[trigger] cg_pcre2_syntax::ir::covers(out, x) == taken_cover(h, p, x),
    ensures
        forall|x: int|
            #[trigger] cg_pcre2_syntax::ir::covers(out.push(h[b]@[p[b] as int]), x) == taken_cover(
                h,
                p.update(b, (p[b] + 1) as usize),
                x,
            ),
{
    let r = h[b]@[p[b] as int];
    let q = p.update(b, (p[b] + 1) as usize);
    let s = h[b]@.take(p[b] as int);
    assert(h[b]@.take(q[b] as int) =~= s.push(r));
    cg_pcre2_syntax::ir::lemma_covers_push(out, r);
    cg_pcre2_syntax::ir::lemma_covers_push(s, r);
    assert forall|x: int| #[trigger] cg_pcre2_syntax::ir::covers(out.push(r), x) == taken_cover(h, q, x) by {
        assert(cg_pcre2_syntax::ir::covers(out, x) == taken_cover(h, p, x));
        assert(cg_pcre2_syntax::ir::covers(out.push(r), x) == (cg_pcre2_syntax::ir::covers(out, x)
            || cg_pcre2_syntax::ir::in_range(r, x)));
        assert(cg_pcre2_syntax::ir::covers(s.push(r), x) == (cg_pcre2_syntax::ir::covers(s, x)
            || cg_pcre2_syntax::ir::in_range(r, x)));
        if taken_cover(h, q, x) {
            let k = choose|k: int|
                0 <= k < h.len() && k < q.len() && #[trigger] cg_pcre2_syntax::ir::covers(h[k]@.take(q[k] as int), x);
            if k != b {
                assert(q[k] == p[k]);
                assert(taken_cover(h, p, x));
            } else if cg_pcre2_syntax::ir::covers(s, x) {
                assert(taken_cover(h, p, x));
            }
        }
        if taken_cover(h, p, x) {
            let k = choose|k: int|
                0 <= k < h.len() && k < p.len() && #[trigger] cg_pcre2_syntax::ir::covers(h[k]@.take(p[k] as int), x);
            if k != b {
                assert(q[k] == p[k]);
            }
            assert(cg_pcre2_syntax::ir::covers(h[k]@.take(q[k] as int), x));
        }
        if cg_pcre2_syntax::ir::in_range(r, x) {
            assert(cg_pcre2_syntax::ir::covers(h[b]@.take(q[b] as int), x));
        }
    }
}

/// Every table taken to its end: what was taken is what the tables hold.
proof fn lemma_taken_all(h: Seq<&[(u32, u32)]>, p: Seq<usize>)
    requires
        p.len() == h.len(),
        forall|k: int| 0 <= k < p.len() ==> #[trigger] p[k] == h[k]@.len(),
    ensures
        forall|x: int| #[trigger] taken_cover(h, p, x) == heads_cover(h, x),
{
    assert forall|x: int| #[trigger] taken_cover(h, p, x) == heads_cover(h, x) by {
        if taken_cover(h, p, x) {
            let k = choose|k: int|
                0 <= k < h.len() && k < p.len() && #[trigger] cg_pcre2_syntax::ir::covers(h[k]@.take(p[k] as int), x);
            assert(h[k]@.take(p[k] as int) =~= h[k]@);
        }
        if heads_cover(h, x) {
            let k = choose|k: int| 0 <= k < h.len() && #[trigger] cg_pcre2_syntax::ir::covers(h[k]@, x);
            assert(h[k]@.take(p[k] as int) =~= h[k]@);
            assert(cg_pcre2_syntax::ir::covers(h[k]@.take(p[k] as int), x));
        }
    }
}

/// Whether category `c`'s code points are in `prop`, for the properties
/// that are unions of categories: a group, `L&`, `Xan` and `Xwd`
/// (`has_property`'s tests of the record's category).
fn category_in(prop: Property, c: GeneralCategory) -> (r: bool)
    ensures
        r == spec_category_in(prop, c),
{
    match prop {
        Property::Group(g) => c.group() == g,
        Property::LAmp => matches!(c, GeneralCategory::Lu | GeneralCategory::Ll | GeneralCategory::Lt),
        Property::Xan => matches!(c.group(), CategoryGroup::L | CategoryGroup::N),
        Property::Xwd => {
            matches!(c.group(), CategoryGroup::L | CategoryGroup::N) || matches!(c, GeneralCategory::Mn | GeneralCategory::Pc)
        },
        _ => false,
    }
}

/// The code points of `prop`, a union of categories ([`category_in`]),
/// from the categories' tables (`tables[c]`, category `c`'s ranges),
/// normalized. The tables are merged in code point order: the categories
/// are disjoint and each table is sorted, so `normalize` finds them in
/// order and does not sort. `None` if memory ran out. Proved: the result
/// is `normal`, and its code points are the union of the tables whose
/// categories are `prop`'s ([`categories_cover`]).
fn build_from_categories(prop: Property, tables: &[&[(u32, u32)]]) -> (r: Option<Box<[(u32, u32)]>>)
    requires
        forall|k: int| 0 <= k < tables@.len() ==> ok(#[trigger] tables@[k]@),
    ensures
        r matches Some(v) ==> normal(v@, MAX_UNICODE),
        r matches Some(v) ==> forall|x: int|
            0 <= x <= MAX_UNICODE ==> (#[trigger] cg_pcre2_syntax::ir::covers(v@, x) == categories_cover(
                prop,
                tables@,
                x,
            )),
{
    // The tables in `prop`, with how far each is taken.
    let mut heads: Vec<&[(u32, u32)]> = Vec::new();
    let mut pos: Vec<usize> = Vec::new();
    let mut total: usize = 0;
    let mut v: u8 = 0;
    loop
        invariant
            forall|k: int| 0 <= k < tables@.len() ==> ok(#[trigger] tables@[k]@),
            heads@.len() == pos@.len(),
            forall|k: int| 0 <= k < heads@.len() ==> ok(#[trigger] heads@[k]@),
            forall|k: int| 0 <= k < pos@.len() ==> #[trigger] pos@[k] == 0,
            v <= 30,
            total == left(heads@, pos@),
            forall|x: int| #[trigger] heads_cover(heads@, x) == picked_cover(prop, tables@, v as int, x),
        ensures
            heads@.len() == pos@.len(),
            forall|k: int| 0 <= k < heads@.len() ==> ok(#[trigger] heads@[k]@),
            forall|k: int| 0 <= k < pos@.len() ==> #[trigger] pos@[k] == 0,
            total == left(heads@, pos@),
            forall|x: int| #[trigger] heads_cover(heads@, x) == categories_cover(prop, tables@, x),
        decreases 256 - v,
    {
        let c = match GeneralCategory::from_u8(v) {
            Some(c) => c,
            None => {
                proof {
                    lemma_picked_all(prop, tables@, heads@);
                }
                break;
            },
        };
        let ghost h0 = heads@;
        let ghost p0 = pos@;
        if category_in(prop, c) {
            let h = tables.get(v as usize)?;
            total = total.checked_add(h.len())?;
            heads.push(h);
            pos.push(0);
            proof {
                lemma_left_push(h0, p0, h);
            }
        }
        proof {
            lemma_pick_step(prop, tables@, h0, heads@, v as int);
        }
        if v == u8::MAX {
            break;
        }
        v += 1;
    }
    let mut out: Ranges = Vec::new();
    out.try_reserve(total).ok()?;
    proof {
        lemma_left_zero(heads@, pos@);
        assert forall|x: int| #[trigger] cg_pcre2_syntax::ir::covers(out@, x) == taken_cover(heads@, pos@, x) by {
            if taken_cover(heads@, pos@, x) {
                let k = choose|k: int|
                    0 <= k < heads@.len() && k < pos@.len() && #[trigger] cg_pcre2_syntax::ir::covers(
                        heads@[k]@.take(pos@[k] as int),
                        x,
                    );
                assert(heads@[k]@.take(0) =~= Seq::<(u32, u32)>::empty());
            }
        }
    }
    // Each round takes the head that starts lowest, one range a round; the
    // heads hold `total` ranges.
    let mut rounds: usize = 0;
    while rounds < total
        invariant
            ok(out@),
            heads@.len() == pos@.len(),
            forall|k: int| 0 <= k < heads@.len() ==> ok(#[trigger] heads@[k]@),
            forall|k: int| 0 <= k < pos@.len() ==> #[trigger] pos@[k] <= heads@[k]@.len(),
            rounds <= total,
            left(heads@, pos@) == total - rounds,
            rounds == total ==> forall|k: int| 0 <= k < pos@.len() ==> #[trigger] pos@[k] == heads@[k]@.len(),
            forall|x: int| #[trigger] cg_pcre2_syntax::ir::covers(out@, x) == taken_cover(heads@, pos@, x),
        ensures
            forall|k: int| 0 <= k < pos@.len() ==> #[trigger] pos@[k] == heads@[k]@.len(),
        decreases total - rounds,
    {
        let mut best: usize = heads.len();
        let mut k: usize = 0;
        while k < heads.len()
            invariant
                heads@.len() == pos@.len(),
                forall|j: int| 0 <= j < pos@.len() ==> #[trigger] pos@[j] <= heads@[j]@.len(),
                best == heads@.len() || (best < heads@.len() && pos@[best as int] < heads@[best as int]@.len()),
                best == heads@.len() ==> forall|j: int| 0 <= j < k ==> #[trigger] pos@[j] == heads@[j]@.len(),
                k <= heads@.len(),
            decreases heads@.len() - k,
        {
            let h = heads[k];
            let p = pos[k];
            if p < h.len() {
                if best == heads.len() || h[p].0 < heads[best][pos[best]].0 {
                    best = k;
                }
            }
            k += 1;
        }
        if best == heads.len() {
            break;
        }
        let h = heads[best];
        let p = pos[best];
        let ghost o0 = out@;
        let ghost p0 = pos@;
        out.push(h[p]);
        pos.set(best, p + 1);
        rounds += 1;
        proof {
            lemma_take_step(heads@, p0, o0, best as int);
            lemma_left_step(heads@, p0, best as int);
            lemma_left_zero(heads@, pos@);
        }
    }
    let ghost o1 = out@;
    normalize(&mut out, MAX_UNICODE);
    proof {
        lemma_taken_all(heads@, pos@);
        assert forall|x: int| 0 <= x <= MAX_UNICODE implies (#[trigger] cg_pcre2_syntax::ir::covers(out@, x)
            == categories_cover(prop, tables@, x)) by {
            assert(cg_pcre2_syntax::ir::covers(o1, x) == taken_cover(heads@, pos@, x));
            assert(taken_cover(heads@, pos@, x) == heads_cover(heads@, x));
            assert(heads_cover(heads@, x) == categories_cover(prop, tables@, x));
        }
    }
    Some(boxed(out))
}

/// [`normal`] within the code points, from the `k`th range on, by
/// recursion so that a generated table's is evaluable: each range is
/// non-empty and ends at or below 0x10FFFF, and the next one starts past
/// it and not next to it.
pub(super) open spec fn normal_from(t: Seq<(u32, u32)>, k: int) -> bool
    decreases t.len() - k,
{
    if 0 <= k < t.len() {
        &&& t[k].0 <= t[k].1
        &&& t[k].1 <= 0x10_ffff
        &&& k + 1 < t.len() ==> t[k].1 + 1 < t[k + 1].0
        &&& normal_from(t, k + 1)
    } else {
        true
    }
}

/// [`normal_from`] at one range.
proof fn lemma_normal_from_at(t: Seq<(u32, u32)>, k: int, i: int)
    requires
        normal_from(t, k),
        0 <= k <= i < t.len(),
    ensures
        t[i].0 <= t[i].1,
        t[i].1 <= 0x10_ffff,
        i + 1 < t.len() ==> t[i].1 + 1 < t[i + 1].0,
    decreases i - k,
{
    if k < i {
        lemma_normal_from_at(t, k + 1, i);
    }
}

/// Under [`normal_from`], any later range starts past an earlier one and
/// not next to it.
proof fn lemma_normal_from_apart(t: Seq<(u32, u32)>, i: int, j: int)
    requires
        normal_from(t, 0),
        0 <= i < j < t.len(),
    ensures
        t[i].1 + 1 < t[j].0,
    decreases j - i,
{
    lemma_normal_from_at(t, 0, j - 1);
    if i + 1 < j {
        lemma_normal_from_apart(t, i, j - 1);
    }
}

/// [`normal_from`] from the first range is [`normal`] within the code
/// points.
pub(super) proof fn lemma_normal_from(t: Seq<(u32, u32)>)
    requires
        normal_from(t, 0),
    ensures
        normal(t, 0x10_ffff),
{
    assert forall|i: int| 0 <= i < t.len() implies (#[trigger] t[i]).0 <= t[i].1 && t[i].1 <= 0x10_ffff by {
        lemma_normal_from_at(t, 0, i);
    }
    assert forall|i: int, j: int| 0 <= i < j < t.len() implies (#[trigger] t[i]).1 + 1 < (#[trigger] t[j]).0 by {
        lemma_normal_from_apart(t, i, j);
    }
}

/// `prop`'s ranges. A general category's or a script's are its generated
/// table (`prop_static.rs`, by `category` and `script`), proved normalized
/// and to hold exactly the ASCII code points with the property; any other
/// property's are [`cached_ranges`]', and a union of categories' hold
/// exactly its ASCII code points too ([`union_ranges`]).
fn prop_ranges(prop: Property) -> (r: Option<&'static [(u32, u32)]>)
    ensures
        r matches Some(v) ==> normal(v@, MAX_UNICODE),
        prop is Category ==> (r matches Some(v) && ascii_in(v@, prop)),
        prop is Script ==> (r matches Some(v) && ascii_in(v@, prop)),
        r matches Some(v) ==> ascii_in(v@, prop),
        !(prop is Category || prop is Script || prop is Group || prop is LAmp || prop is Xan || prop is Xwd) ==> (
        r matches Some(v) ==> exact_for(v@, prop)),
{
    match prop {
        Property::Category(c) => Some(super::prop_static::category(c)),
        Property::Script(s) => Some(super::prop_static::script(s)),
        _ => {
            let r = cached_ranges(prop);
            proof {
                if r is Some && !(prop is Group || prop is LAmp || prop is Xan || prop is Xwd) {
                    lemma_ascii_in_of_exact(r->0@, prop);
                }
            }
            r
        },
    }
}

/// A union of categories' ranges ([`category_in`]), built from the
/// category tables ([`build_from_categories`] over
/// `prop_static::category_tables`, each proved to be its category's const):
/// normalized, and holding exactly the ASCII code points with the property
/// ([`lemma_union_ranges_ascii`]). `None` if memory ran out.
fn union_ranges(prop: Property) -> (r: Option<Box<[(u32, u32)]>>)
    requires
        prop is Group || prop is LAmp || prop is Xan || prop is Xwd,
    ensures
        r matches Some(v) ==> normal(v@, MAX_UNICODE) && ascii_in(v@, prop),
{
    let tables = super::prop_static::category_tables();
    proof {
        assert forall|k: int| 0 <= k < tables@.len() implies ok(#[trigger] tables@[k]@) by {
            lemma_normal_ok(tables@[k]@, MAX_UNICODE);
        }
    }
    let r = build_from_categories(prop, &tables);
    proof {
        if r is Some {
            let v = r->0;
            assert forall|x: u32| x < 0x80 implies (#[trigger] cg_pcre2_syntax::ir::covers(v@, x as int))
                == props::spec_has_property(x, prop) by {
                lemma_union_ranges_ascii(prop, tables@, v@, x);
            }
            lemma_ascii_in_of_covers(v@, prop);
        }
    }
    r
}

/// The ranges of `prop`, neither a general category nor a script: a union
/// of categories by [`union_ranges`], any other property from the property
/// runs ([`build_prop`]). Each is built once per process.
///
/// Trusted (verus/theorems/CS2.md, S-s4-24): `OnceLock::get_or_init` returns
/// what was built for the cell's property; `cell_of` gives each property its
/// own cell. The builders are verified; their contracts are this one's.
#[verifier::external_body]
pub(super) fn cached_ranges(prop: Property) -> (r: Option<&'static [(u32, u32)]>)
    ensures
        r matches Some(v) ==> normal(v@, MAX_UNICODE),
        (prop is Group || prop is LAmp || prop is Xan || prop is Xwd) ==> (r matches Some(v) ==> ascii_in(v@, prop)),
        !(prop is Group || prop is LAmp || prop is Xan || prop is Xwd) ==> (r matches Some(v) ==> exact_for(v@, prop)),
{
    type Cell = OnceLock<Option<Box<[(u32, u32)]>>>;
    static CELLS: [Cell; CELLS_LEN] = [const { OnceLock::new() }; CELLS_LEN];
    crate::lazy::get_or_init(CELLS.get(cell_of(prop)?)?, || match prop {
            Property::Group(_) | Property::LAmp | Property::Xan | Property::Xwd => union_ranges(prop),
            _ => build_prop(prop),
        })
        .as_deref()
}

/// The multi-unit UTF-8 lead units a pattern's leading class must begin
/// its members with for [`leads_wide`].
const WIDE_LEADS: usize = 16;

/// The UTF-8 lead unit of code point `cp`.
fn lead_unit(cp: u32) -> u32 {
    if cp < 0x80 {
        cp
    } else if cp < 0x800 {
        0xc0 | (cp >> 6)
    } else if cp < 0x1_0000 {
        0xe0 | (cp >> 12)
    } else {
        0xf0 | (cp >> 18)
    }
}

/// The ranges a class with no ASCII member may have and still not count
/// as wide ([`wide`]).
const HIGH_RANGES: usize = 8;

/// Whether the code points of `ranges` begin with [`WIDE_LEADS`] or more
/// distinct multi-unit lead units (`C0` and up), unless the class has no
/// ASCII member and at most [`HIGH_RANGES`] ranges. Such a class's start
/// loops on every ASCII unit, a run (`dense::Exit::High`), and its tables
/// are small (git grep's `[^\x00-\x7f]+`, #1266). A property class's many
/// ranges make tables that cost more to build than a few searches save
/// (`\p{Mn}+`: a first search over a 278 KB C file took 0.55 ms on the
/// meta engine, 0.92 ms with the build).
// Verus specifies neither `clamp` nor `u64`'s `|=`.
#[allow(clippy::manual_clamp, clippy::assign_op_pattern)]
fn wide(ranges: &[(u32, u32)]) -> bool {
    let mut seen: u64 = 0;
    let mut count: usize = 0;
    let mut low = false;
    let mut i: usize = 0;
    while i < ranges.len()
        invariant
            count <= WIDE_LEADS,
        decreases ranges@.len() - i,
    {
        let (lo, hi) = ranges[i];
        if lo < 0x80 {
            low = true;
        }
        let mut b = lead_unit(lo);
        if b < 0xc0 {
            b = 0xc0;
        }
        if b > 0xf8 {
            b = 0xf8;
        }
        let top = lead_unit(hi);
        while b <= top && b < 0xf8 && count < WIDE_LEADS
            invariant
                count <= WIDE_LEADS,
                0xc0 <= b <= 0xf8,
            decreases 0xf8 - b,
        {
            let bit: u64 = 1u64 << (b - 0xc0);
            if seen & bit == 0 {
                seen = seen | bit;
                count += 1;
            }
            b += 1;
        }
        i += 1;
    }
    count >= WIDE_LEADS && (low || ranges.len() > HIGH_RANGES)
}

/// Whether a UTF pattern `ir` starts with a class (through groups,
/// captures, atomic groups, repeats taken at least once and the first item
/// of a concatenation) whose code points begin with [`WIDE_LEADS`] or more
/// distinct multi-unit lead units ([`wide`]). Every such unit leaves the
/// dense DFA's unanchored start state, so that start is no run (or, for a
/// property class with no ASCII member, a run whose tables cost more than
/// they save), and a search that can walk the tables only from a run start
/// would never walk them (`dense::build_for`).
// `len() == 0`, which Verus specifies, over `is_empty`.
#[allow(clippy::len_zero)]
pub(super) fn leads_wide(ir: &Ir) -> bool {
    let mut id = ir.root;
    let mut fuel: usize = ir.nodes.len();
    while fuel > 0
        decreases fuel,
    {
        fuel -= 1;
        let node = match ir.get(id) {
            Some(n) => n,
            None => return false,
        };
        match &node.kind {
            NodeKind::Group(c) => id = *c,
            NodeKind::Atomic(c) => id = *c,
            NodeKind::Capture { child, .. } => id = *child,
            NodeKind::Repeat(r) => {
                if r.min == 0 {
                    return false;
                }
                id = r.child;
            },
            NodeKind::Concat(v) => {
                if v.len() == 0 {
                    return false;
                }
                id = v[0];
            },
            NodeKind::Class(set) => {
                return match ranges(set, true) {
                    Some(v) => wide(&v),
                    None => false,
                };
            },
            NodeKind::Property(p) => {
                let set = ClassSet { ranges: Vec::new(), props: vec![*p], negated: false };
                return match ranges(&set, true) {
                    Some(v) => wide(&v),
                    None => false,
                };
            },
            _ => return false,
        }
    }
    false
}

/// Appends `src` to `out`; `None` if memory ran out. Into an empty `out`
/// the result is `src` itself. PW10: one step per range of `src`.
fn append(out: &mut Ranges, src: &[(u32, u32)], Tracked(m): Tracked<&mut Meter>) -> (r: Option<()>)
    requires
        ok(old(out)@),
        ok(src@),
    ensures
        ok(final(out)@),
        r is Some && old(out)@.len() == 0 ==> final(out)@ == src@,
        r is Some ==> final(out)@ == old(out)@ + src@,
        final(m).n <= old(m).n + src@.len(),
{
    let ghost start = out@;
    out.try_reserve(src.len()).ok()?;
    let mut k: usize = 0;
    while k < src.len()
        invariant
            ok(out@),
            ok(src@),
            k <= src@.len(),
            out@ == start + src@.subrange(0, k as int),
            m.n <= old(m).n + k,
        decreases src@.len() - k,
    {
        proof {
            m.n = m.n + 1;
        }
        out.push(src[k]);
        k += 1;
        proof {
            assert(src@.subrange(0, k as int) == src@.subrange(0, k - 1) + seq![src@[k - 1]]);
        }
    }
    proof {
        assert(src@.subrange(0, src@.len() as int) == src@);
    }
    Some(())
}

/// `a + b` covers what `a` or `b` covers.
proof fn lemma_covers_append(a: Seq<(u32, u32)>, b: Seq<(u32, u32)>)
    ensures
        forall|x: int| #[trigger] cg_pcre2_syntax::ir::covers(a + b, x) == (cg_pcre2_syntax::ir::covers(a, x)
            || cg_pcre2_syntax::ir::covers(b, x)),
{
    assert forall|x: int| #[trigger] cg_pcre2_syntax::ir::covers(a + b, x) == (cg_pcre2_syntax::ir::covers(a, x)
        || cg_pcre2_syntax::ir::covers(b, x)) by {
        if cg_pcre2_syntax::ir::covers(a + b, x) {
            let i = choose|i: int| 0 <= i < (a + b).len() && #[trigger] cg_pcre2_syntax::ir::in_range((a + b)[i], x);
            if i < a.len() {
                assert(cg_pcre2_syntax::ir::in_range(a[i], x));
            } else {
                assert(cg_pcre2_syntax::ir::in_range(b[i - a.len()], x));
            }
        }
        if cg_pcre2_syntax::ir::covers(a, x) {
            let i = choose|i: int| 0 <= i < a.len() && #[trigger] cg_pcre2_syntax::ir::in_range(a[i], x);
            assert(cg_pcre2_syntax::ir::in_range((a + b)[i], x));
        }
        if cg_pcre2_syntax::ir::covers(b, x) {
            let i = choose|i: int| 0 <= i < b.len() && #[trigger] cg_pcre2_syntax::ir::in_range(b[i], x);
            assert(cg_pcre2_syntax::ir::in_range((a + b)[i + a.len()], x));
        }
    }
}

/// An item of `props`' first `j + 1` passes for `c` when one of its first
/// `j` does or item `j` does.
proof fn lemma_props_take(props: Seq<PropItem>, j: int, c: u32)
    requires
        0 <= j < props.len(),
    ensures
        cg_pcre2_syntax::ir::props_hold(props.take(j + 1), c) == (cg_pcre2_syntax::ir::props_hold(props.take(j), c)
            || props[j].spec_holds(c)),
{
    let a = props.take(j);
    let b = props.take(j + 1);
    if cg_pcre2_syntax::ir::props_hold(b, c) {
        let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i]).spec_holds(c);
        if i < j {
            assert(a[i] == b[i]);
        }
    }
    if cg_pcre2_syntax::ir::props_hold(a, c) {
        let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]).spec_holds(c);
        assert(b[i] == a[i]);
    }
    if props[j].spec_holds(c) {
        assert(b[j] == props[j]);
    }
}

/// A normalized list (`cg-pcre2-syntax`'s `normal`) has no empty range.
proof fn lemma_normal_ok(s: Seq<(u32, u32)>, max: u32)
    requires
        normal(s, max),
    ensures
        ok(s),
{
}

} // verus!

verus! {

/// Appends `(lo, hi)` to `out`; `None` if memory ran out.
fn add(out: &mut Ranges, lo: u32, hi: u32) -> (r: Option<()>)
    requires
        lo <= hi,
        ok(old(out)@),
    ensures
        ok(final(out)@),
        r is Some ==> final(out)@ == old(out)@.push((lo, hi)),
{
    out.try_reserve(1).ok()?;
    out.push((lo, hi));
    Some(())
}

/// The code points up to the last that `out` covers are those `o` covers
/// and those below `b` with `prop`.
spec fn covered_below(out: Seq<(u32, u32)>, o: Seq<(u32, u32)>, prop: Property, b: int) -> bool {
    forall|x: int|
        0 <= x <= MAX_UNICODE ==> #[trigger] cg_pcre2_syntax::ir::covers(out, x) == (cg_pcre2_syntax::ir::covers(o, x) || (
        x < b && props::spec_has_property(x as u32, prop)))
}

/// A property other than `Any`, `Xuc`, `Xps` and `Xsp` is a test of the
/// record: two code points with the same record agree on it.
proof fn lemma_record_test(x: u32, y: u32, prop: Property)
    requires
        props::spec_props(x) == props::spec_props(y),
        !(prop is Xuc || prop is Xps || prop is Xsp),
    ensures
        props::spec_has_property(x, prop) == props::spec_has_property(y, prop),
{
    broadcast use props::lemma_has_property_def;

}

/// [`XUC`] covers exactly the code points `Xuc` names outside the record
/// tests.
proof fn lemma_xuc_covers(x: int)
    requires
        0 <= x <= MAX_UNICODE,
    ensures
        cg_pcre2_syntax::ir::covers(XUC@, x) == (x == 0x24 || x == 0x40 || x == 0x60 || (0xa0 <= x <= 0xd7ff) || x
            >= 0xe000),
{
    let t = XUC@;
    if x == 0x24 {
        assert(cg_pcre2_syntax::ir::in_range(t[0], x));
    } else if x == 0x40 {
        assert(cg_pcre2_syntax::ir::in_range(t[1], x));
    } else if x == 0x60 {
        assert(cg_pcre2_syntax::ir::in_range(t[2], x));
    } else if 0xa0 <= x <= 0xd7ff {
        assert(cg_pcre2_syntax::ir::in_range(t[3], x));
    } else if x >= 0xe000 {
        assert(cg_pcre2_syntax::ir::in_range(t[4], x));
    } else if cg_pcre2_syntax::ir::covers(t, x) {
        let i = choose|i: int| 0 <= i < t.len() && #[trigger] cg_pcre2_syntax::ir::in_range(t[i], x);
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
    }
}

/// [`SPACE`] covers exactly PCRE2's space cases.
proof fn lemma_space_covers(x: int)
    requires
        0 <= x <= MAX_UNICODE,
    ensures
        cg_pcre2_syntax::ir::covers(SPACE@, x) == props::spec_is_pcre_space(x as u32),
{
    let t = SPACE@;
    let c = x as u32;
    assert(c as int == x);
    if 0x09 <= x <= 0x0d {
        assert(cg_pcre2_syntax::ir::in_range(t[0], x));
    } else if x == 0x20 {
        assert(cg_pcre2_syntax::ir::in_range(t[1], x));
    } else if x == 0x85 {
        assert(cg_pcre2_syntax::ir::in_range(t[2], x));
    } else if x == 0xa0 {
        assert(cg_pcre2_syntax::ir::in_range(t[3], x));
    } else if x == 0x1680 {
        assert(cg_pcre2_syntax::ir::in_range(t[4], x));
    } else if x == 0x180e {
        assert(cg_pcre2_syntax::ir::in_range(t[5], x));
    } else if 0x2000 <= x <= 0x200a {
        assert(cg_pcre2_syntax::ir::in_range(t[6], x));
    } else if x == 0x2028 || x == 0x2029 {
        assert(cg_pcre2_syntax::ir::in_range(t[7], x));
    } else if x == 0x202f {
        assert(cg_pcre2_syntax::ir::in_range(t[8], x));
    } else if x == 0x205f {
        assert(cg_pcre2_syntax::ir::in_range(t[9], x));
    } else if x == 0x3000 {
        assert(cg_pcre2_syntax::ir::in_range(t[10], x));
    } else if cg_pcre2_syntax::ir::covers(t, x) {
        let i = choose|i: int| 0 <= i < t.len() && #[trigger] cg_pcre2_syntax::ir::in_range(t[i], x);
        assert(0 <= i <= 10);
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7 || i == 8 || i == 9 || i == 10);
    }
}

/// Appending the ranges of `t` from `k` on to what covers `o` and `t`'s
/// first `k`: one more range keeps `out` covering `o` and `t`'s first
/// `k + 1`.
proof fn lemma_table_step(out: Seq<(u32, u32)>, o: Seq<(u32, u32)>, t: Seq<(u32, u32)>, k: int)
    requires
        0 <= k < t.len(),
        forall|x: int| #[trigger] cg_pcre2_syntax::ir::covers(out, x) == (cg_pcre2_syntax::ir::covers(o, x)
            || cg_pcre2_syntax::ir::covers(t.take(k), x)),
    ensures
        forall|x: int| #[trigger] cg_pcre2_syntax::ir::covers(out.push(t[k]), x) == (cg_pcre2_syntax::ir::covers(o, x)
            || cg_pcre2_syntax::ir::covers(t.take(k + 1), x)),
{
    cg_pcre2_syntax::ir::lemma_covers_push(out, t[k]);
    assert(t.take(k + 1) =~= t.take(k).push(t[k]));
    cg_pcre2_syntax::ir::lemma_covers_push(t.take(k), t[k]);
}

/// How many expansions `expand_prop` may still go through: `Xps` and
/// `Xsp` expand the Z group, which expands nothing further.
spec fn prop_rank(prop: Property) -> nat {
    match prop {
        Property::Xps | Property::Xsp => 1,
        _ => 0,
    }
}

/// The code points (0..=0x10FFFF) with property `prop`, added to `out`
/// unnormalized: up to the last code point, `out` then covers what it
/// covered and exactly the code points with `prop`.
fn expand_prop(prop: Property, out: &mut Ranges) -> (r: Option<()>)
    requires
        ok(old(out)@),
    ensures
        ok(final(out)@),
        r is Some ==> covered_below(final(out)@, old(out)@, prop, MAX_UNICODE + 1),
    decreases prop_rank(prop),
{
    broadcast use props::lemma_has_property_def;

    let ghost o = out@;
    match prop {
        Property::Any => {
            add(out, 0, MAX_UNICODE)?;
            proof {
                cg_pcre2_syntax::ir::lemma_covers_push(o, (0, MAX_UNICODE));
            }
        },
        Property::Xuc => {
            let table = XUC;
            proof {
                assert forall|k: int| 0 <= k < XUC@.len() implies #[trigger] XUC@[k].0 <= XUC@[k].1 by {
                    assert(k == 0 || k == 1 || k == 2 || k == 3 || k == 4);
                }
                assert(XUC@.take(0) =~= Seq::<(u32, u32)>::empty());
            }
            let mut k: usize = 0;
            while k < table.len()
                invariant
                    ok(out@),
                    table == XUC,
                    ok(table@),
                    k <= table@.len(),
                    forall|x: int| #[trigger] cg_pcre2_syntax::ir::covers(out@, x) == (cg_pcre2_syntax::ir::covers(o, x)
                        || cg_pcre2_syntax::ir::covers(table@.take(k as int), x)),
                ensures
                    k == table@.len(),
                decreases table@.len() - k,
            {
                let Some(&(lo, hi)) = table.get(k) else {
                    break;
                };
                proof {
                    lemma_table_step(out@, o, table@, k as int);
                }
                add(out, lo, hi)?;
                k += 1;
            }
            proof {
                assert(table@.take(table@.len() as int) =~= XUC@);
                assert forall|x: int| 0 <= x <= MAX_UNICODE implies #[trigger] cg_pcre2_syntax::ir::covers(out@, x) == (
                cg_pcre2_syntax::ir::covers(o, x) || (x < MAX_UNICODE + 1 && props::spec_has_property(x as u32, prop))) by {
                    lemma_xuc_covers(x);
                }
            }
        },
        Property::Xps | Property::Xsp => {
            let table = SPACE;
            proof {
                assert forall|k: int| 0 <= k < SPACE@.len() implies #[trigger] SPACE@[k].0 <= SPACE@[k].1 by {
                    assert(0 <= k <= 10);
                    assert(k == 0 || k == 1 || k == 2 || k == 3 || k == 4 || k == 5 || k == 6 || k == 7 || k == 8 || k == 9 || k == 10);
                }
                assert(SPACE@.take(0) =~= Seq::<(u32, u32)>::empty());
            }
            let mut k: usize = 0;
            while k < table.len()
                invariant
                    ok(out@),
                    table == SPACE,
                    ok(table@),
                    k <= table@.len(),
                    forall|x: int| #[trigger] cg_pcre2_syntax::ir::covers(out@, x) == (cg_pcre2_syntax::ir::covers(o, x)
                        || cg_pcre2_syntax::ir::covers(table@.take(k as int), x)),
                ensures
                    k == table@.len(),
                decreases table@.len() - k,
            {
                let Some(&(lo, hi)) = table.get(k) else {
                    break;
                };
                proof {
                    lemma_table_step(out@, o, table@, k as int);
                }
                add(out, lo, hi)?;
                k += 1;
            }
            let ghost mid = out@;
            proof {
                assert(table@.take(table@.len() as int) =~= SPACE@);
            }
            expand_prop(Property::Group(CategoryGroup::Z), out)?;
            proof {
                assert forall|x: int| 0 <= x <= MAX_UNICODE implies #[trigger] cg_pcre2_syntax::ir::covers(out@, x) == (
                cg_pcre2_syntax::ir::covers(o, x) || (x < MAX_UNICODE + 1 && props::spec_has_property(x as u32, prop))) by {
                    lemma_space_covers(x);
                    assert(cg_pcre2_syntax::ir::covers(mid, x) == (cg_pcre2_syntax::ir::covers(o, x)
                        || cg_pcre2_syntax::ir::covers(SPACE@, x)));
                }
            }
        },
        // The other tests depend only on the record.
        prop => {
            let runs = runs()?;
            let mut i: usize = 0;
            while i < runs.len()
                invariant
                    runs_ok(runs@),
                    runs_exact(runs@),
                    ok(out@),
                    i <= runs@.len(),
                    !(prop is Xuc || prop is Xps || prop is Xsp),
                    covered_below(out@, o, prop, if i == 0 { 0 } else { run_end(runs@, i - 1) }),
                ensures
                    i == runs@.len(),
                decreases runs@.len() - i,
            {
                let Some(&(start, _)) = runs.get(i) else {
                    break;
                };
                let ghost k = i as int;
                let ghost before = out@;
                proof {
                    // The run starts where the one before ended.
                    if k > 0 {
                        assert(run_end(runs@, k - 1) == start);
                    }
                    assert(run_exact(runs@, k));
                    assert(start < run_end(runs@, k));
                    assert(props::spec_props(start as int as u32) == *runs@[k].1);
                }
                i += 1;
                if !has_property(start, prop) {
                    proof {
                        assert forall|x: int| 0 <= x <= MAX_UNICODE implies #[trigger] cg_pcre2_syntax::ir::covers(out@, x)
                            == (cg_pcre2_syntax::ir::covers(o, x) || (x < run_end(runs@, k) && props::spec_has_property(
                            x as u32,
                            prop,
                        ))) by {
                            if start <= x < run_end(runs@, k) {
                                assert(props::spec_props(x as u32) == *runs@[k].1);
                                lemma_record_test(x as u32, start, prop);
                            }
                        }
                    }
                    continue;
                }
                let end = match runs.get(i) {
                    Some(&(next, _)) => next - 1,
                    None => MAX_UNICODE,
                };
                proof {
                    assert(end as int == run_end(runs@, k) - 1);
                }
                add(out, start, end)?;
                proof {
                    cg_pcre2_syntax::ir::lemma_covers_push(before, (start, end));
                    assert forall|x: int| 0 <= x <= MAX_UNICODE implies #[trigger] cg_pcre2_syntax::ir::covers(out@, x) == (
                    cg_pcre2_syntax::ir::covers(o, x) || (x < run_end(runs@, k) && props::spec_has_property(x as u32, prop))) by {
                        if start <= x < run_end(runs@, k) {
                            assert(props::spec_props(x as u32) == *runs@[k].1);
                            lemma_record_test(x as u32, start, prop);
                        }
                    }
                }
            }
            proof {
                // The last run ends past the last code point.
                assert(runs@.len() > 0);
                assert(run_end(runs@, runs@.len() - 1) == MAX_UNICODE + 1);
                assert(covered_below(out@, o, prop, MAX_UNICODE + 1));
            }
        },
    }
    Some(())
}

/// A range of `t` from the `k`th on holds `x`, looking only at ranges
/// that start by `x` (a sorted table's scan stops at the first that does
/// not; that it is sorted is not needed for what a hit shows).
pub(super) open spec fn scan(t: Seq<(u32, u32)>, x: u32, k: int) -> bool
    decreases t.len() - k,
{
    if 0 <= k < t.len() && t[k].0 <= x {
        x <= t[k].1 || scan(t, x, k + 1)
    } else {
        false
    }
}

/// Every ASCII code point from `x` on with `prop` (by
/// `cg_pcre2_unicode::props::ascii_has_property`, the tables' literals) is
/// in a range of `t`, found by [`scan`].
pub(super) open spec fn ascii_in_from(t: Seq<(u32, u32)>, prop: Property, x: int) -> bool
    decreases 128 - x,
{
    if x < 0 || x >= 128 {
        true
    } else {
        (cg_pcre2_unicode::props::ascii_has_property(x as u32, prop) ==> scan(t, x as u32, 0)) && ascii_in_from(t, prop, x + 1)
    }
}

/// Every code point in `lo..=hi` below 128 has `prop` (by
/// `ascii_has_property`).
pub(super) open spec fn range_ascii_has(lo: int, hi: int, prop: Property) -> bool
    decreases 128 - lo,
{
    if lo > hi || lo < 0 || lo >= 128 {
        true
    } else {
        cg_pcre2_unicode::props::ascii_has_property(lo as u32, prop) && range_ascii_has(lo + 1, hi, prop)
    }
}

/// Every ASCII code point in a range of `t` from the `k`th on has `prop`:
/// the converse of [`ascii_in_from`], over every range, so it needs nothing
/// of the table's order.
pub(super) open spec fn ascii_out_from(t: Seq<(u32, u32)>, prop: Property, k: int) -> bool
    decreases t.len() - k,
{
    if 0 <= k < t.len() {
        range_ascii_has(t[k].0 as int, t[k].1 as int, prop) && ascii_out_from(t, prop, k + 1)
    } else {
        true
    }
}

/// The ASCII code points `t` covers are exactly those with `prop`: every
/// one with `prop` is in a range of `t` ([`ascii_in_from`]), and every one
/// in a range of `t` has `prop` ([`ascii_out_from`]). What each generated
/// property table is proved to hold (`prop_static`).
pub(super) open spec fn ascii_in(t: Seq<(u32, u32)>, prop: Property) -> bool {
    ascii_in_from(t, prop, 0) && ascii_out_from(t, prop, 0)
}

/// What [`scan`] finds is covered.
proof fn lemma_scan_covers(t: Seq<(u32, u32)>, x: u32, k: int)
    requires
        scan(t, x, k),
    ensures
        cg_pcre2_syntax::ir::covers(t, x as int),
    decreases t.len() - k,
{
    if x <= t[k].1 {
        assert(cg_pcre2_syntax::ir::in_range(t[k], x as int));
    } else {
        lemma_scan_covers(t, x, k + 1);
    }
}

/// A table that is [`ascii_in`] for `prop` covers every ASCII code point
/// with `prop`.
pub(super) proof fn lemma_ascii_in(t: Seq<(u32, u32)>, prop: Property, x: u32)
    requires
        ascii_in(t, prop),
        x < 0x80,
        cg_pcre2_unicode::props::spec_has_property(x, prop),
    ensures
        cg_pcre2_syntax::ir::covers(t, x as int),
{
    cg_pcre2_unicode::props::lemma_ascii_has_property(x, prop);
    lemma_ascii_in_at(t, prop, 0, x as int);
    lemma_scan_covers(t, x, 0);
}

/// A table that is [`ascii_in`] for `prop` has `prop` at every ASCII code
/// point it covers: the converse of [`lemma_ascii_in`], which a negated
/// item, whose members are those the table does not cover, needs.
pub(super) proof fn lemma_ascii_out(t: Seq<(u32, u32)>, prop: Property, x: u32)
    requires
        ascii_in(t, prop),
        x < 0x80,
        cg_pcre2_syntax::ir::covers(t, x as int),
    ensures
        cg_pcre2_unicode::props::spec_has_property(x, prop),
{
    let k = choose|k: int| 0 <= k < t.len() && #[trigger] cg_pcre2_syntax::ir::in_range(t[k], x as int);
    lemma_ascii_out_at(t, prop, 0, k);
    lemma_range_ascii_at(t[k].0 as int, t[k].1 as int, prop, x as int);
    cg_pcre2_unicode::props::lemma_ascii_has_property(x, prop);
}

/// Under [`wf`](cg_pcre2_syntax::ir::wf), a range at `j` that holds `x`
/// is found by [`scan`] from any range up to it: each earlier one starts
/// below it.
proof fn lemma_scan_finds(t: Seq<(u32, u32)>, x: u32, k: int, j: int)
    requires
        cg_pcre2_syntax::ir::wf(t),
        0 <= k <= j < t.len(),
        cg_pcre2_syntax::ir::in_range(t[j], x as int),
    ensures
        scan(t, x, k),
    decreases j - k,
{
    if k < j {
        assert(t[k].1 + 1 < t[j].0);
        lemma_scan_finds(t, x, k + 1, j);
    }
}

/// [`ascii_in_from`] from `x` on, of a normalized table that covers an
/// ASCII code point just when it has `prop`.
proof fn lemma_ascii_in_from_covers(t: Seq<(u32, u32)>, prop: Property, x: int)
    requires
        normal(t, MAX_UNICODE),
        forall|y: u32| y < 0x80 ==> (#[trigger] cg_pcre2_syntax::ir::covers(t, y as int)) == props::spec_has_property(y, prop),
        0 <= x <= 128,
    ensures
        ascii_in_from(t, prop, x),
    decreases 128 - x,
{
    if x < 128 {
        let y = x as u32;
        props::lemma_ascii_has_property(y, prop);
        if props::ascii_has_property(y, prop) {
            assert(cg_pcre2_syntax::ir::covers(t, y as int));
            let j = choose|j: int| 0 <= j < t.len() && #[trigger] cg_pcre2_syntax::ir::in_range(t[j], y as int);
            lemma_scan_finds(t, y, 0, j);
        }
        lemma_ascii_in_from_covers(t, prop, x + 1);
    }
}

/// [`range_ascii_has`] from `lo` to the end of range `k`, of a table that
/// covers an ASCII code point just when it has `prop`.
proof fn lemma_range_ascii_covers(t: Seq<(u32, u32)>, prop: Property, k: int, lo: int)
    requires
        forall|y: u32| y < 0x80 ==> (#[trigger] cg_pcre2_syntax::ir::covers(t, y as int)) == props::spec_has_property(y, prop),
        0 <= k < t.len(),
        t[k].0 <= lo,
    ensures
        range_ascii_has(lo, t[k].1 as int, prop),
    decreases 128 - lo,
{
    if lo <= t[k].1 && lo < 128 {
        let y = lo as u32;
        assert(cg_pcre2_syntax::ir::in_range(t[k], y as int));
        assert(cg_pcre2_syntax::ir::covers(t, y as int));
        props::lemma_ascii_has_property(y, prop);
        lemma_range_ascii_covers(t, prop, k, lo + 1);
    }
}

/// [`ascii_out_from`] from range `k` on, of such a table.
proof fn lemma_ascii_out_from_covers(t: Seq<(u32, u32)>, prop: Property, k: int)
    requires
        forall|y: u32| y < 0x80 ==> (#[trigger] cg_pcre2_syntax::ir::covers(t, y as int)) == props::spec_has_property(y, prop),
        0 <= k <= t.len(),
    ensures
        ascii_out_from(t, prop, k),
    decreases t.len() - k,
{
    if k < t.len() {
        lemma_range_ascii_covers(t, prop, k, t[k].0 as int);
        lemma_ascii_out_from_covers(t, prop, k + 1);
    }
}

/// A normalized table that covers an ASCII code point just when it has
/// `prop` is [`ascii_in`] for `prop`: the converse of [`lemma_ascii_in`]
/// and [`lemma_ascii_out`] together.
proof fn lemma_ascii_in_of_covers(t: Seq<(u32, u32)>, prop: Property)
    requires
        normal(t, MAX_UNICODE),
        forall|y: u32| y < 0x80 ==> (#[trigger] cg_pcre2_syntax::ir::covers(t, y as int)) == props::spec_has_property(y, prop),
    ensures
        ascii_in(t, prop),
{
    lemma_ascii_in_from_covers(t, prop, 0);
    lemma_ascii_out_from_covers(t, prop, 0);
}

/// [`ascii_out_from`] at one range.
proof fn lemma_ascii_out_at(t: Seq<(u32, u32)>, prop: Property, k0: int, k: int)
    requires
        ascii_out_from(t, prop, k0),
        0 <= k0 <= k < t.len(),
    ensures
        range_ascii_has(t[k].0 as int, t[k].1 as int, prop),
    decreases k - k0,
{
    if k > k0 {
        lemma_ascii_out_at(t, prop, k0 + 1, k);
    }
}

/// [`range_ascii_has`] at one code point.
proof fn lemma_range_ascii_at(lo: int, hi: int, prop: Property, x: int)
    requires
        range_ascii_has(lo, hi, prop),
        0 <= lo <= x <= hi,
        x < 128,
    ensures
        cg_pcre2_unicode::props::ascii_has_property(x as u32, prop),
    decreases x - lo,
{
    if x > lo {
        lemma_range_ascii_at(lo + 1, hi, prop, x);
    }
}

/// [`ascii_in_from`] at one code point.
proof fn lemma_ascii_in_at(t: Seq<(u32, u32)>, prop: Property, x: int, j: int)
    requires
        ascii_in_from(t, prop, x),
        0 <= x <= j < 128,
    ensures
        cg_pcre2_unicode::props::ascii_has_property(j as u32, prop) ==> scan(t, j as u32, 0),
    decreases j - x,
{
    if j > x {
        lemma_ascii_in_at(t, prop, x + 1, j);
    }
}

/// A word shifted right by `s` to nothing has no bit set at or past `s`.
proof fn lemma_shift_zero(w: u64, s: u64, j: u64)
    requires
        w >> s == 0,
        s <= j < 64,
    ensures
        (w >> j) & 1u64 == 0,
{
    assert((w >> j) & 1u64 == 0) by (bit_vector)
        requires
            w >> s == 0u64,
            s <= j < 64u64,
    ;
}

/// The characters of `set` in `0..=max` as normalized ranges; `None` if
/// memory ran out. Every ASCII member is in a range, property items
/// included (through each property's ranges' ASCII part, [`ascii_in`]);
/// for a set with no property items, every member below 256 is (in UTF
/// mode the ranges are exactly the members).
pub(super) fn ranges(set: &ClassSet, utf: bool) -> (r: Option<Ranges>)
    ensures
        r matches Some(v) ==> ok(v@),
        r matches Some(v) ==> (set.props@.len() == 0 ==> forall|c: int|
            #![trigger cg_pcre2_syntax::ir::covers(v@, c)]
            0 <= c < 256 && set.spec_contains(c as u32) ==> cg_pcre2_syntax::ir::covers(v@, c)),
        r matches Some(v) ==> forall|c: int|
            #![trigger cg_pcre2_syntax::ir::covers(v@, c)]
            0 <= c < 0x80 && set.spec_contains(c as u32) ==> cg_pcre2_syntax::ir::covers(v@, c),
{
    let tracked mut m = Meter { n: 0 };
    ranges_counted(set, utf, Tracked(&mut m))
}

/// [`ranges`], its rounds counted (PW10): at most [`ranges_cost`] steps
/// for the set's ranges and property items, and at most [`list_max`]
/// ranges.
pub(super) fn ranges_counted(set: &ClassSet, utf: bool, Tracked(m): Tracked<&mut Meter>) -> (r: Option<Ranges>)
    ensures
        r matches Some(v) ==> ok(v@),
        r matches Some(v) ==> (set.props@.len() == 0 ==> forall|c: int|
            #![trigger cg_pcre2_syntax::ir::covers(v@, c)]
            0 <= c < 256 && set.spec_contains(c as u32) ==> cg_pcre2_syntax::ir::covers(v@, c)),
        r matches Some(v) ==> forall|c: int|
            #![trigger cg_pcre2_syntax::ir::covers(v@, c)]
            0 <= c < 0x80 && set.spec_contains(c as u32) ==> cg_pcre2_syntax::ir::covers(v@, c),
        r matches Some(v) ==> v@.len() <= list_max(),
        final(m).n <= old(m).n + ranges_cost(set.ranges@.len() as int, set.props@.len() as int, utf),
{
    if !utf {
        // 256 characters, by the IR's own rule
        // (`ClassSet::bitmap_below_256`), as runs of set bits.
        let tracked mut st = cg_pcre2_syntax::sort::Steps { n: 0 };
        let words = set.bitmap_below_256_counted(Tracked(&mut st));
        proof {
            m.n = m.n + st.n;
        }
        let ghost m1 = m.n;
        let mut out: Ranges = Vec::new();
        let mut c: u32 = 0;
        while c < 256
            invariant
                forall|k: int| 0 <= k < out@.len() ==> #[trigger] out@[k].1 < c,
                c <= 384,
                ok(out@),
                forall|x: int|
                    #![trigger cg_pcre2_syntax::ir::bit(words, x)]
                    0 <= x < c && cg_pcre2_syntax::ir::bit(words, x) ==> cg_pcre2_syntax::ir::covers(out@, x),
                m1 <= m.n <= m1 + c,
                m.n <= m1 + 256,
                out@.len() <= m.n - m1,
                !utf,
                m1 <= old(m).n + cg_pcre2_syntax::ir::bitmap_bound(set.ranges@.len() as int, set.props@.len() as int),
            ensures
                c >= 256,
            decreases 512 - c,
        {
            proof {
                m.n = m.n + 1;
            }
            let Some(&word) = words.get((c / 64) as usize) else {
                proof {
                    assert(false);
                }
                break;
            };
            let rest = word >> (c % 64);
            if rest == 0 {
                proof {
                    assert forall|x: int|
                        #![trigger cg_pcre2_syntax::ir::bit(words, x)]
                        0 <= x < (c / 64 + 1) * 64 && cg_pcre2_syntax::ir::bit(words, x) implies cg_pcre2_syntax::ir::covers(
                        out@,
                        x,
                    ) by {
                        if x >= c {
                            assert(x / 64 == c / 64);
                            lemma_shift_zero(word, (c % 64) as u64, (x % 64) as u64);
                        }
                    }
                    assert((c / 64 + 1) * 64 > c) by (nonlinear_arith);
                }
                c = (c / 64 + 1) * 64;
                continue;
            }
            proof {
                vstd::std_specs::bits::axiom_u64_trailing_zeros(rest);
                let t = rest.trailing_zeros();
                cg_pcre2_syntax::ir::lemma_shift_bit(word, (c % 64) as u64, t as u64);
                assert forall|x: int|
                    #![trigger cg_pcre2_syntax::ir::bit(words, x)]
                    0 <= x < c + t && cg_pcre2_syntax::ir::bit(words, x) implies cg_pcre2_syntax::ir::covers(out@, x) by {
                    if x >= c {
                        let j = (x - c) as u64;
                        assert((rest >> j) & 1u64 == 0u64);
                        cg_pcre2_syntax::ir::lemma_shift_bit(word, (c % 64) as u64, j);
                        assert(x / 64 == c / 64 && x % 64 == c % 64 + j);
                    }
                }
            }
            c += rest.trailing_zeros();
            let bits = *words.get((c / 64) as usize)? >> (c % 64);
            proof {
                vstd::std_specs::bits::axiom_u64_trailing_zeros(!bits);
            }
            let run = bits.trailing_ones();
            // The scan stopped on a set bit, so the run is at least one
            // long; Verus is not shown that, and an empty run is no class.
            if run == 0 {
                return None;
            }
            let end = c + run - 1;
            let ghost o0 = out@;
            let mut extended = false;
            // A run that reaches the end of a word goes on in the next.
            if let Some(last) = out.last_mut() {
                if last.1 + 1 == c {
                    last.1 = end;
                    extended = true;
                }
            }
            if !extended {
                out.try_reserve(1).ok()?;
                out.push((c, end));
            }
            proof {
                // What was covered stays covered, and `c..=end` now is.
                assert(extended ==> o0.len() > 0 && out@.len() == o0.len() && out@[o0.len() - 1] == (
                o0[o0.len() - 1].0,
                end,
                ) && forall|i: int| 0 <= i < o0.len() - 1 ==> out@[i] == o0[i]);
                assert(!extended ==> out@ == o0.push((c, end)));
                assert forall|x: int|
                    #![trigger cg_pcre2_syntax::ir::bit(words, x)]
                    0 <= x < end + 1 && cg_pcre2_syntax::ir::bit(words, x) implies cg_pcre2_syntax::ir::covers(out@, x) by {
                    if x < c {
                        let i = choose|i: int| 0 <= i < o0.len() && #[trigger] cg_pcre2_syntax::ir::in_range(o0[i], x);
                        assert(cg_pcre2_syntax::ir::in_range(out@[i], x));
                    } else if extended {
                        let i = o0.len() - 1;
                        assert(o0[i].0 <= o0[i].1);
                        assert(cg_pcre2_syntax::ir::in_range(out@[i], x));
                    } else {
                        assert(cg_pcre2_syntax::ir::in_range(out@[o0.len() as int], x));
                    }
                }
            }
            c = end + 1;
        }
        proof {
            if set.props@.len() == 0 {
                assert forall|x: int|
                    #![trigger cg_pcre2_syntax::ir::covers(out@, x)]
                    0 <= x < 256 && set.spec_contains(x as u32) implies cg_pcre2_syntax::ir::covers(out@, x) by {
                    assert((x as u32) as int == x);
                    assert(!cg_pcre2_syntax::ir::props_hold(set.props@, x as u32));
                    assert(cg_pcre2_syntax::ir::bit(words, x));
                }
            }
            // Property items included: the bitmap is the set's members.
            assert forall|x: int|
                #![trigger cg_pcre2_syntax::ir::covers(out@, x)]
                0 <= x < 0x80 && set.spec_contains(x as u32) implies cg_pcre2_syntax::ir::covers(out@, x) by {
                assert(cg_pcre2_syntax::ir::bit(words, x));
            }
        }
        return Some(out);
    }
    proof {
        lemma_ranges_cost(set.ranges@.len() as int, set.props@.len() as int);
    }
    let mut v: Ranges = Vec::new();
    v.try_reserve(set.ranges.len()).ok()?;
    let mut k: usize = 0;
    while k < set.ranges.len()
        invariant
            ok(v@),
            k <= set.ranges@.len(),
            forall|x: int|
                #[trigger] cg_pcre2_syntax::ir::covers(v@, x) == cg_pcre2_syntax::ir::covers(set.ranges@.subrange(0, k as int), x),
            v@.len() <= k,
            m.n <= old(m).n + k,
        decreases set.ranges@.len() - k,
    {
        proof {
            m.n = m.n + 1;
        }
        let ghost v0 = v@;
        if let Some(&(lo, hi)) = set.ranges.get(k) {
            if lo <= hi {
                v.push((lo, hi));
            }
        }
        proof {
            let r = set.ranges@[k as int];
            assert(set.ranges@.subrange(0, k + 1) =~= set.ranges@.subrange(0, k as int).push(r));
            cg_pcre2_syntax::ir::lemma_covers_push(set.ranges@.subrange(0, k as int), r);
            cg_pcre2_syntax::ir::lemma_covers_push(v0, r);
            assert forall|x: int|
                #[trigger] cg_pcre2_syntax::ir::covers(v@, x) == cg_pcre2_syntax::ir::covers(set.ranges@.subrange(0, k + 1), x) by {
                assert(cg_pcre2_syntax::ir::covers(v0.push(r), x) == (cg_pcre2_syntax::ir::covers(v0, x)
                    || cg_pcre2_syntax::ir::in_range(r, x)));
                assert(cg_pcre2_syntax::ir::covers(set.ranges@.subrange(0, k as int).push(r), x) == (
                cg_pcre2_syntax::ir::covers(set.ranges@.subrange(0, k as int), x) || cg_pcre2_syntax::ir::in_range(r, x)));
                assert(cg_pcre2_syntax::ir::covers(v0, x) == cg_pcre2_syntax::ir::covers(set.ranges@.subrange(0, k as int), x));
            }
        }
        k += 1;
    }
    proof {
        assert(set.ranges@.subrange(0, k as int) =~= set.ranges@);
    }
    // A set that is one property and nothing else (`\p{Lu}`) is that
    // property's ranges as they are: they need no sort.
    let mut normalized = v.is_empty();
    proof {
        if normalized {
            assert(normal(v@, MAX_UNICODE));
        }
    }
    let mut k: usize = 0;
    // PW10: each property item costs at most `a` steps and adds at most
    // `b` ranges.
    let ghost rn = set.ranges@.len() as int;
    let ghost pn = set.props@.len() as int;
    let ghost a = 2 * list_max() + 2;
    let ghost b = list_max() + 1;
    proof {
        assert(set.props@.take(0) =~= Seq::<PropItem>::empty());
        assert(0 <= pn * a && 0 <= pn * b) by (nonlinear_arith)
            requires
                0 <= pn,
                0 <= a,
                0 <= b,
        ;
        cg_pcre2_syntax::sort::lemma_sort_bound_mono(0, ranges_len(rn, pn));
    }
    while k < set.props.len()
        invariant
            ok(v@),
            normalized ==> normal(v@, MAX_UNICODE),
            normalized ==> v@.len() == 0 || set.props@.len() > 0,
            set.props@.len() == 0 ==> forall|x: int|
                #[trigger] cg_pcre2_syntax::ir::covers(v@, x) == cg_pcre2_syntax::ir::covers(set.ranges@, x),
            k <= set.props@.len(),
            forall|x: int|
                0 <= x < 0x80 ==> #[trigger] cg_pcre2_syntax::ir::covers(v@, x) == (cg_pcre2_syntax::ir::covers(
                    set.ranges@,
                    x,
                ) || cg_pcre2_syntax::ir::props_hold(set.props@.take(k as int), x as u32)),
            utf,
            rn == set.ranges@.len(),
            pn == set.props@.len(),
            a == 2 * list_max() + 2,
            b == list_max() + 1,
            0 <= pn * a,
            0 <= pn * b,
            0 <= cg_pcre2_syntax::sort::sort_bound(ranges_len(rn, pn)),
            v@.len() <= rn + k * b,
            m.n <= old(m).n + rn + k * a,
        ensures
            k == set.props@.len(),
        decreases set.props@.len() - k,
    {
        let (prop, negated) = match set.props.get(k) {
            Some(&PropItem { prop, negated }) => (prop, negated),
            None => break,
        };
        let ghost j = k as int;
        let ghost v0 = v@;
        let ghost m0 = m.n;
        proof {
            m.n = m.n + 1;
            assert((j + 1) * a == j * a + a && (j + 1) * b == j * b + b) by (nonlinear_arith);
            assert((j + 1) * a <= pn * a) by (nonlinear_arith)
                requires
                    j + 1 <= pn,
                    0 <= a,
            ;
        }
        k += 1;
        let p = prop_ranges(prop)?;
        proof {
            lemma_normal_ok(p@, MAX_UNICODE);
            lemma_normal_len(p@);
        }
        let first = v.is_empty();
        if negated {
            let tracked mut st = cg_pcre2_syntax::sort::Steps { n: 0 };
            let c = complement_counted(p, MAX_UNICODE, 0, Tracked(&mut st));
            proof {
                m.n = m.n + st.n;
            }
            let c = c.ok()?;
            proof {
                lemma_normal_ok(c@, MAX_UNICODE);
            }
            append(&mut v, &c, Tracked(m))?;
            normalized = first && normalized;
            proof {
                if normalized {
                    assert(v@ == c@);
                }
                lemma_covers_append(v0, c@);
                assert forall|x: int|
                    0 <= x < 0x80 implies #[trigger] cg_pcre2_syntax::ir::covers(v@, x) == (cg_pcre2_syntax::ir::covers(
                    set.ranges@,
                    x,
                ) || cg_pcre2_syntax::ir::props_hold(set.props@.take(k as int), x as u32)) by {
                    lemma_props_take(set.props@, j, x as u32);
                    let y = x as u32;
                    assert(y as int == x);
                    if cg_pcre2_syntax::ir::covers(p@, x) {
                        lemma_ascii_out(p@, prop, y);
                    }
                    if props::spec_has_property(y, prop) {
                        lemma_ascii_in(p@, prop, y);
                    }
                }
            }
        } else {
            append(&mut v, p, Tracked(m))?;
            normalized = first && normalized;
            proof {
                if normalized {
                    assert(v@ == p@);
                }
                lemma_covers_append(v0, p@);
                assert forall|x: int|
                    0 <= x < 0x80 implies #[trigger] cg_pcre2_syntax::ir::covers(v@, x) == (cg_pcre2_syntax::ir::covers(
                    set.ranges@,
                    x,
                ) || cg_pcre2_syntax::ir::props_hold(set.props@.take(k as int), x as u32)) by {
                    lemma_props_take(set.props@, j, x as u32);
                    let y = x as u32;
                    assert(y as int == x);
                    if cg_pcre2_syntax::ir::covers(p@, x) {
                        lemma_ascii_out(p@, prop, y);
                    }
                    if props::spec_has_property(y, prop) {
                        lemma_ascii_in(p@, prop, y);
                    }
                }
            }
        }
    }
    proof {
        assert(set.props@.take(k as int) =~= set.props@);
    }
    let ghost v1 = v@;
    proof {
        cg_pcre2_syntax::sort::lemma_sort_bound_mono(v1.len() as int, ranges_len(rn, pn));
    }
    // Sorted, merged and clipped to the code points.
    if !normalized {
        let tracked mut st = cg_pcre2_syntax::sort::Steps { n: 0 };
        normalize_counted(&mut v, MAX_UNICODE, Tracked(&mut st));
        proof {
            m.n = m.n + st.n;
        }
    }
    proof {
        // Without property items, the ranges' characters up to the last
        // code point.
        if set.props@.len() == 0 {
            assert forall|x: int|
                0 <= x <= MAX_UNICODE implies #[trigger] cg_pcre2_syntax::ir::covers(v@, x) == cg_pcre2_syntax::ir::covers(
                set.ranges@,
                x,
            ) by {
                assert(cg_pcre2_syntax::ir::covers(v1, x) == cg_pcre2_syntax::ir::covers(set.ranges@, x));
                if normalized {
                    assert(v1.len() == 0);
                    assert(!cg_pcre2_syntax::ir::covers(v1, x));
                }
            }
        }
    }
    proof {
        // The ASCII members, property items included, before the set's
        // negation.
        assert forall|x: int| 0 <= x < 0x80 implies #[trigger] cg_pcre2_syntax::ir::covers(v@, x) == (
        cg_pcre2_syntax::ir::covers(set.ranges@, x) || cg_pcre2_syntax::ir::props_hold(set.props@, x as u32)) by {
            assert(cg_pcre2_syntax::ir::covers(v1, x) == (cg_pcre2_syntax::ir::covers(set.ranges@, x)
                || cg_pcre2_syntax::ir::props_hold(set.props@, x as u32)));
        }
    }
    if set.negated {
        let tracked mut st = cg_pcre2_syntax::sort::Steps { n: 0 };
        let c = complement_counted(&v, MAX_UNICODE, 0, Tracked(&mut st));
        proof {
            m.n = m.n + st.n;
        }
        let c = c.ok()?;
        proof {
            lemma_normal_len(c@);
            lemma_normal_ok(c@, MAX_UNICODE);
            if set.props@.len() == 0 {
                lemma_members_in(set, c@, v@);
            }
            assert forall|x: int|
                #![trigger cg_pcre2_syntax::ir::covers(c@, x)]
                0 <= x < 0x80 && set.spec_contains(x as u32) implies cg_pcre2_syntax::ir::covers(c@, x) by {
                assert((x as u32) as int == x);
                assert(cg_pcre2_syntax::ir::covers(v@, x) == (cg_pcre2_syntax::ir::covers(set.ranges@, x)
                    || cg_pcre2_syntax::ir::props_hold(set.props@, x as u32)));
            }
        }
        Some(c)
    } else {
        proof {
            assert forall|x: int|
                #![trigger cg_pcre2_syntax::ir::covers(v@, x)]
                0 <= x < 0x80 && set.spec_contains(x as u32) implies cg_pcre2_syntax::ir::covers(v@, x) by {
                assert((x as u32) as int == x);
            }
            lemma_normal_ok(v@, MAX_UNICODE);
            lemma_normal_len(v@);
            if set.props@.len() == 0 {
                assert forall|x: int|
                    #![trigger cg_pcre2_syntax::ir::covers(v@, x)]
                    0 <= x < 256 && set.spec_contains(x as u32) implies cg_pcre2_syntax::ir::covers(v@, x) by {
                    assert((x as u32) as int == x);
                    assert(!cg_pcre2_syntax::ir::props_hold(set.props@, x as u32));
                    assert(cg_pcre2_syntax::ir::covers(set.ranges@, x));
                }
            }
        }
        Some(v)
    }
}

/// A negated set with no property items: the complement `c` of ranges
/// `v` that hold exactly the set's ranges' characters up to the last code
/// point holds every member below 256.
proof fn lemma_members_in(set: &ClassSet, c: Seq<(u32, u32)>, v: Seq<(u32, u32)>)
    requires
        set.props@.len() == 0,
        set.negated,
        forall|x: int| #[trigger] cg_pcre2_syntax::ir::covers(c, x) == (0 <= x <= MAX_UNICODE && !cg_pcre2_syntax::ir::covers(v, x)),
        forall|x: int|
            0 <= x <= MAX_UNICODE ==> #[trigger] cg_pcre2_syntax::ir::covers(v, x) == cg_pcre2_syntax::ir::covers(set.ranges@, x),
    ensures
        forall|x: int|
            #![trigger cg_pcre2_syntax::ir::covers(c, x)]
            0 <= x < 256 && set.spec_contains(x as u32) ==> cg_pcre2_syntax::ir::covers(c, x),
{
    assert forall|x: int|
        #![trigger cg_pcre2_syntax::ir::covers(c, x)]
        0 <= x < 256 && set.spec_contains(x as u32) implies cg_pcre2_syntax::ir::covers(c, x) by {
        assert((x as u32) as int == x);
        assert(!cg_pcre2_syntax::ir::props_hold(set.props@, x as u32));
        assert(cg_pcre2_syntax::ir::covers(v, x) == cg_pcre2_syntax::ir::covers(set.ranges@, x));
    }
}

} // verus!

verus! {

/// `set` as a class ([`Build`]): Unicode scalar values in UTF mode (plus, with
/// `with_surrogates`, the byte forms of the surrogates it contains, see
/// [`ranges_hir`]), bytes otherwise.
pub(super) fn hir<N: Build>(set: &ClassSet, utf: bool, with_surrogates: bool) -> (r: Option<N>)
    ensures
        r matches Some(h) ==> h.depth() <= 3,
{
    let ranges = ranges(set, utf)?;
    Some(N::ranges(&ranges, utf, with_surrogates))
}

/// Adds the scalar values `lo..=hi` to `class`, if they are a non-empty
/// range of `char`s.
fn push_scalars(class: &mut ClassUnicode, lo: u32, hi: u32) {
    if let (Some(a), Some(b)) = (char::from_u32(lo), char::from_u32(hi)) {
        if a <= b {
            class.push(ClassUnicodeRange::new(a, b));
        }
    }
}

/// Normalized `ranges` as an `Hir` class. In UTF mode the surrogates in
/// the ranges, which have no `char`, become their three-byte `ED xx xx`
/// forms alternated with the class: only an unchecked subject
/// (`PCRE2_NO_UTF_CHECK`) can hold one, and the VM decodes it as its code
/// point (`utf::surrogate_at`), so the two engines agree. Without
/// `with_surrogates` (`PCRE2_MATCH_INVALID_UTF`, where the VM finds no
/// character in a surrogate's bytes) they are left out. At most three
/// levels deep (RN2): an alternation of the class and the byte forms'
/// concatenations; a byte class alone without UTF.
pub(super) fn ranges_hir(ranges: &[(u32, u32)], utf: bool, with_surrogates: bool) -> (r: Hir)
    ensures
        hir_depth(r) <= 3,
        !utf ==> hir_depth(r) == 0,
{
    if utf {
        let mut class = ClassUnicode::empty();
        let mut surrogates: Vec<Hir> = Vec::new();
        let mut k: usize = 0;
        while k < ranges.len()
            invariant
                hirs_le(surrogates@, 1),
            decreases ranges@.len() - k,
        {
            let Some(&(lo, hi)) = ranges.get(k) else {
                break;
            };
            k += 1;
            // The scalar values below and above the surrogates.
            push_scalars(&mut class, lo, hi.min(0xd7ff));
            push_scalars(&mut class, lo.max(0xe000), hi);
            let (lo, hi) = (lo.max(0xd800), hi.min(0xdfff));
            if lo <= hi && with_surrogates {
                surrogate_hirs(lo, hi, &mut surrogates);
            }
        }
        let class = Hir::class(regex_syntax::hir::Class::Unicode(class));
        if surrogates.is_empty() {
            class
        } else {
            let ghost old_surrogates = surrogates@;
            surrogates.insert(0, class);
            proof {
                assert forall|i: int| 0 <= i < surrogates@.len() implies hir_depth(#[trigger] surrogates@[i]) <= 1 by {
                    if i > 0 {
                        assert(surrogates@[i] == old_surrogates[i - 1]);
                    }
                }
                assert(hirs_le(surrogates@, 1));
            }
            Hir::alternation(surrogates)
        }
    } else {
        let mut class = ClassBytes::empty();
        let mut k: usize = 0;
        while k < ranges.len()
            decreases ranges@.len() - k,
        {
            let Some(&(lo, hi)) = ranges.get(k) else {
                break;
            };
            k += 1;
            if let (Ok(a), Ok(b)) = (u8::try_from(lo), u8::try_from(hi.min(0xff))) {
                class.push(ClassBytesRange::new(a, b));
            }
        }
        Hir::class(regex_syntax::hir::Class::Bytes(class))
    }
}

/// A continuation byte holding the low six bits of `v`.
fn unit(v: u32) -> u8 {
    0x80 | (v & 0x3f) as u8
}

/// The bytes `a..=b` as an `Hir` class.
fn byte_class(range: (u8, u8)) -> (r: Hir)
    ensures
        hir_depth(r) == 0,
{
    let (a, b) = range;
    Hir::class(regex_syntax::hir::Class::Bytes(ClassBytes::new([ClassBytesRange::new(a, b)])))
}

/// `ED`, then a byte of `b1`, then a byte of `b2`.
fn seq(b1: (u8, u8), b2: (u8, u8)) -> (r: Hir)
    ensures
        hir_depth(r) <= 1,
{
    let v = vec![Hir::literal([0xedu8]), byte_class(b1), byte_class(b2)];
    proof {
        assert(hirs_le(v@, 0));
    }
    Hir::concat(v)
}

/// The UTF-8 forms of the surrogates `lo..=hi` (within U+D800..U+DFFF):
/// `ED`, then `0x80 | (c >> 6 & 0x3f)`, then `0x80 | (c & 0x3f)`, as at
/// most three byte sequences, each one level deep.
fn surrogate_hirs(lo: u32, hi: u32, out: &mut Vec<Hir>)
    requires
        hirs_le(old(out)@, 1),
    ensures
        hirs_le(final(out)@, 1),
{
    let (first, last) = (lo >> 6, hi >> 6);
    proof {
        assert(lo >> 6u32 <= 0x3ff_ffff) by (bit_vector);
    }
    if first == last {
        out.push(seq((unit(first), unit(first)), (unit(lo), unit(hi))));
        return;
    }
    out.push(seq((unit(first), unit(first)), (unit(lo), 0xbf)));
    if first + 1 < last {
        out.push(seq((unit(first + 1), unit(last - 1)), (0x80, 0xbf)));
    }
    out.push(seq((unit(last), unit(last)), (0x80, unit(hi))));
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use cg_pcre2_unicode::props::Script;

    fn contains(r: &[(u32, u32)], c: u32) -> bool {
        r.iter().any(|&(lo, hi)| lo <= c && c <= hi)
    }

    /// Each kind of property expands to exactly the characters
    /// `has_property` accepts, positive and negated, in UTF mode.
    #[test]
    fn expansion_matches_has_property() {
        let props = [
            Property::Any,
            Property::Xuc,
            Property::Xsp,
            Property::Xps,
            Property::Xan,
            Property::Xwd,
            Property::LAmp,
            Property::Group(CategoryGroup::L),
            Property::Category(GeneralCategory::Nd),
            Property::Script(Script::Greek),
            Property::ScriptExtensions(Script::Greek),
        ];
        for prop in props {
            for negated in [false, true] {
                let set = ClassSet {
                    ranges: vec![(0x41, 0x43)],
                    props: vec![PropItem { prop, negated }],
                    negated: false,
                };
                let r = ranges(&set, true).unwrap();
                // Every 7th code point plus the edges of each range keeps
                // the debug-build test fast and still checks each run.
                let mut probes: Vec<u32> = (0..=MAX_UNICODE).step_by(7).collect();
                probes
                    .extend(r.iter().flat_map(|&(lo, hi)| {
                        [lo.saturating_sub(1), lo, hi, hi.saturating_add(1)]
                    }));
                for c in probes.into_iter().filter(|&c| c <= MAX_UNICODE) {
                    assert_eq!(
                        contains(&r, c),
                        set.contains(c),
                        "{prop:?} negated={negated} at {c:#x}"
                    );
                }
            }
        }
    }

    /// Without UTF the ranges are the set's members below 256, as
    /// `ClassSet::contains` gives them one by one: runs across the 64-bit
    /// words of the bitmap, properties and negation included.
    #[test]
    fn byte_ranges_match_contains() {
        let sets = [
            (vec![], vec![]),
            (vec![(0, 0xff)], vec![]),
            (
                vec![(0x3f, 0x40), (0x7f, 0x81), (0xbf, 0xc0), (0xff, 0xff)],
                vec![],
            ),
            (vec![(0x10, 0x10), (0x12, 0x13), (0x41, 0x5a)], vec![]),
            (vec![(0x30, 0x39)], vec![Property::Group(CategoryGroup::L)]),
            (vec![], vec![Property::Category(GeneralCategory::Nd)]),
            (vec![(0x100, 0x200)], vec![Property::Xwd]),
        ];
        for (members, props) in sets {
            for negated in [false, true] {
                for prop_negated in [false, true] {
                    let set = ClassSet {
                        ranges: members.clone(),
                        props: props
                            .iter()
                            .map(|&prop| PropItem {
                                prop,
                                negated: prop_negated,
                            })
                            .collect(),
                        negated,
                    };
                    let mut want: Ranges = Vec::new();
                    for c in 0..=0xffu32 {
                        if set.contains(c) {
                            match want.last_mut() {
                                Some(last) if last.1 + 1 == c => last.1 = c,
                                _ => want.push((c, c)),
                            }
                        }
                    }
                    assert_eq!(ranges(&set, false).unwrap(), want, "{set:?}");
                }
            }
        }
    }

    /// Every property, positive and negated, and a few mixed sets expand
    /// in UTF mode to exactly the ranges `cg-pcre2-syntax`'s own resolution
    /// gives.
    #[test]
    fn ranges_match_syntax_resolve() {
        use cg_pcre2_unicode::props::{BidiClass, BoolProp};
        let mut props = vec![
            Property::Any,
            Property::LAmp,
            Property::Xan,
            Property::Xps,
            Property::Xsp,
            Property::Xuc,
            Property::Xwd,
        ];
        for v in 0..=u8::MAX {
            props.extend(CategoryGroup::from_u8(v).map(Property::Group));
            props.extend(GeneralCategory::from_u8(v).map(Property::Category));
            props.extend(Script::from_u8(v).map(Property::Script));
            props.extend(Script::from_u8(v).map(Property::ScriptExtensions));
            props.extend(BidiClass::from_u8(v).map(Property::Bidi));
            props.extend(BoolProp::from_u8(v).map(Property::Bool));
        }
        let mut sets: Vec<ClassSet> = props
            .iter()
            .flat_map(|&prop| {
                [false, true].map(|negated| ClassSet {
                    ranges: vec![],
                    props: vec![PropItem { prop, negated }],
                    negated: false,
                })
            })
            .collect();
        let greek = Property::Script(Script::Greek);
        let nd = Property::Category(GeneralCategory::Nd);
        for negated in [false, true] {
            sets.push(ClassSet {
                ranges: vec![(0x41, 0x43), (0x3b0, 0x3c0), (0x10_fff0, 0x10_ffff)],
                props: vec![PropItem {
                    prop: greek,
                    negated: false,
                }],
                negated,
            });
            sets.push(ClassSet {
                ranges: vec![(0x30, 0x39), (0xd800, 0xdfff)],
                props: vec![
                    PropItem {
                        prop: nd,
                        negated: true,
                    },
                    PropItem {
                        prop: Property::Xsp,
                        negated: false,
                    },
                ],
                negated,
            });
            sets.push(ClassSet {
                ranges: vec![(0, 0x10_ffff)],
                props: vec![PropItem {
                    prop: greek,
                    negated: true,
                }],
                negated,
            });
        }
        let want = cg_pcre2_syntax::ir::resolve_sets(&sets, MAX_UNICODE).unwrap();
        for (set, want) in sets.iter().zip(want) {
            assert_eq!(ranges(set, true).unwrap(), want, "{set:?}");
        }
    }

    /// Every property `\p{..}` can name.
    /// Writes `prop_static.rs`, every general category's and script's
    /// ranges as `build_prop` builds them from the property runs, when
    /// `CG_PCRE2_GEN_PROP_STATIC` names the file:
    /// `CG_PCRE2_GEN_PROP_STATIC=crates/cg-pcre2/src/linear/prop_static.rs cargo test
    /// -p cg-pcre2 --lib write_prop_static`.
    #[test]
    fn write_prop_static() {
        let Ok(path) = std::env::var("CG_PCRE2_GEN_PROP_STATIC") else {
            return;
        };
        use std::fmt::Write;
        let mut s = String::new();
        s.push_str(
            "//! Every general category's and every script's code points, as
",
        );
        s.push_str(
            "//! `class::build_prop` builds them from the property runs. Generated by
",
        );
        s.push_str(
            "//! `linear::class::tests::write_prop_static`; do not edit.
//! `static_ranges_equal_the_block_walk` checks it.
//!
//! Each table is a `const` inside `verus!`, so proofs read it, and each
//! table's ASCII part is proved by evaluation to hold exactly the ASCII
//! code points with its property (`lemma_category_ascii`,
//! `lemma_script_ascii`: `class::ascii_in`, against
//! `cg_pcre2_unicode::props::ascii_has_property`), and each table to be
//! normalized (`class::normal_from`). `category` and `script` return a
//! value's table with both facts, and name it: the table is
//! `category_table` (`script_table`) at the value's index
//! (`class::category_index`, `script_index`). `category_tables` returns
//! every category's table in discriminant order, each proved to be
//! `category_table` at its index, for `class::union_ranges`.

#[cfg(verus_keep_ghost)]
use super::class::{ascii_in, category_index, lemma_normal_from, normal_from};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::normal;
#[cfg(verus_keep_ghost)]
use cg_pcre2_unicode::props::Property;
use cg_pcre2_unicode::props::{GeneralCategory, Script};
use vstd::prelude::*;

verus! {

",
        );
        // `kind`: the enum (`GeneralCategory`, `Script`); `prop`: the
        // `Property` variant; `var`: the lookup's parameter; `names`: each
        // value's variant name; `own_index`: whether to write `{lower}_index`
        // here (`category_index` is `class`'s, for `lemma_union_ascii`).
        let table = |s: &mut String,
                     name: &str,
                     kind: &str,
                     prop: &str,
                     lower: &str,
                     var: &str,
                     rows: &[Box<[(u32, u32)]>],
                     names: &[String],
                     own_index: bool| {
            for (i, r) in rows.iter().enumerate() {
                writeln!(
                    s,
                    "#[verifier::opaque]
#[rustfmt::skip]
pub(super) const {name}_{i}: [(u32, u32); {}] = [",
                    r.len()
                )
                .unwrap();
                for (lo, hi) in r.iter() {
                    write!(s, "({lo:#x}, {hi:#x}), ").unwrap();
                }
                s.push_str("];\n\n");
            }
            for (i, n) in names.iter().enumerate() {
                writeln!(
                    s,
                    "#[rustfmt::skip]
proof fn lemma_{lower}_{i}()
    ensures
        ascii_in({name}_{i}@, Property::{prop}({kind}::{n})),
{{
    reveal({name}_{i});
    assert(ascii_in({name}_{i}@, Property::{prop}({kind}::{n}))) by (compute_only);
}}

#[rustfmt::skip]
proof fn lemma_{lower}_normal_{i}()
    ensures
        normal_from({name}_{i}@, 0),
{{
    reveal({name}_{i});
    assert(normal_from({name}_{i}@, 0)) by (compute_only);
}}

#[rustfmt::skip]
proof fn lemma_{lower}_named_{i}()
    ensures
        {lower}_index({kind}::{n}) == {i},
        {kind}::spec_from_u8({i}u8) == Some({kind}::{n}),
        {lower}_table({lower}_index({kind}::{n})) == {name}_{i}@,
{{
    assert({lower}_index({kind}::{n}) == {i}) by (compute_only);
    assert({kind}::spec_from_u8({i}u8) == Some({kind}::{n})) by (compute_only);
}}
"
                )
                .unwrap();
            }
            writeln!(
                s,
                "/// `{var}`'s table, [`{lower}_table`] at `{var}`'s index: normalized,
/// and holding exactly the ASCII code points of `{var}`'s property.
#[rustfmt::skip]
#[verifier::spinoff_prover]
pub(super) fn {lower}({var}: {kind}) -> (r: &'static [(u32, u32)])
    ensures
        r@ == {lower}_table({lower}_index({var})),
        normal(r@, 0x10_ffff),
        ascii_in(r@, Property::{prop}({var})),
{{
    match {var} {{"
            )
            .unwrap();
            for (i, n) in names.iter().enumerate() {
                writeln!(
                    s,
                    "        {kind}::{n} => {{
            proof {{ lemma_{lower}_{i}(); lemma_{lower}_normal_{i}(); lemma_normal_from({name}_{i}@); lemma_{lower}_named_{i}(); }}
            &{name}_{i}
        }},"
                )
                .unwrap();
            }
            s.push_str("    }\n}\n\n");
            if own_index {
                writeln!(
                    s,
                    "/// `{var}`'s discriminant, its table's index.
#[rustfmt::skip]
pub(super) open spec fn {lower}_index({var}: {kind}) -> int {{
    match {var} {{"
                )
                .unwrap();
                for (i, n) in names.iter().enumerate() {
                    writeln!(s, "        {kind}::{n} => {i},").unwrap();
                }
                s.push_str("    }\n}\n\n");
                writeln!(
                    s,
                    "/// [`{lower}_index`] is `{var}`'s discriminant: [`lemma_{lower}_ascii`]'s
/// table at it is `{var}`'s.
#[rustfmt::skip]
#[verifier::spinoff_prover]
pub(super) proof fn lemma_{lower}_index({var}: {kind})
    ensures
        0 <= {lower}_index({var}) < {},
        {kind}::spec_from_u8({lower}_index({var}) as u8) == Some({var}),
{{
    match {var} {{",
                    names.len()
                )
                .unwrap();
                for (i, n) in names.iter().enumerate() {
                    writeln!(s, "        {kind}::{n} => lemma_{lower}_named_{i}(),").unwrap();
                }
                s.push_str("    }\n}\n\n");
            }
            writeln!(
                s,
                "/// The table of the value with discriminant `i` (`{name}_i`).
#[rustfmt::skip]
pub(super) open spec fn {lower}_table(i: int) -> Seq<(u32, u32)> {{"
            )
            .unwrap();
            for i in 0..rows.len() {
                writeln!(s, "    if i == {i} {{ {name}_{i}@ }} else").unwrap();
            }
            s.push_str("    { Seq::empty() }\n}\n\n");
            writeln!(
                s,
                "/// [`{lower}_table`] at `i` holds exactly the ASCII code points with its property.
#[rustfmt::skip]
pub(super) proof fn lemma_{lower}_ascii(i: int)
    requires
        0 <= i < {},
    ensures
        ascii_in({lower}_table(i), Property::{prop}({kind}::spec_from_u8(i as u8)->0)),
{{",
                rows.len()
            )
            .unwrap();
            for i in 0..rows.len() {
                writeln!(s, "    if i == {i} {{ lemma_{lower}_{i}(); }}").unwrap();
            }
            s.push_str("}\n\n");
        };
        // `{lower}_tables`: every table, in discriminant order, each proved
        // to be `{lower}_table` at its index and normalized.
        let tables = |s: &mut String, name: &str, lower: &str, n: usize| {
            writeln!(
                s,
                "/// The tables of [`{lower}`]'s values, in discriminant order: entry `i`
/// is [`{lower}_table`] at `i`, normalized.
#[rustfmt::skip]
#[verifier::spinoff_prover]
pub(super) fn {lower}_tables() -> (r: [&'static [(u32, u32)]; {n}])
    ensures
        forall|i: int| 0 <= i < {n} ==> (#[trigger] r@[i])@ == {lower}_table(i) && normal(r@[i]@, 0x10_ffff),
{{
    let r: [&'static [(u32, u32)]; {n}] = ["
            )
            .unwrap();
            for i in 0..n {
                writeln!(s, "        &{name}_{i},").unwrap();
            }
            writeln!(
                s,
                "    ];
    proof {{
        assert forall|i: int| 0 <= i < {n} implies (#[trigger] r@[i])@ == {lower}_table(i) && normal(r@[i]@, 0x10_ffff) by {{"
            )
            .unwrap();
            for i in 0..n {
                let head = if i == 0 {
                    "            if"
                } else {
                    "            } else if"
                };
                writeln!(
                    s,
                    "{head} i == {i} {{
                lemma_{lower}_normal_{i}();
                lemma_normal_from({name}_{i}@);
                assert(r@[{i}]@ == {name}_{i}@);"
                )
                .unwrap();
            }
            s.push_str("            }\n        }\n    }\n    r\n}\n\n");
        };
        let cat_values: Vec<GeneralCategory> =
            (0..=u8::MAX).map_while(GeneralCategory::from_u8).collect();
        let cats: Vec<_> = cat_values
            .iter()
            .map(|&c| build_prop(Property::Category(c)).unwrap())
            .collect();
        let cat_names: Vec<String> = cat_values.iter().map(|c| format!("{c:?}")).collect();
        let script_values: Vec<Script> = (0..=u8::MAX).map_while(Script::from_u8).collect();
        let scripts: Vec<_> = script_values
            .iter()
            .map(|&v| build_prop(Property::Script(v)).unwrap())
            .collect();
        let script_names: Vec<String> = script_values.iter().map(|v| format!("{v:?}")).collect();
        table(
            &mut s,
            "CATEGORY",
            "GeneralCategory",
            "Category",
            "category",
            "c",
            &cats,
            &cat_names,
            false,
        );
        table(
            &mut s,
            "SCRIPT",
            "Script",
            "Script",
            "script",
            "s",
            &scripts,
            &script_names,
            true,
        );
        tables(&mut s, "CATEGORY", "category", cats.len());
        s.push_str("} // verus!\n");
        std::fs::write(path, s).unwrap();
    }

    /// The generated tables are what `build_prop` builds from the property
    /// runs, and so is every property `prop_ranges` builds from them: a
    /// group, `L&`, `Xan` and `Xwd`.
    #[test]
    fn static_ranges_equal_the_block_walk() {
        for p in every_property() {
            assert_eq!(prop_ranges(p).unwrap(), &*build_prop(p).unwrap(), "{p:?}");
        }
        use super::super::prop_static::{category, category_tables};
        let tables = category_tables();
        assert_eq!(tables.len(), CATEGORIES);
        assert_eq!((0..=u8::MAX).map_while(Script::from_u8).count(), SCRIPTS);
        // The tables `union_ranges` reads are `category`'s, in
        // discriminant order (proved too: `category_tables`' contract).
        for (i, t) in tables.iter().enumerate() {
            let c = u8::try_from(i)
                .ok()
                .and_then(GeneralCategory::from_u8)
                .unwrap_or_else(|| panic!("category {i}"));
            assert_eq!(*t, category(c), "{c:?}");
        }
    }

    /// What each table's `ascii_in` lemma proves, both ways: an ASCII code
    /// point is in table `i` just when it has `i`'s property.
    #[test]
    fn static_tables_hold_exactly_their_ascii() {
        use super::super::prop_static::{category, script};
        let tables = (0..=u8::MAX)
            .map_while(GeneralCategory::from_u8)
            .map(|c| (category(c), Property::Category(c)));
        let scripts = (0..=u8::MAX)
            .map_while(Script::from_u8)
            .map(|s| (script(s), Property::Script(s)));
        for (t, p) in tables.chain(scripts) {
            for cp in 0..0x80u32 {
                let held = t.iter().any(|&(lo, hi)| lo <= cp && cp <= hi);
                assert_eq!(held, has_property(cp, p), "{p:?} at {cp:#x}");
            }
        }
    }

    /// What `lemma_union_ascii` proves of the unions `prop_ranges` builds
    /// from the category tables: an ASCII code point is in a group's, `L&`'s,
    /// `Xan`'s or `Xwd`'s ranges just when it has the property.
    #[test]
    fn union_ranges_hold_exactly_their_ascii() {
        let mut unions = vec![Property::LAmp, Property::Xan, Property::Xwd];
        unions.extend(
            (0..=u8::MAX)
                .filter_map(CategoryGroup::from_u8)
                .map(Property::Group),
        );
        for p in unions {
            let v = prop_ranges(p).unwrap_or_else(|| panic!("{p:?}"));
            for cp in 0..0x80u32 {
                let held = v.iter().any(|&(lo, hi)| lo <= cp && cp <= hi);
                assert_eq!(held, has_property(cp, p), "{p:?} at {cp:#x}");
            }
        }
    }

    /// A pattern is led by a wide class when its first item, through groups,
    /// captures and repeats taken at least once, is a class whose code points
    /// begin with 16 or more multi-unit lead units; not when that item may be
    /// skipped, is narrow, has no ASCII member and a few ranges (its start
    /// loops on every ASCII unit, a run, #1266), or is not a class.
    #[test]
    fn wide_leading_classes() {
        use crate::options::{CompileOptions, UTF};
        use crate::regex::Regex;
        let rows: [(&[u8], bool); 18] = [
            (br"[\p{M}a]+x", true),
            (br"\p{Lu}+x", true),
            (br"([\p{Lo}_])x", true),
            (br"(?:\p{L}{2,})", true),
            (br"[\p{Greek}\p{Cyrillic}\p{Han}0-9]+x", true),
            (br"\P{L}y", true),
            (br"[^a]+", true),
            // No ASCII member, but a property's many ranges.
            (br"\p{M}+x", true),
            (br"(\p{Lo})x", true),
            (br"[\p{Greek}\p{Cyrillic}\p{Han}]+x", true),
            // No ASCII member and few ranges: the start is a run (#1266).
            (br"[^\x00-\x7f]+", false),
            (br"(?:[\x{100}-\x{10ffff}])+", false),
            (br"[A-Z]+x", false),
            (br"\p{Greek}+x", false),
            (br"x\p{M}+", false),
            (br"\p{M}*x", false),
            (br"\p{M}+x|y", false),
            (br"\w+x", false),
        ];
        for (p, want) in rows {
            let re = Regex::new_tiered_up(p, &CompileOptions::with_options(UTF)).unwrap();
            let lin = re.program().linear().unwrap();
            assert_eq!(
                leads_wide(&lin.ir),
                want,
                "{}: led by a wide class",
                String::from_utf8_lossy(p)
            );
        }
    }

    fn every_property() -> Vec<Property> {
        use cg_pcre2_unicode::props::{BidiClass, BoolProp};
        let mut props = vec![
            Property::Any,
            Property::LAmp,
            Property::Xan,
            Property::Xps,
            Property::Xsp,
            Property::Xuc,
            Property::Xwd,
        ];
        for v in 0..=u8::MAX {
            props.extend(CategoryGroup::from_u8(v).map(Property::Group));
            props.extend(GeneralCategory::from_u8(v).map(Property::Category));
            props.extend(Script::from_u8(v).map(Property::Script));
            props.extend(Script::from_u8(v).map(Property::ScriptExtensions));
            props.extend(BidiClass::from_u8(v).map(Property::Bidi));
            props.extend(BoolProp::from_u8(v).map(Property::Bool));
        }
        props
    }

    /// Each property has its own cell, and the cells are exactly
    /// `CELLS_LEN`: the counts are each enum's.
    #[test]
    fn cells_cover_every_property() {
        let props = every_property();
        let mut seen = std::collections::BTreeSet::new();
        for &prop in &props {
            let cell = cell_of(prop).unwrap_or_else(|| panic!("{prop:?} has no cell"));
            assert!(cell < CELLS_LEN, "{prop:?}: cell {cell}");
            assert!(seen.insert(cell), "{prop:?} shares cell {cell}");
        }
        assert_eq!(seen.len(), CELLS_LEN);
    }

    /// The block walk's runs are the runs a lookup of every code point
    /// finds: the same starts, each with the record `props` gives it.
    #[test]
    fn block_walk_runs_equal_the_code_point_walk() {
        let mut want: Vec<Run> = Vec::new();
        for c in 0..=MAX_UNICODE {
            let r = props::props(c);
            if want.last().is_none_or(|&(_, last)| !std::ptr::eq(last, r)) {
                want.push((c, r));
            }
        }
        let got = runs().unwrap();
        assert_eq!(got.len(), want.len());
        for (g, w) in got.iter().zip(&want) {
            assert_eq!(g.0, w.0);
            assert!(std::ptr::eq(g.1, w.1), "record at {:#x}", g.0);
        }
    }

    /// Each property's cached ranges hold exactly the code points
    /// `has_property` accepts, for every property and every code point,
    /// and they are normalized (sorted, merged, non-empty).
    #[test]
    fn cached_property_ranges_equal_has_property_everywhere() {
        let props = every_property();
        let threads = std::thread::available_parallelism().map_or(4, |n| n.get());
        std::thread::scope(|s| {
            for chunk in props.chunks(props.len().div_ceil(threads)) {
                s.spawn(move || {
                    for &prop in chunk {
                        let got = prop_ranges(prop).unwrap();
                        for w in got.windows(2) {
                            assert!(w[0].1 + 1 < w[1].0, "{prop:?}: {w:?} not merged");
                        }
                        let mut k = 0;
                        for c in 0..=MAX_UNICODE {
                            while k < got.len() && got[k].1 < c {
                                k += 1;
                            }
                            let cached = k < got.len() && got[k].0 <= c;
                            assert_eq!(cached, has_property(c, prop), "{prop:?} at {c:#x}");
                        }
                        // A second read is the same cell.
                        assert!(std::ptr::eq(got, prop_ranges(prop).unwrap()));
                    }
                });
            }
        });
    }

    #[test]
    fn negated_sets_and_bytes() {
        let set = ClassSet {
            ranges: vec![(0x61, 0x7a)],
            props: vec![],
            negated: true,
        };
        assert_eq!(
            ranges(&set, true).unwrap(),
            vec![(0, 0x60), (0x7b, MAX_UNICODE)]
        );
        assert_eq!(ranges(&set, false).unwrap(), vec![(0, 0x60), (0x7b, 0xff)]);
        let all = ClassSet {
            ranges: vec![(0, MAX_UNICODE)],
            props: vec![],
            negated: true,
        };
        assert_eq!(ranges(&all, true).unwrap(), vec![]);
        assert_eq!(ranges(&all, false).unwrap(), vec![]);
    }
}
