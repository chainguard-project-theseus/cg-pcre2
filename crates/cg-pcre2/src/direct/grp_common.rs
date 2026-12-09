//! The parts of a grouped direct emit that do not depend on how it lays
//! out its code (verus/theorems/DE1.md, items 11 to 17 and 21), proved
//! against the grouped stage proofs' specifications. A pattern of
//! alternatives and groups, `^` first and `$` last or not, is read an
//! element at a time ([`read_el`]: the elements [`pat_gtoks`] reads), and
//! as each is read:
//!
//! - a repeat's mode is decided by a lookahead over the raw pattern, its
//!   groups found by depth-counting scans, at most [`WALK_FUEL`] element
//!   reads, `$` answered by the repeat's item ([`grep_mode`]:
//!   auto-possessification's [`gwalk`], [`gchosen_at`], [`doll_apart`]);
//! - the start bits take one step ([`Fold`]: [`tstep`], so the fold is
//!   [`tfold`], and at the end [`gmap`]);
//! - the lead takes the element, passes an anchor, and is dropped at an
//!   `|` outside every group ([`LeadRun`]: [`glead_chars`]);
//! - the gate takes it ([`Gate`]: [`gfrom`], so the pattern is a
//!   [`gpattern`] and its groups [`gcap_fit`]), declining at a group nested
//!   [`GROUP_DEPTH_MAX`] deep, and at an anchor where its caller takes
//!   none (`MULTILINE`, `NEWLINE_NUL`);
//! - the budget counts it ([`Budget`]: `4 * (2 * E + 1) * R` below 1000, as
//!   `engine::gseq_accepted` has it), declining at the first element that
//!   crosses it;
//! - its code units are checked, declining a class or `\d` written
//!   caselessly and `\d` under UCP ([`clean`]: [`case_ok`]).
//!
//! Every function is sound under any decline: an answer it gives is the
//! specification's, and `None` (or `false`) leaves the pattern to the IR
//! path. `direct::grp` composes them with its code layout.

use super::{Item, Piece, disjoint, flip, is_plain, item_mask, one_bit, piece_desc, read_piece};
#[cfg(verus_keep_ghost)]
use super::{
    dig_bits, it_set, it_tok, lead_at, lead_chars, lead_inv, lead_pairs, lemma_lead_empty,
    lemma_lead_end, lemma_lead_prefix, lemma_lead_step, lemma_lead_whole, only_bit, pc_tok,
    read_ok, run_lead, suffix_greed, tok_pair,
};
#[cfg(verus_keep_ghost)]
use crate::analysis::study::bits::{
    Tf, eb, el_desc, gmap, lemma_holds_union, lemma_tfold_cat, lemma_tfold_one, sopt, tclose, tf0,
    tfail, tfin, tfold, tinit, tnext, tok_bits, top_is, tset, tstep,
};
use crate::analysis::study::bits::{Tst, or_bits, pair_none, zero_bits};
use crate::analysis::study::sat_add;
#[cfg(verus_keep_ghost)]
use crate::analysis::study::{default_fcc, holds, sat, sp_pair};
#[cfg(verus_keep_ghost)]
use crate::compile::gseq::{
    doll_apart, doll_free, gbars, gchosen_at, gcl, gclose, gnext, gopt, gwalk, lemma_gcl_ge,
    lemma_nrep_cat, noanc, nrep, one_of, wrap,
};
#[cfg(verus_keep_ghost)]
use crate::compile::subset::{bit_set, rep_mode};
use crate::compile::try_push;
use crate::driver::Lead;
use crate::options::CompileOptions;
use crate::vm::{CodeUnit, RepeatMode};
use cg_pcre2_syntax::ast::Greed;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::Anchor;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::parse::MAX_GROUP_NUMBER;
#[cfg(any(test, verus_keep_ghost))]
use cg_pcre2_syntax::parse::opt;
use cg_pcre2_syntax::subset::{GTok, Tok};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::subset::{
    anc_at, apart, ascii_flip, bar_at, cap_at, case_ok, char_tok, close_at, cmt_at, cmt_end,
    cmt_run, cskip, dig_at, dig_set, gcap_fit, gfrom, gitem_at, gpattern, item_at,
    lemma_anc_ends_from, lemma_rep_tok, letter, ncap, open_at, pat_anc, pat_gtoks, piece_len,
    plain, qmark_at, quant_unit, rep_greed, rep_tok, tok_has, tok_set, type_mark,
};
use vstd::prelude::*;

verus! {

/// The most groups a grouped direct emit has open one inside another: it
/// leaves a pattern nested deeper to the IR path, which bounds the code
/// it moves when a group's `|` or `)?` is read (DE1's single-pass design
/// A) to that many times the code.
pub(crate) const GROUP_DEPTH_MAX: usize = 8;

/// The most elements a walk deciding a repeat reads.
pub(super) const WALK_FUEL: usize = 1000;

/// The most groups a walk deciding a repeat enters one call inside
/// another (verus/theorems/RN1.md): past it the walk declines.
pub(super) const WALK_DEPTH: usize = 16;

/// The most capturing groups the gate takes ([`MAX_GROUP_NUMBER`]).
const CAPS_MAX: u32 = 65535;

// ---- Reading the elements ----

/// An element: a piece, a `(` (`true` for a capturing one), an `|`, a
/// `)` (`true` for an optional group's `)?`), or an anchor (`true` for
/// the last unit's `$`, `false` for the first's `^`).
pub(super) enum El {
    Piece(Piece),
    Open(bool),
    Bar,
    Close(bool),
    Anc(bool),
}

/// What [`read_el`] finds: the end of the pattern, or an element, where
/// it starts (past any comments) and where the next one does.
pub(super) enum Read {
    End,
    El(El, usize, usize),
}

/// The element `el` is, as [`pat_gtoks`] reads it under the compile
/// options `c`.
pub(super) open spec fn el_tok(el: El, c: u32) -> GTok {
    match el {
        El::Piece(pc) => GTok::P(pc_tok(pc, c)),
        El::Open(b) => GTok::Open(b),
        El::Bar => GTok::Bar,
        El::Close(q) => GTok::Close(q),
        El::Anc(d) => GTok::A(anc_of(d, c)),
    }
}

/// The IR anchor of `$` (`dollar`) or `^` under the compile options `c`,
/// as [`pat_anc`] reads it.
pub(super) open spec fn anc_of(dollar: bool, c: u32) -> Anchor {
    if dollar {
        Anchor::Dollar { endonly: c & opt::DOLLAR_ENDONLY != 0 }
    } else {
        Anchor::Circ
    }
}

/// [`gfrom`]'s test of the element `el`, the groups `cs` open and `fresh`
/// when it starts an alternative, groups nested at most `lim` deep.
pub(super) open spec fn gok(el: El, cs: Seq<bool>, fresh: bool, lim: int) -> bool {
    match el {
        El::Piece(_) | El::Anc(_) => true,
        El::Open(_) => cs.len() + 1 <= lim,
        El::Bar => !fresh,
        El::Close(_) => !fresh && cs.len() > 0,
    }
}

/// The groups open after the element `el`.
pub(super) open spec fn gcs(el: El, cs: Seq<bool>) -> Seq<bool> {
    match el {
        El::Open(b) => cs.push(b),
        El::Close(_) => cs.drop_last(),
        _ => cs,
    }
}

/// An alternative starts after the element `el`.
pub(super) open spec fn gfr(el: El) -> bool {
    el is Open || el is Bar
}

/// The element `el` read at `j` of `p` under the compile options `c`,
/// starting at `s` past any comments and ending at `nx`: the elements
/// from `j` on are it and those from `nx` on, [`gfrom`] from `j` is its
/// test and `gfrom` from `nx`, and a piece is the one at `s`.
pub(super) open spec fn read_at<U: CodeUnit>(p: Seq<U>, j: int, el: El, s: int, nx: int, c: u32) -> bool {
    &&& 0 <= j <= s < nx <= p.len()
    &&& pat_gtoks(p, j, c) == seq![el_tok(el, c)] + pat_gtoks(p, nx, c)
    &&& forall|cs: Seq<bool>, fresh: bool, lim: int| #[trigger] gfrom(p, j, cs, fresh, lim) == (gok(el, cs, fresh, lim) && gfrom(
        p,
        nx,
        gcs(el, cs),
        gfr(el),
        lim,
    ))
    &&& el matches El::Piece(pc) ==> read_ok(p, s, pc, c)
}

/// From `j` on, `p` has no more elements: comments to its end.
pub(super) open spec fn end_at<U: CodeUnit>(p: Seq<U>, j: int, c: u32) -> bool {
    &&& 0 <= j <= p.len()
    &&& pat_gtoks(p, j, c) == Seq::<GTok>::empty()
    &&& forall|cs: Seq<bool>, fresh: bool, lim: int| #[trigger] gfrom(p, j, cs, fresh, lim) == gfrom(
        p,
        p.len() as int,
        cs,
        fresh,
        lim,
    )
}

/// Code unit `k` of `p` is no `[` when `cl`, and starts no `\d` when `dg`.
pub(super) open spec fn ok_unit<U: CodeUnit>(p: Seq<U>, k: int, cl: bool, dg: bool) -> bool {
    &&& cl ==> p[k].spec_value() != 0x5b
    &&& dg ==> !dig_at(p, k)
}

/// Every code unit of `p` before `i` is [`ok_unit`].
pub(super) open spec fn clean<U: CodeUnit>(p: Seq<U>, i: int, cl: bool, dg: bool) -> bool {
    forall|k: int| 0 <= k < i ==> #[trigger] ok_unit(p, k, cl, dg)
}

/// Where the comment at `i` ends, if one is there ([`cmt_at`]); none of
/// its units is a `[` or a `\`.
fn cmt_len<U: CodeUnit>(pattern: &[U], i: usize) -> (r: Option<usize>)
    requires
        i < pattern@.len(),
    ensures
        r is Some == cmt_at(pattern@, i as int),
        r matches Some(e) ==> e == cmt_end(pattern@, i as int) && e <= pattern@.len() && forall|k: int|
            i <= k < e ==> (#[trigger] pattern@[k]).spec_value() != 0x5b && pattern@[k].spec_value() != 0x5c,
{
    let ghost p = pattern@;
    let n = pattern.len();
    if n - i <= 3 || pattern[i].value() != 0x28 || pattern[i + 1].value() != 0x3f || pattern[i + 2].value() != 0x23 {
        return None;
    }
    let mut j = i + 3;
    while j < n && is_plain(pattern[j].value())
        invariant
            p == pattern@,
            n == p.len(),
            i + 3 <= j <= n,
            cmt_run(p, i + 3) == (j - (i + 3)) + cmt_run(p, j as int),
            forall|k: int| i + 3 <= k < j ==> (#[trigger] p[k]).spec_value() <= 0x7f && plain(p[k].spec_value() as u8),
        decreases n - j,
    {
        j += 1;
    }
    proof {
        assert(cmt_run(p, j as int) == 0);
    }
    if j < n && pattern[j].value() == 0x29 {
        proof {
            assert forall|k: int| i <= k < j + 1 implies (#[trigger] p[k]).spec_value() != 0x5b && p[k].spec_value() != 0x5c by {
                if i + 3 <= k < j {
                    assert(plain(p[k].spec_value() as u8));
                    assert(p[k].spec_value() as u8 == p[k].spec_value());
                }
            }
        }
        Some(j + 1)
    } else {
        None
    }
}

/// The units from `j` on past the comments there: where the first that
/// starts none is, the elements and [`gfrom`] there what they are at `j`.
fn skip_cmts<U: CodeUnit>(pattern: &[U], j: usize, Ghost(c): Ghost<u32>) -> (s: usize)
    requires
        j <= pattern@.len(),
    ensures
        j <= s <= pattern@.len(),
        s < pattern@.len() ==> !cmt_at(pattern@, s as int),
        s == j || cmt_at(pattern@, j as int),
        s == cskip(pattern@, j as int),
        pat_gtoks(pattern@, j as int, c) == pat_gtoks(pattern@, s as int, c),
        forall|cs: Seq<bool>, fresh: bool, lim: int| #[trigger] gfrom(pattern@, j as int, cs, fresh, lim) == gfrom(
            pattern@,
            s as int,
            cs,
            fresh,
            lim,
        ),
        forall|k: int| j <= k < s ==> (#[trigger] pattern@[k]).spec_value() != 0x5b && pattern@[k].spec_value() != 0x5c,
{
    let ghost p = pattern@;
    let mut i = j;
    while i < pattern.len()
        invariant
            p == pattern@,
            j <= i <= p.len(),
            i == j || cmt_at(p, j as int),
            cskip(p, j as int) == cskip(p, i as int),
            pat_gtoks(p, j as int, c) == pat_gtoks(p, i as int, c),
            forall|cs: Seq<bool>, fresh: bool, lim: int| #[trigger] gfrom(p, j as int, cs, fresh, lim) == gfrom(
                p,
                i as int,
                cs,
                fresh,
                lim,
            ),
            forall|k: int| j <= k < i ==> (#[trigger] p[k]).spec_value() != 0x5b && p[k].spec_value() != 0x5c,
        decreases p.len() - i,
    {
        match cmt_len(pattern, i) {
            Some(e) => {
                proof {
                    assert(!open_at(p, i as int) && !cap_at(p, i as int) && !bar_at(p, i as int) && !close_at(p, i as int));
                    assert(pat_gtoks(p, i as int, c) == pat_gtoks(p, e as int, c));
                    assert(cskip(p, i as int) == cskip(p, e as int));
                    assert forall|cs: Seq<bool>, fresh: bool, lim: int| #[trigger] gfrom(p, i as int, cs, fresh, lim) == gfrom(
                        p,
                        e as int,
                        cs,
                        fresh,
                        lim,
                    ) by {}
                }
                i = e;
            },
            None => {
                proof {
                    assert(cskip(p, i as int) == i);
                }
                return i;
            },
        }
    }
    i
}

/// No unit of `p` from `a` to `b` is a `[` when `cl`, nor starts a `\d`
/// when `dg`.
fn units_ok<U: CodeUnit>(pattern: &[U], a: usize, b: usize, cl: bool, dg: bool) -> (r: bool)
    requires
        a <= b <= pattern@.len(),
    ensures
        r ==> forall|k: int| a <= k < b ==> #[trigger] ok_unit(pattern@, k, cl, dg),
{
    let n = pattern.len();
    let mut k = a;
    while k < b
        invariant
            a <= k <= b <= n,
            n == pattern@.len(),
            forall|x: int| a <= x < k ==> #[trigger] ok_unit(pattern@, x, cl, dg),
        decreases b - k,
    {
        let v = pattern[k].value();
        if cl && v == 0x5b {
            return false;
        }
        if dg && v == 0x5c && k + 1 < n && pattern[k + 1].value() == 0x64 {
            return false;
        }
        k += 1;
    }
    true
}

/// The element of `pattern` at `j`, past any comments, under the compile
/// options `c`: the end, or an element ([`read_at`]); `None` at a unit no
/// element starts with, or when `cl` or `dg` and a unit read is not
/// [`ok_unit`] (a class or `\d` written caselessly, `\d` under UCP).
pub(super) fn read_el<U: CodeUnit>(pattern: &[U], j: usize, cl: bool, dg: bool, Ghost(c): Ghost<u32>) -> (r: Option<Read>)
    requires
        j <= pattern@.len(),
    ensures
        r matches Some(Read::End) ==> end_at(pattern@, j as int, c) && forall|k: int| j <= k < pattern@.len() ==> #[trigger] ok_unit(
            pattern@,
            k,
            cl,
            dg,
        ),
        r matches Some(Read::El(el, s, nx)) ==> read_at(pattern@, j as int, el, s as int, nx as int, c) && forall|k: int|
            j <= k < nx ==> #[trigger] ok_unit(pattern@, k, cl, dg),
        r matches Some(Read::El(_, s, _)) ==> s == j || cmt_at(pattern@, j as int),
        r matches Some(Read::End) ==> j == pattern@.len() || cmt_at(pattern@, j as int),
        r matches Some(Read::El(El::Piece(pc), _, nx)) ==> nx == pc.next,
        r matches Some(Read::El(el, s, _)) ==> (!(el is Piece) ==> !item_at(pattern@, s as int)),
{
    let ghost p = pattern@;
    let n = pattern.len();
    let s = skip_cmts(pattern, j, Ghost(c));
    proof {
        assert forall|k: int| j <= k < s implies #[trigger] ok_unit(p, k, cl, dg) by {}
    }
    if s >= n {
        return Some(Read::End);
    }
    let v = pattern[s].value();
    if v == 0x28 {
        if n - s > 2 && pattern[s + 1].value() == 0x3f && pattern[s + 2].value() == 0x3a {
            proof {
                assert(open_at(p, s as int));
                assert forall|k: int| j <= k < s + 3 implies #[trigger] ok_unit(p, k, cl, dg) by {}
            }
            return Some(Read::El(El::Open(false), s, s + 3));
        }
        if n - s > 1 && pattern[s + 1].value() != 0x3f && pattern[s + 1].value() != 0x2a {
            proof {
                assert(cap_at(p, s as int) && !open_at(p, s as int));
                assert forall|k: int| j <= k < s + 1 implies #[trigger] ok_unit(p, k, cl, dg) by {}
            }
            return Some(Read::El(El::Open(true), s, s + 1));
        }
        return None;
    }
    if v == 0x7c {
        proof {
            assert(bar_at(p, s as int) && !open_at(p, s as int) && !cap_at(p, s as int));
            assert forall|k: int| j <= k < s + 1 implies #[trigger] ok_unit(p, k, cl, dg) by {}
        }
        return Some(Read::El(El::Bar, s, s + 1));
    }
    if v == 0x29 {
        let q = s + 1 < n && pattern[s + 1].value() == 0x3f;
        let nx = if q {
            s + 2
        } else {
            s + 1
        };
        proof {
            assert(close_at(p, s as int) && !bar_at(p, s as int) && !open_at(p, s as int) && !cap_at(p, s as int));
            assert(q == qmark_at(p, s + 1));
            assert forall|k: int| j <= k < nx implies #[trigger] ok_unit(p, k, cl, dg) by {}
        }
        return Some(Read::El(El::Close(q), s, nx));
    }
    // `^` is an anchor as the first element, past the comments the
    // pattern starts with.
    if v == 0x5e && j != 0 {
        return None;
    }
    if v == 0x5e || (s + 1 == n && v == 0x24) {
        let dollar = v == 0x24;
        proof {
            assert(anc_at(p, s as int) && !close_at(p, s as int) && !bar_at(p, s as int) && !open_at(p, s as int) && !cap_at(
                p,
                s as int,
            ));
            assert(pat_anc(p, s as int, c) == anc_of(dollar, c));
            assert(pat_gtoks(p, s as int, c) == seq![GTok::A(anc_of(dollar, c))] + pat_gtoks(p, s + 1, c));
            assert forall|cs: Seq<bool>, fresh: bool, lim: int| #[trigger] gfrom(p, s as int, cs, fresh, lim) == gfrom(
                p,
                s + 1,
                cs,
                false,
                lim,
            ) by {}
            assert forall|k: int| j <= k < s + 1 implies #[trigger] ok_unit(p, k, cl, dg) by {}
        }
        return Some(Read::El(El::Anc(dollar), s, s + 1));
    }
    let pc = read_piece(pattern, s, true, Ghost(c))?;
    let nx = pc.next;
    if (cl || dg) && !units_ok(pattern, s, nx, cl, dg) {
        return None;
    }
    proof {
        assert(!open_at(p, s as int) && !cap_at(p, s as int) && !bar_at(p, s as int) && !close_at(p, s as int));
        assert(!anc_at(p, s as int));
        assert(gitem_at(p, s as int));
        assert(pat_gtoks(p, s as int, c) == seq![GTok::P(pc_tok(pc, c))] + pat_gtoks(p, s + piece_len(p, s as int), c));
        assert forall|cs: Seq<bool>, fresh: bool, lim: int| #[trigger] gfrom(p, s as int, cs, fresh, lim) == gfrom(
            p,
            nx as int,
            cs,
            false,
            lim,
        ) by {}
        if !(cl || dg) {
            assert forall|k: int| s <= k < nx implies #[trigger] ok_unit(p, k, cl, dg) by {}
        }
    }
    Some(Read::El(El::Piece(pc), s, nx))
}

/// A run of [`ok_unit`]s after a [`clean`] prefix.
pub(super) proof fn lemma_clean_more<U: CodeUnit>(p: Seq<U>, i: int, j: int, cl: bool, dg: bool)
    requires
        clean(p, i, cl, dg),
        0 <= i <= j,
        forall|k: int| i <= k < j ==> #[trigger] ok_unit(p, k, cl, dg),
    ensures
        clean(p, j, cl, dg),
{
}

/// A pattern read through clean, `cl` under `CASELESS` and `dg` under
/// `CASELESS` or UCP, is written within the subset's cases.
pub(super) proof fn lemma_clean_case_ok<U: CodeUnit>(p: Seq<U>, c: u32, cl: bool, dg: bool)
    requires
        clean(p, p.len() as int, cl, dg),
        cl == (c & opt::CASELESS != 0),
        dg == (c & opt::CASELESS != 0 || c & opt::UCP != 0),
    ensures
        case_ok(p, c),
{
    assert forall|i: int| dg implies !#[trigger] dig_at(p, i) by {
        if 0 <= i < p.len() {
            assert(ok_unit(p, i, cl, dg));
        }
    }
    assert forall|i: int| 0 <= i < p.len() && cl implies (#[trigger] p[i]).spec_value() != 0x5b by {
        assert(ok_unit(p, i, cl, dg));
    }
}

// ---- Positions ----

/// A pattern's elements read as one outer group ([`wrap`]), as
/// auto-possessification walks them.
pub(super) open spec fn ges<U: CodeUnit>(p: Seq<U>, c: u32) -> Seq<GTok> {
    wrap(pat_gtoks(p, 0, c))
}

/// Unit `j` of `p` is at element `k` of [`ges`]: the elements from `j` on
/// are those from `k` on, the outer group's `)` aside.
pub(super) open spec fn at_el<U: CodeUnit>(p: Seq<U>, c: u32, j: int, k: int) -> bool {
    let ts = pat_gtoks(p, 0, c);
    &&& 0 <= j <= p.len()
    &&& 1 <= k <= ts.len() + 1
    &&& pat_gtoks(p, j, c) == ts.subrange(k - 1, ts.len() as int)
}

/// The start of a pattern is its first element, after the outer `(`.
pub(super) proof fn lemma_at_start<U: CodeUnit>(p: Seq<U>, c: u32)
    ensures
        at_el(p, c, 0, 1),
{
    let ts = pat_gtoks(p, 0, c);
    assert(ts.subrange(0, ts.len() as int) =~= ts);
}

/// An element read at a position: it is the element there, and the next
/// position is the next element's.
pub(super) proof fn lemma_at_next<U: CodeUnit>(p: Seq<U>, c: u32, j: int, k: int, g: GTok, nx: int)
    requires
        at_el(p, c, j, k),
        0 <= nx <= p.len(),
        pat_gtoks(p, j, c) == seq![g] + pat_gtoks(p, nx, c),
    ensures
        k <= pat_gtoks(p, 0, c).len(),
        pat_gtoks(p, 0, c)[k - 1] == g,
        ges(p, c)[k] == g,
        ges(p, c).len() == pat_gtoks(p, 0, c).len() + 2,
        at_el(p, c, nx, k + 1),
{
    let ts = pat_gtoks(p, 0, c);
    let rest = pat_gtoks(p, nx, c);
    let tail = ts.subrange(k - 1, ts.len() as int);
    assert(tail.len() == 1 + rest.len());
    assert(tail[0] == g);
    assert(ts[k - 1] == tail[0]);
    assert(wrap(ts)[k] == ts[k - 1]);
    assert(ts.subrange(k, ts.len() as int) =~= tail.subrange(1, tail.len() as int));
    assert((seq![g] + rest).subrange(1, tail.len() as int) =~= rest);
}

/// The end of a pattern is the outer group's `)`, its last element.
pub(super) proof fn lemma_at_end<U: CodeUnit>(p: Seq<U>, c: u32, j: int, k: int)
    requires
        at_el(p, c, j, k),
        pat_gtoks(p, j, c) == Seq::<GTok>::empty(),
    ensures
        k == pat_gtoks(p, 0, c).len() + 1,
        ges(p, c)[k] == GTok::Close(false),
        ges(p, c).len() == k + 1,
{
    let ts = pat_gtoks(p, 0, c);
    assert(ts.subrange(k - 1, ts.len() as int).len() == 0);
    assert(wrap(ts)[k] == GTok::Close(false));
}

// ---- Deciding repeats ----

/// A scan [`gnext`] that stops at an `|` closes where [`gcl`] from just
/// after it does, and one that stops at a `)` is `gcl`'s.
pub(super) proof fn lemma_gnext_gcl(es: Seq<GTok>, j: int, d: nat)
    requires
        0 <= j <= es.len(),
    ensures
        ({
            let k = gnext(es, j, d);
            &&& j <= k
            &&& 0 <= k < es.len() && es[k] is Bar ==> gcl(es, j, d) == gcl(es, k + 1, 0)
            &&& 0 <= k < es.len() && es[k] is Close ==> gcl(es, j, d) == k
        }),
    decreases es.len() - j,
{
    if j < es.len() {
        match es[j] {
            GTok::Open(_) => lemma_gnext_gcl(es, j + 1, d + 1),
            GTok::Close(_) => if d > 0 {
                lemma_gnext_gcl(es, j + 1, (d - 1) as nat);
            },
            GTok::Bar => if d > 0 {
                lemma_gnext_gcl(es, j + 1, d);
            },
            GTok::P(_) | GTok::A(_) => lemma_gnext_gcl(es, j + 1, d),
        }
    }
}

/// What a walk compares with: `.` (`dot`, which no item is apart from),
/// or the characters of `bmask`, a repeat's item `bt`'s.
pub(super) open spec fn wbase(dot: bool, bmask: [u8; 32], bt: Tok) -> bool {
    &&& dot ==> !tok_set(bt)
    &&& !dot ==> tok_set(bt) && forall|x: u32| x < 256 ==> (#[trigger] bit_set(bmask, x) <==> tok_has(bt, x))
}

/// From `j0`, element `k0`, inside a group: where its `)` is, depth
/// counted, at most `fuel` elements read ([`gcl`]); the end of the
/// pattern for the outer group. `None` when fuel runs out or no element
/// is there.
fn close_at_<U: CodeUnit>(pattern: &[U], j0: usize, fuel: usize, Ghost(k0): Ghost<int>, Ghost(c): Ghost<u32>) -> (r: (
    Option<usize>,
    usize,
))
    requires
        at_el(pattern@, c, j0 as int, k0),
    ensures
        r.1 <= fuel,
        r.0 matches Some(j) ==> at_el(pattern@, c, j as int, gcl(ges(pattern@, c), k0, 0)),
{
    let ghost p = pattern@;
    let ghost es = ges(p, c);
    let mut j = j0;
    let mut f = fuel;
    let mut d: usize = 0;
    let ghost mut kk = k0;
    while f > 0
        invariant
            p == pattern@,
            es == ges(p, c),
            at_el(p, c, j as int, kk),
            f <= fuel,
            d <= fuel - f,
            gcl(es, k0, 0) == gcl(es, kk, d as nat),
        decreases f,
    {
        f -= 1;
        let Some(rd) = read_el(pattern, j, false, false, Ghost(c)) else {
            return (None, f);
        };
        match rd {
            Read::End => {
                proof {
                    lemma_at_end(p, c, j as int, kk);
                }
                if d == 0 {
                    return (Some(j), f);
                }
                return (None, f);
            },
            Read::El(el, _s, nx) => {
                let ghost g = el_tok(el, c);
                proof {
                    lemma_at_next(p, c, j as int, kk, g, nx as int);
                }
                match el {
                    El::Open(_) => {
                        d += 1;
                    },
                    El::Close(_) => {
                        if d == 0 {
                            return (Some(j), f);
                        }
                        d -= 1;
                    },
                    _ => {},
                }
                j = nx;
                proof {
                    kk = kk + 1;
                }
            },
        }
    }
    (None, f)
}

/// From `j0`, element `k0`, inside a group: its next `|` or `)`, depth
/// counted ([`gnext`]), whether it is an `|`, a `)?` if not, and where
/// the element after it starts; at least one element read when it finds
/// one, at most `fuel`.
fn sep_at<U: CodeUnit>(pattern: &[U], j0: usize, fuel: usize, Ghost(k0): Ghost<int>, Ghost(c): Ghost<u32>) -> (r: (
    Option<(bool, bool, usize)>,
    usize,
))
    requires
        at_el(pattern@, c, j0 as int, k0),
    ensures
        r.1 <= fuel,
        r.0 is Some ==> r.1 < fuel,
        r.0 matches Some((bar, q, after)) ==> ({
            let es = ges(pattern@, c);
            let m = gnext(es, k0, 0);
            &&& k0 <= m <= pat_gtoks(pattern@, 0, c).len()
            &&& bar ==> es[m] is Bar
            &&& !bar ==> es[m] == GTok::Close(q)
            &&& at_el(pattern@, c, after as int, m + 1)
        }),
{
    let ghost p = pattern@;
    let ghost es = ges(p, c);
    let mut j = j0;
    let mut f = fuel;
    let mut d: usize = 0;
    let ghost mut kk = k0;
    while f > 0
        invariant
            p == pattern@,
            es == ges(p, c),
            at_el(p, c, j as int, kk),
            k0 <= kk,
            f <= fuel,
            d <= fuel - f,
            gnext(es, k0, 0) == gnext(es, kk, d as nat),
        decreases f,
    {
        f -= 1;
        let Some(rd) = read_el(pattern, j, false, false, Ghost(c)) else {
            return (None, f);
        };
        match rd {
            Read::End => {
                return (None, f);
            },
            Read::El(el, _s, nx) => {
                let ghost g = el_tok(el, c);
                proof {
                    lemma_at_next(p, c, j as int, kk, g, nx as int);
                }
                match el {
                    El::Open(_) => {
                        d += 1;
                    },
                    El::Close(q) => {
                        if d == 0 {
                            return (Some((false, q, nx)), f);
                        }
                        d -= 1;
                    },
                    El::Bar => {
                        if d == 0 {
                            return (Some((true, false, nx)), f);
                        }
                    },
                    El::Piece(_) | El::Anc(_) => {},
                }
                j = nx;
                proof {
                    kk = kk + 1;
                }
            },
        }
    }
    (None, f)
}

/// Whether what follows from `j0`, element `k0` of [`ges`], lets a repeat
/// of `bt` (`greedy` or not) be possessive ([`gwalk`]): the elements read
/// off the raw pattern, a group's alternatives and its end found by
/// [`sep_at`] and [`close_at_`], at most `fuel` elements read in all;
/// `$` lets it be just when `doll` ([`doll_apart`]), `^` never.
/// Each group it enters is a call one `depth` less. `None` when fuel or
/// depth runs out or no element is there.
#[allow(clippy::too_many_arguments)]
fn gwalk_at<U: CodeUnit>(
    pattern: &[U],
    j0: usize,
    dot: bool,
    bmask: &[u8; 32],
    doll: bool,
    greedy: bool,
    caseless: bool,
    fuel: usize,
    depth: usize,
    Ghost(k0): Ghost<int>,
    Ghost(bt): Ghost<Tok>,
    Ghost(c): Ghost<u32>,
) -> (r: (Option<bool>, usize))
    requires
        at_el(pattern@, c, j0 as int, k0),
        wbase(dot, *bmask, bt),
        doll == doll_apart(bt),
        caseless == (c & opt::CASELESS != 0),
    ensures
        r.1 <= fuel,
        r.0 matches Some(b) ==> b == gwalk(ges(pattern@, c), bt, greedy, k0),
    decreases depth,
{
    let ghost p = pattern@;
    let ghost es = ges(p, c);
    let mut j = j0;
    let mut f = fuel;
    let ghost mut kk = k0;
    while f > 0
        invariant
            p == pattern@,
            es == ges(p, c),
            at_el(p, c, j as int, kk),
            f <= fuel,
            gwalk(es, bt, greedy, k0) == gwalk(es, bt, greedy, kk),
            wbase(dot, *bmask, bt),
            doll == doll_apart(bt),
            caseless == (c & opt::CASELESS != 0),
        decreases f,
    {
        f -= 1;
        let Some(rd) = read_el(pattern, j, false, false, Ghost(c)) else {
            return (None, f);
        };
        let (el, nx) = match rd {
            Read::End => {
                proof {
                    lemma_at_end(p, c, j as int, kk);
                    assert(gwalk(es, bt, greedy, kk + 1) == greedy);
                }
                return (Some(greedy), f);
            },
            Read::El(el, _s, nx) => (el, nx),
        };
        let ghost g = el_tok(el, c);
        proof {
            lemma_at_next(p, c, j as int, kk, g, nx as int);
        }
        match el {
            El::Anc(d) => {
                // `$` lets the repeat be possessive as `doll` says; `^`
                // never does.
                return (Some(d && doll), f);
            },
            El::Piece(pc) => {
                proof {
                    lemma_rep_tok(it_tok(pc.item, c), c);
                }
                if dot || pc.item.kind == 1 {
                    proof {
                        if pc.item.kind == 1 {
                            assert(it_tok(pc.item, c) is Any || it_tok(pc.item, c) is AnyNl);
                        }
                        assert(!apart(bt, it_tok(pc.item, c)));
                        assert(!apart(bt, rep_tok(it_tok(pc.item, c), c)));
                    }
                    return (Some(false), f);
                }
                let m = item_mask(&pc.item, caseless, Ghost(c));
                if !disjoint(bmask, &m) {
                    proof {
                        let x = choose|x: u32| x < 256 && #[trigger] bit_set(*bmask, x) && bit_set(m, x);
                        assert(tok_has(bt, x) && tok_has(it_tok(pc.item, c), x));
                        assert(!apart(bt, it_tok(pc.item, c)));
                        assert(!apart(bt, rep_tok(it_tok(pc.item, c), c)));
                    }
                    return (Some(false), f);
                }
                proof {
                    assert forall|x: u32| x < 256 implies !(#[trigger] tok_has(bt, x) && tok_has(it_tok(pc.item, c), x)) by {
                        assert(bit_set(*bmask, x) == tok_has(bt, x));
                        assert(bit_set(m, x) == tok_has(it_tok(pc.item, c), x));
                    }
                    assert(apart(bt, it_tok(pc.item, c)));
                }
                if pc.quant == 0 || pc.quant == 0x2b {
                    return (Some(true), f);
                }
                j = nx;
                proof {
                    kk = kk + 1;
                }
            },
            El::Close(_) => {
                if !greedy {
                    return (Some(false), f);
                }
                j = nx;
                proof {
                    kk = kk + 1;
                }
            },
            El::Bar => {
                let (o, f2) = close_at_(pattern, nx, f, Ghost(kk + 1), Ghost(c));
                f = f2;
                let Some(j2) = o else {
                    return (None, f);
                };
                proof {
                    lemma_gcl_ge(es, kk + 1, 0);
                }
                j = j2;
                proof {
                    kk = gcl(es, kk + 1, 0);
                }
            },
            El::Open(_) => {
                if depth == 0 {
                    return (None, f);
                }
                let (o, f2) = gwalk_at(pattern, nx, dot, bmask, doll, greedy, caseless, f, depth - 1, Ghost(kk + 1), Ghost(bt), Ghost(c));
                f = f2;
                match o {
                    None => {
                        return (None, f);
                    },
                    Some(false) => {
                        return (Some(false), f);
                    },
                    Some(true) => {},
                }
                let ghost ko = kk;
                let ghost fo = f;
                let mut a = nx;
                let ghost mut pk = kk + 1;
                let mut done = false;
                while !done
                    invariant
                        p == pattern@,
                        es == ges(p, c),
                        f <= fo,
                        fo < fuel,
                        depth > 0,
                        wbase(dot, *bmask, bt),
                        doll == doll_apart(bt),
                        caseless == (c & opt::CASELESS != 0),
                        0 <= ko < es.len(),
                        es[ko] is Open,
                        gwalk(es, bt, greedy, ko + 1),
                        !done ==> {
                            &&& at_el(p, c, a as int, pk)
                            &&& ko + 1 <= pk
                            &&& gbars(es, bt, greedy, ko + 1) == gbars(es, bt, greedy, pk)
                            &&& gcl(es, ko + 1, 0) == gcl(es, pk, 0)
                            &&& gwalk(es, bt, greedy, k0) == gwalk(es, bt, greedy, ko)
                        },
                        done ==> at_el(p, c, j as int, kk) && gwalk(es, bt, greedy, k0) == gwalk(es, bt, greedy, kk),
                    decreases f,
                {
                    let (o, f3) = sep_at(pattern, a, f, Ghost(pk), Ghost(c));
                    f = f3;
                    let Some((bar, q, after)) = o else {
                        return (None, f);
                    };
                    let ghost m = gnext(es, pk, 0);
                    proof {
                        lemma_gnext_gcl(es, pk, 0);
                    }
                    if bar {
                        let (o2, f4) = gwalk_at(pattern, after, dot, bmask, doll, greedy, caseless, f, depth - 1, Ghost(m + 1), Ghost(bt), Ghost(c));
                        f = f4;
                        match o2 {
                            None => {
                                return (None, f);
                            },
                            Some(false) => {
                                proof {
                                    assert(!gbars(es, bt, greedy, pk));
                                }
                                return (Some(false), f);
                            },
                            Some(true) => {},
                        }
                        a = after;
                        proof {
                            assert(gbars(es, bt, greedy, pk) == gbars(es, bt, greedy, m + 1));
                            pk = m + 1;
                        }
                    } else {
                        proof {
                            assert(gbars(es, bt, greedy, pk));
                            assert(gclose(es, ko) == m);
                        }
                        if !q {
                            proof {
                                assert(!gopt(es, ko));
                            }
                            return (Some(true), f);
                        }
                        proof {
                            assert(gopt(es, ko));
                        }
                        j = after;
                        proof {
                            kk = m + 1;
                        }
                        done = true;
                    }
                }
            },
        }
    }
    (None, f)
}


/// Whether a repeat of the item `it` may be possessive before `$`
/// ([`doll_apart`] of the repeat's token): a character, caseless or not,
/// that is no vertical space, `\d`, or a class of one such character.
// Comparisons, not `RangeInclusive::contains`: vstd states it only through `contains_spec`.
#[allow(clippy::manual_range_contains)]
fn doll_of(it: &Item, Ghost(c): Ghost<u32>) -> (r: bool)
    requires
        it.kind <= 2,
        it.kind == 0 ==> it.ch <= 0x7f,
        it.digit ==> !it.negated && dig_bits(it.bits),
    ensures
        r == doll_apart(rep_tok(it_tok(*it, c), c)),
{
    broadcast use vstd::iset::lemma_iset_new;

    if it.kind == 0 {
        let r = !(0x0a <= it.ch && it.ch <= 0x0d);
        proof {
            let ch = it.ch;
            assert(r == doll_free(ch));
            if c & opt::CASELESS != 0 {
                assert(it_tok(*it, c) == Tok::CharI(ch, ascii_flip(ch)));
                if letter(ch) {
                    assert(doll_free(ascii_flip(ch)));
                } else {
                    assert(ascii_flip(ch) == ch);
                }
            } else {
                assert(rep_tok(it_tok(*it, c), c) == Tok::Char(ch));
            }
        }
        r
    } else if it.kind == 1 {
        proof {
            assert(it_tok(*it, c) == cg_pcre2_syntax::subset::tok_of(cg_pcre2_syntax::subset::dot_kind(c)));
            assert(rep_tok(it_tok(*it, c), c) is Any || rep_tok(it_tok(*it, c), c) is AnyNl);
        }
        false
    } else if it.digit {
        proof {
            let s = it_set(*it);
            assert(s =~= dig_set());
            assert(it_tok(*it, c) == Tok::Class(s));
        }
        true
    } else if it.negated {
        proof {
            let s = it_set(*it);
            assert(it_tok(*it, c) == Tok::Class(s));
            // 256 and 257 are both in it: no single character, no `\d`.
            assert(s.contains(256) && s.contains(257) && !dig_set().contains(256));
            assert forall|b: u32| !(doll_free(b) && #[trigger] one_of(s, b)) by {
                if one_of(s, b) {
                    assert(s.contains(256u32) && s.contains(257u32));
                }
            }
        }
        false
    } else {
        let one = one_bit(&it.bits);
        let ghost s = it_set(*it);
        proof {
            assert(!s.contains(type_mark()) && dig_set().contains(type_mark()));
            assert forall|x: u32| #[trigger] s.contains(x) == bit_set(it.bits, x) by {}
            assert(it_tok(*it, c) == Tok::Class(s));
        }
        match one {
            Some(a) => {
                let r = !(0x0a <= a && a <= 0x0d) && a != 0x85;
                proof {
                    assert forall|x: u32| #[trigger] s.contains(x) <==> x == a by {
                        assert(s.contains(x) == bit_set(it.bits, x));
                    }
                    assert(r == doll_free(a));
                    assert(one_of(s, a));
                    if !r {
                        assert forall|b: u32| !(doll_free(b) && #[trigger] one_of(s, b)) by {
                            if one_of(s, b) {
                                assert(s.contains(a));
                            }
                        }
                    }
                }
                r
            },
            None => {
                proof {
                    assert forall|b: u32| !(doll_free(b) && #[trigger] one_of(s, b)) by {
                        assert(!only_bit(it.bits, b));
                        if one_of(s, b) {
                            assert forall|x: u32| #[trigger] bit_set(it.bits, x) <==> x == b by {
                                assert(s.contains(x) == bit_set(it.bits, x));
                            }
                            assert(only_bit(it.bits, b));
                        }
                    }
                }
                false
            },
        }
    }
}

/// The repeat mode of the repeated piece `pc`, element `t` of the
/// pattern's elements, which ends where element `t + 1` starts:
/// auto-possessification's when it is `on` ([`gchosen_at`]), else as
/// written, `UNGREEDY` applied. `None` when its walk runs out of
/// [`WALK_FUEL`].
#[allow(clippy::too_many_arguments)]
pub(super) fn grep_mode<U: CodeUnit>(
    pattern: &[U],
    pc: &Piece,
    on: bool,
    ungreedy: bool,
    caseless: bool,
    Ghost(t): Ghost<int>,
    Ghost(c): Ghost<u32>,
) -> (r: Option<RepeatMode>)
    requires
        pc.quant != 0,
        quant_unit(pc.quant),
        pc.item.kind <= 2,
        pc.item.kind == 0 ==> pc.item.ch <= 0x7f,
        pc.item.digit ==> !pc.item.negated && dig_bits(pc.item.bits),
        0 <= t < pat_gtoks(pattern@, 0, c).len(),
        pat_gtoks(pattern@, 0, c)[t] == GTok::P(pc_tok(*pc, c)),
        at_el(pattern@, c, pc.next as int, t + 2),
        ungreedy == (c & opt::UNGREEDY != 0),
        caseless == (c & opt::CASELESS != 0),
    ensures
        r matches Some(m) ==> m == rep_mode(
            if on && gchosen_at(pat_gtoks(pattern@, 0, c), t) {
                Greed::Possessive
            } else {
                rep_greed(suffix_greed(pc.suffix), c)
            },
        ),
{
    let written = if pc.suffix == 0x3f {
        Greed::Lazy
    } else if pc.suffix == 0x2b {
        Greed::Possessive
    } else {
        Greed::Greedy
    };
    let g = if ungreedy {
        match written {
            Greed::Greedy => Greed::Lazy,
            Greed::Lazy => Greed::Greedy,
            Greed::Possessive => Greed::Possessive,
        }
    } else {
        written
    };
    let ghost ts = pat_gtoks(pattern@, 0, c);
    let ghost bt = rep_tok(it_tok(pc.item, c), c);
    proof {
        lemma_rep_tok(it_tok(pc.item, c), c);
        assert(g == rep_greed(suffix_greed(pc.suffix), c));
    }
    let mut chosen = false;
    if on && !matches!(g, Greed::Possessive) {
        let dot = pc.item.kind == 1;
        let m = if dot {
            [0u8; 32]
        } else {
            item_mask(&pc.item, caseless, Ghost(c))
        };
        proof {
            if dot {
                assert(it_tok(pc.item, c) is Any || it_tok(pc.item, c) is AnyNl);
            }
        }
        let doll = doll_of(&pc.item, Ghost(c));
        let (o, _f) = gwalk_at(
            pattern,
            pc.next,
            dot,
            &m,
            doll,
            matches!(g, Greed::Greedy),
            caseless,
            WALK_FUEL,
            WALK_DEPTH,
            Ghost(t + 2),
            Ghost(bt),
            Ghost(c),
        );
        chosen = o?;
        proof {
            assert(ges(pattern@, c) == wrap(ts));
            assert(chosen == gchosen_at(ts, t));
        }
    }
    if chosen {
        Some(RepeatMode::Possessive)
    } else {
        Some(
            match g {
                Greed::Greedy => RepeatMode::Greedy,
                Greed::Lazy => RepeatMode::Lazy,
                Greed::Possessive => RepeatMode::Possessive,
            },
        )
    }
}

// ---- The start bits ----

/// A frame of [`Fold`]: a group's [`Tf`], its characters as a bitmap.
#[derive(Clone, Copy)]
pub(super) struct Ef {
    pub(super) bits: [u8; 32],
    pub(super) calls: u32,
    pub(super) cont: bool,
    pub(super) stop: bool,
}

/// The frame `e` is `f`.
pub(super) open spec fn ef_is(e: Ef, f: Tf) -> bool {
    &&& holds(e.bits, f.bits)
    &&& e.calls == f.calls
    &&& e.cont == f.cont
    &&& e.stop == f.stop
}

/// [`eb`], run.
fn eb_of(e: Ef) -> (r: Ef)
    ensures
        forall|f: Tf| ef_is(e, f) ==> ef_is(r, #[trigger] eb(f)),
{
    Ef { bits: e.bits, calls: e.calls, cont: e.cont || !e.stop, stop: false }
}

/// The start bits, one element at a time: the scan [`tstep`] runs, its
/// state `st`, when start-of-match optimization is `on`.
pub(super) struct Fold {
    pub(super) on: bool,
    pub(super) fs: Vec<Ef>,
    pub(super) skip: usize,
    pub(super) fail: bool,
    pub(super) st: Ghost<Tst>,
}

impl Fold {
    /// The fields are the scan's state.
    pub(super) open spec fn wf(&self) -> bool {
        let s = self.st@;
        &&& self.fail == s.fail
        &&& self.skip == s.skip
        &&& self.fs@.len() == s.fs.len()
        &&& forall|i: int| 0 <= i < s.fs.len() ==> #[trigger] ef_is(self.fs@[i], s.fs[i])
    }

    /// The scan's start, with the outer group's `(` stepped
    /// ([`tinit`], [`wrap`]), when `on`; `None` when it cannot allocate.
    pub(super) fn new(on: bool) -> (r: Option<Fold>)
        ensures
            r matches Some(f) ==> f.on == on && f.wf() && f.skip == 0 && f.st@ == tstep(tinit(), GTok::Open(false)),
    {
        let z = zero_bits();
        let mut fs = Vec::new();
        if try_push(&mut fs, Ef { bits: z, calls: 0, cont: false, stop: false }).is_err() {
            return None;
        }
        let z1 = zero_bits();
        if try_push(&mut fs, Ef { bits: z1, calls: 1, cont: false, stop: false }).is_err() {
            return None;
        }
        let r = Fold { on, fs, skip: 0, fail: false, st: Ghost(tstep(tinit(), GTok::Open(false))) };
        proof {
            let s = tstep(tinit(), GTok::Open(false));
            assert(s.fs =~= seq![tinit().fs[0], tf0()]);
            assert(ef_is(r.fs@[0], s.fs[0]));
            assert(ef_is(r.fs@[1], s.fs[1]));
        }
        Some(r)
    }

    /// A piece, its start-bits description given ([`el_desc`]).
    fn piece(&mut self, fail: bool, mask: &[u8; 32], next: bool, Ghost(g): Ghost<GTok>)
        requires
            old(self).wf(),
            el_desc(0, fail, *mask, next, g),
        ensures
            final(self).wf(),
            final(self).on == old(self).on,
            final(self).skip == old(self).skip,
            final(self).st@ == tstep(old(self).st@, g),
    {
        let ghost s = self.st@;
        self.st = Ghost(tstep(s, g));
        if self.fail || self.fs.is_empty() || self.skip > 0 {
            return;
        }
        let n = self.fs.len();
        let top = self.fs[n - 1];
        proof {
            assert(ef_is(top, s.fs.last()));
        }
        if top.stop {
            return;
        }
        if fail {
            self.fail = true;
            return;
        }
        let mut b = top.bits;
        or_bits(&mut b, mask);
        let nf = Ef { bits: b, calls: top.calls, cont: top.cont, stop: !next };
        self.fs.set(n - 1, nf);
        proof {
            let f = s.fs.last();
            let t = g->P_0;
            lemma_holds_union(top.bits, *mask, b, f.bits, tset(t));
            let s2 = tstep(s, g);
            assert(s2.fs =~= s.fs.drop_last().push(Tf { bits: f.bits.union(tset(t)), calls: f.calls, cont: f.cont, stop: !tnext(t) }));
            assert forall|i: int| 0 <= i < s2.fs.len() implies #[trigger] ef_is(self.fs@[i], s2.fs[i]) by {
                if i < n - 1 {
                    assert(ef_is(old(self).fs@[i], s.fs[i]));
                }
            }
        }
    }

    /// An anchor, `$` when `dollar`: `^` leaves the scan as it is; `$`
    /// gives up unless the branch has stopped.
    fn anc(&mut self, dollar: bool, Ghost(g): Ghost<GTok>)
        requires
            old(self).wf(),
            g matches GTok::A(a) && (a is Dollar) == dollar,
        ensures
            final(self).wf(),
            final(self).on == old(self).on,
            final(self).skip == old(self).skip,
            final(self).st@ == tstep(old(self).st@, g),
    {
        let ghost s = self.st@;
        self.st = Ghost(tstep(s, g));
        if self.fail || self.fs.is_empty() || self.skip > 0 {
            return;
        }
        let n = self.fs.len();
        let top = self.fs[n - 1];
        proof {
            assert(ef_is(top, s.fs.last()));
        }
        if dollar && !top.stop {
            self.fail = true;
        }
    }

    /// A group's `(`: false when it cannot allocate.
    fn open(&mut self, Ghost(g): Ghost<GTok>) -> (r: bool)
        requires
            old(self).wf(),
            g is Open,
            old(self).skip < usize::MAX,
        ensures
            r ==> final(self).wf(),
            r ==> final(self).on == old(self).on,
            r ==> final(self).skip <= old(self).skip + 1,
            r ==> final(self).st@ == tstep(old(self).st@, g),
    {
        let ghost s = self.st@;
        self.st = Ghost(tstep(s, g));
        if self.fail || self.fs.is_empty() {
            return true;
        }
        if self.skip > 0 {
            self.skip += 1;
            return true;
        }
        let n = self.fs.len();
        let top = self.fs[n - 1];
        proof {
            assert(ef_is(top, s.fs.last()));
        }
        if top.stop {
            self.skip = 1;
            return true;
        }
        let z = zero_bits();
        if try_push(&mut self.fs, Ef { bits: z, calls: 1, cont: false, stop: false }).is_err() {
            return false;
        }
        proof {
            let s2 = tstep(s, g);
            assert(s2.fs =~= s.fs.push(tf0()));
            assert forall|i: int| 0 <= i < s2.fs.len() implies #[trigger] ef_is(self.fs@[i], s2.fs[i]) by {
                if i < n {
                    assert(ef_is(old(self).fs@[i], s.fs[i]));
                }
            }
        }
        true
    }

    /// An `|`.
    fn bar(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).on == old(self).on,
            final(self).skip == old(self).skip,
            final(self).st@ == tstep(old(self).st@, GTok::Bar),
    {
        let ghost s = self.st@;
        self.st = Ghost(tstep(s, GTok::Bar));
        if self.fail || self.fs.is_empty() || self.skip > 0 {
            return;
        }
        let n = self.fs.len();
        let top = self.fs[n - 1];
        proof {
            assert(ef_is(top, s.fs.last()));
        }
        let e = eb_of(top);
        self.fs.set(n - 1, e);
        proof {
            let s2 = tstep(s, GTok::Bar);
            assert(s2.fs =~= s.fs.drop_last().push(eb(s.fs.last())));
            assert forall|i: int| 0 <= i < s2.fs.len() implies #[trigger] ef_is(self.fs@[i], s2.fs[i]) by {
                if i < n - 1 {
                    assert(ef_is(old(self).fs@[i], s.fs[i]));
                }
            }
        }
    }

    /// A group's `)`, an optional one's `)?` when `q`.
    fn close(&mut self, q: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).on == old(self).on,
            final(self).skip <= old(self).skip,
            final(self).st@ == tstep(old(self).st@, GTok::Close(q)),
    {
        let ghost s = self.st@;
        self.st = Ghost(tstep(s, GTok::Close(q)));
        if self.fail || self.fs.is_empty() {
            return;
        }
        if self.skip > 0 {
            self.skip -= 1;
            return;
        }
        let n = self.fs.len();
        let mut top = self.fs[n - 1];
        proof {
            assert(ef_is(top, s.fs.last()));
        }
        let ghost s1 = if q {
            top_is(s, eb(s.fs.last()))
        } else {
            s
        };
        if q {
            top = eb_of(top);
            self.fs.set(n - 1, top);
        }
        proof {
            assert(s1.fs.len() == n);
            assert(ef_is(top, s1.fs.last()));
            assert forall|i: int| 0 <= i < n implies #[trigger] ef_is(self.fs@[i], s1.fs[i]) by {
                if i < n - 1 {
                    assert(ef_is(old(self).fs@[i], s.fs[i]));
                    assert(s1.fs[i] == s.fs[i]);
                }
            }
            assert(tstep(s, GTok::Close(q)) == tclose(s1));
        }
        if n < 2 {
            self.fail = true;
            return;
        }
        let fe = eb_of(top);
        let pp = self.fs[n - 2];
        proof {
            assert(ef_is(pp, s1.fs[n - 2]));
        }
        let mut pb = pp.bits;
        or_bits(&mut pb, &fe.bits);
        let np = Ef { bits: pb, calls: sat_add(pp.calls, fe.calls), cont: pp.cont, stop: !fe.cont };
        self.fs.pop();
        self.fs.set(n - 2, np);
        proof {
            let f = eb(s1.fs.last());
            let pf = s1.fs[n - 2];
            lemma_holds_union(pp.bits, fe.bits, pb, pf.bits, f.bits);
            let s2 = tclose(s1);
            assert(s2.fs =~= s1.fs.drop_last().drop_last().push(
                Tf { bits: pf.bits.union(f.bits), calls: sat(pf.calls, f.calls), cont: pf.cont, stop: !f.cont },
            ));
            assert forall|i: int| 0 <= i < s2.fs.len() implies #[trigger] ef_is(self.fs@[i], s2.fs[i]) by {
                if i < n - 2 {
                    assert(ef_is(old(self).fs@[i], s.fs[i]));
                    assert(s1.fs[i] == s.fs[i]);
                }
            }
        }
    }

    /// The start bits a finished scan gives ([`tfin`]).
    fn bits(&self) -> (r: Option<[u8; 32]>)
        requires
            self.wf(),
        ensures
            (r is Some) == (tfin(self.st@) is Some),
            r matches Some(b) ==> tfin(self.st@) matches Some(s) && holds(b, s),
    {
        let ghost s = self.st@;
        if self.fail || self.fs.len() != 1 {
            return None;
        }
        let f = self.fs[0];
        proof {
            assert(ef_is(f, s.fs[0]));
        }
        if !f.stop || f.calls > 1000 || !pair_none(&f.bits) {
            proof {
                assert(ISet::new(|x: u32| bit_set(f.bits, x)) =~= s.fs[0].bits);
            }
            return None;
        }
        proof {
            assert(ISet::new(|x: u32| bit_set(f.bits, x)) =~= s.fs[0].bits);
        }
        Some(f.bits)
    }
}

/// The start bits of a pattern's first `t` elements: off unless
/// start-of-match optimization is on ([`sopt`]), else the scan of the
/// outer group's `(` and them.
pub(super) open spec fn fold_at<U: CodeUnit>(f: Fold, p: Seq<U>, t: int, options: &CompileOptions) -> bool {
    let ts = pat_gtoks(p, 0, options.options);
    &&& f.on == sopt(options)
    &&& f.on ==> f.wf() && f.skip <= t && f.st@ == tfold(tstep(tinit(), GTok::Open(false)), ts.subrange(0, t))
}

/// [`Fold::start`] under `options` is the start bits of no elements.
pub(super) proof fn lemma_fold_start<U: CodeUnit>(f: Fold, p: Seq<U>, options: &CompileOptions)
    requires
        f.on == sopt(options),
        f.on ==> f.wf() && f.skip == 0 && f.st@ == tstep(tinit(), GTok::Open(false)),
    ensures
        fold_at(f, p, 0, options),
{
    let ts = pat_gtoks(p, 0, options.options);
    assert(ts.subrange(0, 0) =~= Seq::<GTok>::empty());
}

/// A scan of one element more.
proof fn lemma_tfold_next(s: Tst, ts: Seq<GTok>, t: int)
    requires
        0 <= t < ts.len(),
    ensures
        tfold(s, ts.subrange(0, t + 1)) == tstep(tfold(s, ts.subrange(0, t)), ts[t]),
{
    assert(ts.subrange(0, t + 1).drop_last() =~= ts.subrange(0, t));
    assert(ts.subrange(0, t + 1).last() == ts[t]);
}

/// The scan of a pattern's elements in its outer group ([`tok_bits`]).
proof fn lemma_fold_wrap(ts: Seq<GTok>)
    ensures
        tok_bits(ts) == tfin(tstep(tfold(tstep(tinit(), GTok::Open(false)), ts.subrange(0, ts.len() as int)), GTok::Close(false))),
{
    let a = seq![GTok::Open(false)];
    let z = seq![GTok::Close(false)];
    assert(ts.subrange(0, ts.len() as int) =~= ts);
    assert(wrap(ts) == a + ts + z);
    lemma_tfold_cat(tinit(), a + ts, z);
    lemma_tfold_cat(tinit(), a, ts);
    lemma_tfold_one(tinit(), GTok::Open(false));
    lemma_tfold_one(tfold(tinit(), a + ts), GTok::Close(false));
}

impl Fold {
    /// The start bits off, or the scan of the outer group's `(`
    /// ([`fold_at`] of no elements, [`lemma_fold_start`]); `None` when it
    /// cannot allocate.
    pub(super) fn start(on: bool) -> (r: Option<Fold>)
        ensures
            r matches Some(f) ==> f.on == on && (f.on ==> f.wf() && f.skip == 0 && f.st@ == tstep(tinit(), GTok::Open(false))),
    {
        Fold::new(on)
    }

    /// The element `el`, element `t` of `p`'s, one step of the scan: false
    /// when it cannot allocate.
    pub(super) fn step_el<U: CodeUnit>(
        &mut self,
        el: &El,
        caseless: bool,
        Ghost(p): Ghost<Seq<U>>,
        Ghost(t): Ghost<int>,
        Ghost(options): Ghost<&CompileOptions>,
    ) -> (r: bool)
        requires
            fold_at(*old(self), p, t, options),
            0 <= t < pat_gtoks(p, 0, options.options).len(),
            t < usize::MAX,
            pat_gtoks(p, 0, options.options)[t] == el_tok(*el, options.options),
            caseless == (options.options & opt::CASELESS != 0),
            el matches El::Piece(pc) ==> pc.item.kind <= 2 && (pc.item.kind == 0 ==> pc.item.ch <= 0x7f) && (pc.quant != 0
                ==> quant_unit(pc.quant)) && (pc.item.one ==> pc.item.kind == 2 && pc.item.negated),
        ensures
            r ==> fold_at(*final(self), p, t + 1, options),
    {
        let ghost ts = pat_gtoks(p, 0, options.options);
        proof {
            lemma_tfold_next(tstep(tinit(), GTok::Open(false)), ts, t);
        }
        if !self.on {
            return true;
        }
        match el {
            El::Piece(pc) => {
                let (fl, mask, nxt) = piece_desc(pc, caseless, Ghost(options.options));
                self.piece(fl, &mask, nxt, Ghost(ts[t]));
            },
            El::Open(_) => {
                if !self.open(Ghost(ts[t])) {
                    return false;
                }
            },
            El::Bar => self.bar(),
            El::Close(q) => self.close(*q),
            El::Anc(d) => self.anc(*d, Ghost(ts[t])),
        }
        true
    }

    /// The start bitmap of the pattern `p`, all its elements stepped
    /// ([`gmap`]): the outer group's `)`, then [`tfin`].
    pub(super) fn finish<U: CodeUnit>(&mut self, Ghost(p): Ghost<Seq<U>>, Ghost(options): Ghost<&CompileOptions>) -> (r: Option<
        [u8; 32],
    >)
        requires
            fold_at(*old(self), p, pat_gtoks(p, 0, options.options).len() as int, options),
        ensures
            (r is Some) == (gmap(pat_gtoks(p, 0, options.options), options) is Some),
            r matches Some(b) ==> gmap(pat_gtoks(p, 0, options.options), options) matches Some(s) && holds(b, s),
    {
        proof {
            lemma_fold_wrap(pat_gtoks(p, 0, options.options));
        }
        if !self.on {
            return None;
        }
        self.close(false);
        self.bits()
    }
}

// ---- The lead ----

/// How many groups are open after the first `t` of the elements `ts`.
pub(crate) open spec fn gdepth(ts: Seq<GTok>, t: int) -> int
    decreases t,
{
    if t <= 0 {
        0
    } else {
        gdepth(ts, t - 1) + if ts[t - 1] is Open {
            1int
        } else if ts[t - 1] is Close {
            -1int
        } else {
            0int
        }
    }
}

/// One of the first `t` elements is an `|` outside every group.
pub(crate) open spec fn top_bar(ts: Seq<GTok>, t: int) -> bool {
    exists|i: int| 0 <= i < t && #[trigger] ts[i] is Bar && gdepth(ts, i) == 0
}

/// Where the elements a lead reads start: past a leading anchor, which
/// matches no character (`engine::lead_of` passes over it).
pub(crate) open spec fn lead_off(ts: Seq<GTok>) -> int {
    if ts.len() > 0 && ts[0] is A {
        1
    } else {
        0
    }
}

/// How many elements a lead reads: those past [`lead_off`] but a
/// trailing anchor.
pub(crate) open spec fn lead_len_of(ts: Seq<GTok>) -> int {
    if ts.len() > lead_off(ts) && ts.last() is A {
        ts.len() - lead_off(ts) - 1
    } else {
        ts.len() - lead_off(ts)
    }
}

/// The lead position of element `t`: its index among the elements a
/// lead reads, an anchor's the place it stands.
pub(super) open spec fn lpos(ts: Seq<GTok>, t: int) -> int {
    if t < lead_off(ts) {
        0
    } else if t - lead_off(ts) > lead_len_of(ts) {
        lead_len_of(ts)
    } else {
        t - lead_off(ts)
    }
}

/// The elements `ts` as the items a lead reads, a leading and a trailing
/// anchor left out: a piece its token, any other element one no lead
/// continues.
pub(crate) open spec fn gflat(ts: Seq<GTok>) -> Seq<Tok> {
    Seq::new(
        lead_len_of(ts) as nat,
        |i: int|
            match ts[i + lead_off(ts)] {
                GTok::P(t) => t,
                _ => Tok::Other,
            },
    )
}

/// The lead of a pattern of alternatives and groups of elements `ts`:
/// none if it has an `|` outside every group, else its characters,
/// caseless or not, before its first other element, a leading `^` passed.
pub(crate) open spec fn glead_chars(ts: Seq<GTok>) -> Seq<(u32, u32)> {
    if top_bar(ts, ts.len() as int) {
        Seq::empty()
    } else {
        lead_chars(gflat(ts))
    }
}

/// The lead taken as the elements are read: it, whether every element
/// so far continued it (`leading`), and whether an `|` outside every
/// group has dropped it (`bar`).
pub(super) struct LeadRun {
    pub(super) lead: Lead,
    pub(super) leading: bool,
    pub(super) bar: bool,
}

/// The lead of the first `t` elements of `p` under the compile options
/// `c`: none once an `|` outside every group is read, else
/// `direct::lead_inv` of them.
pub(super) open spec fn lead_run_at<U: CodeUnit>(r: LeadRun, p: Seq<U>, c: u32, t: int) -> bool {
    let ts = pat_gtoks(p, 0, c);
    &&& 0 <= t <= ts.len()
    &&& r.bar == top_bar(ts, t)
    &&& r.bar ==> run_lead(Seq::empty(), r.lead)
    &&& !r.bar ==> lead_inv(gflat(ts), lpos(ts, t), r.leading, r.lead)
}

/// An anchor among the elements `ts` of a pattern stands where a lead
/// reads none: first, before them, or last, after them; any other
/// element is the lead's item at its position.
proof fn lemma_lpos<U: CodeUnit>(p: Seq<U>, c: u32, t: int)
    requires
        0 <= t < pat_gtoks(p, 0, c).len(),
    ensures
        ({
            let ts = pat_gtoks(p, 0, c);
            &&& 0 <= lead_len_of(ts)
            &&& ts[t] is A ==> lpos(ts, t + 1) == lpos(ts, t)
            &&& !(ts[t] is A) ==> lpos(ts, t) == t - lead_off(ts) && lpos(ts, t + 1) == lpos(ts, t) + 1 && lpos(ts, t)
                < lead_len_of(ts) && gflat(ts)[lpos(ts, t)] == match ts[t] {
                GTok::P(x) => x,
                _ => Tok::Other,
            }
        }),
{
    let ts = pat_gtoks(p, 0, c);
    lemma_anc_ends_from(p, 0, c);
    if ts[t] is A {
        assert(t == 0 || t == ts.len() - 1);
    } else {
        assert(t == 0 ==> lead_off(ts) == 0);
        assert(t == ts.len() - 1 ==> !(ts.last() is A));
    }
}

impl LeadRun {
    /// No element read ([`lemma_lead_run_start`]).
    pub(super) fn new() -> (r: LeadRun)
        ensures
            r.lead.len == 0,
            forall|i: int| 0 <= i < crate::driver::LEAD_MAX ==> #[trigger] r.lead.units@[i] == (0u8, 0u8),
            forall|i: int| 0 <= i < crate::driver::LEAD_CHUNKS ==> #[trigger] r.lead.want@[i] == 0,
            forall|i: int| 0 <= i < crate::driver::LEAD_CHUNKS ==> #[trigger] r.lead.mask@[i] == 0,
            forall|i: int| 0 <= i < crate::driver::LEAD_CHUNKS ==> !(#[trigger] r.lead.wide@[i]),
            !r.lead.behind,
            r.lead.rare == 0,
            r.leading,
            !r.bar,
    {
        LeadRun { lead: Lead::empty(), leading: true, bar: false }
    }

    /// The element `el`, element `t` of `p`'s: a character, caseless or
    /// not, while every element before it continued the lead, is pushed;
    /// an `|` outside every group (`top`) drops the lead; anything else
    /// ends it.
    // A lead's characters are below 0x80, so `as u8` keeps their values.
    #[allow(clippy::cast_possible_truncation)]
    pub(super) fn step_el<U: CodeUnit>(
        &mut self,
        el: &El,
        top: bool,
        caseless: bool,
        Ghost(p): Ghost<Seq<U>>,
        Ghost(t): Ghost<int>,
        Ghost(c): Ghost<u32>,
    )
        requires
            lead_run_at(*old(self), p, c, t),
            t < pat_gtoks(p, 0, c).len(),
            pat_gtoks(p, 0, c)[t] == el_tok(*el, c),
            *el is Bar ==> top == (gdepth(pat_gtoks(p, 0, c), t) == 0),
            caseless == (c & opt::CASELESS != 0),
            el matches El::Piece(pc) ==> pc.item.kind <= 2 && (pc.item.kind == 0 ==> pc.item.ch <= 0x7f),
        ensures
            lead_run_at(*final(self), p, c, t + 1),
    {
        let ghost ts = pat_gtoks(p, 0, c);
        let ghost fl = gflat(ts);
        let ghost u = lpos(ts, t);
        proof {
            lemma_lpos(p, c, t);
            if top_bar(ts, t + 1) && !top_bar(ts, t) {
                let i = choose|i: int| 0 <= i < t + 1 && #[trigger] ts[i] is Bar && gdepth(ts, i) == 0;
                assert(i == t);
            }
            if top_bar(ts, t) {
                let i = choose|i: int| 0 <= i < t && #[trigger] ts[i] is Bar && gdepth(ts, i) == 0;
                assert(0 <= i < t + 1 && ts[i] is Bar && gdepth(ts, i) == 0);
            }
            if *el is Bar && top {
                assert(0 <= t < t + 1 && ts[t] is Bar && gdepth(ts, t) == 0);
            }
        }
        if self.bar {
            return;
        }
        if let El::Anc(_) = el {
            // An anchor stands before or after the lead's items.
            return;
        }
        let ghost l0 = self.lead;
        match el {
            El::Piece(pc) if self.leading && pc.item.kind == 0 && pc.quant == 0 => {
                let ch = pc.item.ch;
                let other = if caseless {
                    flip(ch)
                } else {
                    ch
                };
                proof {
                    assert(fl[u] == char_tok(ch, c));
                    assert(lead_at(fl, u));
                    if caseless && !letter(ch) {
                        assert(ascii_flip(ch) == ch);
                    }
                    assert(tok_pair(fl[u]) == (ch, other));
                    assert(other <= 0x7f);
                }
                let pushed = self.lead.push(ch as u8, other as u8);
                proof {
                    lemma_lead_step(fl, u, l0, self.lead, pushed);
                }
                self.leading = pushed;
                return;
            },
            El::Bar if top => {
                self.bar = true;
                self.leading = false;
                self.lead = Lead::empty();
                proof {
                    lemma_lead_empty(Seq::<(u32, u32)>::empty(), self.lead);
                    assert(Seq::<(u32, u32)>::empty().subrange(0, 0) =~= Seq::<(u32, u32)>::empty());
                }
                return;
            },
            _ => {},
        }
        proof {
            reveal(lead_inv);
            if self.leading {
                if *el is Piece {
                    let pc = el->Piece_0;
                    if pc.item.kind == 0 && pc.quant == 0 {
                        assert(false);
                    }
                    assert(!lead_at(fl, u));
                } else {
                    assert(fl[u] == Tok::Other);
                    assert(!lead_at(fl, u));
                }
                lemma_lead_prefix(fl, u);
                assert(lead_chars(fl) =~= lead_pairs(fl, u));
            } else {
                lemma_lead_whole(fl, u, u + 1, self.lead);
            }
        }
        self.leading = false;
    }
}

/// [`LeadRun::new`] is the lead of no elements.
pub(super) proof fn lemma_lead_run_start<U: CodeUnit>(r: LeadRun, p: Seq<U>, c: u32)
    requires
        r.lead.len == 0,
        forall|i: int| 0 <= i < crate::driver::LEAD_MAX ==> #[trigger] r.lead.units@[i] == (0u8, 0u8),
        forall|i: int| 0 <= i < crate::driver::LEAD_CHUNKS ==> #[trigger] r.lead.want@[i] == 0,
        forall|i: int| 0 <= i < crate::driver::LEAD_CHUNKS ==> #[trigger] r.lead.mask@[i] == 0,
        forall|i: int| 0 <= i < crate::driver::LEAD_CHUNKS ==> !(#[trigger] r.lead.wide@[i]),
        !r.lead.behind,
        r.lead.rare == 0,
        r.leading,
        !r.bar,
    ensures
        lead_run_at(r, p, c, 0),
{
    let ts = pat_gtoks(p, 0, c);
    if ts.len() > 0 {
        lemma_lpos(p, c, 0);
    }
    assert(lpos(ts, 0) == 0);
    super::lemma_lead_start(gflat(ts), r.lead);
}

/// The lead of a pattern read through is [`glead_chars`]'s.
pub(super) proof fn lemma_lead_run_end<U: CodeUnit>(r: LeadRun, p: Seq<U>, c: u32)
    requires
        lead_run_at(r, p, c, pat_gtoks(p, 0, c).len() as int),
    ensures
        run_lead(glead_chars(pat_gtoks(p, 0, c)), r.lead),
{
    let ts = pat_gtoks(p, 0, c);
    if !r.bar {
        if ts.len() > 0 {
            lemma_lpos(p, c, 0);
        }
        assert(lpos(ts, ts.len() as int) == lead_len_of(ts));
        assert(gflat(ts).len() == lead_len_of(ts));
        lemma_lead_end(gflat(ts), r.leading, r.lead);
    }
}

// ---- The gate ----

/// The groups open (`opens`, outermost first, `true` for a capturing
/// one), whether an alternative has just started (`fresh`), how many
/// capturing groups have opened (`caps`), and whether anchors are taken
/// (`anc`: outside `MULTILINE` and `NEWLINE_NUL`, as the caller says).
pub(super) struct Gate {
    pub(super) opens: Vec<bool>,
    pub(super) fresh: bool,
    pub(super) caps: u32,
    pub(super) anc: bool,
}

/// The gate at unit `j`, after the first `t` elements of `p` under the
/// compile options `c`, groups nested at most `lim` deep: the pattern is
/// one of alternatives and groups ([`gpattern`]) if the rest is from here
/// ([`gfrom`]); its open groups are as many as [`gdepth`] counts; its
/// capturing groups so far are counted and within [`gcap_fit`]'s bounds;
/// and anchors are taken only outside `MULTILINE`, none read when not.
pub(super) open spec fn gate_at<U: CodeUnit>(g: Gate, p: Seq<U>, c: u32, j: int, t: int, lim: int) -> bool {
    let ts = pat_gtoks(p, 0, c);
    &&& 0 <= t <= ts.len()
    &&& gfrom(p, j, g.opens@, g.fresh, lim) ==> gpattern(p, lim)
    &&& g.opens@.len() == gdepth(ts, t)
    &&& g.caps == ncap(ts.subrange(0, t))
    &&& g.caps <= MAX_GROUP_NUMBER
    &&& c & opt::NO_AUTO_CAPTURE != 0 ==> g.caps == 0
    &&& c & opt::UNGREEDY != 0 ==> !ts.subrange(0, t).contains(GTok::Close(true))
    &&& g.anc ==> c & opt::MULTILINE == 0
    &&& !g.anc ==> noanc(ts.subrange(0, t))
}

/// [`Gate::new`] is the gate at the start of any pattern.
pub(super) proof fn lemma_gate_start<U: CodeUnit>(g: Gate, p: Seq<U>, c: u32, lim: int)
    requires
        g.opens@.len() == 0,
        g.fresh,
        g.caps == 0,
        g.anc ==> c & opt::MULTILINE == 0,
    ensures
        gate_at(g, p, c, 0, 0, lim),
{
    let ts = pat_gtoks(p, 0, c);
    assert(ts.subrange(0, 0) =~= Seq::<GTok>::empty());
    assert(g.opens@ =~= Seq::<bool>::empty());
}

impl Gate {
    /// No element read, anchors taken when `anc` ([`lemma_gate_start`]).
    pub(super) fn new(anc: bool) -> (r: Gate)
        ensures
            r.opens@.len() == 0,
            r.fresh,
            r.caps == 0,
            r.anc == anc,
    {
        Gate { opens: Vec::new(), fresh: true, caps: 0, anc }
    }

    /// How many groups are open.
    pub(super) fn depth(&self) -> (r: usize)
        ensures
            r == self.opens@.len(),
    {
        self.opens.len()
    }

    /// The element `el` read at `j` to `nx`, element `t`: false when it
    /// starts an empty alternative or ends one, closes no group, makes a
    /// capturing group optional, opens a group past `lim` or
    /// [`GROUP_DEPTH_MAX`] deep, a capturing one under `NO_AUTO_CAPTURE` or
    /// past [`MAX_GROUP_NUMBER`], or an optional one under `UNGREEDY`; or
    /// it is an anchor and anchors are not taken.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn step<U: CodeUnit>(
        &mut self,
        el: &El,
        lim: u32,
        nac: bool,
        ungreedy: bool,
        Ghost(p): Ghost<Seq<U>>,
        Ghost(c): Ghost<u32>,
        Ghost(j): Ghost<int>,
        Ghost(s): Ghost<int>,
        Ghost(nx): Ghost<int>,
        Ghost(t): Ghost<int>,
    ) -> (r: bool)
        requires
            gate_at(*old(self), p, c, j, t, lim as int),
            read_at(p, j, *el, s, nx, c),
            at_el(p, c, j, t + 1),
            nac == (c & opt::NO_AUTO_CAPTURE != 0),
            ungreedy == (c & opt::UNGREEDY != 0),
        ensures
            r ==> gate_at(*final(self), p, c, nx, t + 1, lim as int),
            final(self).anc == old(self).anc,
    {
        let ghost ts = pat_gtoks(p, 0, c);
        let ghost cs0 = self.opens@;
        let ghost f0 = self.fresh;
        proof {
            lemma_at_next(p, c, j, t + 1, el_tok(*el, c), nx);
            assert(ts[t] == el_tok(*el, c));
            assert(ts.subrange(0, t + 1).drop_last() =~= ts.subrange(0, t));
            assert(ts.subrange(0, t + 1) =~= ts.subrange(0, t).push(ts[t]));
            assert(gfrom(p, j, cs0, f0, lim as int) == (gok(*el, cs0, f0, lim as int) && gfrom(
                p,
                nx,
                gcs(*el, cs0),
                gfr(*el),
                lim as int,
            )));
        }
        match el {
            El::Piece(_) => {
                self.fresh = false;
            },
            El::Anc(_) => {
                if !self.anc {
                    return false;
                }
                self.fresh = false;
            },
            El::Open(b) => {
                let d = self.opens.len();
                if d >= GROUP_DEPTH_MAX || d as u64 >= lim as u64 {
                    return false;
                }
                if *b {
                    if nac || self.caps >= CAPS_MAX {
                        return false;
                    }
                    self.caps += 1;
                }
                if try_push(&mut self.opens, *b).is_err() {
                    return false;
                }
                self.fresh = true;
            },
            El::Bar => {
                if self.fresh {
                    return false;
                }
                self.fresh = true;
            },
            El::Close(q) => {
                if self.fresh || self.opens.is_empty() {
                    return false;
                }
                if *q && ungreedy {
                    return false;
                }
                self.opens.pop();
                self.fresh = false;
            },
        }
        proof {
            assert(self.opens@ =~= gcs(*el, cs0));
            assert(self.fresh == gfr(*el));
            assert(gok(*el, cs0, f0, lim as int));
            if ungreedy {
                assert(ts[t] != GTok::Close(true));
                assert forall|i: int| 0 <= i < t + 1 implies #[trigger] ts.subrange(0, t + 1)[i] != GTok::Close(true) by {
                    if i < t {
                        assert(ts.subrange(0, t + 1)[i] == ts.subrange(0, t)[i]);
                    }
                }
            }
            if !self.anc {
                assert forall|i: int| 0 <= i < t + 1 implies !(#[trigger] ts.subrange(0, t + 1)[i] is A) by {
                    if i < t {
                        assert(ts.subrange(0, t + 1)[i] == ts.subrange(0, t)[i]);
                    }
                }
            }
        }
        true
    }

    /// The end of the pattern, read at `j` after `t` elements: true when
    /// no group is open and the last alternative is not empty, and then
    /// the pattern is one of alternatives and groups with groups the
    /// subset takes, and with no anchor when anchors are not taken.
    pub(super) fn done<U: CodeUnit>(&self, Ghost(p): Ghost<Seq<U>>, Ghost(c): Ghost<u32>, Ghost(j): Ghost<int>, Ghost(t): Ghost<int>, Ghost(lim): Ghost<int>) -> (r: bool)
        requires
            gate_at(*self, p, c, j, t, lim),
            end_at(p, j, c),
            at_el(p, c, j, t + 1),
        ensures
            r ==> gpattern(p, lim) && gcap_fit(p, c) && t == pat_gtoks(p, 0, c).len(),
            r && !self.anc ==> noanc(pat_gtoks(p, 0, c)),
    {
        let r = self.opens.is_empty() && !self.fresh;
        proof {
            let ts = pat_gtoks(p, 0, c);
            lemma_at_end(p, c, j, t + 1);
            assert(ts.subrange(0, t) =~= ts);
            if c & opt::MULTILINE != 0 {
                assert(noanc(ts));
                assert forall|i: int| 0 <= i < ts.len() implies !(#[trigger] ts[i] is A) by {}
            }
            if r {
                assert(self.opens@ =~= Seq::<bool>::empty());
                assert(gfrom(p, p.len() as int, self.opens@, self.fresh, lim));
                assert(gfrom(p, j, self.opens@, self.fresh, lim));
            }
        }
        r
    }
}

// ---- The budget ----

/// The elements and repeats read, for auto-possessification's call
/// budget.
pub(super) struct Budget {
    pub(super) e: usize,
    pub(super) nr: usize,
}

/// The counts of the first `t` of the elements `ts`: `t`, and their
/// repeats ([`nrep`]).
pub(super) open spec fn budget_at(b: Budget, ts: Seq<GTok>, t: int) -> bool {
    &&& b.e == t
    &&& b.nr == nrep(ts.subrange(0, t))
}

/// The repeats of one element more.
proof fn lemma_nrep_next(ts: Seq<GTok>, t: int)
    requires
        0 <= t < ts.len(),
    ensures
        nrep(ts.subrange(0, t + 1)) == nrep(ts.subrange(0, t)) + if (ts[t] matches GTok::P(Tok::Rep(..))) || ts[t] == GTok::Close(
            true,
        ) {
            1int
        } else {
            0int
        },
        0 <= nrep(ts.subrange(0, t)) <= t,
{
    assert(ts.subrange(0, t + 1).drop_last() =~= ts.subrange(0, t));
    assert(ts.subrange(0, t + 1).last() == ts[t]);
    lemma_nrep_cat(ts.subrange(0, t), Seq::empty());
}

impl Budget {
    /// None read.
    pub(super) fn new(Ghost(ts): Ghost<Seq<GTok>>) -> (r: Budget)
        ensures
            budget_at(r, ts, 0),
    {
        proof {
            assert(ts.subrange(0, 0) =~= Seq::<GTok>::empty());
        }
        Budget { e: 0, nr: 0 }
    }

    /// The element `el`, element `t` of `ts`, counted: whether the counts
    /// are still within the budget, `4 * (2 * E + 1) * R` below 1000 or no
    /// repeat.
    pub(super) fn count(&mut self, el: &El, Ghost(ts): Ghost<Seq<GTok>>, Ghost(t): Ghost<int>, Ghost(c): Ghost<u32>) -> (r: bool)
        requires
            budget_at(*old(self), ts, t),
            0 <= t < ts.len(),
            ts[t] == el_tok(*el, c),
            t + 1 < usize::MAX,
        ensures
            budget_at(*final(self), ts, t + 1),
            r == (final(self).nr == 0 || 4 * (2 * final(self).e + 1) * final(self).nr < 1000),
    {
        proof {
            lemma_nrep_next(ts, t);
        }
        self.e += 1;
        let rep = match el {
            El::Piece(pc) => pc.quant != 0,
            El::Close(q) => *q,
            _ => false,
        };
        proof {
            if *el is Piece {
                assert(rep == (pc_tok(el->Piece_0, c) is Rep));
            }
        }
        if rep {
            self.nr += 1;
        }
        let e = self.e;
        let nr = self.nr;
        if nr == 0 {
            return true;
        }
        if e >= 1000 {
            proof {
                assert(4 * (2 * e + 1) * nr >= 1000) by (nonlinear_arith)
                    requires
                        e >= 1000,
                        nr >= 1,
                ;
            }
            return false;
        }
        proof {
            assert(4 * (2 * e + 1) * nr <= 4 * 2001 * 1000) by (nonlinear_arith)
                requires
                    e < 1000,
                    nr <= e,
            ;
        }
        4 * (2 * e + 1) * nr < 1000
    }
}

/// The counts of a whole pattern within the budget: the budget
/// `engine::gseq_accepted` holds a pattern of alternatives and groups to.
pub(super) proof fn lemma_budget_end(b: Budget, ts: Seq<GTok>)
    requires
        budget_at(b, ts, ts.len() as int),
        b.nr == 0 || 4 * (2 * b.e + 1) * b.nr < 1000,
    ensures
        4 * (2 * ts.len() + 1) * nrep(ts) < 1000,
{
    assert(ts.subrange(0, ts.len() as int) =~= ts);
    if b.nr == 0 {
        assert(4 * (2 * ts.len() + 1) * 0 == 0) by (nonlinear_arith);
    }
}

/// The counts only grow: a prefix past the budget leaves the whole
/// pattern past it, so the first element that crosses it declines no
/// pattern the end would take.
pub(super) proof fn lemma_budget_mono(ts: Seq<GTok>, t: int)
    requires
        0 <= t <= ts.len(),
    ensures
        4 * (2 * t + 1) * nrep(ts.subrange(0, t)) <= 4 * (2 * ts.len() + 1) * nrep(ts),
{
    let a = ts.subrange(0, t);
    let z = ts.subrange(t, ts.len() as int);
    assert(a + z =~= ts);
    lemma_nrep_cat(a, z);
    lemma_nrep_cat(z, Seq::empty());
    let x = nrep(a);
    let y = nrep(ts);
    assert(4 * (2 * t + 1) * x <= 4 * (2 * ts.len() + 1) * y) by (nonlinear_arith)
        requires
            0 <= t <= ts.len(),
            0 <= x <= y,
    ;
}

/// The common parts run over a pattern as a grouped emitter would run
/// them, for the tests ([`probe`]): each repeat's mode, the start bitmap,
/// the lead, and the elements and repeats counted.
#[cfg(test)]
pub(crate) struct Probe {
    pub(crate) modes: Vec<RepeatMode>,
    pub(crate) bitmap: Option<[u8; 32]>,
    pub(crate) lead: Lead,
    pub(crate) elements: usize,
    pub(crate) repeats: usize,
}

/// The common parts run over `pattern` under `options` as a grouped
/// emitter would run them, for the tests: each element read once, the
/// gate, the budget, the clean units, the start bits and the lead taken
/// as it is read, and each repeat's mode. `None` where any of them
/// declines. Test code only: it is not verified, and its ghost arguments
/// are erased.
// `s` is read only by the erased ghost arguments.
#[cfg(test)]
#[allow(unused_variables)]
pub(crate) fn probe(pattern: &[u8], options: &CompileOptions) -> Option<Probe> {
    use crate::options::{NO_AUTO_POSSESS, NO_START_OPTIMIZE, OPTIM_AUTO_POSSESS, OPTIM_START_OPTIMIZE};
    let c = options.options;
    let caseless = c & opt::CASELESS != 0;
    let ungreedy = c & opt::UNGREEDY != 0;
    let nac = c & opt::NO_AUTO_CAPTURE != 0;
    let dg = caseless || c & opt::UCP != 0;
    let on = c & NO_AUTO_POSSESS == 0 && options.optimization_flags & OPTIM_AUTO_POSSESS != 0;
    let sopt = options.optimization_flags & OPTIM_START_OPTIMIZE != 0 && c & NO_START_OPTIMIZE == 0;
    let lim = options.parens_nest_limit;
    let ghost ts = pat_gtoks(pattern@, 0, c);
    let mut gate = Gate::new(c & opt::MULTILINE == 0 && options.newline != 6);
    let mut fold = Fold::start(sopt)?;
    let mut lead = LeadRun::new();
    let mut budget = Budget::new(Ghost(ts));
    let mut modes = Vec::new();
    let mut j: usize = 0;
    let ghost mut t: int = 0;
    loop {
        let rd = read_el(pattern, j, caseless, dg, Ghost(c))?;
        let Read::El(el, s, nx) = rd else {
            break;
        };
        let top = gate.depth() == 0;
        if !gate.step::<u8>(&el, lim, nac, ungreedy, Ghost(pattern@), Ghost(c), Ghost(j as int), Ghost(s as int), Ghost(nx as int), Ghost(t)) {
            return None;
        }
        if !budget.count(&el, Ghost(ts), Ghost(t), Ghost(c)) {
            return None;
        }
        match &el {
            El::Piece(pc) if pc.quant != 0 => {
                modes.push(grep_mode(pattern, pc, on, ungreedy, caseless, Ghost(t), Ghost(c))?);
            },
            _ => {},
        }
        if !fold.step_el::<u8>(&el, caseless, Ghost(pattern@), Ghost(t), Ghost(options)) {
            return None;
        }
        lead.step_el::<u8>(&el, top, caseless, Ghost(pattern@), Ghost(t), Ghost(c));
        j = nx;
        proof {
            t = t + 1;
        }
    }
    if !gate.done::<u8>(Ghost(pattern@), Ghost(c), Ghost(j as int), Ghost(t), Ghost(lim as int)) {
        return None;
    }
    let bitmap = fold.finish::<u8>(Ghost(pattern@), Ghost(options));
    Some(Probe { modes, bitmap, lead: lead.lead, elements: budget.e, repeats: budget.nr })
}

} // verus!
