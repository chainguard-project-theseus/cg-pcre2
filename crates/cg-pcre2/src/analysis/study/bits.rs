//! The start bitmap read off a pattern's pieces or elements
//! (verus/theorems/DE1.md, item 13): upstream's `set_start_bits()` over
//! the pieces of a sequence the direct emit takes ([`sq_items`]), or as a
//! left fold over the elements of a pattern of alternatives and groups
//! with a stack of group frames ([`tfold`], [`tok_bits`]), and the proof
//! that each is the study's ([`super::start_map`]) on the IR the IR path's
//! front makes of them ([`lemma_smap`], [`lemma_gmap`]).
//! `direct::compile_possess` runs the scan of a sequence as it reads the
//! pieces. The fold is a stage proof for a grouped emitter still to be
//! designed; no statement applies [`lemma_gmap`] yet.

#[cfg(verus_keep_ghost)]
use super::{
    CALL_LIMIT, Sb, Ssb, Step, bitmap_is, default_fcc, flat, flats, holds, leaf_fail, leaf_set,
    sat, sb_body, sb_brs, sb_group, sb_init, sb_item, sb_items, sbranches, sp_pair, start_map,
    start_opt,
};
#[cfg(verus_keep_ghost)]
use crate::compile::gseq::{gposs, gpossessed, wrap};
#[cfg(verus_keep_ghost)]
use crate::compile::subset::bit_set;
#[cfg(verus_keep_ghost)]
use crate::options::CASELESS;
#[cfg(verus_keep_ghost)]
use crate::options::{CompileOptions, NO_START_OPTIMIZE, OPTIM_START_OPTIMIZE};
#[cfg(verus_keep_ghost)]
use crate::tables::c_flip;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::ir::{Ir, Node, NodeId, NodeKind};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::subset::GTok;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::subset::{
    Tok, ascii_flip, carest, ccrest, cigt, cigts, cigw, cigws, igch, igmid, igopt_at, inode_tok,
    inodes_rep_at, ir_cgtoks, ir_is_cgseq, ir_is_rseq, ir_piece_at, ir_rseq_toks, ir_sitem,
    lemma_carest, lemma_ccrest, lemma_cigt_class, lemma_cigws_each, letter, node_tok, possessed,
    possessive,
};
use vstd::prelude::*;

verus! {

// ---- The start bits of the elements ----

/// What a group's scan has found so far: the characters its bits hold,
/// its calls, whether a branch of it ended with no mandatory item
/// (`cont`: the group is then `Continue`), and whether its current
/// branch stopped at one (`stop`).
// Read only in specifications.
#[allow(dead_code)]
pub(crate) ghost struct Tf {
    pub(crate) bits: ISet<u32>,
    pub(crate) calls: u32,
    pub(crate) cont: bool,
    pub(crate) stop: bool,
}

/// The scan's state: the frames of the groups it is in, outermost first
/// (the first a frame for the whole pattern's result); how many groups
/// deep it skips, past a stop; and whether it gave up.
// Read only in specifications.
#[allow(dead_code)]
pub(crate) ghost struct Tst {
    pub(crate) fs: Seq<Tf>,
    pub(crate) skip: nat,
    pub(crate) fail: bool,
}

/// The item of a piece: a repeat's, or the piece itself.
pub(crate) open spec fn tbase(t: Tok) -> Tok {
    match t {
        Tok::Rep(b, _, _, _) => *b,
        _ => t,
    }
}

/// The start bits give up on a piece: `.` either way, or `[^c]`
/// (`OP_NOT`, [`cg_pcre2_syntax::subset::not_tset`]), repeated or not.
pub(crate) open spec fn tfail(t: Tok) -> bool {
    ||| tbase(t) is Any
    ||| tbase(t) is AnyNl
    ||| tbase(t) matches Tok::Class(s) && cg_pcre2_syntax::subset::not_tset(s)
}

/// The scan goes on past a piece: a repeat with no least count.
pub(crate) open spec fn tnext(t: Tok) -> bool {
    t matches Tok::Rep(_, min, _, _) && min == 0
}

/// The characters a piece adds to the start bits: a character, with its
/// flip when written caselessly, or a class's characters below 256.
pub(crate) open spec fn tset(t: Tok) -> ISet<u32> {
    match tbase(t) {
        Tok::Char(c) => ISet::new(|x: u32| x == c),
        Tok::CharI(c, _) => ISet::new(|x: u32| x == c || x == ascii_flip(c)),
        Tok::Class(s) => ISet::new(|x: u32| x < 256 && s.contains(x)),
        _ => ISet::empty(),
    }
}

/// A group's frame as it opens: no bits, one call.
pub(crate) open spec fn tf0() -> Tf {
    Tf { bits: ISet::empty(), calls: 1, cont: false, stop: false }
}

/// A frame at the end of a branch: one that ended with no mandatory item
/// makes the group `Continue`; the next branch starts afresh.
pub(crate) open spec fn eb(f: Tf) -> Tf {
    Tf { bits: f.bits, calls: f.calls, cont: f.cont || !f.stop, stop: false }
}

/// `s` with its top frame `f`.
pub(crate) open spec fn top_is(s: Tst, f: Tf) -> Tst {
    Tst { fs: s.fs.drop_last().push(f), skip: s.skip, fail: s.fail }
}

/// A group's `)`: its last branch ends and its bits and calls go to the
/// frame it is in, which stops if the group was `Done` (`bits_group_step`).
pub(crate) open spec fn tclose(s: Tst) -> Tst {
    if s.fs.len() < 2 {
        Tst { fs: s.fs, skip: s.skip, fail: true }
    } else {
        let f = eb(s.fs.last());
        let p = s.fs[s.fs.len() - 2];
        Tst {
            fs: s.fs.drop_last().drop_last().push(
                Tf { bits: p.bits.union(f.bits), calls: sat(p.calls, f.calls), cont: p.cont, stop: !f.cont },
            ),
            skip: s.skip,
            fail: false,
        }
    }
}

/// One element of the scan: a piece adds its characters and stops the
/// branch, or with no least count goes on, or gives up; a `(` opens a
/// frame; a `|` ends a branch; a `)` closes the frame, an optional
/// group's after an empty branch; `^` goes on and `$` gives up. Past a
/// stop the rest of the branch is skipped, groups and all, up to its `|`
/// or `)`.
pub(crate) open spec fn tstep(s: Tst, g: GTok) -> Tst {
    if s.fail || s.fs.len() == 0 {
        s
    } else if s.skip > 0 {
        match g {
            GTok::Open(_) => Tst { fs: s.fs, skip: s.skip + 1, fail: false },
            GTok::Close(_) => Tst { fs: s.fs, skip: (s.skip - 1) as nat, fail: false },
            _ => s,
        }
    } else {
        let f = s.fs.last();
        match g {
            // `^` adds nothing and goes on; `$` gives up.
            GTok::A(a) => if f.stop || !(a is Dollar) {
                s
            } else {
                Tst { fs: s.fs, skip: 0, fail: true }
            },
            GTok::P(t) => if f.stop {
                s
            } else if tfail(t) {
                Tst { fs: s.fs, skip: 0, fail: true }
            } else {
                top_is(s, Tf { bits: f.bits.union(tset(t)), calls: f.calls, cont: f.cont, stop: !tnext(t) })
            },
            GTok::Open(_) => if f.stop {
                Tst { fs: s.fs, skip: 1, fail: false }
            } else {
                Tst { fs: s.fs.push(tf0()), skip: 0, fail: false }
            },
            GTok::Bar => top_is(s, eb(f)),
            // An optional group's `)?` closes it as `(?:...|)` closes.
            GTok::Close(o) => if o {
                tclose(top_is(s, eb(f)))
            } else {
                tclose(s)
            },
        }
    }
}

/// The scan of the elements `ts` from `s`.
pub(crate) open spec fn tfold(s: Tst, ts: Seq<GTok>) -> Tst
    decreases ts.len(),
{
    if ts.len() == 0 {
        s
    } else {
        tstep(tfold(s, ts.drop_last()), ts.last())
    }
}

/// The scan's start: the frame for the pattern's result alone.
pub(crate) open spec fn tinit() -> Tst {
    Tst { fs: seq![Tf { bits: ISet::empty(), calls: 0, cont: false, stop: false }], skip: 0, fail: false }
}

/// The start bits a finished scan gives: those of a pattern that is
/// `Done` within the call limit, if they are not one character or a case
/// pair (which the study makes a first code unit, [`sp_pair`]).
pub(crate) open spec fn tfin(s: Tst) -> Option<ISet<u32>> {
    if !s.fail && s.fs.len() == 1 && s.fs[0].stop && s.fs[0].calls <= 1000 && sp_pair(
        s.fs[0].bits,
        default_fcc(),
        0,
        None,
        None,
    ) is None {
        Some(s.fs[0].bits)
    } else {
        None
    }
}

/// The start bits of a pattern of alternatives and groups of elements
/// `ts`, read as one outer group ([`wrap`]).
pub(crate) open spec fn tok_bits(ts: Seq<GTok>) -> Option<ISet<u32>> {
    tfin(tfold(tinit(), wrap(ts)))
}

/// Start-of-match optimization is on under `options` (the IR path's
/// [`start_opt`] of an IR with their compile options).
pub(crate) open spec fn sopt(options: &CompileOptions) -> bool {
    options.optimization_flags & OPTIM_START_OPTIMIZE != 0 && options.options & NO_START_OPTIMIZE == 0
}

/// The start bitmap of a pattern of alternatives and groups of elements
/// `ts` under `options`.
pub(crate) open spec fn gmap(ts: Seq<GTok>, options: &CompileOptions) -> Option<ISet<u32>> {
    if sopt(options) {
        tok_bits(ts)
    } else {
        None
    }
}

/// The start bits of the pieces `ts` from `i` on, `b` found before
/// (`sb_items` of one branch): the bits, and whether the pieces ended
/// (0), stopped at a mandatory piece (1) or gave up (2).
pub(crate) open spec fn sq_items(ts: Seq<Tok>, i: int, b: ISet<u32>) -> (ISet<u32>, u8)
    decreases ts.len() - i,
{
    if i < 0 || i >= ts.len() {
        (b, 0u8)
    } else if tfail(ts[i]) {
        (b, 2u8)
    } else if tnext(ts[i]) {
        sq_items(ts, i + 1, b.union(tset(ts[i])))
    } else {
        (b.union(tset(ts[i])), 1u8)
    }
}

/// [`sq_items`] ends one of three ways.
pub(crate) proof fn lemma_sq_range(ts: Seq<Tok>, i: int, b: ISet<u32>)
    ensures
        sq_items(ts, i, b).1 <= 2,
    decreases ts.len() - i,
{
    if 0 <= i < ts.len() && !tfail(ts[i]) && tnext(ts[i]) {
        lemma_sq_range(ts, i + 1, b.union(tset(ts[i])));
    }
}

/// The start bits of a sequence of pieces `ts`.
pub(crate) open spec fn sq_bits(ts: Seq<Tok>) -> Option<ISet<u32>> {
    let r = sq_items(ts, 0, ISet::empty());
    if r.1 == 1 && sp_pair(r.0, default_fcc(), 0, None, None) is None {
        Some(r.0)
    } else {
        None
    }
}

/// The start bitmap of a sequence of pieces `ts` under `options`.
pub(crate) open spec fn smap(ts: Seq<Tok>, options: &CompileOptions) -> Option<ISet<u32>> {
    if sopt(options) {
        sq_bits(ts)
    } else {
        None
    }
}

/// A sequence of pieces whose first is a character below 0x80, written
/// caselessly or not, has no start bits: the study makes that character,
/// with its other case, its first code unit instead ([`sp_pair`]).
pub(crate) proof fn lemma_char_first(ts: Seq<Tok>, v: u32, c: u32)
    requires
        ts.len() > 0,
        ts[0] == cg_pcre2_syntax::subset::char_tok(v, c),
        v <= 0x7f,
    ensures
        sq_bits(ts) is None,
{
    broadcast use vstd::iset::lemma_iset_new;

    let s = tset(ts[0]);
    assert(sq_items(ts, 0, ISet::empty()) == (ISet::empty().union(s), 1u8));
    assert(ISet::empty().union(s) =~= s);
    let fcc = default_fcc();
    if ts[0] is Char || ascii_flip(v) == v {
        // A character alone, or written caselessly with no other case.
        assert(s.contains(v));
        assert forall|x: u32| #[trigger] s.contains(x) implies x == v by {}
        super::lemma_pair_gap(s, fcc, 0, v as int, None, None);
        super::lemma_pair_gap(s, fcc, v as int + 1, 256, Some(v), None);
    } else {
        // A letter and its other case, four bytes apart.
        let w = ascii_flip(v);
        let lo = if v < w { v } else { w };
        let hi = if v < w { w } else { v };
        assert(0x41 <= lo <= 0x5a && hi == lo + 0x20);
        assert(fcc[hi as int] as u32 == lo);
        assert(lo / 8 != hi / 8);
        assert forall|x: u32| #[trigger] s.contains(x) implies x == lo || x == hi by {}
        assert(s.contains(lo) && s.contains(hi));
        super::lemma_pair_gap(s, fcc, 0, lo as int, None, None);
        super::lemma_pair_gap(s, fcc, lo as int + 1, hi as int, Some(lo), None);
        super::lemma_pair_gap(s, fcc, hi as int + 1, 256, Some(lo), Some(hi));
    }
}

// ---- The scan, run ----

/// What a scan's step is told of the element `g`: its `kind` (0 a piece,
/// 1 a `(`, 2 a `|`, 3 a `)`, 4 an anchor) and, for a piece, whether the
/// start bits give up on it, the characters it adds (`mask`) and whether
/// the scan goes on past it; for an anchor, whether it gives up (`$`).
pub(crate) open spec fn el_desc(kind: u8, fail: bool, mask: [u8; 32], next: bool, g: GTok) -> bool {
    &&& kind <= 4
    &&& kind == 0 ==> (g matches GTok::P(t) && fail == tfail(t) && next == tnext(t) && (!fail ==> holds(mask, tset(t))))
    &&& kind == 1 ==> g is Open
    &&& kind == 2 ==> g is Bar
    &&& kind == 3 ==> g == GTok::Close(false)
    &&& kind == 4 ==> (g matches GTok::A(a) && fail == (a is Dollar))
}

/// A bitmap of no characters holds none.
proof fn lemma_zero_holds(m: [u8; 32])
    requires
        forall|i: int| 0 <= i < 32 ==> #[trigger] m[i] == 0u8,
    ensures
        holds(m, ISet::empty()),
{
    assert forall|x: u32| !#[trigger] bit_set(m, x) by {
        if x < 256 {
            assert(x >> 3 < 32) by (bit_vector)
                requires
                    x < 256,
            ;
            assert(m[(x >> 3) as int] == 0u8);
            assert(0u8 & (1u8 << (x & 7)) == 0) by (bit_vector);
        }
    }
}

/// A zero bitmap.
pub(crate) fn zero_bits() -> (r: [u8; 32])
    ensures
        holds(r, ISet::empty()),
{
    let m = [0u8; 32];
    proof {
        broadcast use vstd::array::group_array_axioms;

        lemma_zero_holds(m);
    }
    m
}

/// Bitmaps of two sets, joined, hold their union.
pub(crate) proof fn lemma_holds_union(a: [u8; 32], b: [u8; 32], m: [u8; 32], sa: ISet<u32>, sb: ISet<u32>)
    requires
        holds(a, sa),
        holds(b, sb),
        forall|x: u32| #[trigger] bit_set(m, x) <==> bit_set(a, x) || bit_set(b, x),
    ensures
        holds(m, sa.union(sb)),
{
    assert forall|x: u32| #[trigger] bit_set(m, x) <==> sa.union(sb).contains(x) by {
        assert(bit_set(a, x) <==> sa.contains(x));
        assert(bit_set(b, x) <==> sb.contains(x));
    }
}

/// `a` joined with `b`.
pub(crate) fn or_bits(a: &mut [u8; 32], b: &[u8; 32])
    ensures
        forall|x: u32| #[trigger] bit_set(*final(a), x) <==> bit_set(*old(a), x) || bit_set(*b, x),
{
    let ghost a0 = *a;
    let mut k: usize = 0;
    while k < 32
        invariant
            k <= 32,
            forall|j: int| 0 <= j < k ==> #[trigger] a[j] == a0[j] | b[j],
            forall|j: int| k <= j < 32 ==> #[trigger] a[j] == a0[j],
        decreases 32 - k,
    {
        a[k] |= b[k];
        k += 1;
    }
    proof {
        broadcast use vstd::array::group_array_axioms;

        assert forall|x: u32| #[trigger] bit_set(*a, x) <==> bit_set(a0, x) || bit_set(*b, x) by {
            if x < 256 {
                assert(x >> 3 < 32 && x & 7 < 8) by (bit_vector)
                    requires
                        x < 256,
                ;
                let j = (x >> 3) as int;
                let p = a0[j];
                let q = b[j];
                assert(a[j] == p | q);
                assert(((p | q) & (1u8 << (x & 7)) != 0) == ((p & (1u8 << (x & 7)) != 0) || (q & (1u8 << (x & 7)) != 0)))
                    by (bit_vector)
                    requires
                        x & 7 < 8,
                ;
            }
        }
    }
}

/// The default tables' case flip of `c` ([`default_fcc`]).
// Comparisons, not `RangeInclusive::contains`: vstd states it only through `contains_spec`.
#[allow(clippy::manual_range_contains)]
fn fcc_of(c: u32) -> (r: u32)
    requires
        c < 256,
    ensures
        r == default_fcc()[c as int] as u32,
{
    if 0x61 <= c && c <= 0x7a {
        c - 0x20
    } else if 0x41 <= c && c <= 0x5a {
        c + 0x20
    } else {
        c
    }
}

/// The character `d` is not in `map` when its byte, the one `c` starts,
/// has no bit set.
proof fn lemma_byte_zero_bit(map: [u8; 32], c: u32, d: u32)
    requires
        c < 256,
        c & 7 == 0,
        c <= d < c + 8,
        map[(c >> 3) as int] == 0,
    ensures
        !bit_set(map, d),
{
    assert((d >> 3) == (c >> 3)) by (bit_vector)
        requires
            c < 256,
            c & 7 == 0,
            c <= d,
            d < c + 8,
    ;
    let m = map[(d >> 3) as int];
    let sh = d & 7;
    assert(m & (1u8 << sh) == 0) by (bit_vector)
        requires
            m == 0,
    ;
}

/// A byte of `map` with no bit set holds none of its eight characters,
/// from `c` on, which [`sp_pair`] passes over.
proof fn lemma_sp_skip_byte(map: [u8; 32], fcc: Seq<u8>, c: u32, a: Option<u32>, b: Option<u32>)
    requires
        c < 256,
        c & 7 == 0,
        map[(c >> 3) as int] == 0,
    ensures
        sp_pair(ISet::new(|x: u32| bit_set(map, x)), fcc, c as int, a, b) == sp_pair(
            ISet::new(|x: u32| bit_set(map, x)),
            fcc,
            c + 8,
            a,
            b,
        ),
{
    broadcast use vstd::iset::lemma_iset_new;

    let s = ISet::new(|x: u32| bit_set(map, x));
    lemma_byte_zero_bit(map, c, (c + 7) as u32);
    lemma_byte_zero_bit(map, c, (c + 6) as u32);
    lemma_byte_zero_bit(map, c, (c + 5) as u32);
    lemma_byte_zero_bit(map, c, (c + 4) as u32);
    lemma_byte_zero_bit(map, c, (c + 3) as u32);
    lemma_byte_zero_bit(map, c, (c + 2) as u32);
    lemma_byte_zero_bit(map, c, (c + 1) as u32);
    lemma_byte_zero_bit(map, c, c);
    assert(sp_pair(s, fcc, c + 7, a, b) == sp_pair(s, fcc, c + 8, a, b));
    assert(sp_pair(s, fcc, c + 6, a, b) == sp_pair(s, fcc, c + 7, a, b));
    assert(sp_pair(s, fcc, c + 5, a, b) == sp_pair(s, fcc, c + 6, a, b));
    assert(sp_pair(s, fcc, c + 4, a, b) == sp_pair(s, fcc, c + 5, a, b));
    assert(sp_pair(s, fcc, c + 3, a, b) == sp_pair(s, fcc, c + 4, a, b));
    assert(sp_pair(s, fcc, c + 2, a, b) == sp_pair(s, fcc, c + 3, a, b));
    assert(sp_pair(s, fcc, c + 1, a, b) == sp_pair(s, fcc, c + 2, a, b));
    assert(sp_pair(s, fcc, c as int, a, b) == sp_pair(s, fcc, c + 1, a, b));
}

/// Whether the study makes no first code unit of the bitmap `map`: it
/// is not one character or a case pair in different bytes
/// ([`sp_pair`], `Study::bitmap_pair` with the default tables).
pub(crate) fn pair_none(map: &[u8; 32]) -> (r: bool)
    ensures
        r == (sp_pair(ISet::new(|x: u32| bit_set(*map, x)), default_fcc(), 0, None, None) is None),
{
    let ghost s = ISet::new(|x: u32| bit_set(*map, x));
    let mut a: Option<u32> = None;
    let mut b: Option<u32> = None;
    let mut c: u32 = 0;
    while c < 256
        invariant
            c <= 256,
            s == ISet::new(|x: u32| bit_set(*map, x)),
            sp_pair(s, default_fcc(), 0, None, None) == sp_pair(s, default_fcc(), c as int, a, b),
            a matches Some(f) ==> f < c,
            b matches Some(f) ==> f < c,
        decreases 256 - c,
    {
        proof {
            broadcast use vstd::iset::lemma_iset_new;

            assert(c >> 3 < 32 && c & 7 < 8) by (bit_vector)
                requires
                    c < 256,
            ;
        }
        // A byte with no bit set is eight characters passed over at once.
        if c & 7 == 0 && map[(c >> 3) as usize] == 0 {
            proof {
                assert(c + 8 <= 256) by (bit_vector)
                    requires
                        c < 256,
                        c & 7 == 0,
                ;
                lemma_sp_skip_byte(*map, default_fcc(), c, a, b);
            }
            c += 8;
            continue;
        }
        if map[(c >> 3) as usize] & (1u8 << (c & 7)) == 0 {
            proof {
                assert(!s.contains(c));
            }
            c += 1;
            continue;
        }
        proof {
            assert(s.contains(c));
        }
        match a {
            None => a = Some(c),
            Some(first) => {
                if b.is_some() || first / 8 == c / 8 || fcc_of(c) != first {
                    return true;
                }
                b = Some(c);
            },
        }
        c += 1;
    }
    a.is_none()
}

// ---- The scan's algebra ----

/// A scan of two runs of elements is the second's from the first's.
pub(crate) proof fn lemma_tfold_cat(s: Tst, a: Seq<GTok>, b: Seq<GTok>)
    ensures
        tfold(s, a + b) == tfold(tfold(s, a), b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_tfold_cat(s, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

/// A scan of one element is its step.
pub(crate) proof fn lemma_tfold_one(s: Tst, g: GTok)
    ensures
        tfold(s, seq![g]) == tstep(s, g),
{
    assert(seq![g].drop_last() =~= Seq::<GTok>::empty());
    assert(tfold(s, seq![g].drop_last()) == s);
}

/// A scan that gave up stays so.
proof fn lemma_tfold_fail(s: Tst, ts: Seq<GTok>)
    requires
        s.fail,
    ensures
        tfold(s, ts) == s,
    decreases ts.len(),
{
    if ts.len() > 0 {
        lemma_tfold_fail(s, ts.drop_last());
    }
}

/// A step skips at most one group deeper.
pub(crate) proof fn lemma_tstep_skip(s: Tst, g: GTok)
    ensures
        tstep(s, g).skip <= s.skip + 1,
{
}

/// An optional group's `)?` steps as a `|` then a `)` do.
pub(crate) proof fn lemma_tstep_opt(s: Tst)
    ensures
        tstep(tstep(s, GTok::Bar), GTok::Close(false)) == tstep(s, GTok::Close(true)),
{
}

/// A repeat made possessive steps as it did.
proof fn lemma_tstep_poss(s: Tst, g: GTok)
    ensures
        tstep(s, gposs(g)) == tstep(s, g),
{
    if let GTok::P(t) = g {
        assert(tbase(possessive(t)) == tbase(t));
        assert(tnext(possessive(t)) == tnext(t));
    }
}

/// Two runs of elements the same but for repeats made possessive scan
/// alike.
proof fn lemma_tfold_poss(s: Tst, a: Seq<GTok>, b: Seq<GTok>)
    requires
        a.len() == b.len(),
        forall|k: int| 0 <= k < a.len() ==> #[trigger] a[k] == b[k] || a[k] == gposs(b[k]),
    ensures
        tfold(s, a) == tfold(s, b),
    decreases a.len(),
{
    if a.len() > 0 {
        assert forall|k: int| 0 <= k < a.drop_last().len() implies #[trigger] a.drop_last()[k] == b.drop_last()[k]
            || a.drop_last()[k] == gposs(b.drop_last()[k]) by {
            assert(a[k] == b[k] || a[k] == gposs(b[k]));
        }
        lemma_tfold_poss(s, a.drop_last(), b.drop_last());
        let x = tfold(s, a.drop_last());
        assert(a.last() == a[a.len() - 1]);
        assert(b.last() == b[b.len() - 1]);
        lemma_tstep_poss(x, b.last());
    }
}

/// The start bits are the same once repeats are made possessive.
pub(crate) proof fn lemma_tok_bits_poss(ts: Seq<GTok>, on: bool)
    ensures
        tok_bits(gpossessed(ts, on)) == tok_bits(ts),
{
    let ps = gpossessed(ts, on);
    let a = wrap(ps);
    let b = wrap(ts);
    assert forall|k: int| 0 <= k < a.len() implies #[trigger] a[k] == b[k] || a[k] == gposs(b[k]) by {
        if 1 <= k <= ts.len() {
            assert(a[k] == ps[k - 1]);
            assert(b[k] == ts[k - 1]);
        }
    }
    lemma_tfold_poss(tinit(), a, b);
}

/// The pieces' start bits are the same once repeats are made possessive.
proof fn lemma_sq_poss(ts: Seq<Tok>, on: bool, i: int, b: ISet<u32>)
    ensures
        sq_items(possessed(ts, on), i, b) == sq_items(ts, i, b),
    decreases ts.len() - i,
{
    let ps = possessed(ts, on);
    if 0 <= i < ts.len() {
        assert(tbase(possessive(ts[i])) == tbase(ts[i]));
        assert(tnext(possessive(ts[i])) == tnext(ts[i]));
        lemma_sq_poss(ts, on, i + 1, b.union(tset(ts[i])));
    }
}

/// The sequence's start bits are the same once repeats are made
/// possessive.
pub(crate) proof fn lemma_sq_bits_poss(ts: Seq<Tok>, on: bool)
    ensures
        sq_bits(possessed(ts, on)) == sq_bits(ts),
{
    lemma_sq_poss(ts, on, 0, ISet::empty());
}

// ---- The study's start bits are the elements' ----

/// A literal written caselessly is no letter: the lowering makes a letter
/// written caselessly a caseless literal.
pub(crate) open spec fn lit_case(n: Node) -> bool {
    match n.kind {
        NodeKind::Literal(c) => n.options.compile & CASELESS != 0 ==> !letter(c),
        _ => true,
    }
}

/// Every node of `nodes` is [`lit_case`].
#[verifier::opaque]
pub(crate) open spec fn lit_all(nodes: Seq<Node>) -> bool {
    forall|e: int| 0 <= e < nodes.len() ==> #[trigger] lit_case(nodes[e])
}

/// Auto-possessification keeps [`lit_case`] node by node: it changes
/// repeats alone, and no repeat is a literal.
proof fn lemma_case_keep(a: &Ir, b: &Ir, k: int)
    requires
        crate::analysis::possess::same_but_greed(a, b),
        0 <= k < a.nodes@.len(),
        lit_case(a.nodes@[k]),
    ensures
        lit_case(b.nodes@[k]),
{
    if !(a.nodes@[k].kind is Repeat) {
        assert(b.nodes@[k] == a.nodes@[k]);
    }
}

/// Auto-possessification keeps [`lit_all`].
pub(crate) proof fn lemma_lit_keep(a: &Ir, b: &Ir)
    requires
        crate::analysis::possess::same_but_greed(a, b),
        lit_all(a.nodes@),
    ensures
        lit_all(b.nodes@),
{
    reveal(lit_all);
    assert forall|e: int| 0 <= e < b.nodes@.len() implies #[trigger] lit_case(b.nodes@[e]) by {
        assert(lit_case(a.nodes@[e]));
        lemma_case_keep(a, b, e);
    }
}

/// Auto-possessification keeps [`rlit`] of a sequence's IR.
pub(crate) proof fn lemma_rlit_keep(a: &Ir, b: &Ir)
    requires
        crate::analysis::possess::same_but_greed(a, b),
        ir_is_rseq(a),
        rlit(a),
    ensures
        rlit(b),
{
    reveal(rlit);
    let r = a.root.spec_index() as int;
    if let NodeKind::Concat(items) = a.nodes@[r].kind {
        assert(b.nodes@[r] == a.nodes@[r]);
        assert forall|j: int| 0 <= j < items@.len() implies #[trigger] lit_case(b.nodes@[items@[j].spec_index() as int]) by {
            let p = items@[j].spec_index() as int;
            assert(ir_piece_at(a, p));
            assert(lit_case(a.nodes@[p]));
            lemma_case_keep(a, b, p);
        }
    } else {
        lemma_case_keep(a, b, r);
    }
}

/// The study's case flip of an ASCII character is [`ascii_flip`].
proof fn lemma_flip(c: u32)
    requires
        c < 0x80,
    ensures
        c_flip(c as int) as u32 == ascii_flip(c),
        c & 0xff == c,
        ascii_flip(c) < 0x80,
{
    assert(c & 0xff == c) by (bit_vector)
        requires
            c < 0x80u32,
    ;
}

/// The characters an item node adds to the start bits are its token's.
proof fn lemma_leaf(n: Node, t: Tok)
    requires
        cg_pcre2_syntax::subset::ir_gitem(&n),
        t == cg_pcre2_syntax::subset::ntok(n) || t == cg_pcre2_syntax::subset::rep_tok(cg_pcre2_syntax::subset::ntok(n), n.options.compile),
    ensures
        leaf_set(n) == tset(t),
        leaf_fail(n) == tfail(t),
        !(t is Rep),
{
    broadcast use vstd::iset::lemma_iset_new;

    cg_pcre2_syntax::subset::lemma_ir_dig(&n);
    cg_pcre2_syntax::subset::lemma_ir_not(&n);
    cg_pcre2_syntax::subset::lemma_ntok(n);
    if cg_pcre2_syntax::subset::ir_not(&n) {
        // `[^c]`'s set below 256 is its token's, and the start bits give
        // up on it.
        let set = n.kind->Class_0;
        crate::compile::subset::lemma_cview_not(&n);
        assert(leaf_set(n) =~= tset(t));
        return;
    }
    if let NodeKind::Class(set) = n.kind {
        crate::compile::subset::lemma_cview_low(&*set);
    }
    if cg_pcre2_syntax::subset::ir_dig(&n) {
        // `\d`'s set below 256 is its token's.
        let set = n.kind->Class_0;
        cg_pcre2_syntax::subset::lemma_dig_ranges(&*set);
        crate::compile::subset::lemma_cview_dig();
        assert(leaf_set(n) =~= tset(t));
        return;
    }
    match n.kind {
        NodeKind::Literal(c) => {
            lemma_flip(c);
            assert(leaf_set(n) =~= tset(t));
        },
        NodeKind::CaselessLiteral(cc) => {
            lemma_flip(cc.c);
            assert(leaf_set(n) =~= tset(t));
        },
        NodeKind::Class(set) => {
            assert(leaf_set(n) =~= tset(t));
        },
        _ => {
            assert(leaf_set(n) =~= tset(t));
        },
    }
}

/// `set_start_bits()` on a piece that is no group: its token's step.
proof fn lemma_item(nodes: Seq<Node>, kb: int, id: NodeId, o: Sb)
    requires
        0 <= id.spec_index() < nodes.len(),
        (cg_pcre2_syntax::subset::ir_gitem(&nodes[id.spec_index() as int]) && lit_case(nodes[id.spec_index() as int]))
            || inodes_rep_at(nodes, id.spec_index() as int),
    ensures
        ({
            let t = inode_tok(nodes, id.spec_index() as int);
            let r = sb_item(nodes, kb, id, o);
            &&& r.0.rc == o.rc && r.0.calls == o.calls
            &&& tfail(t) ==> r.0 == o && r.1 == Step::Fail
            &&& !tfail(t) ==> r.0.bits == o.bits.union(tset(t)) && r.1 == (if tnext(t) {
                Step::Next
            } else {
                Step::Stop
            })
        }),
{
    let k = id.spec_index() as int;
    if nodes[k].kind is Repeat {
        let ch = nodes[k - 1];
        let b = cg_pcre2_syntax::subset::rep_tok(cg_pcre2_syntax::subset::ntok(ch), ch.options.compile);
        cg_pcre2_syntax::subset::lemma_ir_dig(&ch);
        cg_pcre2_syntax::subset::lemma_ntok(ch);
        lemma_leaf(ch, b);
        assert(tbase(inode_tok(nodes, k)) == b);
    } else {
        lemma_leaf(nodes[k], cg_pcre2_syntax::subset::ntok(nodes[k]));
    }
}

/// `set_start_bits()`' result so far, of a frame.
spec fn sbf(f: Tf) -> Sb {
    Sb {
        rc: if f.cont {
            Ssb::Continue
        } else {
            Ssb::Done
        },
        bits: f.bits,
        calls: f.calls,
    }
}

/// A scan in a branch, not skipping and not given up.
spec fn runs(s: Tst) -> bool {
    &&& !s.fail
    &&& s.skip == 0
    &&& s.fs.len() >= 1
}

/// `sb_items` keeps the result so far.
proof fn lemma_items_rc(nodes: Seq<Node>, kb: int, items: Seq<NodeId>, i: int, o: Sb)
    ensures
        sb_items(nodes, kb, items, i, o).0.rc == o.rc,
    decreases items.len() - i,
{
    if 0 <= i < items.len() {
        let (o2, s) = sb_item(nodes, kb, items[i], o);
        assert(o2.rc == o.rc);
        if s is Next {
            lemma_items_rc(nodes, kb, items, i + 1, o2);
        }
    }
}

/// Past a stop, or skipping, an IR subtree's elements ([`cigt`]) leave
/// the scan as it was.
proof fn lemma_skip(nodes: Seq<Node>, k: int, lo: int, c: int, s: Tst)
    requires
        cigw(nodes, k, lo, c),
        !s.fail,
        s.fs.len() >= 1,
        s.skip > 0 || (c <= 1 && s.fs.last().stop),
    ensures
        tfold(s, cigt(nodes, k, c)) == s,
    decreases k, c, 0int,
{
    if c == 2 && nodes[k].kind is Alternation {
        lemma_skips(nodes, nodes[k].kind->Alternation_0@, lo, k, 1, s);
    } else if c >= 1 && nodes[k].kind is Concat {
        lemma_skips(nodes, nodes[k].kind->Concat_0@, lo, k, 0, s);
    } else if c >= 1 {
        lemma_skip(nodes, k, lo, c - 1, s);
    } else if nodes[k].kind is Group || nodes[k].kind is Capture {
        let o = GTok::Open(nodes[k].kind is Capture);
        let body = cigt(nodes, k - 1, 2);
        let s1 = tstep(s, o);
        assert(cigt(nodes, k, 0) == seq![o] + body + seq![GTok::Close(false)]);
        lemma_tfold_one(s, o);
        lemma_skip(nodes, k - 1, lo, 2, s1);
        lemma_tfold_cat(s, seq![o], body);
        lemma_tfold_cat(s, seq![o] + body, seq![GTok::Close(false)]);
        lemma_tfold_one(s1, GTok::Close(false));
    } else if igopt_at(nodes, k) {
        let o = GTok::Open(nodes[k - 1].kind is Capture);
        let e = GTok::Close(true);
        let body = cigt(nodes, k - 2, 2);
        let s1 = tstep(s, o);
        assert(cigw(nodes, k - 1, lo, 0));
        assert(cigt(nodes, k, 0) == seq![o] + body + seq![e]);
        lemma_tfold_one(s, o);
        lemma_skip(nodes, k - 2, lo, 2, s1);
        lemma_tfold_cat(s, seq![o], body);
        lemma_tfold_cat(s, seq![o] + body, seq![e]);
        lemma_tfold_one(s1, e);
    } else if nodes[k].kind is Assertion {
        lemma_tfold_one(s, GTok::A(nodes[k].kind->Assertion_0));
    } else {
        lemma_tfold_one(s, GTok::P(inode_tok(nodes, k)));
    }
}

/// [`lemma_skip`] for a chain of subtrees ([`cigws`]).
proof fn lemma_skips(nodes: Seq<Node>, ids: Seq<NodeId>, lo: int, hi: int, c: int, s: Tst)
    requires
        cigws(nodes, ids, lo, hi, c),
        !s.fail,
        s.fs.len() >= 1,
        s.skip > 0 || (c == 0 && s.fs.last().stop),
    ensures
        tfold(s, cigts(nodes, ids, hi, c)) == s,
    decreases hi, c, ids.len(),
{
    if ids.len() > 0 {
        let x = ids.last().spec_index() as int;
        let m = igmid(ids.drop_last(), lo);
        let a = cigts(nodes, ids.drop_last(), hi, c);
        let bar = if c == 1 && ids.len() > 1 {
            seq![GTok::Bar]
        } else {
            Seq::empty()
        };
        // The chain before the last stops at its start.
        cg_pcre2_syntax::subset::lemma_cigws_hi(nodes, ids.drop_last(), lo, m, hi, c);
        lemma_skips(nodes, ids.drop_last(), lo, m, c, s);
        assert(cigts(nodes, ids, hi, c) == a + bar + cigt(nodes, x, c));
        lemma_tfold_cat(s, a, bar);
        if bar.len() > 0 {
            assert(bar == seq![GTok::Bar]);
            lemma_tfold_one(s, GTok::Bar);
        }
        lemma_skip(nodes, x, m, c, s);
        lemma_tfold_cat(s, a + bar, cigt(nodes, x, c));
    }
}

/// Past a stop, a chain of pieces' elements from `j` on ([`ccrest`])
/// leave the scan as it was.
proof fn lemma_skip_rest(nodes: Seq<Node>, items: Seq<NodeId>, j: int, lo: int, hi: int, s: Tst)
    requires
        0 <= j <= items.len(),
        forall|i: int| j <= i < items.len() ==> (#[trigger] items[i]).spec_index() < hi && cigw(
            nodes,
            items[i].spec_index() as int,
            igmid(items.subrange(0, i), lo),
            0,
        ),
        runs(s),
        s.fs.last().stop,
    ensures
        tfold(s, ccrest(nodes, items, j, hi)) == s,
    decreases items.len() - j,
{
    if j < items.len() {
        let x = items[j].spec_index() as int;
        lemma_skip(nodes, x, igmid(items.subrange(0, j), lo), 0, s);
        lemma_skip_rest(nodes, items, j + 1, lo, hi, s);
        lemma_tfold_cat(s, cigt(nodes, x, 0), ccrest(nodes, items, j + 1, hi));
    } else {
        assert(ccrest(nodes, items, j, hi) =~= Seq::<GTok>::empty());
    }
}

/// [`flats`] of nodes that are no sequence and no empty node are the
/// nodes.
proof fn lemma_flats_id(nodes: Seq<Node>, ids: Seq<NodeId>, k: int)
    requires
        forall|j: int| 0 <= j < ids.len() ==> {
            &&& (#[trigger] ids[j]).spec_index() < k
            &&& ids[j].spec_index() < nodes.len()
            &&& !(nodes[ids[j].spec_index() as int].kind is Concat)
            &&& !(nodes[ids[j].spec_index() as int].kind is Empty)
        },
    ensures
        flats(nodes, ids, k) == ids,
    decreases ids.len(),
{
    if ids.len() > 0 {
        let d = ids.drop_last();
        assert forall|j: int| 0 <= j < d.len() implies {
            &&& (#[trigger] d[j]).spec_index() < k
            &&& d[j].spec_index() < nodes.len()
            &&& !(nodes[d[j].spec_index() as int].kind is Concat)
            &&& !(nodes[d[j].spec_index() as int].kind is Empty)
        } by {
            assert(d[j] == ids[j]);
        }
        lemma_flats_id(nodes, d, k);
        assert(ids.last() == ids[ids.len() - 1]);
        assert(flat(nodes, ids.last()) == seq![ids.last()]);
        assert(d.push(ids.last()) =~= ids);
        assert(d + seq![ids.last()] =~= ids);
    }
}

/// `s` with its top frame its own.
proof fn lemma_top_same(s: Tst)
    requires
        s.fs.len() >= 1,
    ensures
        top_is(s, s.fs.last()) == s,
{
    assert(s.fs.drop_last().push(s.fs.last()) =~= s.fs);
}

/// `set_start_bits()` on a piece ([`cigw`] class 0) is its elements'
/// scan: the bits and calls it finds, stopping or going on, or giving up.
proof fn lemma_piece(nodes: Seq<Node>, id: NodeId, lo: int, kb: int, s: Tst)
    requires
        cigw(nodes, id.spec_index() as int, lo, 0),
        id.spec_index() <= kb,
        lit_all(nodes),
        runs(s),
        !s.fs.last().stop,
    ensures
        ({
            let f = s.fs.last();
            let r = sb_item(nodes, kb, id, sbf(f));
            let rr = tfold(s, cigt(nodes, id.spec_index() as int, 0));
            &&& r.0.rc == sbf(f).rc
            &&& rr.fail == (r.1 is Fail)
            &&& !(r.1 is Fail) ==> (r.1 is Stop || r.1 is Next) && rr == top_is(
                s,
                Tf { bits: r.0.bits, calls: r.0.calls, cont: f.cont, stop: r.1 is Stop },
            )
        }),
    decreases id.spec_index(), 0int, 1int,
{
    let k = id.spec_index() as int;
    let f = s.fs.last();
    if nodes[k].kind is Group || nodes[k].kind is Capture {
        let c = match nodes[k].kind {
            NodeKind::Group(c) => c,
            NodeKind::Capture { child, .. } => child,
            _ => id,
        };
        assert(c.spec_index() == k - 1);
        let o = GTok::Open(nodes[k].kind is Capture);
        let body = cigt(nodes, k - 1, 2);
        let s1 = tstep(s, o);
        assert(s1 == Tst { fs: s.fs.push(tf0()), skip: 0, fail: false });
        assert(s1.fs.last() == tf0());
        assert(cigt(nodes, k, 0) == seq![o] + body + seq![GTok::Close(false)]);
        lemma_tfold_one(s, o);
        lemma_body(nodes, c, lo, s1);
        lemma_tfold_cat(s, seq![o], body);
        lemma_tfold_cat(s, seq![o] + body, seq![GTok::Close(false)]);
        let r1 = tfold(s1, body);
        lemma_tfold_one(r1, GTok::Close(false));
        assert(sbf(tf0()) == sb_init());
        assert(sb_item(nodes, kb, id, sbf(f)) == sb_group(sbf(f), sb_body(nodes, c)));
        if !r1.fail {
            assert(s1.fs.drop_last() =~= s.fs);
            assert(r1.fs.drop_last() == s.fs);
            assert(r1.fs[r1.fs.len() - 2] == r1.fs.drop_last()[s.fs.len() - 1]);
            assert(r1.fs.drop_last().drop_last() == s.fs.drop_last());
        }
    } else if igopt_at(nodes, k) {
        lemma_piece_opt(nodes, id, lo, kb, s);
    } else if nodes[k].kind is Assertion {
        // `^` goes on, the frame as it was; `$` gives up.
        let a = nodes[k].kind->Assertion_0;
        assert(cigt(nodes, k, 0) == seq![GTok::A(a)]);
        lemma_tfold_one(s, GTok::A(a));
        lemma_top_same(s);
    } else {
        assert(cigt(nodes, k, 0) == seq![GTok::P(inode_tok(nodes, k))]);
        reveal(lit_all);
        lemma_item(nodes, kb, id, sbf(f));
        lemma_tfold_one(s, GTok::P(inode_tok(nodes, k)));
    }
}

/// [`lemma_piece`] for an optional group ([`igopt_at`]): its `)?` ends
/// the body's last branch and an empty one, so the scan goes on past it
/// unless the body gave up (OP_BRAZERO).
proof fn lemma_piece_opt(nodes: Seq<Node>, id: NodeId, lo: int, kb: int, s: Tst)
    requires
        cigw(nodes, id.spec_index() as int, lo, 0),
        igopt_at(nodes, id.spec_index() as int),
        id.spec_index() <= kb,
        lit_all(nodes),
        runs(s),
        !s.fs.last().stop,
    ensures
        ({
            let f = s.fs.last();
            let r = sb_item(nodes, kb, id, sbf(f));
            let rr = tfold(s, cigt(nodes, id.spec_index() as int, 0));
            &&& r.0.rc == sbf(f).rc
            &&& rr.fail == (r.1 is Fail)
            &&& !(r.1 is Fail) ==> r.1 is Next && rr == top_is(s, Tf { bits: r.0.bits, calls: r.0.calls, cont: f.cont, stop: false })
        }),
    decreases id.spec_index(), 0int, 0int,
{
    let k = id.spec_index() as int;
    let f = s.fs.last();
    assert(cigw(nodes, k - 1, lo, 0));
    let c = if nodes[k - 1].kind is Group {
        nodes[k - 1].kind->Group_0
    } else {
        nodes[k - 1].kind->Capture_child
    };
    assert(c.spec_index() == k - 2);
    let o = GTok::Open(nodes[k - 1].kind is Capture);
    let e = GTok::Close(true);
    let body = cigt(nodes, k - 2, 2);
    let s1 = tstep(s, o);
    assert(s1 == Tst { fs: s.fs.push(tf0()), skip: 0, fail: false });
    assert(s1.fs.last() == tf0());
    assert(cigt(nodes, k, 0) == seq![o] + body + seq![e]);
    lemma_tfold_one(s, o);
    lemma_body(nodes, c, lo, s1);
    lemma_tfold_cat(s, seq![o], body);
    lemma_tfold_cat(s, seq![o] + body, seq![e]);
    let r1 = tfold(s1, body);
    lemma_tfold_one(r1, e);
    assert(sbf(tf0()) == sb_init());
    let g = sb_body(nodes, c);
    assert(sb_item(nodes, kb, id, sbf(f)) == (
        Sb { rc: sbf(f).rc, bits: sbf(f).bits.union(g.bits), calls: sat(sbf(f).calls, g.calls) },
        if g.rc == Ssb::Fail {
            Step::Fail
        } else {
            Step::Next
        },
    ));
    if !r1.fail {
        let r2 = top_is(r1, eb(r1.fs.last()));
        assert(s1.fs.drop_last() =~= s.fs);
        assert(r1.fs.drop_last() == s.fs);
        assert(r2.fs.drop_last() =~= s.fs);
        assert(r2.fs.last() == eb(r1.fs.last()));
        assert(r2.fs[r2.fs.len() - 2] == r2.fs.drop_last()[s.fs.len() - 1]);
        assert(r2.fs.drop_last().drop_last() == s.fs.drop_last());
    }
}

/// `set_start_bits()` on the items of a chain of pieces from `j` on
/// ([`ccrest`]) is their elements' scan.
proof fn lemma_items(nodes: Seq<Node>, items: Seq<NodeId>, j: int, lo: int, hi: int, kb: int, s: Tst)
    requires
        0 <= j <= items.len(),
        hi <= kb,
        forall|i: int| j <= i < items.len() ==> (#[trigger] items[i]).spec_index() < hi && cigw(
            nodes,
            items[i].spec_index() as int,
            igmid(items.subrange(0, i), lo),
            0,
        ),
        lit_all(nodes),
        runs(s),
        !s.fs.last().stop,
    ensures
        items_ok(s, sb_items(nodes, kb, items, j, sbf(s.fs.last())), tfold(s, ccrest(nodes, items, j, hi))),
    decreases hi, 0int, items.len() - j,
{
    let f = s.fs.last();
    if j < items.len() {
        let id = items[j];
        let x = id.spec_index() as int;
        let rest = ccrest(nodes, items, j + 1, hi);
        assert(ccrest(nodes, items, j, hi) == cigt(nodes, x, 0) + rest);
        lemma_piece(nodes, id, igmid(items.subrange(0, j), lo), kb, s);
        lemma_tfold_cat(s, cigt(nodes, x, 0), rest);
        let r1 = sb_item(nodes, kb, id, sbf(f));
        let s1 = tfold(s, cigt(nodes, x, 0));
        if r1.1 is Fail {
            lemma_tfold_fail(s1, rest);
        } else if r1.1 is Stop {
            lemma_skip_rest(nodes, items, j + 1, lo, hi, s1);
        } else {
            let f1 = Tf { bits: r1.0.bits, calls: r1.0.calls, cont: f.cont, stop: false };
            assert(s1.fs.last() == f1);
            assert(sbf(f1) == r1.0);
            lemma_items(nodes, items, j + 1, lo, hi, kb, s1);
            let r2 = sb_items(nodes, kb, items, j + 1, sbf(f1));
            assert(top_is(s1, Tf { bits: r2.0.bits, calls: r2.0.calls, cont: f.cont, stop: r2.1 == 1 }).fs =~= top_is(
                s,
                Tf { bits: r2.0.bits, calls: r2.0.calls, cont: f.cont, stop: r2.1 == 1 },
            ).fs);
        }
    } else {
        assert(ccrest(nodes, items, j, hi) =~= Seq::<GTok>::empty());
        lemma_top_same(s);
    }
}

/// The scan `rr` from `s` is a branch's start bits `r` (`sb_items`): it
/// gives up just where they do, and else its top frame holds their bits
/// and calls, stopped if they did.
spec fn items_ok(s: Tst, r: (Sb, u8), rr: Tst) -> bool {
    let f = s.fs.last();
    &&& rr.fail == (r.1 == 2)
    &&& r.1 != 2 ==> r.1 <= 1 && rr == top_is(s, Tf { bits: r.0.bits, calls: r.0.calls, cont: f.cont, stop: r.1 == 1 })
}

/// The scan `rr` from `s` is a body's start bits `g` (`sb_brs`): it gives
/// up just where they do, and else its top frame, once its last branch
/// ends, is them.
spec fn brs_ok(s: Tst, g: Sb, rr: Tst) -> bool {
    &&& rr.fail == (g.rc == Ssb::Fail)
    &&& !rr.fail ==> rr.skip == 0 && rr.fs.len() == s.fs.len() && rr.fs.drop_last() == s.fs.drop_last() && sbf(eb(rr.fs.last()))
        == g
}

/// A branch's start bits `r` from the frame `f` as a frame stopped if
/// they did, once the branch ends: `Continue` if it ended, else `f`'s
/// result (`sb_brs`' step).
proof fn lemma_end(f: Tf, r: (Sb, u8))
    requires
        r.1 <= 1,
        r.0.rc == sbf(f).rc,
    ensures
        sbf(eb(Tf { bits: r.0.bits, calls: r.0.calls, cont: f.cont, stop: r.1 == 1 })) == if r.1 == 0 {
            Sb { rc: Ssb::Continue, bits: r.0.bits, calls: r.0.calls }
        } else {
            r.0
        },
{
}

/// `set_start_bits()` on the branch an alternative is ([`cigw`] class 1)
/// is its elements' scan.
proof fn lemma_alt(nodes: Seq<Node>, a: NodeId, lo: int, kb: int, s: Tst)
    requires
        cigw(nodes, a.spec_index() as int, lo, 1),
        a.spec_index() <= kb,
        lit_all(nodes),
        runs(s),
        !s.fs.last().stop,
    ensures
        sb_items(nodes, kb, flat(nodes, a), 0, sbf(s.fs.last())).0.rc == sbf(s.fs.last()).rc,
        items_ok(s, sb_items(nodes, kb, flat(nodes, a), 0, sbf(s.fs.last())), tfold(s, cigt(nodes, a.spec_index() as int, 1))),
    decreases a.spec_index(), 1int, 1int,
{
    lemma_items_rc(nodes, kb, flat(nodes, a), 0, sbf(s.fs.last()));
    if nodes[a.spec_index() as int].kind is Concat {
        lemma_alt_cat(nodes, a, lo, kb, s);
    } else {
        lemma_alt_one(nodes, a, lo, kb, s);
    }
}

/// [`lemma_alt`] for a sequence of pieces.
proof fn lemma_alt_cat(nodes: Seq<Node>, a: NodeId, lo: int, kb: int, s: Tst)
    requires
        cigw(nodes, a.spec_index() as int, lo, 1),
        nodes[a.spec_index() as int].kind is Concat,
        a.spec_index() <= kb,
        lit_all(nodes),
        runs(s),
        !s.fs.last().stop,
    ensures
        items_ok(s, sb_items(nodes, kb, flat(nodes, a), 0, sbf(s.fs.last())), tfold(s, cigt(nodes, a.spec_index() as int, 1))),
    decreases a.spec_index(), 1int, 0int,
{
    let k = a.spec_index() as int;
    let items = nodes[k].kind->Concat_0@;
    lemma_cat_items(nodes, a, lo);
    lemma_items(nodes, items, 0, lo, k, kb, s);
}

/// A sequence of pieces ([`cigw`] class 1) is the branch of its items,
/// each a piece below it, and its elements are theirs ([`ccrest`]).
#[verifier::spinoff_prover]
proof fn lemma_cat_items(nodes: Seq<Node>, a: NodeId, lo: int)
    requires
        cigw(nodes, a.spec_index() as int, lo, 1),
        nodes[a.spec_index() as int].kind is Concat,
    ensures
        ({
            let k = a.spec_index() as int;
            let items = nodes[k].kind->Concat_0@;
            &&& flat(nodes, a) == items
            &&& cigt(nodes, k, 1) == ccrest(nodes, items, 0, k)
            &&& forall|i: int| 0 <= i < items.len() ==> (#[trigger] items[i]).spec_index() < k && cigw(
                nodes,
                items[i].spec_index() as int,
                igmid(items.subrange(0, i), lo),
                0,
            )
        }),
{
    let k = a.spec_index() as int;
    let items = nodes[k].kind->Concat_0@;
    lemma_cigws_each(nodes, items, lo, k, 0);
    lemma_ccrest(nodes, items, k);
    assert forall|j: int| 0 <= j < items.len() implies {
        &&& (#[trigger] items[j]).spec_index() < k
        &&& items[j].spec_index() < nodes.len()
        &&& !(nodes[items[j].spec_index() as int].kind is Concat)
        &&& !(nodes[items[j].spec_index() as int].kind is Empty)
    } by {
        assert(cigw(nodes, items[j].spec_index() as int, igmid(items.subrange(0, j), lo), 0));
    }
    lemma_flats_id(nodes, items, k);
}

/// [`lemma_alt`] for one piece.
proof fn lemma_alt_one(nodes: Seq<Node>, a: NodeId, lo: int, kb: int, s: Tst)
    requires
        cigw(nodes, a.spec_index() as int, lo, 1),
        !(nodes[a.spec_index() as int].kind is Concat),
        a.spec_index() <= kb,
        lit_all(nodes),
        runs(s),
        !s.fs.last().stop,
    ensures
        items_ok(s, sb_items(nodes, kb, flat(nodes, a), 0, sbf(s.fs.last())), tfold(s, cigt(nodes, a.spec_index() as int, 1))),
    decreases a.spec_index(), 1int, 0int,
{
    let k = a.spec_index() as int;
    let f = s.fs.last();
    assert(cigw(nodes, k, lo, 0));
    lemma_cigt_class(nodes, k);
    assert(flat(nodes, a) == seq![a]);
    lemma_piece(nodes, a, lo, kb, s);
    let r1 = sb_item(nodes, kb, a, sbf(f));
    assert(seq![a][0] == a);
    if r1.1 is Next {
        assert(sb_items(nodes, kb, seq![a], 1, r1.0) == (r1.0, 0u8));
    }
}

/// `set_start_bits()` on the alternatives `j` on of an alternation, each
/// after its `|` ([`carest`]), is their elements' scan; `s` stands just
/// before the `|` of alternative `j`.
proof fn lemma_brs(nodes: Seq<Node>, x: NodeId, lo: int, j: int, s: Tst)
    requires
        x.spec_index() < nodes.len(),
        nodes[x.spec_index() as int].kind is Alternation,
        cigws(nodes, nodes[x.spec_index() as int].kind->Alternation_0@, lo, x.spec_index() as int, 1),
        0 <= j <= nodes[x.spec_index() as int].kind->Alternation_0@.len(),
        lit_all(nodes),
        runs(s),
    ensures
        brs_ok(
            s,
            sb_brs(nodes, x.spec_index() as int, sbranches(nodes, x), j, sbf(eb(s.fs.last()))),
            tfold(s, carest(nodes, nodes[x.spec_index() as int].kind->Alternation_0@, j, x.spec_index() as int)),
        ),
    decreases x.spec_index(), 2int, 2 * (nodes[x.spec_index() as int].kind->Alternation_0@.len() - j) + 1,
{
    let k = x.spec_index() as int;
    let alts = nodes[k].kind->Alternation_0@;
    if j < alts.len() {
        lemma_brs_step(nodes, x, lo, j, s);
    } else {
        assert(carest(nodes, alts, j, k) =~= Seq::<GTok>::empty());
        assert(sbranches(nodes, x).len() == alts.len());
    }
}

/// [`lemma_brs`] from an alternative on.
#[verifier::spinoff_prover]
proof fn lemma_brs_step(nodes: Seq<Node>, x: NodeId, lo: int, j: int, s: Tst)
    requires
        x.spec_index() < nodes.len(),
        nodes[x.spec_index() as int].kind is Alternation,
        cigws(nodes, nodes[x.spec_index() as int].kind->Alternation_0@, lo, x.spec_index() as int, 1),
        0 <= j < nodes[x.spec_index() as int].kind->Alternation_0@.len(),
        lit_all(nodes),
        runs(s),
    ensures
        brs_ok(
            s,
            sb_brs(nodes, x.spec_index() as int, sbranches(nodes, x), j, sbf(eb(s.fs.last()))),
            tfold(s, carest(nodes, nodes[x.spec_index() as int].kind->Alternation_0@, j, x.spec_index() as int)),
        ),
    decreases x.spec_index(), 2int, 2 * (nodes[x.spec_index() as int].kind->Alternation_0@.len() - j),
{
    let k = x.spec_index() as int;
    let alts = nodes[k].kind->Alternation_0@;
    let bs = sbranches(nodes, x);
    let f = s.fs.last();
    lemma_cigws_each(nodes, alts, lo, k, 1);
    assert(bs.len() == alts.len());
    {
        let aj = alts[j];
        let alt = cigt(nodes, aj.spec_index() as int, 1);
        let rest = carest(nodes, alts, j + 1, k);
        assert(carest(nodes, alts, j, k) == seq![GTok::Bar] + alt + rest);
        let s1 = tstep(s, GTok::Bar);
        assert(s1 == top_is(s, eb(f)));
        assert(s1.fs.last() == eb(f));
        lemma_tfold_one(s, GTok::Bar);
        assert(bs[j] == flat(nodes, aj));
        lemma_alt(nodes, aj, igmid(alts.subrange(0, j), lo), k, s1);
        lemma_tfold_cat(s, seq![GTok::Bar], alt);
        lemma_tfold_cat(s, seq![GTok::Bar] + alt, rest);
        let o = sbf(eb(f));
        let r = sb_items(nodes, k, bs[j], 0, o);
        let s2 = tfold(s1, alt);
        if r.1 == 2 {
            lemma_tfold_fail(s2, rest);
            assert(sb_brs(nodes, k, bs, j, o).rc == Ssb::Fail);
        } else {
            let f2 = Tf { bits: r.0.bits, calls: r.0.calls, cont: eb(f).cont, stop: r.1 == 1 };
            assert(s2.fs.last() == f2);
            assert(s2.fs.drop_last() =~= s.fs.drop_last());
            lemma_end(eb(f), r);
            assert(sb_brs(nodes, k, bs, j, o) == sb_brs(nodes, k, bs, j + 1, sbf(eb(f2))));
            lemma_brs(nodes, x, lo, j + 1, s2);
        }
    }
}

/// `set_start_bits()` on a body ([`cigw`] class 2) from the frame of
/// `s`, not stopped, is its elements' scan: [`sb_brs`] of its branches is
/// the frame once its last branch ends.
proof fn lemma_body(nodes: Seq<Node>, x: NodeId, lo: int, s: Tst)
    requires
        cigw(nodes, x.spec_index() as int, lo, 2),
        lit_all(nodes),
        runs(s),
        !s.fs.last().stop,
    ensures
        brs_ok(s, sb_brs(nodes, x.spec_index() as int, sbranches(nodes, x), 0, sbf(s.fs.last())), tfold(s, cigt(nodes, x.spec_index() as int, 2))),
    decreases x.spec_index(), 3int, 1int,
{
    let k = x.spec_index() as int;
    let f = s.fs.last();
    let bs = sbranches(nodes, x);
    if nodes[k].kind is Alternation {
        lemma_body_alt(nodes, x, lo, s);
    } else {
        assert(cigw(nodes, k, lo, 1));
        lemma_cigt_class(nodes, k);
        assert(bs == seq![flat(nodes, x)]);
        lemma_alt(nodes, x, lo, k, s);
        let r = sb_items(nodes, k, bs[0], 0, sbf(f));
        if r.1 != 2 {
            let f1 = Tf { bits: r.0.bits, calls: r.0.calls, cont: f.cont, stop: r.1 == 1 };
            let rr = tfold(s, cigt(nodes, k, 2));
            assert(rr.fs.last() == f1);
            assert(rr.fs.drop_last() =~= s.fs.drop_last());
            lemma_end(f, r);
            assert(sb_brs(nodes, k, bs, 1, if r.1 == 0 {
                Sb { rc: Ssb::Continue, bits: r.0.bits, calls: r.0.calls }
            } else {
                r.0
            }) == sbf(eb(f1)));
        }
    }
}

/// [`lemma_body`] for an alternation.
proof fn lemma_body_alt(nodes: Seq<Node>, x: NodeId, lo: int, s: Tst)
    requires
        cigw(nodes, x.spec_index() as int, lo, 2),
        nodes[x.spec_index() as int].kind is Alternation,
        lit_all(nodes),
        runs(s),
        !s.fs.last().stop,
    ensures
        brs_ok(s, sb_brs(nodes, x.spec_index() as int, sbranches(nodes, x), 0, sbf(s.fs.last())), tfold(s, cigt(nodes, x.spec_index() as int, 2))),
    decreases x.spec_index(), 3int, 0int,
{
    let k = x.spec_index() as int;
    let f = s.fs.last();
    let bs = sbranches(nodes, x);
    let alts = nodes[k].kind->Alternation_0@;
    lemma_cigws_each(nodes, alts, lo, k, 1);
    assert(alts.subrange(0, 0) =~= Seq::<NodeId>::empty());
    lemma_carest(nodes, alts, k);
    let a0 = alts[0];
    let alt = cigt(nodes, a0.spec_index() as int, 1);
    let rest = carest(nodes, alts, 1, k);
    assert(cigt(nodes, k, 2) == alt + rest);
    assert(bs[0] == flat(nodes, a0));
    lemma_alt(nodes, a0, lo, k, s);
    lemma_tfold_cat(s, alt, rest);
    let r = sb_items(nodes, k, bs[0], 0, sbf(f));
    let s1 = tfold(s, alt);
    if r.1 == 2 {
        lemma_tfold_fail(s1, rest);
        assert(sb_brs(nodes, k, bs, 0, sbf(f)).rc == Ssb::Fail);
    } else {
        let f1 = Tf { bits: r.0.bits, calls: r.0.calls, cont: f.cont, stop: r.1 == 1 };
        assert(s1.fs.last() == f1);
        assert(s1.fs.drop_last() =~= s.fs.drop_last());
        lemma_end(f, r);
        assert(sb_brs(nodes, k, bs, 0, sbf(f)) == sb_brs(nodes, k, bs, 1, sbf(eb(f1))));
        lemma_brs(nodes, x, lo, 1, s1);
    }
}

/// The study's start bitmap of a pattern of alternatives and groups' IR
/// is its elements' (verus/theorems/DE1.md, item 13).
pub(crate) proof fn lemma_gmap(ir: &Ir, options: &CompileOptions)
    requires
        ir_is_cgseq(ir),
        lit_all(ir.nodes@),
    ensures
        start_map(ir, options) == if start_opt(ir, options) {
            tok_bits(ir_cgtoks(ir))
        } else {
            None
        },
{
    let nodes = ir.nodes@;
    let x = ir.root;
    let k = x.spec_index() as int;
    let ts = ir_cgtoks(ir);
    let s0 = tinit();
    let s1 = tstep(s0, GTok::Open(false));
    assert(s1 == Tst { fs: s0.fs.push(tf0()), skip: 0, fail: false });
    assert(s1.fs.last() == tf0());
    lemma_body(nodes, x, 0, s1);
    lemma_tfold_one(s0, GTok::Open(false));
    lemma_tfold_cat(s0, seq![GTok::Open(false)], ts);
    lemma_tfold_cat(s0, seq![GTok::Open(false)] + ts, seq![GTok::Close(false)]);
    let r1 = tfold(s1, ts);
    lemma_tfold_one(r1, GTok::Close(false));
    assert(sbf(tf0()) == sb_init());
    let g = sb_body(nodes, x);
    super::lemma_start_map(ir, options);
    if !r1.fail {
        assert(s1.fs.drop_last() =~= s0.fs);
        assert(r1.fs.len() == 2);
        assert(r1.fs[0] == r1.fs.drop_last()[0]);
        let e = eb(r1.fs.last());
        let fin = tfold(s0, wrap(ts));
        assert(fin.fs.len() == 1);
        assert(fin.fs[0].bits =~= g.bits);
        assert(fin.fs[0].calls == g.calls);
        assert(fin.fs[0].stop == (g.rc == Ssb::Done));
        assert(CALL_LIMIT == 1000);
    } else {
        lemma_tfold_fail(r1, seq![GTok::Close(false)]);
    }
}

/// Every root piece of a sequence's IR is [`lit_case`].
#[verifier::opaque]
pub(crate) open spec fn rlit(ir: &Ir) -> bool {
    let r = ir.root.spec_index() as int;
    match ir.nodes@[r].kind {
        NodeKind::Concat(items) => forall|j: int| 0 <= j < items@.len() ==> #[trigger] lit_case(ir.nodes@[items@[j].spec_index() as int]),
        _ => lit_case(ir.nodes@[r]),
    }
}

/// `set_start_bits()` on a sequence's pieces from `i` on is
/// [`sq_items`] of their tokens.
proof fn lemma_sq(nodes: Seq<Node>, kb: int, items: Seq<NodeId>, ts: Seq<Tok>, i: int, o: Sb)
    requires
        0 <= i <= items.len(),
        ts.len() == items.len(),
        forall|j: int| i <= j < items.len() ==> {
            &&& 0 <= (#[trigger] items[j]).spec_index() < nodes.len()
            &&& (ir_sitem(&nodes[items[j].spec_index() as int]) && lit_case(nodes[items[j].spec_index() as int])) || inodes_rep_at(
                nodes,
                items[j].spec_index() as int,
            )
            &&& ts[j] == inode_tok(nodes, items[j].spec_index() as int)
        },
    ensures
        ({
            let q = sq_items(ts, i, o.bits);
            sb_items(nodes, kb, items, i, o) == (Sb { rc: o.rc, bits: q.0, calls: o.calls }, q.1)
        }),
    decreases items.len() - i,
{
    if i < items.len() {
        lemma_item(nodes, kb, items[i], o);
        let r = sb_item(nodes, kb, items[i], o);
        if r.1 is Next {
            lemma_sq(nodes, kb, items, ts, i + 1, r.0);
        }
    }
}

/// The study's start bitmap of a sequence's IR is its pieces'
/// (verus/theorems/DE1.md, item 13).
pub(crate) proof fn lemma_smap(ir: &Ir, options: &CompileOptions)
    requires
        ir_is_rseq(ir),
        rlit(ir),
        cg_pcre2_syntax::subset::no_not(ir.nodes@),
    ensures
        start_map(ir, options) == if start_opt(ir, options) {
            sq_bits(ir_rseq_toks(ir))
        } else {
            None
        },
{
    let nodes = ir.nodes@;
    let x = ir.root;
    let r = x.spec_index() as int;
    let items = flat(nodes, x);
    let q = sq_items(ir_rseq_toks(ir), 0, ISet::empty());
    lemma_root_items(ir);
    super::lemma_start_map(ir, options);
    assert(sbranches(nodes, x) == seq![items]);
    lemma_sq_range(ir_rseq_toks(ir), 0, ISet::empty());
    let g = sb_body(nodes, x);
    let bs = seq![items];
    assert(bs[0] == items);
    let o2 = Sb { rc: Ssb::Done, bits: q.0, calls: 1 };
    if q.1 == 2 {
        assert(g.rc == Ssb::Fail);
    } else if q.1 == 0 {
        assert(g == sb_brs(nodes, r, bs, 1, Sb { rc: Ssb::Continue, bits: q.0, calls: 1 }));
        assert(g.rc == Ssb::Continue);
    } else {
        assert(g == sb_brs(nodes, r, bs, 1, o2));
        assert(g == o2);
    }
    assert(CALL_LIMIT == 1000);
}

/// The study's start bits of a sequence's one branch are [`sq_items`] of
/// its pieces' tokens.
proof fn lemma_root_items(ir: &Ir)
    requires
        ir_is_rseq(ir),
        rlit(ir),
        cg_pcre2_syntax::subset::no_not(ir.nodes@),
    ensures
        ({
            let q = sq_items(ir_rseq_toks(ir), 0, ISet::empty());
            sb_items(ir.nodes@, ir.root.spec_index() as int, flat(ir.nodes@, ir.root), 0, sb_init()) == (
                Sb { rc: Ssb::Done, bits: q.0, calls: 1 },
                q.1,
            )
        }),
{
    let nodes = ir.nodes@;
    let x = ir.root;
    let r = x.spec_index() as int;
    let ts = ir_rseq_toks(ir);
    let items = flat(nodes, x);
    reveal(rlit);
    match nodes[r].kind {
        NodeKind::Concat(its) => {
            let is = its@;
            assert forall|j: int| 0 <= j < is.len() implies {
                &&& (#[trigger] is[j]).spec_index() < r
                &&& is[j].spec_index() < nodes.len()
                &&& !(nodes[is[j].spec_index() as int].kind is Concat)
                &&& !(nodes[is[j].spec_index() as int].kind is Empty)
            } by {
                assert(ir_piece_at(ir, is[j].spec_index() as int));
            }
            lemma_flats_id(nodes, is, r);
            assert(items == is);
            assert forall|j: int| 0 <= j < is.len() implies {
                &&& 0 <= (#[trigger] is[j]).spec_index() < nodes.len()
                &&& (ir_sitem(&nodes[is[j].spec_index() as int]) && lit_case(nodes[is[j].spec_index() as int])) || inodes_rep_at(
                    nodes,
                    is[j].spec_index() as int,
                )
                &&& ts[j] == inode_tok(nodes, is[j].spec_index() as int)
            } by {
                assert(ir_piece_at(ir, is[j].spec_index() as int));
                assert(lit_case(nodes[is[j].spec_index() as int]));
                assert(ts[j] == node_tok(ir, is[j].spec_index() as int));
                cg_pcre2_syntax::subset::lemma_rseq_inode_tok(ir, is[j].spec_index() as int);
            }
            lemma_sq(nodes, r, is, ts, 0, sb_init());
        },
        NodeKind::Empty => {
            assert(items =~= Seq::<NodeId>::empty());
            assert(ts =~= Seq::<Tok>::empty());
        },
        _ => {
            assert(items == seq![x]);
            assert(ir_piece_at(ir, r));
            cg_pcre2_syntax::subset::lemma_rseq_inode_tok(ir, r);
            assert(ts == seq![inode_tok(nodes, r)]);
            lemma_sq(nodes, r, items, ts, 0, sb_init());
        },
    }
}

} // verus!
