//! The flags rule (`op::nflags_ok`) of the linear emitters' code, proved
//! template by template: each `b.cond` follows its own compare, and no
//! branch goes to a `b.cond` or to a vector operation's later word
//! (`op::land`). A template's proof reads its instructions from the code
//! (`sim::at_code`) and asks of each place outside it that a branch goes
//! to that it is a [`lab`]; the block and program proofs give those places
//! from the layout, as the certificate's proofs (`cert`) give their facts.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::check::{Cond, Insn, is_cond};
#[cfg(verus_keep_ghost)]
use super::super::dispatch::{Disp, disp_at, disp_wf, dsize, tree_at, tsize};
#[cfg(verus_keep_ghost)]
use super::super::fsim::{exits_insns, reset_insns, skip_insns, try_insns, tryend_insns};
#[cfg(verus_keep_ghost)]
use super::super::op::{aflag_at, aflags_in, aflags_ok, land, lands};
#[cfg(verus_keep_ghost)]
use super::super::sim::{
    at_code, edge_insns, eline_insns, end_insns, endpart_insns, head_insns, head_of,
    lemma_at_code_split, looks_insns, next_insns, part, rec_insns, recpart_insns, rel19, rel26,
    save_insns, sline_insns, start_insns, wafter_insns, wbefore_insns, wcmp_insns, wins_insns,
    word_insns,
};
#[cfg(verus_keep_ghost)]
use super::super::validate::{hs, vshape};
#[cfg(verus_keep_ghost)]
use super::super::vsim::{
    VShape, head4, lemma_mask_len, loop_insns, mask_insns, pre_insns, shape_wf, tail_insns,
};
#[cfg(verus_keep_ghost)]
use super::super::{Block, Edge, Find, Program, Record};
#[cfg(verus_keep_ghost)]
use super::{EMIT_MAX, Plan, cert};

verus! {

broadcast use super::lemma_f19, super::lemma_f26;

/// `t` is a place of `is` a branch may go to under the flags rule: in the
/// code or just past it, and an `op::land` (no `b.cond`, and no vector
/// operation's later word).
pub(crate) open spec fn lab(is: Seq<Insn>, t: int) -> bool {
    0 <= t <= is.len() && lands(is, t)
}

/// The rule over two ranges, one after the other, is the rule over both.
pub(crate) proof fn lemma_in_cat(is: Seq<Insn>, a: int, b: int, c: int)
    requires
        aflags_in(is, a, b),
        aflags_in(is, b, c),
    ensures
        aflags_in(is, a, c),
{
}

// Reading a template.

/// The instruction at `x` of a template `t` at `q`, and the one before it
/// inside `t`.
pub(crate) proof fn lemma_at(is: Seq<Insn>, q: int, t: Seq<Insn>, x: int)
    requires
        at_code(is, q, t),
        q <= x < q + t.len(),
    ensures
        is[x] == t[x - q],
        x > q ==> is[x - 1] == t[x - 1 - q],
{
    assert(is[q + (x - q)] == t[x - q]);
    if x > q {
        assert(is[q + (x - 1 - q)] == t[x - 1 - q]);
    }
}

/// A part `s` of a template `t` at `q`, `i` words in, is in the code.
pub(crate) proof fn lemma_at_sub(is: Seq<Insn>, q: int, t: Seq<Insn>, i: int, s: Seq<Insn>)
    requires
        at_code(is, q, t),
        0 <= i,
        i + s.len() <= t.len(),
        forall|j: int| 0 <= j < s.len() ==> t[i + j] == #[trigger] s[j],
    ensures
        at_code(is, q + i, s),
{
    assert forall|j: int| 0 <= j < s.len() implies #[trigger] is[q + i + j] == s[j] by {
        assert(is[q + (i + j)] == t[i + j]);
    }
}

/// No instruction of `t` branches.
pub(crate) open spec fn plain_code(t: Seq<Insn>) -> bool {
    forall|j: int| 0 <= j < t.len() ==> !(#[trigger] t[j] is B) && !is_cond(t[j])
}

/// Code that does not branch keeps the rule.
pub(crate) proof fn lemma_plain(is: Seq<Insn>, q: int, t: Seq<Insn>)
    requires
        at_code(is, q, t),
        plain_code(t),
    ensures
        aflags_in(is, q, q + t.len()),
{
    assert forall|x: int| q <= x < q + t.len() implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
    }
}


// ---------------------------------------------------------------------
// The linear templates (`sim`, `vsim`, `dispatch`, `fsim`). Every place a
// template's branches go to outside it is a parameter (`fail`, `ret`,
// `head`, its end), asked to be a [`lab`]; each template's first
// instruction is an `op::land`, so a template's own place is a [`lab`]
// when the code after it starts with one.

/// The code is small enough that every branch reaches every place.
pub(crate) open spec fn small(is: Seq<Insn>) -> bool {
    is.len() <= EMIT_MAX
}

/// `^`: to `fail` off the subject's start.
proof fn lemma_start(is: Seq<Insn>, q: int, fail: int)
    requires
        small(is),
        at_code(is, q, start_insns(q, fail)),
        lab(is, fail),
    ensures
        aflags_in(is, q, q + 1),
        lab(is, q),
{
    lemma_at(is, q, start_insns(q, fail), q);
}

/// `$`: to `fail` off the subject's end.
proof fn lemma_end(is: Seq<Insn>, q: int, fail: int)
    requires
        small(is),
        at_code(is, q, end_insns(q, fail)),
        lab(is, fail),
    ensures
        aflags_in(is, q, q + 2),
        lab(is, q),
{
    let t = end_insns(q, fail);
    assert forall|x: int| q <= x < q + 2 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
    }
    lemma_at(is, q, t, q);
}

/// The start of a line, on to `q + 5` where it holds.
proof fn lemma_sline(is: Seq<Insn>, q: int, nl: u8, fail: int)
    requires
        small(is),
        at_code(is, q, sline_insns(q, nl, fail)),
        lab(is, fail),
        lab(is, q + 5),
    ensures
        aflags_in(is, q, q + 5),
        lab(is, q),
{
    let t = sline_insns(q, nl, fail);
    assert forall|x: int| q <= x < q + 5 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
    }
    lemma_at(is, q, t, q);
}

/// The end of a line, on to `q + 5` where it holds.
proof fn lemma_eline(is: Seq<Insn>, q: int, nl: u8, fail: int)
    requires
        small(is),
        at_code(is, q, eline_insns(q, nl, fail)),
        lab(is, fail),
        lab(is, q + 5),
    ensures
        aflags_in(is, q, q + 5),
        lab(is, q),
{
    let t = eline_insns(q, nl, fail);
    assert forall|x: int| q <= x < q + 5 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
    }
    lemma_at(is, q, t, q);
}

/// The word boundary looks: both halves and the compare, to `fail`.
#[verifier::spinoff_prover]
proof fn lemma_word(is: Seq<Insn>, q: int, lk: u8, fail: int)
    requires
        small(is),
        at_code(is, q, word_insns(q, lk, fail)),
        lab(is, fail),
    ensures
        aflags_in(is, q, q + word_insns(q, lk, fail).len()),
        lab(is, q),
{
    let a = wbefore_insns(q);
    let b = wafter_insns(q + 5);
    let c = wcmp_insns(q + 10, lk, fail);
    let t = word_insns(q, lk, fail);
    lemma_at_code_split(is, q, a + b, c);
    lemma_at_code_split(is, q, a, b);
    lemma_at(is, q + 5, b, q + 5);
    lemma_at(is, q + 10, c, q + 10);
    assert forall|x: int| q <= x < q + 5 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, a, x);
    }
    assert forall|x: int| q + 5 <= x < q + 10 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q + 5, b, x);
    }
    assert forall|x: int| q + 10 <= x < q + 10 + c.len() implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q + 10, c, x);
    }
    lemma_at(is, q, a, q);
}

/// The looks `lk` at `q`, to `fail` where they fail, on to their end.
#[verifier::spinoff_prover]
proof fn lemma_looks(is: Seq<Insn>, lk: u8, nl: u8, q: int, fail: int)
    requires
        small(is),
        at_code(is, q, looks_insns(lk, nl, q, fail)),
        lab(is, fail),
        lab(is, q + looks_insns(lk, nl, q, fail).len()),
    ensures
        aflags_in(is, q, q + looks_insns(lk, nl, q, fail).len()),
        lab(is, q),
{
    let s1 = part(lk & 1 != 0, start_insns(q, fail));
    let q1 = q + s1.len();
    let s2 = part(lk & 2 != 0, end_insns(q1, fail));
    let q2 = q1 + s2.len();
    let s3 = part(lk & 4 != 0, sline_insns(q2, nl, fail));
    let q3 = q2 + s3.len();
    let s4 = part(lk & 8 != 0, eline_insns(q3, nl, fail));
    let q4 = q3 + s4.len();
    let s5 = part(lk & 48 != 0, word_insns(q4, lk, fail));
    let t = looks_insns(lk, nl, q, fail);
    assert(t == s1 + s2 + s3 + s4 + s5);
    lemma_at_code_split(is, q, s1 + s2 + s3 + s4, s5);
    lemma_at_code_split(is, q, s1 + s2 + s3, s4);
    lemma_at_code_split(is, q, s1 + s2, s3);
    lemma_at_code_split(is, q, s1, s2);
    if lk & 48 != 0 {
        lemma_word(is, q4, lk, fail);
    }
    if lk & 8 != 0 {
        lemma_eline(is, q3, nl, fail);
    }
    if lk & 4 != 0 {
        lemma_sline(is, q2, nl, fail);
    }
    if lk & 2 != 0 {
        lemma_end(is, q1, fail);
    }
    if lk & 1 != 0 {
        lemma_start(is, q, fail);
    }
}

/// The record template does not branch.
proof fn lemma_rec_plain(saves: u32, n: int, k: int)
    ensures
        plain_code(rec_insns(saves, n, k)),
    decreases n - k,
{
    if !(k >= n || k >= 32) {
        lemma_rec_plain(saves, n, k + 1);
    }
}

/// The save template does not branch, and is stores alone.
proof fn lemma_save_plain(saves: u32, k: int, w: int)
    ensures
        plain_code(save_insns(saves, k, w)),
        forall|j: int| 0 <= j < save_insns(saves, k, w).len() ==> #[trigger] save_insns(saves, k, w)[j] is StrX2,
    decreases w - k,
{
    if !(k >= w || k < 0) {
        lemma_save_plain(saves, k + 1, w);
    }
}

/// An edge's `wins` part, to the return.
proof fn lemma_wins(is: Seq<Insn>, wins: bool, rec: Option<Record>, q: int, ret: int)
    requires
        small(is),
        at_code(is, q, wins_insns(wins, rec, q, ret)),
        lab(is, ret),
    ensures
        aflags_in(is, q, q + wins_insns(wins, rec, q, ret).len()),
        wins_insns(wins, rec, q, ret).len() > 0 ==> land(is[q]),
{
    let t = wins_insns(wins, rec, q, ret);
    if t.len() > 0 {
        lemma_at(is, q, t, q);
        assert(aflag_at(is, q));
    }
}

/// An edge's template: to the return, or its `wins` part, looks and
/// saves, then on to `head`.
proof fn lemma_edge(is: Seq<Insn>, e: Edge, rec: Option<Record>, nl: u8, w: int, q: int, ret: int, head: int)
    requires
        small(is),
        at_code(is, q, edge_insns(e, rec, nl, w, q, ret, head)),
        lab(is, ret),
        lab(is, head),
    ensures
        aflags_in(is, q, q + edge_insns(e, rec, nl, w, q, ret, head).len()),
        lab(is, q),
{
    let t = edge_insns(e, rec, nl, w, q, ret, head);
    match e {
        Edge::Stop => {
            lemma_at(is, q, t, q);
            assert(aflag_at(is, q));
        },
        Edge::Go { looks, saves, wins, .. } => {
            if wins && rec is Some && rec->0.looks == 0 {
                lemma_wins(is, wins, rec, q, ret);
            } else {
                lemma_edge_go(is, looks, saves, wins, rec, nl, w, q, ret, head);
            }
        },
    }
}

/// A `Go` edge that does not stop at once: its `wins` part, looks and
/// saves, then on to `head`.
#[verifier::spinoff_prover]
proof fn lemma_edge_go(is: Seq<Insn>, looks: u8, saves: u32, wins: bool, rec: Option<Record>, nl: u8, w: int, q: int, ret: int, head: int)
    requires
        small(is),
        !(wins && rec is Some && rec->0.looks == 0),
        at_code(is, q, edge_go(looks, saves, wins, rec, nl, w, q, ret, head)),
        lab(is, ret),
        lab(is, head),
    ensures
        aflags_in(is, q, q + edge_go(looks, saves, wins, rec, nl, w, q, ret, head).len()),
        lab(is, q),
{
    let wi = wins_insns(wins, rec, q, ret);
    let q1 = q + wi.len();
    let l = part(looks != 0, looks_insns(looks, nl, q1, ret));
    let q2 = q1 + l.len();
    let s = save_insns(saves, 0, w);
    let q3 = q2 + s.len();
    let tl = seq![Insn::AddX2, Insn::B { imm: rel26(q3 + 1, head) }];
    let t = edge_go(looks, saves, wins, rec, nl, w, q, ret, head);
    assert(t == wi + l + s + tl);
    lemma_at_code_split(is, q, wi + l + s, tl);
    lemma_at_code_split(is, q, wi + l, s);
    lemma_at_code_split(is, q, wi, l);
    assert forall|x: int| q3 <= x < q3 + 2 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q3, tl, x);
    }
    lemma_save_plain(saves, 0, w);
    lemma_plain(is, q2, s);
    if s.len() > 0 {
        lemma_at(is, q2, s, q2);
    } else {
        lemma_at(is, q3, tl, q3);
    }
    if looks != 0 {
        lemma_looks(is, looks, nl, q1, ret);
    }
    lemma_wins(is, wins, rec, q, ret);
}

/// [`edge_insns`] of a `Go` edge that does not stop at once.
spec fn edge_go(looks: u8, saves: u32, wins: bool, rec: Option<Record>, nl: u8, w: int, q: int, ret: int, head: int) -> Seq<Insn> {
    let wi = wins_insns(wins, rec, q, ret);
    let q1 = q + wi.len();
    let l = part(looks != 0, looks_insns(looks, nl, q1, ret));
    let q2 = q1 + l.len();
    let s = save_insns(saves, 0, w);
    let q3 = q2 + s.len();
    wi + l + s + seq![Insn::AddX2, Insn::B { imm: rel26(q3 + 1, head) }]
}

/// A block's head, to `end` at the subject's end.
proof fn lemma_head(is: Seq<Insn>, h: int, end: int)
    requires
        small(is),
        at_code(is, h, head_insns(h, end)),
        lab(is, end),
    ensures
        aflags_in(is, h, h + 4),
        lab(is, h),
{
    let t = head_insns(h, end);
    assert forall|x: int| h <= x < h + 4 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, h, t, x);
    }
    lemma_at(is, h, t, h);
}

/// The run's loop back, to `h`.
proof fn lemma_next(is: Seq<Insn>, q: int, h: int)
    requires
        small(is),
        at_code(is, q, next_insns(q, h)),
        lab(is, h),
    ensures
        aflags_in(is, q, q + 2),
        lab(is, q),
{
    let t = next_insns(q, h);
    assert forall|x: int| q <= x < q + 2 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
    }
    lemma_at(is, q, t, q);
}

/// A step's record code, on to its end.
#[verifier::spinoff_prover]
proof fn lemma_recpart(is: Seq<Insn>, rec: Option<Record>, n: int, nl: u8, q: int)
    requires
        small(is),
        at_code(is, q, recpart_insns(rec, n, nl, q)),
        lab(is, q + recpart_insns(rec, n, nl, q).len()),
    ensures
        aflags_in(is, q, q + recpart_insns(rec, n, nl, q).len()),
        lab(is, q),
{
    match rec {
        None => {},
        Some(r) => {
            if r.looks == 0 {
                let ri = rec_insns(r.saves, n, 0);
                lemma_rec_plain(r.saves, n, 0);
                lemma_plain(is, q, ri);
                assert(ri.len() > 0 ==> aflag_at(is, q));
                if ri.len() > 0 {
                    lemma_at(is, q, ri, q);
                }
            } else {
                lemma_recpart_looks(is, r, n, nl, q);
            }
        },
    }
}

/// [`lemma_recpart`] for a record with looks: the flag set, the looks to
/// the record's end, the record and the flag cleared.
#[verifier::spinoff_prover]
proof fn lemma_recpart_looks(is: Seq<Insn>, r: Record, n: int, nl: u8, q: int)
    requires
        small(is),
        r.looks != 0,
        at_code(is, q, recpart_insns(Some(r), n, nl, q)),
        lab(is, q + recpart_insns(Some(r), n, nl, q).len()),
    ensures
        aflags_in(is, q, q + recpart_insns(Some(r), n, nl, q).len()),
        lab(is, q),
{
    let t = recpart_insns(Some(r), n, nl, q);
    let ri = rec_insns(r.saves, n, 0);
    lemma_rec_plain(r.saves, n, 0);
    let skip = q + 1 + looks_insns(r.looks, nl, q + 1, 0).len() + ri.len() + 1;
    let lk = looks_insns(r.looks, nl, q + 1, skip);
    let a = seq![Insn::Movz { t: 8, imm: 0 }];
    let b = seq![Insn::Movz { t: 8, imm: 1 }];
    assert(t == a + lk + ri + b);
    super::lemma_looks_len_any(r.looks, nl, q + 1, skip);
    super::lemma_looks_len_any(r.looks, nl, q + 1, 0);
    lemma_at_code_split(is, q, a + lk + ri, b);
    lemma_at_code_split(is, q, a + lk, ri);
    lemma_at_code_split(is, q, a, lk);
    lemma_plain(is, q + 1 + lk.len(), ri);
    lemma_plain(is, q + 1 + lk.len() + ri.len(), b);
    lemma_plain(is, q, a);
    lemma_at(is, q, a, q);
    lemma_rec_lab(is, q + 1 + lk.len(), r.saves, n);
    assert(skip == q + t.len());
    lemma_looks(is, r.looks, nl, q + 1, skip);
}

/// The record template's place is a [`lab`]: it starts with a store or a
/// move.
#[verifier::spinoff_prover]
proof fn lemma_rec_lab(is: Seq<Insn>, x: int, saves: u32, n: int)
    requires
        0 <= x,
        x + rec_insns(saves, n, 0).len() <= is.len(),
        at_code(is, x, rec_insns(saves, n, 0)),
    ensures
        lab(is, x),
{
    let ri = rec_insns(saves, n, 0);
    assert(ri.len() > 0);
    lemma_at(is, x, ri, x);
    assert(ri[0] is MovX6X2 || ri[0] is StrX2 || ri[0] is LdrSlot);
}

/// A block's end code, to the return.
#[verifier::spinoff_prover]
proof fn lemma_endpart(is: Seq<Insn>, rec: Option<Record>, n: int, nl: u8, q: int, ret: int)
    requires
        small(is),
        at_code(is, q, endpart_insns(rec, n, nl, q, ret)),
        lab(is, ret),
    ensures
        aflags_in(is, q, q + endpart_insns(rec, n, nl, q, ret).len()),
        lab(is, q),
{
    let t = endpart_insns(rec, n, nl, q, ret);
    match rec {
        None => {
            lemma_at(is, q, t, q);
            assert(aflag_at(is, q));
        },
        Some(r) => {
            let lk = looks_insns(r.looks, nl, q, ret);
            let ri = rec_insns(r.saves, n, 0);
            let b = seq![Insn::B { imm: rel26(q + lk.len() + ri.len(), ret) }];
            assert(t == lk + ri + b);
            lemma_at_code_split(is, q, lk + ri, b);
            lemma_at_code_split(is, q, lk, ri);
            lemma_rec_plain(r.saves, n, 0);
            lemma_plain(is, q + lk.len(), ri);
            let e = q + lk.len() + ri.len();
            lemma_at(is, e, b, e);
            assert(aflag_at(is, e));
            if ri.len() > 0 {
                lemma_at(is, q + lk.len(), ri, q + lk.len());
            }
            lemma_looks(is, r.looks, nl, q, ret);
        },
    }
}

/// The vector scan's constants do not branch.
proof fn lemma_pre(is: Seq<Insn>, sh: VShape, q: int)
    requires
        at_code(is, q, pre_insns(sh)),
    ensures
        aflags_in(is, q, q + pre_insns(sh).len()),
        pre_insns(sh).len() > 0 ==> lab(is, q),
{
    lemma_plain(is, q, pre_insns(sh));
    if pre_insns(sh).len() > 0 {
        lemma_at(is, q, pre_insns(sh), q);
    }
}

/// The ranges' code does not branch.
proof fn lemma_mask_plain(sh: VShape, n: int)
    ensures
        plain_code(mask_insns(sh, n)),
    decreases n,
{
    if n > 0 {
        lemma_mask_plain(sh, n - 1);
    }
}

/// The vector scan's loop at `top`, to the unit-at-a-time loop at `h`
/// with fewer than 16 units left, and falling into it at the end.
#[verifier::spinoff_prover]
proof fn lemma_loop(is: Seq<Insn>, sh: VShape, top: int, h: int)
    requires
        small(is),
        shape_wf(sh),
        at_code(is, top, loop_insns(sh, top, h)),
        lab(is, h),
    ensures
        aflags_in(is, top, top + 11 + 3 * sh.nr),
        lab(is, top),
{
    super::super::vsim::lemma_loop_parts(is, sh, top, h);
    lemma_mask_len(sh, sh.nr);
    let a = head4(top, h);
    let m = mask_insns(sh, sh.nr);
    let t = tail_insns(sh, top);
    let q = top + 3 + 3 * sh.nr;
    assert forall|x: int| top <= x < top + 4 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, top, a, x);
    }
    lemma_mask_plain(sh, sh.nr);
    lemma_plain(is, top + 4, m);
    lemma_at(is, q, t, q + 5);
    lemma_at(is, top, a, top);
    assert forall|x: int| q <= x < q + 8 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, t, x);
    }
}

/// The tree over runs `lo..hi` at `q`, to the places `pos` names.
proof fn lemma_tree(is: Seq<Insn>, q: int, l: Seq<(u8, usize)>, pos: Seq<usize>, lo: int, hi: int)
    requires
        small(is),
        0 <= lo < hi <= l.len(),
        tree_at(is, q, l, pos, lo, hi),
        forall|j: int| 0 <= j < l.len() ==> 0 <= (#[trigger] l[j]).1 < pos.len() && lab(is, pos[l[j].1 as int] as int),
    ensures
        aflags_in(is, q, q + tsize(hi - lo)),
        lab(is, q),
    decreases hi - lo,
{
    if hi - lo <= 1 {
        assert(aflag_at(is, q));
        assert(tsize(hi - lo) == 1);
    } else {
        let mid = lo + (hi - lo) / 2;
        let right = q + 2 + tsize(mid - lo);
        lemma_tree(is, q + 2, l, pos, lo, mid);
        lemma_tree(is, right, l, pos, mid, hi);
        assert(aflag_at(is, q));
        assert(aflag_at(is, q + 1));
        assert(tsize(hi - lo) == 2 + tsize(mid - lo) + tsize(hi - mid));
    }
}

/// A dispatch at `q`, to the places `pos` names.
proof fn lemma_disp(is: Seq<Insn>, q: int, d: Disp, pos: Seq<usize>, n: int)
    requires
        small(is),
        disp_at(is, q, d, pos),
        disp_wf(d, n, pos.len() as int),
        forall|j: int| 0 <= j < pos.len() ==> lab(is, #[trigger] pos[j] as int),
    ensures
        aflags_in(is, q, q + dsize(d)),
        lab(is, q),
{
    let l = d.list@;
    if d.eq {
        assert forall|x: int| q <= x < q + 2 * l.len() + 1 implies #[trigger] aflag_at(is, x) by {
            let j = (x - q) / 2;
            if x < q + 2 * l.len() {
                assert(is[q + 2 * j] == (Insn::CmpImm { n: 9, imm: l[j].0 as u32 }));
            }
        }
        if l.len() > 0 {
            assert(is[q + 2 * 0] == (Insn::CmpImm { n: 9, imm: l[0].0 as u32 }));
        }
    } else {
        lemma_tree(is, q, l, pos, 0, l.len() as int);
    }
}


// ---------------------------------------------------------------------
// A block's code (`super::block_facts`) and the program's.

/// A gated block's gate, run dispatch, advance, constants and vector
/// loop, up to its scalar loop at `h`.
#[verifier::spinoff_prover]
proof fn lemma_gate(is: Seq<Insn>, run: Disp, sh: VShape, h0: int, g: int, h: int, end: int, step: int, cc: int)
    requires
        small(is),
        shape_wf(sh),
        disp_wf(run, cc, 2),
        g == h0 + 4 + dsize(run),
        h == g + 1 + 5 * sh.nr + 11,
        0 <= h0,
        super::gate_facts(is, run, sh, h0, g, h, end, step),
        lab(is, h),
        lab(is, end),
        lab(is, step),
    ensures
        aflags_in(is, h0, h),
        lab(is, h0),
{
    lemma_head(is, h0, end);
    let pos = seq![g as usize, step as usize];
    assert(aflag_at(is, g));
    lemma_disp(is, h0 + 4, run, pos, cc);
    lemma_pre(is, sh, g + 1);
    lemma_loop(is, sh, g + 1 + 2 * sh.nr, h);
}

/// A block's scalar loop: its head and, with a run, its dispatch and loop
/// back, up to `step`.
#[verifier::spinoff_prover]
proof fn lemma_scalar(is: Seq<Insn>, run: Disp, runs: bool, h: int, next: int, step: int, end: int, cc: int)
    requires
        small(is),
        0 <= h,
        runs ==> disp_wf(run, cc, 2) && next == h + 4 + dsize(run) && step == next + 2,
        !runs ==> step == h + 4,
        super::scalar_facts(is, run, runs, h, next, step, end),
        lab(is, end),
        lab(is, step),
    ensures
        aflags_in(is, h, step),
        lab(is, h),
{
    lemma_head(is, h, end);
    if runs {
        lemma_next(is, next, h);
        lemma_disp(is, h + 4, run, seq![next as usize, step as usize], cc);
    }
}

/// A block's code up to its step's dispatch at `h0 + pl.a`.
#[verifier::spinoff_prover]
proof fn lemma_front(is: Seq<Insn>, p: Program, blk: Block, pl: Plan, h0: int, cc: int)
    requires
        small(is),
        !pl.stop,
        0 <= h0,
        h0 + pl.len <= is.len(),
        super::plan_vec_ok(p, blk, pl),
        super::plan_disp_ok(blk, cc, pl),
        super::plan_lay_ok(blk, p.slots as int, p.newline, p.width_spec() as int, pl),
        super::front_facts(is, blk, p.slots as int, p.newline, pl, h0),
        lab(is, h0 + pl.a),
        lab(is, h0 + pl.end),
    ensures
        aflags_in(is, h0, h0 + pl.a),
        lab(is, h0),
{
    let n = p.slots as int;
    let nl = p.newline;
    let wd = p.width_spec() as int;
    super::lemma_lay(blk, n, nl, wd, pl);
    super::lemma_disps(blk, cc, pl);
    super::lemma_vec(p, blk, pl);
    super::lemma_order(blk, n, nl, wd, pl, cc);
    super::lemma_recpart_len_any(blk.record, n, nl, h0 + pl.at);
    let nr = pl.lo@.len() as int;
    let runs = blk.run@.len() > 0;
    let h = h0 + pl.h;
    let step = h0 + pl.at;
    let end = h0 + pl.end;
    lemma_recpart(is, blk.record, n, nl, step);
    lemma_scalar(is, pl.run, runs, h, h0 + pl.next, step, end, cc);
    if nr > 0 {
        assert(super::plan_shape(pl).nr == nr);
        lemma_gate(is, pl.run, super::plan_shape(pl), h0, h0 + pl.g, h, end, step, cc);
    }
}

/// A block's arms' edges from arm `j` on, up to the end code at `end`.
proof fn lemma_arms(is: Seq<Insn>, blk: Block, nl: u8, wd: int, ep: Seq<usize>, heads: Seq<int>, j: int, end: int, ret: int)
    requires
        small(is),
        0 <= j < blk.arms@.len(),
        ep.len() == blk.arms@.len() + 1,
        forall|k: int| 0 <= k < blk.arms@.len() - 1 ==> #[trigger] ep[k + 1] == ep[k] + edge_insns(blk.arms@[k].1, blk.record, nl, wd, 0, 0, 0).len(),
        end == ep[blk.arms@.len() - 1] + edge_insns(blk.arms@[blk.arms@.len() - 1].1, blk.record, nl, wd, 0, 0, 0).len(),
        super::arms_at(is, blk, nl, wd, ep, heads, blk.arms@.len() as int, ret),
        lab(is, ret),
        forall|k: int| 0 <= k < blk.arms@.len() ==> lab(is, #[trigger] head_of(blk.arms@[k].1, heads, ret)),
    ensures
        aflags_in(is, ep[j] as int, end),
        forall|k: int| j <= k < blk.arms@.len() ==> lab(is, #[trigger] ep[k] as int),
    decreases blk.arms@.len() - j,
{
    let na = blk.arms@.len() as int;
    let e = blk.arms@[j].1;
    let q = ep[j] as int;
    let hd = head_of(e, heads, ret);
    assert(super::edge_at(is, e, blk.record, nl, wd, q, heads, ret));
    super::lemma_edge_len_any(e, blk.record, nl, wd, q, ret, hd);
    lemma_edge(is, e, blk.record, nl, wd, q, ret, hd);
    if j + 1 < na {
        lemma_arms(is, blk, nl, wd, ep, heads, j + 1, end, ret);
    }
}

/// A block's code from its step's dispatch: the dispatch, the edges and
/// the end code.
#[verifier::spinoff_prover]
proof fn lemma_back(is: Seq<Insn>, p: Program, blk: Block, pl: Plan, h0: int, cc: int, heads: Seq<int>, ret: int)
    requires
        small(is),
        !pl.stop,
        0 <= h0,
        h0 + pl.len <= is.len(),
        super::plan_disp_ok(blk, cc, pl),
        super::plan_lay_ok(blk, p.slots as int, p.newline, p.width_spec() as int, pl),
        super::back_facts(is, blk, p.slots as int, p.newline, p.width_spec() as int, pl, h0, heads, ret),
        lab(is, ret),
        lab(is, head_of(blk.default, heads, ret)),
        forall|k: int| 0 <= k < blk.arms@.len() ==> lab(is, #[trigger] head_of(blk.arms@[k].1, heads, ret)),
    ensures
        aflags_in(is, h0 + pl.a, h0 + pl.len),
        lab(is, h0 + pl.a),
        lab(is, h0 + pl.end),
{
    let n = p.slots as int;
    let nl = p.newline;
    let wd = p.width_spec() as int;
    let na = blk.arms@.len() as int;
    super::lemma_lay(blk, n, nl, wd, pl);
    super::lemma_lay_arms(blk, n, nl, wd, pl, h0);
    super::lemma_disps(blk, cc, pl);
    let ep = super::eabs(pl, h0);
    let def = ep[na] as int;
    let end = h0 + pl.end;
    let hdd = head_of(blk.default, heads, ret);
    super::lemma_endpart_len_any(blk.end, n, nl, end, ret);
    lemma_endpart(is, blk.end, n, nl, end, ret);
    super::lemma_edge_len_any(blk.default, blk.record, nl, wd, def, ret, hdd);
    lemma_edge(is, blk.default, blk.record, nl, wd, def, ret, hdd);
    if na > 0 {
        lemma_arms(is, blk, nl, wd, ep, heads, 0, end, ret);
    }
    assert forall|j: int| 0 <= j < ep.len() implies lab(is, #[trigger] ep[j] as int) by {}
    lemma_disp(is, h0 + pl.a, pl.step, ep, cc);
}

/// A live block's first instruction is an `op::land`: a stopping block's
/// `b`, else a head's `cmp`.
proof fn lemma_block_first(is: Seq<Insn>, p: Program, b: int, heads: Seq<int>, pl: Plan, h0: int, cc: int, ret: int)
    requires
        0 <= b < p.blocks@.len(),
        super::plan_ok(p, b, cc, pl),
        cert::block_o(is, p, b, heads, pl, h0, ret),
    ensures
        0 <= h0 < is.len(),
        land(is[h0]),
{
    reveal(cert::block_o);
    let blk = p.blocks@[b];
    if pl.stop {
        assert(is[h0 + 0] == seq![Insn::B { imm: rel26(h0, ret) }][0]);
    } else {
        super::lemma_lay(blk, p.slots as int, p.newline, p.width_spec() as int, pl);
        super::lemma_vec(p, blk, pl);
        if pl.lo@.len() > 0 {
            assert(is[h0 + 0] == head_insns(h0, h0 + pl.end)[0]);
        } else {
            assert(is[h0 + pl.h + 0] == head_insns(h0 + pl.h, h0 + pl.end)[0]);
        }
    }
}

/// A live block's code keeps the rule.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_block(is: Seq<Insn>, p: Program, b: int, heads: Seq<int>, pl: Plan, h0: int, cc: int, ret: int)
    requires
        small(is),
        0 <= b < p.blocks@.len(),
        super::plan_ok(p, b, cc, pl),
        cert::block_o(is, p, b, heads, pl, h0, ret),
        0 <= h0,
        h0 + pl.len <= is.len(),
        lab(is, ret),
        lab(is, head_of(p.blocks@[b].default, heads, ret)),
        forall|k: int| 0 <= k < p.blocks@[b].arms@.len() ==> lab(is, #[trigger] head_of(p.blocks@[b].arms@[k].1, heads, ret)),
    ensures
        aflags_in(is, h0, h0 + pl.len),
{
    reveal(cert::block_o);
    let blk = p.blocks@[b];
    if pl.stop {
        assert(is[h0 + 0] == seq![Insn::B { imm: rel26(h0, ret) }][0]);
        assert(aflag_at(is, h0));
    } else {
        lemma_back(is, p, blk, pl, h0, cc, heads, ret);
        lemma_front(is, p, blk, pl, h0, cc);
    }
}

/// An edge of a live block goes to the return or a live block's head,
/// each a [`lab`].
proof fn lemma_edge_lab(is: Seq<Insn>, p: Program, lv: Seq<bool>, heads: Seq<u32>, b: int, e: Edge, ret: int)
    requires
        p.wf(),
        lv.len() == p.blocks@.len(),
        super::closed(p, lv),
        0 <= b < p.blocks@.len(),
        lv[b],
        e == p.blocks@[b].default || exists|j: int| 0 <= j < p.blocks@[b].arms@.len() && p.blocks@[b].arms@[j].1 == e,
        heads.len() == p.blocks@.len(),
        lab(is, ret),
        forall|t: int| 0 <= t < p.blocks@.len() && #[trigger] lv[t] ==> lab(is, heads[t] as int),
    ensures
        lab(is, head_of(e, hs(heads), ret)),
{
    let nb = p.blocks@.len() as int;
    if let Edge::Go { to, .. } = e {
        let blk = p.blocks@[b];
        assert(super::super::block_wf(blk, nb));
        if e != blk.default {
            let j = choose|j: int| 0 <= j < blk.arms@.len() && blk.arms@[j].1 == e;
            assert(super::super::edge_wf(blk.arms@[j].1, nb));
            assert(super::edge_to(blk.arms@[j].1) == Some(to as int));
        }
        assert(lv[to as int]);
        assert(hs(heads)[to as int] == heads[to as int] as int);
    }
}

/// The blocks through `i` keep the rule.
proof fn lemma_blocks(is: Seq<Insn>, p: Program, cc: int, lv: Seq<bool>, plans: Seq<Plan>, heads: Seq<u32>, starts: Seq<usize>, i: int, ret: int)
    requires
        small(is),
        p.wf(),
        lv.len() == p.blocks@.len(),
        super::closed(p, lv),
        super::laid(p, cc, lv, plans, heads, starts, p.blocks@.len() as int),
        starts[p.blocks@.len() as int] <= is.len(),
        forall|k: int| 0 <= k < p.blocks@.len() && #[trigger] lv[k] ==> cert::block_o(is, p, k, hs(heads), plans[k], starts[k] as int, ret),
        lab(is, ret),
        forall|t: int| 0 <= t < p.blocks@.len() && #[trigger] lv[t] ==> lab(is, heads[t] as int),
        0 <= i <= p.blocks@.len(),
    ensures
        aflags_in(is, starts[0] as int, starts[i] as int),
    decreases i,
{
    let nb = p.blocks@.len() as int;
    if i > 0 {
        let b = i - 1;
        lemma_blocks(is, p, cc, lv, plans, heads, starts, b, ret);
        if lv[b] {
            let blk = p.blocks@[b];
            super::lemma_starts(p, cc, lv, plans, heads, starts, nb, i, nb);
            lemma_edge_lab(is, p, lv, heads, b, blk.default, ret);
            assert forall|k: int| 0 <= k < blk.arms@.len() implies lab(is, #[trigger] head_of(blk.arms@[k].1, hs(heads), ret)) by {
                lemma_edge_lab(is, p, lv, heads, b, blk.arms@[k].1, ret);
            }
            lemma_block(is, p, b, hs(heads), plans[b], starts[b] as int, cc, ret);
        }
    }
}

/// The heads of the live blocks are each a [`lab`].
proof fn lemma_heads_lab(is: Seq<Insn>, p: Program, cc: int, lv: Seq<bool>, plans: Seq<Plan>, heads: Seq<u32>, starts: Seq<usize>, ret: int)
    requires
        super::laid(p, cc, lv, plans, heads, starts, p.blocks@.len() as int),
        lv.len() == p.blocks@.len(),
        starts[p.blocks@.len() as int] <= is.len(),
        forall|k: int| 0 <= k < p.blocks@.len() && #[trigger] lv[k] ==> cert::block_o(is, p, k, hs(heads), plans[k], starts[k] as int, ret),
    ensures
        forall|t: int| 0 <= t < p.blocks@.len() && #[trigger] lv[t] ==> lab(is, heads[t] as int),
{
    let nb = p.blocks@.len() as int;
    assert forall|t: int| 0 <= t < nb && #[trigger] lv[t] implies lab(is, heads[t] as int) by {
        super::lemma_starts(p, cc, lv, plans, heads, starts, nb, t + 1, nb);
        lemma_block_first(is, p, t, hs(heads), plans[t], starts[t] as int, cc, ret);
    }
}

/// The flags rule of the anchored code (rule 5): what [`super::emit`]
/// builds, its entry and return code then each live block's, keeps it at
/// every instruction.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_prog_flags(is: Seq<Insn>, p: Program, cc: int, lv: Seq<bool>, plans: Seq<Plan>, heads: Seq<u32>, starts: Seq<usize>)
    requires
        p.wf(),
        lv.len() == p.blocks@.len(),
        super::closed(p, lv),
        lv[p.start as int],
        super::laid(p, cc, lv, plans, heads, starts, p.blocks@.len() as int),
        starts[0] == 4,
        starts[p.blocks@.len() as int] <= EMIT_MAX,
        is.len() == starts[p.blocks@.len() as int],
        at_code(is, 0, seq![Insn::Bti, Insn::B { imm: rel26(1, heads[p.start as int] as int) }, Insn::MovX0X6, Insn::Ret]),
        forall|k: int| 0 <= k < p.blocks@.len() && #[trigger] lv[k] ==> cert::block_o(is, p, k, hs(heads), plans[k], starts[k] as int, 2),
    ensures
        aflags_ok(is),
{
    let nb = p.blocks@.len() as int;
    let t = seq![Insn::Bti, Insn::B { imm: rel26(1, heads[p.start as int] as int) }, Insn::MovX0X6, Insn::Ret];
    lemma_at(is, 0, t, 2);
    super::lemma_starts(p, cc, lv, plans, heads, starts, nb, 0, nb);
    lemma_heads_lab(is, p, cc, lv, plans, heads, starts, 2);
    assert(lab(is, heads[p.start as int] as int));
    assert forall|x: int| 0 <= x < 4 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, 0, t, x);
    }
    lemma_blocks(is, p, cc, lv, plans, heads, starts, nb, 2);
    reveal(aflags_ok);
}


// ---------------------------------------------------------------------
// A find program's code (`find`): the driver, the blocks with the try's
// end as their return, the try's end and the returns.

/// The path resets do not branch.
proof fn lemma_reset_plain(resets: u32, k: int)
    ensures
        plain_code(reset_insns(resets, k)),
    decreases 32 - k,
{
    if !(k >= 32 || k < 0) {
        lemma_reset_plain(resets, k + 1);
    }
}

/// The try's end at `r`, to the returns at `hit` and the scan at 2.
#[verifier::spinoff_prover]
proof fn lemma_tryend(is: Seq<Insn>, resets: u32, r: int)
    requires
        small(is),
        at_code(is, r, tryend_insns(resets, r)),
        at_code(is, r + tryend_insns(resets, r).len(), exits_insns()),
        lab(is, 2),
    ensures
        aflags_in(is, r, r + tryend_insns(resets, r).len() + 10),
        lab(is, r),
{
    let l = reset_insns(resets, 0).len() as int;
    let q = r + 2 + l;
    let hit = q + 7;
    let a = seq![Insn::CmnX6, Insn::BCond { cond: Cond::Ne, imm: rel19(r + 1, hit) }];
    let rs = reset_insns(resets, 0);
    let b = seq![
        Insn::SubW13,
        Insn::MovX2X12,
        Insn::CmpX2X1,
        Insn::BCond { cond: Cond::Hs, imm: rel19(q + 3, hit + 3) },
        Insn::AddX2,
        Insn::CbW { r: 13, nz: false, imm: rel19(q + 5, hit + 6) },
        Insn::B { imm: rel26(q + 6, 2) },
    ];
    let t = tryend_insns(resets, r);
    assert(t == a + rs + b);
    lemma_at_code_split(is, r, a + rs, b);
    lemma_at_code_split(is, r, a, rs);
    let ex = exits_insns();
    lemma_plain(is, hit, ex);
    lemma_at(is, hit, ex, hit);
    lemma_at(is, hit, ex, hit + 3);
    lemma_at(is, hit, ex, hit + 6);
    lemma_reset_plain(resets, 0);
    lemma_plain(is, r + 2, rs);
    assert forall|x: int| r <= x < r + 2 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, r, a, x);
    }
    assert forall|x: int| q <= x < q + 7 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, q, b, x);
    }
    lemma_at(is, r, a, r);
}

/// The driver's try at `tried` and its end at `end`: each to the start
/// block's head `hst`, or the end to the no-match return at `hit + 3`.
proof fn lemma_drv_ends(is: Seq<Insn>, at_end: bool, tried: int, end: int, hst: int, hit: int)
    requires
        small(is),
        at_code(is, tried, try_insns(tried, hst)),
        at_end ==> at_code(is, end, try_insns(end, hst)),
        !at_end ==> at_code(is, end, seq![Insn::B { imm: rel26(end, hit + 3) }]),
        lab(is, hst),
        lab(is, hit + 3),
    ensures
        aflags_in(is, tried, tried + 2),
        aflags_in(is, end, end + if at_end { 2int } else { 1 }),
        lab(is, tried),
        lab(is, end),
{
    let t = try_insns(tried, hst);
    lemma_at(is, tried, t, tried);
    assert forall|x: int| tried <= x < tried + 2 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, tried, t, x);
    }
    let et = if at_end {
        try_insns(end, hst)
    } else {
        seq![Insn::B { imm: rel26(end, hit + 3) }]
    };
    lemma_at(is, end, et, end);
    assert forall|x: int| end <= x < end + et.len() implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, end, et, x);
    }
}

/// The start-of-line gate's skip at `skip`: to `end` at the subject's
/// end, else back to the scan at 2.
proof fn lemma_drv_skip(is: Seq<Insn>, skip: int, nl: u8, end: int)
    requires
        small(is),
        at_code(is, skip, skip_insns(skip, nl, end)),
        lab(is, end),
        lab(is, 2),
    ensures
        aflags_in(is, skip, skip + 7),
        lab(is, skip),
{
    let k = skip_insns(skip, nl, end);
    lemma_at(is, skip, k, skip);
    assert forall|x: int| skip <= x < skip + 7 implies #[trigger] aflag_at(is, x) by {
        lemma_at(is, skip, k, x);
    }
}

/// The driver's scan, gate, try, skip and end, up to the blocks.
#[verifier::spinoff_prover]
proof fn lemma_driver(
    is: Seq<Insn>,
    p: Program,
    f: Find,
    sh: VShape,
    run: Disp,
    cc: int,
    h: int,
    next: int,
    step: int,
    tried: int,
    skip: int,
    end: int,
    hst: int,
    hit: int,
)
    requires
        small(is),
        sh.nr > 0 ==> shape_wf(sh),
        f.scan.run@.len() > 0 ==> disp_wf(run, cc, 2),
        h == if sh.nr > 0 { 2 + 5 * sh.nr + 11 } else { 2 },
        next == h + 4 + (if f.scan.run@.len() > 0 { dsize(run) } else { 0 }),
        step == if f.scan.run@.len() > 0 { next + 2 } else { h + 4 },
        tried == if f.line { step + 5 } else { step },
        skip == tried + 2,
        end == if f.line { skip + 7 } else { skip },
        super::find::driver_at(is, p, f, sh, run, h, next, step, tried, skip, end, hst, hit),
        end + 2 <= is.len(),
        lab(is, hst),
        lab(is, hit + 3),
    ensures
        aflags_in(is, 0, end + if f.at_end { 2int } else { 1 }),
        lab(is, 2),
{
    let runs = f.scan.run@.len() > 0;
    lemma_drv_ends(is, f.at_end, tried, end, hst, hit);
    if f.line {
        lemma_at(is, skip, skip_insns(skip, p.newline, end), skip);
        lemma_sline(is, step, p.newline, skip);
    }
    lemma_scalar(is, run, runs, h, next, step, end, cc);
    if sh.nr > 0 {
        lemma_loop(is, sh, 2 + 2 * sh.nr, h);
        lemma_pre(is, sh, 2);
    }
    if f.line {
        lemma_drv_skip(is, skip, p.newline, end);
    }
    assert(aflag_at(is, 0) && aflag_at(is, 1));
}

/// The flags rule of a find program's code (rule 5).
#[verifier::spinoff_prover]
pub(super) proof fn lemma_find_flags(
    is: Seq<Insn>,
    p: Program,
    f: Find,
    cc: int,
    lv: Seq<bool>,
    plans: Seq<Plan>,
    heads: Seq<u32>,
    starts: Seq<usize>,
    lo: Seq<u8>,
    w: Seq<u8>,
    exit: bool,
    run: Disp,
    h: int,
    next: int,
    step: int,
    tried: int,
    skip: int,
    end: int,
    hst: int,
    hit: int,
    ret: int,
)
    requires
        p.wf(),
        lv.len() == p.blocks@.len(),
        super::closed(p, lv),
        lv[p.start as int],
        super::laid(p, cc, lv, plans, heads, starts, p.blocks@.len() as int),
        starts[0] == if f.at_end { end + 2 } else { end + 1 },
        starts[p.blocks@.len() as int] == ret,
        super::run_plan(p, f.scan, cc, lo, w, exit, run),
        h == if lo.len() > 0 { 2 + 5 * lo.len() + 11 } else { 2 },
        next == h + 4 + (if f.scan.run@.len() > 0 { dsize(run) } else { 0 }),
        step == if f.scan.run@.len() > 0 { next + 2 } else { h + 4 },
        tried == if f.line { step + 5 } else { step },
        skip == tried + 2,
        end == if f.line { skip + 7 } else { skip },
        super::find::driver_at(is, p, f, vshape(lo, w, exit), run, h, next, step, tried, skip, end, hst, hit),
        hst == heads[p.start as int] as int,
        at_code(is, ret, tryend_insns(f.resets, ret)),
        hit == ret + tryend_insns(f.resets, ret).len(),
        at_code(is, hit, exits_insns()),
        is.len() == hit + 10 <= EMIT_MAX,
        forall|k: int| 0 <= k < p.blocks@.len() && #[trigger] lv[k] ==> super::block_facts(is, p, k, hs(heads), plans[k], starts[k] as int, ret),
    ensures
        aflags_ok(is),
{
    reveal(super::run_plan);
    let nb = p.blocks@.len() as int;
    assert forall|k: int| 0 <= k < nb && #[trigger] lv[k] implies cert::block_o(is, p, k, hs(heads), plans[k], starts[k] as int, ret) by {
        cert::lemma_block_o(is, p, k, hs(heads), plans[k], starts[k] as int, ret);
    }
    super::lemma_starts(p, cc, lv, plans, heads, starts, nb, 0, nb);
    lemma_heads_lab(is, p, cc, lv, plans, heads, starts, ret);
    let ex = exits_insns();
    lemma_at(is, hit, ex, hit + 3);
    lemma_driver(is, p, f, vshape(lo, w, exit), run, cc, h, next, step, tried, skip, end, hst, hit);
    lemma_tryend(is, f.resets, ret);
    lemma_blocks(is, p, cc, lv, plans, heads, starts, nb, ret);
    reveal(aflags_ok);
}

} // verus!
