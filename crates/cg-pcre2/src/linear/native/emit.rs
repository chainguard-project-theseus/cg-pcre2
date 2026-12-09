//! The aarch64 encoder, as operations, proved (JS1, JS2, JS3 and JS7 by
//! construction): a [`Program`] is laid out from its blocks' sizes
//! ([`plan`]) before any word is written, then emitted template by
//! template from the generators `validate` proves equal to `sim`'s
//! templates, each with every target it names already known, and the
//! class dispatches from `dispatch`'s plans. [`emit`] ensures the code
//! meets `sim::native_code` for the program, so that `sim::lemma_native`
//! gives its answer, and that every instruction is in the subset and
//! carries only what the program allows (`dispatch::iok`, JS7). The code is
//! built as operations (`op::Ops`), read by the proofs as their aarch64
//! lowering; the words are `check::enc` of each operation's lowering, the
//! same words `a64::encode` emits (`tests::emits_the_encoder_s_words`).
//!
//! Nothing is checked as the code is built: [`emit`] also returns the
//! facts at each instruction (`cert::prog_f`, a function of the layout),
//! and proves they are the checker's certificate for the code
//! (`cert::lcert`; JS1, JS2), so [`encode`] ensures `check::cert` of its
//! words.

// Branch offsets and labels are word indexes below `EMIT_MAX`.
#![allow(clippy::cast_possible_truncation)]
// The emitters take each label the proof names, so their arguments are
// many.
#![allow(clippy::too_many_arguments)]

mod cert;
mod find;
pub(crate) mod flags;

#[cfg(verus_keep_ghost)]
pub(crate) use find::find_plan_ok;
pub(crate) use find::{FindPlan, encode_find, encode_find_x64, plan_find};
#[cfg(test)]
pub(crate) use find::{encode_find_of, encode_find_x64_of};

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::check;
#[cfg(verus_keep_ghost)]
use super::check::{Cond, cert, wf};
use super::check::{Facts, Insn};
use super::dispatch::{self, Disp, put};
#[cfg(verus_keep_ghost)]
use super::dispatch::{
    all_ok, disp_at, disp_wf, dsize, iok, lemma_disp_ext, lemma_prefix_trans, pos_ok, prefix,
};
#[cfg(verus_keep_ghost)]
use super::inside;
use super::op::{Op, Ops};
#[cfg(verus_keep_ghost)]
use super::op::{a64_placed, aflags_ok, link, nflags_ok, nwf_code, regs};
#[cfg(verus_keep_ghost)]
use super::sim::{
    at_code, block_ok, code_pre, edge_insns, edge_ok, eline_insns, end_insns, endpart_insns,
    head_insns, head_of, lemma_rel19, lemma_rel26, looks_insns, native_code, next_insns, part,
    rec_insns, recpart_insns, rel19, rel26, ret_insns, run_ok, save_insns, sline_insns,
    start_insns, stop_block, stops_at_once, wafter_insns, walk_s, walk0, walk0_s, wbefore_insns,
    wcmp_insns, wins_insns, word_insns,
};
#[cfg(verus_keep_ghost)]
use super::spec::{edge_from, edge_spec};
#[cfg(verus_keep_ghost)]
use super::templates::class_index;
use super::validate::{
    edge_exec, endpart_exec, head_exec, head_of_exec, loop_exec, next_exec, pre_exec, recpart_exec,
    rel26_exec, stops, stops_at_once_exec,
};
#[cfg(verus_keep_ghost)]
use super::validate::{hs, vshape};
#[cfg(verus_keep_ghost)]
use super::vsim::{
    VShape, cmh, gate_code, gate_ok, head4, hit, kval, lemma_mask_len, loop_insns, mask_insns,
    mask_to, pre_insns, range_insns, scalar_head, shape_wf, tail_insns, vec_code, vec_ok,
};
use super::{Block, Edge, Program, Record, has, run_ranges};

verus! {

/// The most words the emitter lays out: every branch it writes reaches
/// every word, and the templates' generators take positions below it.
pub(crate) const EMIT_MAX: usize = 0x7C00;

/// The most byte ranges a vector run tests (two constant registers each,
/// v16 to v23).
pub(crate) const VECTOR_RANGES: usize = 4;

/// The word of the return code, `mov x0, x6; ret`.
const RET: usize = 2;

// ---------------------------------------------------------------------
// The templates' instructions are in the subset and carry only what the
// program allows (JS7).

/// Each part of a concatenation is [`all_ok`].
proof fn lemma_ok_cat(a: Seq<Insn>, b: Seq<Insn>, p: Program)
    requires
        all_ok(a, p),
        all_ok(b, p),
    ensures
        all_ok(a + b, p),
{
    reveal(all_ok);
    assert forall|q: int| 0 <= q < (a + b).len() implies iok(#[trigger] (a + b)[q], p) by {
        if q < a.len() {
            assert((a + b)[q] == a[q]);
        } else {
            assert((a + b)[q] == b[q - a.len()]);
        }
    }
}

/// A branch's 19-bit field is in range.
proof fn lemma_rel19_wf(from: int, to: int)
    ensures
        rel19(from, to) < 0x8_0000,
{
}

/// A `b`'s 26-bit field is in range.
proof fn lemma_rel26_wf(from: int, to: int)
    ensures
        rel26(from, to) < 0x400_0000,
{
}

/// A 19-bit branch field reads back as the distance it was made from
/// (`flags`, `btemit::flags`).
pub(crate) broadcast proof fn lemma_f19(from: int, to: int)
    requires
        -0x4_0000 <= to - from < 0x4_0000,
    ensures
        #[trigger] check::simm(rel19(from, to), 19) == to - from,
{
    lemma_rel19(from, to);
}

/// A 26-bit branch field reads back as the distance it was made from.
pub(crate) broadcast proof fn lemma_f26(from: int, to: int)
    requires
        -0x200_0000 <= to - from < 0x200_0000,
    ensures
        #[trigger] check::simm(rel26(from, to), 26) == to - from,
{
    lemma_rel26(from, to);
}

/// The looks template is [`all_ok`] for the program's newline.
proof fn lemma_looks_ok(lk: u8, p: Program, q: int, fail: int)
    ensures
        all_ok(looks_insns(lk, p.newline, q, fail), p),
{
    reveal(all_ok);
    let nl = p.newline;
    let s1 = part(lk & 1 != 0, start_insns(q, fail));
    let q1 = q + s1.len();
    let s2 = part(lk & 2 != 0, end_insns(q1, fail));
    let q2 = q1 + s2.len();
    let s3 = part(lk & 4 != 0, sline_insns(q2, nl, fail));
    let q3 = q2 + s3.len();
    let s4 = part(lk & 8 != 0, eline_insns(q3, nl, fail));
    let q4 = q3 + s4.len();
    let s5 = part(lk & 48 != 0, word_insns(q4, lk, fail));
    assert(all_ok(start_insns(q, fail), p)) by {
        lemma_rel19_wf(q, fail);
    }
    assert(all_ok(end_insns(q1, fail), p)) by {
        lemma_rel19_wf(q1 + 1, fail);
    }
    assert(all_ok(sline_insns(q2, nl, fail), p)) by {
        lemma_rel19_wf(q2, q2 + 5);
        lemma_rel19_wf(q2 + 4, fail);
    }
    assert(all_ok(eline_insns(q3, nl, fail), p)) by {
        lemma_rel19_wf(q3 + 1, q3 + 5);
        lemma_rel19_wf(q3 + 4, fail);
    }
    assert(all_ok(word_insns(q4, lk, fail), p)) by {
        lemma_rel19_wf(q4 + 1, q4 + 5);
        lemma_rel19_wf(q4 + 7, q4 + 10);
        lemma_rel19_wf(q4 + 11, fail);
        lemma_rel19_wf(q4 + 12, fail);
        assert(all_ok(wbefore_insns(q4), p));
        assert(all_ok(wafter_insns(q4 + 5), p));
        assert(all_ok(wcmp_insns(q4 + 10, lk, fail), p));
        lemma_ok_cat(wbefore_insns(q4), wafter_insns(q4 + 5), p);
        lemma_ok_cat(wbefore_insns(q4) + wafter_insns(q4 + 5), wcmp_insns(q4 + 10, lk, fail), p);
    }
    assert(all_ok(s1, p) && all_ok(s2, p) && all_ok(s3, p) && all_ok(s4, p) && all_ok(s5, p));
    lemma_ok_cat(s1, s2, p);
    lemma_ok_cat(s1 + s2, s3, p);
    lemma_ok_cat(s1 + s2 + s3, s4, p);
    lemma_ok_cat(s1 + s2 + s3 + s4, s5, p);
}

/// The record template is [`all_ok`].
proof fn lemma_rec_ok(saves: u32, n: int, k: int, p: Program)
    requires
        0 <= k,
        n <= p.width_spec(),
    ensures
        all_ok(rec_insns(saves, n, k), p),
    decreases n - k,
{
    reveal(all_ok);
    if !(k >= n || k >= 32) {
        lemma_rec_ok(saves, n, k + 1, p);
        if super::sim::bit(saves, k) {
            lemma_ok_cat(seq![Insn::StrX2 { b: 3, k: k as u32 }], rec_insns(saves, n, k + 1), p);
        } else {
            lemma_ok_cat(seq![Insn::LdrSlot { t: 11, k: k as u32 }, Insn::StrSlot { t: 11, k: k as u32 }], rec_insns(saves, n, k + 1), p);
        }
    }
}

/// The save template is [`all_ok`].
proof fn lemma_save_ok(saves: u32, k: int, wd: int, p: Program)
    requires
        0 <= k,
        wd == p.width_spec(),
        super::saves_in(saves, p),
    ensures
        all_ok(save_insns(saves, k, wd), p),
    decreases wd - k,
{
    reveal(all_ok);
    if k < wd {
        lemma_save_ok(saves, k + 1, wd, p);
        if super::sim::bit(saves, k) {
            lemma_ok_cat(seq![Insn::StrX2 { b: 4, k: k as u32 }], save_insns(saves, k + 1, wd), p);
        }
    }
}

/// An edge's template is [`all_ok`].
proof fn lemma_edge_ok(e: Edge, rec: Option<Record>, p: Program, q: int, ret: int, head: int)
    requires
        e matches Edge::Go { saves, .. } ==> super::saves_in(saves, p),
    ensures
        all_ok(edge_insns(e, rec, p.newline, p.width_spec() as int, q, ret, head), p),
{
    let wd = p.width_spec() as int;
    reveal(all_ok);
    lemma_rel26_wf(q, ret);
    lemma_rel19_wf(q, ret);
    match e {
        Edge::Stop => {},
        Edge::Go { looks, saves, wins, .. } => {
            let w = wins_insns(wins, rec, q, ret);
            if !(wins && rec is Some && rec->0.looks == 0) {
                let q1 = q + w.len();
                let l = part(looks != 0, looks_insns(looks, p.newline, q1, ret));
                let q2 = q1 + l.len();
                let s = save_insns(saves, 0, wd);
                let q3 = q2 + s.len();
                let t = seq![Insn::AddX2, Insn::B { imm: rel26(q3 + 1, head) }];
                lemma_rel26_wf(q3 + 1, head);
                lemma_looks_ok(looks, p, q1, ret);
                lemma_save_ok(saves, 0, wd, p);
                assert(all_ok(w, p) && all_ok(l, p) && all_ok(t, p));
                lemma_ok_cat(w, l, p);
                lemma_ok_cat(w + l, s, p);
                lemma_ok_cat(w + l + s, t, p);
            }
        },
    }
}

/// The step's record template is [`all_ok`].
proof fn lemma_recpart_ok(rec: Option<Record>, n: int, p: Program, q: int)
    requires
        n <= p.width_spec(),
    ensures
        all_ok(recpart_insns(rec, n, p.newline, q), p),
{
    reveal(all_ok);
    match rec {
        None => {},
        Some(r) => {
            lemma_rec_ok(r.saves, n, 0, p);
            if r.looks != 0 {
                let nl = p.newline;
                let lk = looks_insns(r.looks, nl, q + 1, q + 1 + looks_insns(r.looks, nl, q + 1, 0).len() + rec_insns(r.saves, n, 0).len() + 1);
                lemma_looks_ok(r.looks, p, q + 1, q + 1 + looks_insns(r.looks, nl, q + 1, 0).len() + rec_insns(r.saves, n, 0).len() + 1);
                let a = seq![Insn::Movz { t: 8, imm: 0 }];
                let z = seq![Insn::Movz { t: 8, imm: 1 }];
                assert(all_ok(a, p) && all_ok(z, p));
                lemma_ok_cat(a, lk, p);
                lemma_ok_cat(a + lk, rec_insns(r.saves, n, 0), p);
                lemma_ok_cat(a + lk + rec_insns(r.saves, n, 0), z, p);
            }
        },
    }
}

/// The end template is [`all_ok`].
proof fn lemma_endpart_ok(rec: Option<Record>, n: int, p: Program, q: int, ret: int)
    requires
        n <= p.width_spec(),
    ensures
        all_ok(endpart_insns(rec, n, p.newline, q, ret), p),
{
    reveal(all_ok);
    lemma_rel26_wf(q, ret);
    match rec {
        None => {},
        Some(r) => {
            let lk = looks_insns(r.looks, p.newline, q, ret);
            let ri = rec_insns(r.saves, n, 0);
            let z = seq![Insn::B { imm: rel26(q + lk.len() + ri.len(), ret) }];
            lemma_rel26_wf(q + lk.len() + ri.len(), ret);
            lemma_looks_ok(r.looks, p, q, ret);
            lemma_rec_ok(r.saves, n, 0, p);
            assert(all_ok(z, p));
            lemma_ok_cat(lk, ri, p);
            lemma_ok_cat(lk + ri, z, p);
        },
    }
}

/// A vector scan's constants are [`all_ok`].
proof fn lemma_pre_ok(sh: VShape, p: Program)
    requires
        shape_wf(sh),
    ensures
        all_ok(pre_insns(sh), p),
{
    reveal(all_ok);
    assert forall|j: int| 0 <= j < pre_insns(sh).len() implies iok(#[trigger] pre_insns(sh)[j], p) by {
        assert(0 <= kval(sh, j) < 256) by {
            if j % 2 == 0 {
                assert(0 <= j / 2 < sh.nr);
            } else {
                assert(0 <= j / 2 < sh.nr);
            }
        }
    }
}

/// A vector scan's ranges are [`all_ok`].
proof fn lemma_mask_ok(sh: VShape, n: int, p: Program)
    requires
        0 <= n <= 4,
    ensures
        all_ok(mask_insns(sh, n), p),
    decreases n,
{
    reveal(all_ok);
    if n > 0 {
        lemma_mask_ok(sh, n - 1, p);
        assert(all_ok(range_insns(sh, n - 1), p));
        lemma_ok_cat(mask_insns(sh, n - 1), range_insns(sh, n - 1), p);
    }
}

/// A vector scan's loop is [`all_ok`].
proof fn lemma_loop_ok(sh: VShape, top: int, h: int, p: Program)
    requires
        shape_wf(sh),
    ensures
        all_ok(loop_insns(sh, top, h), p),
{
    reveal(all_ok);
    let q = top + 3 + 3 * sh.nr;
    lemma_rel19_wf(top + 2, h);
    lemma_rel19_wf(q + 2, q + 5);
    lemma_rel26_wf(q + 4, top);
    lemma_mask_ok(sh, sh.nr, p);
    assert(all_ok(head4(top, h), p));
    assert(all_ok(tail_insns(sh, top), p));
    lemma_ok_cat(head4(top, h), mask_insns(sh, sh.nr), p);
    lemma_ok_cat(head4(top, h) + mask_insns(sh, sh.nr), tail_insns(sh, top), p);
}

/// Appends `t`, every instruction of which is [`all_ok`], and no slot of
/// which is the landing pad.
fn put_all(is: &mut Ops, t: Ops, Ghost(p): Ghost<Program>)
    requires
        all_ok(old(is)@, p),
        all_ok(t@, p),
        old(is).low(),
        t.body(),
    ensures
        final(is)@ == old(is)@ + t@,
        final(is).low(),
        all_ok(final(is)@, p),
        prefix(old(is)@, final(is)@),
{
    let ghost t0 = t@;
    proof {
        lemma_ok_cat(old(is)@, t0, p);
    }
    is.append(t);
    proof {
        reveal(prefix);
        assert forall|q: int| 0 <= q < old(is)@.len() implies #[trigger] old(is)@[q] == is@[q] by {
            assert(is@[q] == (old(is)@ + t0)[q]);
        }
    }
}

/// Code holding `t` at `q` holds it in any code it starts.
proof fn lemma_at_ext(a: Seq<Insn>, b: Seq<Insn>, q: int, t: Seq<Insn>)
    requires
        at_code(a, q, t),
        prefix(a, b),
    ensures
        at_code(b, q, t),
{
    reveal(prefix);
    assert forall|j: int| 0 <= j < t.len() implies #[trigger] b[q + j] == t[j] by {
        assert(a[q + j] == t[j]);
    }
}

/// Code that ends with `t` from `q` holds it there.
proof fn lemma_at_cat(a: Seq<Insn>, t: Seq<Insn>)
    ensures
        at_code(a + t, a.len() as int, t),
{
    assert forall|j: int| 0 <= j < t.len() implies #[trigger] (a + t)[a.len() + j] == t[j] by {}
}

// ---------------------------------------------------------------------
// The templates' lengths, which do not depend on where they are or
// where they branch.

/// The words the looks `lk` take.
fn looks_len(lk: u8) -> (r: usize)
    ensures
        forall|nl: u8, q: int, fail: int| #[trigger] looks_insns(lk, nl, q, fail).len() == r,
        r <= 26,
{
    let mut n: usize = 0;
    if lk & 1 != 0 {
        n += 1;
    }
    if lk & 2 != 0 {
        n += 2;
    }
    if lk & 4 != 0 {
        n += 5;
    }
    if lk & 8 != 0 {
        n += 5;
    }
    if lk & 48 != 0 {
        n += 11;
        if lk & 16 != 0 {
            n += 1;
        }
        if lk & 32 != 0 {
            n += 1;
        }
    }
    assert forall|nl: u8, q: int, fail: int| #[trigger] looks_insns(lk, nl, q, fail).len() == n by {
        assert forall|q4: int| #[trigger] word_insns(q4, lk, fail).len() == 11 + (if lk & 16 != 0 { 1int } else { 0 }) + (if lk & 32
            != 0 {
            1int
        } else {
            0
        }) by {
            assert(wcmp_insns(q4 + 10, lk, fail).len() == 1 + (if lk & 16 != 0 { 1int } else { 0 }) + (if lk & 32 != 0 {
                1int
            } else {
                0
            }));
        }
    }
    n
}

/// The words a record of slots `0..n` with `saves` takes.
fn rec_len(saves: u32, n: u8) -> (r: usize)
    ensures
        r == rec_insns(saves, n as int, 0).len(),
        r <= 65,
{
    let mut len: usize = 1;
    let mut k: u32 = 0;
    while k < n as u32 && k < 32
        invariant
            k <= 32,
            len <= 1 + 2 * k,
            len + rec_insns(saves, n as int, k as int).len() - 1 == rec_insns(saves, n as int, 0).len(),
        decreases 32 - k,
    {
        let b = saves & (1u32 << k) != 0;
        assert(b == super::sim::bit(saves, k as int));
        len += if b {
            1
        } else {
            2
        };
        k += 1;
    }
    proof {
        super::sim::lemma_rec_len(saves, n as int, k as int);
    }
    len
}

/// The words the step's record takes.
fn recpart_len(rec: Option<Record>, n: u8) -> (r: usize)
    ensures
        forall|nl: u8, q: int| #[trigger] recpart_insns(rec, n as int, nl, q).len() == r,
        r <= 93,
{
    match rec {
        None => 0,
        Some(r) => if r.looks == 0 {
            rec_len(r.saves, n)
        } else {
            2 + looks_len(r.looks) + rec_len(r.saves, n)
        },
    }
}

/// The words the end code takes.
fn endpart_len(rec: Option<Record>, n: u8) -> (r: usize)
    ensures
        forall|nl: u8, q: int, ret: int| #[trigger] endpart_insns(rec, n as int, nl, q, ret).len() == r,
        r <= 92,
{
    match rec {
        None => 1,
        Some(r) => looks_len(r.looks) + rec_len(r.saves, n) + 1,
    }
}

/// The words the saves in `saves` below `wd` take.
fn save_len(saves: u32, wd: u32) -> (r: usize)
    requires
        wd <= 32,
    ensures
        r == save_insns(saves, 0, wd as int).len(),
        r <= wd,
{
    let mut s: usize = 0;
    let mut k: u32 = 0;
    while k < wd
        invariant
            k <= wd <= 32,
            s <= k,
            s + save_insns(saves, k as int, wd as int).len() == save_insns(saves, 0, wd as int).len(),
        decreases wd - k,
    {
        let b = saves & (1u32 << k) != 0;
        assert(b == super::sim::bit(saves, k as int));
        if b {
            s += 1;
        }
        k += 1;
    }
    s
}

/// The words an edge takes.
fn edge_len(e: Edge, rec: Option<Record>, wd: u32) -> (r: usize)
    requires
        wd <= 32,
    ensures
        forall|nl: u8, q: int, ret: int, head: int| #[trigger] edge_insns(e, rec, nl, wd as int, q, ret, head).len() == r,
        1 <= r <= 61,
{
    match e {
        Edge::Stop => 1,
        Edge::Go { looks, saves, wins, .. } => {
            let w: usize = match rec {
                Some(_) => if wins {
                    1
                } else {
                    0
                },
                None => 0,
            };
            if w == 1 && stops_at_once_exec(e, rec) {
                return 1;
            }
            let l = if looks != 0 {
                looks_len(looks)
            } else {
                0
            };
            w + l + save_len(saves, wd) + 2
        },
    }
}

// ---------------------------------------------------------------------
// The program's facts the layout relies on.

/// The classes `p`'s units fall in (at most 256): each unit's class is
/// below it, and each below it is a class index of `p`.
fn class_count(p: &Program) -> (r: usize)
    ensures
        1 <= r <= 256,
        forall|c: int| 0 <= c < r ==> class_index(*p, c),
        forall|u: int| 0 <= u < 256 ==> (#[trigger] p.classes@[u] as int) < r,
{
    let mut most: usize = 1;
    let mut b: usize = 0;
    assert(0 <= p.classes@[0] as int);
    while b < 256
        invariant
            b <= 256,
            1 <= most <= 256,
            exists|u: int| 0 <= u < 256 && most - 1 <= #[trigger] p.classes@[u] as int,
            forall|u: int| 0 <= u < b ==> (#[trigger] p.classes@[u] as int) < most,
        decreases 256 - b,
    {
        let c = p.classes[b] as usize + 1;
        if c > most {
            most = c;
            assert(most - 1 <= p.classes@[b as int] as int);
        }
        b += 1;
    }
    let ghost u = choose|u: int| 0 <= u < 256 && most - 1 <= #[trigger] p.classes@[u] as int;
    assert forall|c: int| 0 <= c < most implies class_index(*p, c) by {
        assert(c <= p.classes@[u] as int);
    }
    most
}

/// The block an edge goes to, if any.
pub(crate) open spec fn edge_to(e: Edge) -> Option<int> {
    match e {
        Edge::Go { to, .. } => Some(to as int),
        Edge::Stop => None,
    }
}

/// Every edge of the blocks `live` marks goes to a block it marks.
pub(crate) open spec fn closed(p: Program, live: Seq<bool>) -> bool {
    forall|i: int|
        0 <= i < p.blocks@.len() && #[trigger] live[i] ==> (edge_to(p.blocks@[i].default) matches Some(t) ==> live[t])
            && forall|j: int|
            0 <= j < p.blocks@[i].arms@.len() ==> (edge_to(#[trigger] p.blocks@[i].arms@[j].1) matches Some(t) ==> live[t])
}

/// Marks `t` reached, queueing it the first time.
fn reach(seen: &mut Vec<bool>, order: &mut Vec<usize>, t: Option<usize>, Ghost(s): Ghost<Set<int>>) -> (r: Ghost<Set<int>>)
    requires
        t matches Some(t) ==> t < old(seen)@.len(),
        s.finite(),
        s.len() == old(order)@.len(),
        forall|k: int| 0 <= k < old(order)@.len() ==> s.contains(#[trigger] old(order)@[k] as int),
        forall|x: int| s.contains(x) ==> 0 <= x < old(seen)@.len() && old(seen)@[x],
        forall|x: int| s.contains(x) ==> exists|j: int| 0 <= j < old(order)@.len() && old(order)@[j] as int == x,
        forall|x: int| 0 <= x < old(seen)@.len() && #[trigger] old(seen)@[x] ==> s.contains(x),
    ensures
        forall|x: int| r@.contains(x) ==> exists|j: int| 0 <= j < final(order)@.len() && final(order)@[j] as int == x,
        final(seen)@.len() == old(seen)@.len(),
        final(order)@.len() >= old(order)@.len(),
        forall|k: int| 0 <= k < old(order)@.len() ==> final(order)@[k] == old(order)@[k],
        r@.finite(),
        r@.len() == final(order)@.len(),
        forall|k: int| 0 <= k < final(order)@.len() ==> r@.contains(#[trigger] final(order)@[k] as int),
        forall|x: int| r@.contains(x) ==> 0 <= x < final(seen)@.len() && final(seen)@[x],
        forall|x: int| 0 <= x < final(seen)@.len() && #[trigger] final(seen)@[x] ==> r@.contains(x),
        forall|x: int| 0 <= x < old(seen)@.len() && old(seen)@[x] ==> #[trigger] final(seen)@[x],
        t matches Some(t) ==> final(seen)@[t as int],
{
    match t {
        Some(t) => if !seen[t] {
            seen.set(t, true);
            order.push(t);
            let ghost s2 = s.insert(t as int);
            assert(!s.contains(t as int));
            assert forall|x: int| s2.contains(x) implies exists|j: int| 0 <= j < order@.len() && order@[j] as int == x by {
                if x == t as int {
                    assert(order@[order@.len() - 1] as int == x);
                } else {
                    let j = choose|j: int| 0 <= j < old(order)@.len() && old(order)@[j] as int == x;
                    assert(order@[j] == old(order)@[j]);
                }
            }
            return Ghost(s2);
        },
        None => {},
    }
    Ghost(s)
}

/// A set of integers in `0..n` has at most `n` of them.
proof fn lemma_bound(s: Set<int>, n: int)
    requires
        0 <= n,
        forall|x: int| s.contains(x) ==> 0 <= x < n,
    ensures
        s.len() <= n,
{
    vstd::set_lib::lemma_int_range(0, n);
    assert(s.subset_of(vstd::set_lib::set_int_range(0, n)));
    vstd::set_lib::lemma_len_subset(s, vstd::set_lib::set_int_range(0, n));
}

/// The blocks a search can enter from `p.start`: every other block's code
/// would never run, so [`emit`] emits none for it.
fn live(p: &Program) -> (r: Vec<bool>)
    requires
        p.wf(),
    ensures
        r@.len() == p.blocks@.len(),
        r@[p.start as int],
        closed(*p, r@),
{
    let n = p.blocks.len();
    let mut seen: Vec<bool> = Vec::with_capacity(n);
    while seen.len() < n
        invariant
            seen@.len() <= n,
            n == p.blocks@.len(),
            forall|x: int| 0 <= x < seen@.len() ==> !#[trigger] seen@[x],
        decreases n - seen@.len(),
    {
        seen.push(false);
    }
    let mut order: Vec<usize> = Vec::with_capacity(n);
    let ghost s0 = Set::<int>::empty();
    let Ghost(s) = reach(&mut seen, &mut order, Some(p.start as usize), Ghost(s0));
    let ghost mut s = s;
    proof {
        lemma_bound(s, n as int);
    }
    let mut k: usize = 0;
    while k < order.len()
        invariant
            p.wf(),
            seen@.len() == n,
            n == p.blocks@.len(),
            k <= order@.len(),
            order@.len() <= n,
            seen@[p.start as int],
            s.finite(),
            s.len() == order@.len(),
            forall|j: int| 0 <= j < order@.len() ==> s.contains(#[trigger] order@[j] as int),
            forall|x: int| s.contains(x) ==> 0 <= x < n && seen@[x],
            forall|x: int| 0 <= x < n && #[trigger] seen@[x] ==> s.contains(x),
            forall|j: int|
                0 <= j < k ==> (edge_to(p.blocks@[#[trigger] order@[j] as int].default) matches Some(t) ==> seen@[t]) && forall|a: int|
                    0 <= a < p.blocks@[order@[j] as int].arms@.len() ==> (edge_to(#[trigger] p.blocks@[order@[j] as int].arms@[a].1) matches Some(
                        t,
                    ) ==> seen@[t]),
            forall|x: int| s.contains(x) ==> exists|j: int| 0 <= j < order@.len() && order@[j] as int == x,
        decreases n - k,
    {
        let b = order[k];
        let blk = &p.blocks[b];
        assert(super::block_wf(*blk, n as int));
        let mut j: usize = 0;
        while j < blk.arms.len()
            invariant
                p.wf(),
                seen@.len() == n,
                n == p.blocks@.len(),
                k < order@.len(),
                b == order@[k as int],
                *blk == p.blocks@[b as int],
                j <= blk.arms@.len(),
                seen@[p.start as int],
                s.finite(),
                s.len() == order@.len(),
                forall|j: int| 0 <= j < order@.len() ==> s.contains(#[trigger] order@[j] as int),
                forall|x: int| s.contains(x) ==> 0 <= x < n && seen@[x],
                forall|x: int| 0 <= x < n && #[trigger] seen@[x] ==> s.contains(x),
                forall|j: int|
                    0 <= j < k ==> (edge_to(p.blocks@[#[trigger] order@[j] as int].default) matches Some(t) ==> seen@[t]) && forall|a: int|
                        0 <= a < p.blocks@[order@[j] as int].arms@.len() ==> (edge_to(#[trigger] p.blocks@[order@[j] as int].arms@[a].1) matches Some(
                            t,
                        ) ==> seen@[t]),
                forall|a: int| 0 <= a < j ==> (edge_to(#[trigger] blk.arms@[a].1) matches Some(t) ==> seen@[t]),
                forall|x: int| s.contains(x) ==> exists|j: int| 0 <= j < order@.len() && order@[j] as int == x,
            decreases blk.arms@.len() - j,
        {
            let ghost o0 = order@;
            let t = match blk.arms[j].1 {
                Edge::Go { to, .. } => Some(to as usize),
                Edge::Stop => None,
            };
            assert(super::edge_wf(blk.arms@[j as int].1, n as int));
            let Ghost(s2) = reach(&mut seen, &mut order, t, Ghost(s));
            proof {
                s = s2;
            }
            j += 1;
        }
        let ghost o0 = order@;
        let t = match blk.default {
            Edge::Go { to, .. } => Some(to as usize),
            Edge::Stop => None,
        };
        let Ghost(s2) = reach(&mut seen, &mut order, t, Ghost(s));
        proof {
            s = s2;
            lemma_bound(s, n as int);
        }
        k += 1;
    }
    assert forall|i: int|
        0 <= i < p.blocks@.len() && #[trigger] seen@[i] implies (edge_to(p.blocks@[i].default) matches Some(t) ==> seen@[t])
        && forall|j: int|
        0 <= j < p.blocks@[i].arms@.len() ==> (edge_to(#[trigger] p.blocks@[i].arms@[j].1) matches Some(t) ==> seen@[t]) by {
        assert(s.contains(i));
        let j = choose|j: int| 0 <= j < order@.len() && order@[j] as int == i;
        assert(p.blocks@[order@[j] as int] == p.blocks@[i]);
    }
    seen
}

/// The first arm of `blk` from `i` that lists class `c`, or the arms'
/// count for the default.
pub(crate) open spec fn arm_of(blk: Block, c: u8, i: int) -> int
    decreases blk.arms@.len() - i,
{
    if i >= blk.arms@.len() || i < 0 {
        blk.arms@.len() as int
    } else if blk.arms@[i].0@.contains(c) {
        i
    } else {
        arm_of(blk, c, i + 1)
    }
}

/// The edge class `c` takes is its arm's, or the default.
proof fn lemma_arm_of(blk: Block, c: u8, i: int)
    requires
        0 <= i <= blk.arms@.len(),
    ensures
        i <= arm_of(blk, c, i) <= blk.arms@.len(),
        edge_from(blk, c, i) == if arm_of(blk, c, i) < blk.arms@.len() {
            blk.arms@[arm_of(blk, c, i)].1
        } else {
            blk.default
        },
    decreases blk.arms@.len() - i,
{
    if i < blk.arms@.len() && !blk.arms@[i].0@.contains(c) {
        lemma_arm_of(blk, c, i + 1);
    }
}

/// [`arm_of`] from the first arm, computed.
fn arm_index(blk: &Block, c: u8) -> (r: usize)
    ensures
        r as int == arm_of(*blk, c, 0),
        r <= blk.arms@.len(),
{
    let mut j: usize = 0;
    while j < blk.arms.len()
        invariant
            j <= blk.arms@.len(),
            arm_of(*blk, c, j as int) == arm_of(*blk, c, 0),
        decreases blk.arms@.len() - j,
    {
        if has(&blk.arms[j].0, c) {
            return j;
        }
        j += 1;
    }
    j
}

// ---------------------------------------------------------------------
// A vector scan's mask, from the run's ranges.

/// A unit is in a range `(lo, lo + w)` exactly when the scan's test
/// `(u - lo) % 256 <= w` says so.
proof fn lemma_in_range(u: int, lo: int, w: int)
    requires
        0 <= u < 256,
        0 <= lo,
        0 <= w,
        lo + w < 256,
    ensures
        (w >= (u - lo) % 256) == (lo <= u <= lo + w),
{
    if u >= lo {
        assert((u - lo) % 256 == u - lo);
    } else {
        assert((u - lo) % 256 == u - lo + 256);
    }
}

/// The mask over the first `n` ranges: some range holds `u` (exit), or
/// none does (stay).
proof fn lemma_mask(sh: VShape, n: int, u: int)
    requires
        1 <= n <= sh.nr,
        shape_wf(sh),
        forall|k: int| 0 <= k < sh.nr ==> #[trigger] sh.lo[k] + sh.w[k] < 256,
        0 <= u < 256,
    ensures
        mask_to(sh, n, u) == if sh.exit {
            exists|k: int| 0 <= k < n && sh.lo[k] <= u <= #[trigger] (sh.lo[k] + sh.w[k])
        } else {
            forall|k: int| 0 <= k < n ==> !(sh.lo[k] <= u <= #[trigger] (sh.lo[k] + sh.w[k]))
        },
    decreases n,
{
    lemma_in_range(u, sh.lo[n - 1], sh.w[n - 1]);
    if n > 1 {
        lemma_mask(sh, n - 1, u);
    }
    if sh.exit {
        if n > 1 && mask_to(sh, n - 1, u) {
            let k = choose|k: int| 0 <= k < n - 1 && sh.lo[k] <= u <= #[trigger] (sh.lo[k] + sh.w[k]);
            assert(0 <= k < n);
        }
        if exists|k: int| 0 <= k < n && sh.lo[k] <= u <= #[trigger] (sh.lo[k] + sh.w[k]) {
            let k = choose|k: int| 0 <= k < n && sh.lo[k] <= u <= #[trigger] (sh.lo[k] + sh.w[k]);
            if k < n - 1 {
                assert(0 <= k < n - 1);
            }
        }
    } else {
        if mask_to(sh, n, u) {
            assert forall|k: int| 0 <= k < n implies !(sh.lo[k] <= u <= #[trigger] (sh.lo[k] + sh.w[k])) by {
                if k < n - 1 {
                    assert(0 <= k < n - 1);
                    lemma_in_range(u, sh.lo[k], sh.w[k]);
                }
            }
        }
    }
}

// ---------------------------------------------------------------------
// A block's layout.

/// A block's layout: whether it is a lone `b ret` (`stop`), its gated
/// vector scan's constants when it has one, its run dispatch (targets 0:
/// stay, 1: leave), its step dispatch (targets: the arms, then the
/// default), and its labels as offsets from its head: the scalar loop
/// `h`, the gate's advance `g`, the loop back `next`, the step `step`,
/// the step's dispatch `a`, each edge's code `epos` (the arms', then the
/// default's), the end code `end`, and the words it takes, `len`.
pub(crate) struct Plan {
    pub(crate) stop: bool,
    pub(crate) lo: Vec<u8>,
    pub(crate) w: Vec<u8>,
    pub(crate) exit: bool,
    pub(crate) run: Disp,
    pub(crate) step: Disp,
    pub(crate) h: usize,
    pub(crate) g: usize,
    pub(crate) next: usize,
    pub(crate) at: usize,
    // Read only by the proof, which a plain build erases.
    #[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
    pub(crate) a: usize,
    pub(crate) epos: Vec<usize>,
    pub(crate) end: usize,
    pub(crate) len: usize,
}

/// The gate's vector shape.
spec fn plan_shape(pl: Plan) -> VShape {
    vshape(pl.lo@, pl.w@, pl.exit)
}

/// A stopping block's layout: a lone `b ret` for the dead state.
spec fn plan_stop_ok(p: Program, b: int, pl: Plan) -> bool {
    let blk = p.blocks@[b];
    &&& pl.len == 1
    &&& b == 0
    &&& blk.run@.len() == 0 && blk.record is None && blk.end is None && blk.default is Stop
    &&& forall|j: int| 0 <= j < blk.arms@.len() ==> (#[trigger] blk.arms@[j]).1 is Stop
}

/// The layout's vector scan: its constants' shape, and that its mask
/// marks the units that leave the run.
#[verifier::opaque]
spec fn plan_vec_ok(p: Program, blk: Block, pl: Plan) -> bool {
    let nr = pl.lo@.len() as int;
    &&& nr <= VECTOR_RANGES
    &&& pl.w@.len() == nr
    &&& nr > 0 ==> blk.run@.len() > 0 && shape_wf(plan_shape(pl)) && forall|u: int|
        0 <= u < 256 ==> mask_to(plan_shape(pl), nr, u) == !blk.run@.contains(#[trigger] p.classes@[u])
}

/// The layout's dispatches over `cc` classes: the run's sends a run class
/// to 0 and every other to 1, the step's each class to its arm.
#[verifier::opaque]
spec fn plan_disp_ok(blk: Block, cc: int, pl: Plan) -> bool {
    let na = blk.arms@.len() as int;
    &&& blk.run@.len() > 0 ==> disp_wf(pl.run, cc, 2) && dsize(pl.run) <= 3 * cc && forall|c: int|
        0 <= c < cc ==> #[trigger] dispatch::target(pl.run, c) == (if blk.run@.contains(c as u8) { 0usize } else { 1usize })
    &&& disp_wf(pl.step, cc, na + 1)
    &&& dsize(pl.step) <= 3 * cc
    &&& forall|c: int| 0 <= c < cc ==> #[trigger] dispatch::target(pl.step, c) as int == arm_of(blk, c as u8, 0)
}

/// The layout's labels: each template right after the one before it.
#[verifier::opaque]
spec fn plan_lay_ok(blk: Block, n: int, nl: u8, wd: int, pl: Plan) -> bool {
    let nr = pl.lo@.len() as int;
    let rd = if blk.run@.len() > 0 { dsize(pl.run) } else { 0 };
    let na = blk.arms@.len() as int;
    let dl = edge_insns(blk.default, blk.record, nl, wd, 0, 0, 0).len() as int;
    &&& nr > 0 ==> pl.g == 4 + rd && pl.h == pl.g + 1 + 5 * nr + 11
    &&& nr == 0 ==> pl.h == 0
    &&& pl.next == pl.h + 4 + rd
    &&& pl.at == if blk.run@.len() > 0 { pl.next + 2 } else { pl.h + 4 }
    &&& pl.a == pl.at + recpart_insns(blk.record, n, nl, 0).len()
    &&& pl.epos@.len() == na + 1
    &&& pl.epos@[na] == pl.a + dsize(pl.step)
    &&& pl.epos@[na] + dl <= pl.end
    &&& na == 0 ==> pl.end == pl.epos@[na] + dl
    &&& na > 0 ==> pl.epos@[0] == pl.epos@[na] + dl
    &&& forall|j: int| 0 <= j < na - 1 ==> #[trigger] pl.epos@[j + 1] == pl.epos@[j] + edge_insns(blk.arms@[j].1, blk.record, nl, wd, 0, 0, 0).len()
    &&& forall|j: int| 0 <= j < na ==> #[trigger] pl.epos@[j] + edge_insns(blk.arms@[j].1, blk.record, nl, wd, 0, 0, 0).len() <= pl.end
    &&& na > 0 ==> pl.end == pl.epos@[na - 1] + edge_insns(blk.arms@[na - 1].1, blk.record, nl, wd, 0, 0, 0).len()
    &&& pl.len == pl.end + endpart_insns(blk.end, n, nl, 0, 0).len()
    &&& pl.len <= 0x8000
}

/// A run's vector scan constants `lo`, `w`, `exit` and dispatch `run` over
/// `cc` classes, as [`plan_run`] makes them: the constants' shape, their
/// mask marking the units that leave the run, and the dispatch sending a
/// run class to 0 and every other to 1.
#[verifier::opaque]
spec fn run_plan(p: Program, blk: Block, cc: int, lo: Seq<u8>, w: Seq<u8>, exit: bool, run: Disp) -> bool {
    let nr = lo.len() as int;
    &&& nr <= VECTOR_RANGES
    &&& w.len() == nr
    &&& nr > 0 ==> blk.run@.len() > 0 && shape_wf(vshape(lo, w, exit)) && forall|u: int|
        0 <= u < 256 ==> mask_to(vshape(lo, w, exit), nr, u) == !blk.run@.contains(#[trigger] p.classes@[u])
    &&& blk.run@.len() > 0 ==> disp_wf(run, cc, 2) && dsize(run) <= 3 * cc && forall|c: int|
        0 <= c < cc ==> #[trigger] dispatch::target(run, c) == (if blk.run@.contains(c as u8) { 0usize } else { 1usize })
}

/// The layout of block `b` of `p` with `cc` classes, as [`plan`] makes it.
spec fn plan_ok(p: Program, b: int, cc: int, pl: Plan) -> bool {
    let blk = p.blocks@[b];
    if pl.stop {
        plan_stop_ok(p, b, pl)
    } else {
        &&& plan_vec_ok(p, blk, pl)
        &&& plan_disp_ok(blk, cc, pl)
        &&& plan_lay_ok(blk, p.slots as int, p.newline, p.width_spec() as int, pl)
    }
}

/// A run's vector scan constants (none when it has no vector scan) and
/// dispatch, as [`plan`] and the find program's scan lay them out.
fn plan_run(p: &Program, blk: &Block, cc: usize) -> (r: (Vec<u8>, Vec<u8>, bool, Disp))
    requires
        p.wf(),
        1 <= cc <= 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] p.classes@[u] as int) < cc,
    ensures
        run_plan(*p, *blk, cc as int, r.0@, r.1@, r.2, r.3),
{
    let ghost blkv = *blk;
    let mut lo: Vec<u8> = Vec::new();
    let mut w: Vec<u8> = Vec::new();
    let mut exit = false;
    if blk.run.len() > 0 {
        let rl = run_ranges(p, blk, true);
        let re = run_ranges(p, blk, false);
        exit = re.len() <= rl.len();
        let rs = if exit {
            re
        } else {
            rl
        };
        if rs.len() > 0 && rs.len() <= VECTOR_RANGES {
            let mut k: usize = 0;
            while k < rs.len()
                invariant
                    k <= rs@.len() <= VECTOR_RANGES,
                    lo@.len() == k,
                    w@.len() == k,
                    forall|j: int| 0 <= j < rs@.len() ==> #[trigger] rs@[j].0 <= rs@[j].1,
                    forall|j: int| 0 <= j < k ==> #[trigger] lo@[j] == rs@[j].0 && w@[j] == rs@[j].1 - rs@[j].0,
                decreases rs@.len() - k,
            {
                let ghost (lo0, w0) = (lo@, w@);
                lo.push(rs[k].0);
                w.push(rs[k].1 - rs[k].0);
                proof {
                    assert forall|j: int| 0 <= j < k + 1 implies #[trigger] lo@[j] == rs@[j].0 && w@[j] == rs@[j].1
                        - rs@[j].0 by {
                        if j < k {
                            assert(lo@[j] == lo0[j] && w@[j] == w0[j]);
                        }
                    }
                }
                k += 1;
            }
            proof {
                let sh = vshape(lo@, w@, exit);
                assert(shape_wf(sh));
                assert forall|k: int| 0 <= k < sh.nr implies #[trigger] sh.lo[k] + sh.w[k] < 256 by {
                    assert(sh.lo[k] == lo@[k] as int && sh.w[k] == w@[k] as int);
                }
                assert forall|u: int| 0 <= u < 256 implies mask_to(sh, sh.nr, u) == !blk.run@.contains(#[trigger] p.classes@[u]) by {
                    lemma_mask(sh, sh.nr, u);
                    assert(inside(*p, *blk, !exit, u) == (blk.run@.contains(p.classes@[u]) == !exit));
                    if exists|j: int| 0 <= j < rs@.len() && rs@[j].0 <= u <= #[trigger] rs@[j].1 {
                        let j = choose|j: int| 0 <= j < rs@.len() && rs@[j].0 <= u <= #[trigger] rs@[j].1;
                        assert(sh.lo[j] <= u <= sh.lo[j] + sh.w[j]);
                    }
                    if exists|k: int| 0 <= k < sh.nr && sh.lo[k] <= u <= #[trigger] (sh.lo[k] + sh.w[k]) {
                        let k = choose|k: int| 0 <= k < sh.nr && sh.lo[k] <= u <= #[trigger] (sh.lo[k] + sh.w[k]);
                        assert(rs@[k].0 <= u <= rs@[k].1);
                    }
                }
            }
        }
    }
    let mut run = Disp { eq: false, common: 0, list: Vec::new() };
    if blk.run.len() > 0 {
        let mut to: Vec<usize> = Vec::with_capacity(cc);
        let mut c: usize = 0;
        while c < cc
            invariant
                c <= cc <= 256,
                *blk == blkv,
                to@.len() == c,
                forall|k: int| 0 <= k < c ==> #[trigger] to@[k] == (if blkv.run@.contains(k as u8) { 0usize } else { 1usize }),
            decreases cc - c,
        {
            to.push(if has(&blk.run, c as u8) {
                0
            } else {
                1
            });
            c += 1;
        }
        run = dispatch::plan(&to, Ghost(2));
    }
    proof {
        reveal(run_plan);
    }
    (lo, w, exit, run)
}

/// Block `b`'s layout, as `a64::block` lays it out.
#[verifier::spinoff_prover]
fn plan(p: &Program, b: usize, cc: usize) -> (r: Option<Plan>)
    requires
        p.wf(),
        b < p.blocks@.len(),
        1 <= cc <= 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] p.classes@[u] as int) < cc,
    ensures
        r matches Some(pl) ==> plan_ok(*p, b as int, cc as int, pl),
{
    let blk = &p.blocks[b];
    let wd = p.width32();
    if b == 0 && stops(blk) {
        return Some(Plan {
            stop: true,
            lo: Vec::new(),
            w: Vec::new(),
            exit: false,
            run: Disp { eq: false, common: 0, list: Vec::new() },
            step: Disp { eq: false, common: 0, list: Vec::new() },
            h: 0,
            g: 0,
            next: 0,
            at: 0,
            a: 0,
            epos: Vec::new(),
            end: 0,
            len: 1,
        });
    }
    let n = p.slots;
    let (lo, w, exit, run) = plan_run(p, blk, cc);
    let ghost blkv = *blk;
    proof {
        reveal(run_plan);
    }
    let na = blk.arms.len();
    let mut to: Vec<usize> = Vec::with_capacity(cc);
    let mut c: usize = 0;
    while c < cc
        invariant
            c <= cc <= 256,
            to@.len() == c,
            na == blkv.arms@.len(),
            *blk == blkv,
            forall|k: int| 0 <= k < c ==> #[trigger] to@[k] as int == arm_of(blkv, k as u8, 0) && to@[k] <= na,
        decreases cc - c,
    {
        to.push(arm_index(blk, c as u8));
        c += 1;
    }
    let step = dispatch::plan(&to, Ghost(na as int + 1));
    let rd = if blk.run.len() > 0 {
        dispatch::size(&run)
    } else {
        0
    };
    let nr = lo.len();
    let (g, h) = if nr > 0 {
        (4 + rd, 4 + rd + 1 + 5 * nr + 11)
    } else {
        (0, 0)
    };
    let next = h + 4 + rd;
    let at = if blk.run.len() > 0 {
        next + 2
    } else {
        h + 4
    };
    let a = at + recpart_len(blk.record, n);
    let def = a + dispatch::size(&step);
    let mut epos: Vec<usize> = Vec::with_capacity(na);
    let mut q = def + edge_len(blk.default, blk.record, wd);
    assert(q <= 3000);
    let mut j: usize = 0;
    while j < na
        invariant
            j <= na == blkv.arms@.len(),
            wd == p.width_spec(),
            *blk == blkv,
            epos@.len() == j,
            q <= EMIT_MAX + 61,
            j > 0 ==> q == epos@[j - 1] + edge_insns(blkv.arms@[j - 1].1, blkv.record, p.newline, p.width_spec() as int, 0, 0, 0).len(),
            j == 0 ==> q == def + edge_insns(blkv.default, blkv.record, p.newline, p.width_spec() as int, 0, 0, 0).len(),
            j > 0 ==> epos@[0] == def + edge_insns(blkv.default, blkv.record, p.newline, p.width_spec() as int, 0, 0, 0).len(),
            forall|k: int| 0 <= k < j - 1 ==> #[trigger] epos@[k + 1] == epos@[k] + edge_insns(blkv.arms@[k].1, blkv.record, p.newline, p.width_spec() as int, 0, 0, 0).len(),
            forall|k: int| 0 <= k < j ==> #[trigger] epos@[k] + edge_insns(blkv.arms@[k].1, blkv.record, p.newline, p.width_spec() as int, 0, 0, 0).len() <= q,
            def + edge_insns(blkv.default, blkv.record, p.newline, p.width_spec() as int, 0, 0, 0).len() <= q,
        decreases na - j,
    {
        // Past the code size limit: `emit` refuses the program.
        if q > EMIT_MAX {
            return None;
        }
        epos.push(q);
        let l = edge_len(blk.arms[j].1, blk.record, wd);
        assert(edge_insns(blkv.arms@[j as int].1, blkv.record, p.newline, p.width_spec() as int, 0, 0, 0).len() == l);
        q += l;
        j += 1;
    }
    epos.push(def);
    let end = q;
    let len = end + endpart_len(blk.end, n);
    let pl = Plan { stop: false, lo, w, exit, run, step, h, g, next, at, a, epos, end, len };
    proof {
        reveal(plan_vec_ok);
        reveal(plan_disp_ok);
        reveal(plan_lay_ok);
    }
    Some(pl)
}



// ---------------------------------------------------------------------
// A block's code, as emitted: each template's facts, with the labels it
// names.

/// The gate (the head and a run dispatch to `g` or `step`), the advance
/// at `g`, and the vector scan `sh` before the scalar loop at `h`.
spec fn gate_facts(is: Seq<Insn>, run: Disp, sh: VShape, h0: int, g: int, h: int, end: int, step: int) -> bool {
    &&& at_code(is, h0, head_insns(h0, end))
    &&& disp_at(is, h0 + 4, run, seq![g as usize, step as usize])
    &&& 0 <= g < is.len() && is[g] == Insn::AddX2
    &&& at_code(is, g + 1, pre_insns(sh))
    &&& at_code(is, g + 1 + 2 * sh.nr, loop_insns(sh, g + 1 + 2 * sh.nr, h))
}

/// The scalar loop at `h`: the head, and with a run its dispatch to `next`
/// or `step` and the loop back at `next`.
spec fn scalar_facts(is: Seq<Insn>, run: Disp, runs: bool, h: int, next: int, step: int, end: int) -> bool {
    &&& at_code(is, h, head_insns(h, end))
    &&& runs ==> disp_at(is, h + 4, run, seq![next as usize, step as usize]) && at_code(is, next, next_insns(next, h))
}

/// Edge `e`'s code at `q`.
spec fn edge_at(is: Seq<Insn>, e: Edge, rec: Option<Record>, nl: u8, wd: int, q: int, heads: Seq<int>, ret: int) -> bool {
    at_code(is, q, edge_insns(e, rec, nl, wd, q, ret, head_of(e, heads, ret)))
}

/// The first `j` arms' edges at `ep`.
spec fn arms_at(is: Seq<Insn>, blk: Block, nl: u8, wd: int, ep: Seq<usize>, heads: Seq<int>, j: int, ret: int) -> bool {
    forall|k: int| 0 <= k < j ==> edge_at(is, (#[trigger] blk.arms@[k]).1, blk.record, nl, wd, ep[k] as int, heads, ret)
}

/// The edges' code positions, absolute: `pl.epos` from the head `h0`.
spec fn eabs(pl: Plan, h0: int) -> Seq<usize> {
    Seq::new(pl.epos@.len(), |k: int| (h0 + pl.epos@[k]) as usize)
}

/// What the code holds of block `b`, laid out as `pl`, from its head `h0`.
spec fn block_facts(is: Seq<Insn>, p: Program, b: int, heads: Seq<int>, pl: Plan, h0: int, ret: int) -> bool {
    let blk = p.blocks@[b];
    let n = p.slots as int;
    let nl = p.newline;
    let wd = p.width_spec() as int;
    let na = blk.arms@.len() as int;
    let ep = eabs(pl, h0);
    if pl.stop {
        at_code(is, h0, seq![Insn::B { imm: rel26(h0, ret) }])
    } else {
        front_facts(is, blk, n, nl, pl, h0) && back_facts(is, blk, n, nl, wd, pl, h0, heads, ret)
    }
}

/// Each block fact holds in any code it starts.
proof fn lemma_block_facts_ext(x: Seq<Insn>, y: Seq<Insn>, p: Program, b: int, heads: Seq<int>, pl: Plan, h0: int, ret: int)
    requires
        0 <= b < p.blocks@.len(),
        block_facts(x, p, b, heads, pl, h0, ret),
        prefix(x, y),
    ensures
        block_facts(y, p, b, heads, pl, h0, ret),
{
    let blk = p.blocks@[b];
    let n = p.slots as int;
    let nl = p.newline;
    let wd = p.width_spec() as int;
    let na = blk.arms@.len() as int;
    let ep = eabs(pl, h0);
    if pl.stop {
        lemma_at_ext(x, y, h0, seq![Insn::B { imm: rel26(h0, ret) }]);
    } else {
        if pl.lo@.len() > 0 {
            lemma_gate_ext(x, y, pl.run, plan_shape(pl), h0, h0 + pl.g, h0 + pl.h, h0 + pl.end, h0 + pl.at);
        }
        lemma_scalar_ext(x, y, pl.run, blk.run@.len() > 0, h0 + pl.h, h0 + pl.next, h0 + pl.at, h0 + pl.end);
        lemma_at_ext(x, y, h0 + pl.at, recpart_insns(blk.record, n, nl, h0 + pl.at));
        lemma_disp_ext(x, y, h0 + pl.a, pl.step, ep);
        lemma_at_ext(x, y, ep[na] as int, edge_insns(blk.default, blk.record, nl, wd, ep[na] as int, ret, head_of(blk.default, heads, ret)));
        lemma_arms_ext(x, y, blk, nl, wd, ep, heads, na, ret);
        lemma_at_ext(x, y, h0 + pl.end, endpart_insns(blk.end, n, nl, h0 + pl.end, ret));
    }
}

/// [`gate_facts`] hold in any code it starts.
proof fn lemma_gate_ext(x: Seq<Insn>, y: Seq<Insn>, run: Disp, sh: VShape, h0: int, g: int, h: int, end: int, step: int)
    requires
        gate_facts(x, run, sh, h0, g, h, end, step),
        prefix(x, y),
    ensures
        gate_facts(y, run, sh, h0, g, h, end, step),
{
    lemma_at_ext(x, y, h0, head_insns(h0, end));
    lemma_disp_ext(x, y, h0 + 4, run, seq![g as usize, step as usize]);
    dispatch::lemma_prefix_at(x, y, g);
    lemma_at_ext(x, y, g + 1, pre_insns(sh));
    lemma_at_ext(x, y, g + 1 + 2 * sh.nr, loop_insns(sh, g + 1 + 2 * sh.nr, h));
}

/// [`scalar_facts`] hold in any code it starts.
proof fn lemma_scalar_ext(x: Seq<Insn>, y: Seq<Insn>, run: Disp, runs: bool, h: int, next: int, step: int, end: int)
    requires
        scalar_facts(x, run, runs, h, next, step, end),
        prefix(x, y),
    ensures
        scalar_facts(y, run, runs, h, next, step, end),
{
    lemma_at_ext(x, y, h, head_insns(h, end));
    if runs {
        lemma_disp_ext(x, y, h + 4, run, seq![next as usize, step as usize]);
        lemma_at_ext(x, y, next, next_insns(next, h));
    }
}

/// [`arms_at`] holds in any code it starts.
proof fn lemma_arms_ext(x: Seq<Insn>, y: Seq<Insn>, blk: Block, nl: u8, wd: int, ep: Seq<usize>, heads: Seq<int>, j: int, ret: int)
    requires
        arms_at(x, blk, nl, wd, ep, heads, j, ret),
        prefix(x, y),
    ensures
        arms_at(y, blk, nl, wd, ep, heads, j, ret),
{
    assert forall|k: int| 0 <= k < j implies edge_at(y, (#[trigger] blk.arms@[k]).1, blk.record, nl, wd, ep[k] as int, heads, ret) by {
        let e = blk.arms@[k].1;
        lemma_at_ext(x, y, ep[k] as int, edge_insns(e, blk.record, nl, wd, ep[k] as int, ret, head_of(e, heads, ret)));
    }
}

/// Every edge of `blk` saves only slots some edge of `p` saves.
#[verifier::opaque]
spec fn blk_saved(blk: Block, p: Program) -> bool {
    &&& blk.default matches Edge::Go { saves, .. } ==> super::saves_in(saves, p)
    &&& forall|j: int| 0 <= j < blk.arms@.len() ==> (#[trigger] blk.arms@[j].1 matches Edge::Go { saves, .. } ==> super::saves_in(saves, p))
}

/// An edge's head is within the code's range for branches.
spec fn heads_ok(blk: Block, heads: Seq<int>, ret: int) -> bool {
    &&& 0 <= ret < EMIT_MAX
    &&& 0 <= head_of(blk.default, heads, ret) < EMIT_MAX
    &&& forall|j: int| 0 <= j < blk.arms@.len() ==> 0 <= #[trigger] head_of(blk.arms@[j].1, heads, ret) < EMIT_MAX
}

/// Emits the gate and the vector scan at `h0`, the end of `is`.
fn emit_gate(
    is: &mut Ops,
    run: &Disp,
    lo: &Vec<u8>,
    w: &Vec<u8>,
    exit: bool,
    g: usize,
    h: usize,
    end: usize,
    step: usize,
    Ghost(p): Ghost<Program>,
    Ghost(cc): Ghost<int>,
)
    requires
        1 <= lo@.len() <= 4,
        w@.len() == lo@.len(),
        shape_wf(vshape(lo@, w@, exit)),
        disp_wf(*run, cc, 2),
        cc <= 256,
        forall|c: int| 0 <= c < cc ==> class_index(p, c),
        g == old(is)@.len() + 4 + dsize(*run),
        h == g + 1 + 5 * lo@.len() + 11,
        h < end < EMIT_MAX,
        h < step < EMIT_MAX,
        all_ok(old(is)@, p),
        old(is).low(),
    ensures
        final(is)@.len() == h,
        prefix(old(is)@, final(is)@),
        final(is).low(),
        all_ok(final(is)@, p),
        gate_facts(final(is)@, *run, vshape(lo@, w@, exit), old(is)@.len() as int, g as int, h as int, end as int, step as int),
{
    let h0 = is.len();
    let ghost sh = vshape(lo@, w@, exit);
    let ghost s0 = is@;
    proof {
        lemma_rel19_wf(h0 + 1, end as int);
        lemma_head_ok(h0 as int, end as int, p);
        lemma_at_cat(is@, head_insns(h0 as int, end as int));
    }
    put_all(is, head_exec(h0, end), Ghost(p));
    let ghost s1 = is@;
    assert forall|j: int| 0 <= j < run.list@.len() implies class_index(p, (#[trigger] run.list@[j]).0 as int) by {}
    dispatch::emit(is, run, &vec![g, step], Ghost(p), Ghost(cc));
    let ghost s2 = is@;
    put(is, Op::IncPos, Ghost(p));
    let ghost s3 = is@;
    emit_vec(is, lo, w, exit, h, Ghost(p));
    proof {
        lemma_prefix_trans(s1, s2, s3);
        lemma_prefix_trans(s1, s3, is@);
        lemma_prefix_trans(s2, s3, is@);
        lemma_prefix_trans(s0, s1, is@);
        lemma_at_ext(s1, is@, h0 as int, head_insns(h0 as int, end as int));
        lemma_disp_ext(s2, is@, h0 + 4, *run, seq![g, step]);
        dispatch::lemma_prefix_at(s3, is@, g as int);
    }
}

/// Emits the vector scan `lo`, `w`, `exit` before the scalar loop at `h`,
/// at the end of `is`.
fn emit_vec(is: &mut Ops, lo: &Vec<u8>, w: &Vec<u8>, exit: bool, h: usize, Ghost(p): Ghost<Program>)
    requires
        1 <= lo@.len() <= 4,
        w@.len() == lo@.len(),
        shape_wf(vshape(lo@, w@, exit)),
        h == old(is)@.len() + 5 * lo@.len() + 11,
        h < EMIT_MAX,
        all_ok(old(is)@, p),
        old(is).low(),
    ensures
        final(is)@.len() == h,
        prefix(old(is)@, final(is)@),
        final(is).low(),
        all_ok(final(is)@, p),
        at_code(final(is)@, old(is)@.len() as int, pre_insns(vshape(lo@, w@, exit))),
        at_code(final(is)@, old(is)@.len() + 2 * lo@.len() as int, loop_insns(vshape(lo@, w@, exit), old(is)@.len() + 2 * lo@.len() as int, h as int)),
{
    let nr = lo.len();
    let ghost sh = vshape(lo@, w@, exit);
    let ghost s3 = is@;
    let top = is.len() + 2 * nr;
    let pre = pre_exec(lo, w);
    proof {
        lemma_pre_ok(sh, p);
        lemma_at_cat(is@, pre@);
    }
    put_all(is, pre, Ghost(p));
    let ghost s4 = is@;
    let lp = loop_exec(exit, nr, top, h);
    proof {
        lemma_loop_ok(sh, top as int, h as int, p);
        lemma_at_cat(is@, lp@);
        lemma_mask_len(sh, nr as int);
    }
    put_all(is, lp, Ghost(p));
    proof {
        lemma_prefix_trans(s3, s4, is@);
        lemma_at_ext(s4, is@, s3.len() as int, pre_insns(sh));
    }
}

/// Emits the scalar loop at `h`, the end of `is`.
fn emit_scalar(
    is: &mut Ops,
    run: &Disp,
    runs: bool,
    next: usize,
    step: usize,
    end: usize,
    Ghost(p): Ghost<Program>,
    Ghost(cc): Ghost<int>,
)
    requires
        runs ==> disp_wf(*run, cc, 2),
        cc <= 256,
        forall|c: int| 0 <= c < cc ==> class_index(p, c),
        runs ==> next == old(is)@.len() + 4 + dsize(*run) && step == next + 2,
        !runs ==> step == old(is)@.len() + 4,
        step < end < EMIT_MAX,
        all_ok(old(is)@, p),
        old(is).low(),
    ensures
        final(is)@.len() == step,
        prefix(old(is)@, final(is)@),
        final(is).low(),
        all_ok(final(is)@, p),
        scalar_facts(final(is)@, *run, runs, old(is)@.len() as int, next as int, step as int, end as int),
{
    let h = is.len();
    let ghost s0 = is@;
    proof {
        lemma_rel19_wf(h + 1, end as int);
        lemma_head_ok(h as int, end as int, p);
        lemma_at_cat(is@, head_insns(h as int, end as int));
    }
    put_all(is, head_exec(h, end), Ghost(p));
    if runs {
        let ghost s1 = is@;
        assert forall|j: int| 0 <= j < run.list@.len() implies class_index(p, (#[trigger] run.list@[j]).0 as int) by {}
        dispatch::emit(is, run, &vec![next, step], Ghost(p), Ghost(cc));
        let ghost s2 = is@;
        proof {
            lemma_rel26_wf(next + 1, h as int);
            lemma_next_ok(next as int, h as int, p);
            lemma_at_cat(is@, next_insns(next as int, h as int));
        }
        put_all(is, next_exec(next, h), Ghost(p));
        proof {
            lemma_prefix_trans(s1, s2, is@);
            lemma_prefix_trans(s0, s1, is@);
            lemma_at_ext(s1, is@, h as int, head_insns(h as int, end as int));
            lemma_disp_ext(s2, is@, h + 4, *run, seq![next, step]);
        }
    }
}

/// Emits the arms' edges of `blk` at `ep`, from the end of `is`.
// `end` is read by the proof, which a plain build erases.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn emit_arms(is: &mut Ops, blk: &Block, nl: u8, wd: u32, ep: &Vec<usize>, heads: &Vec<u32>, end: usize, Ghost(p): Ghost<Program>, ret: usize)
    requires
        wd == p.width_spec(),
        blk_saved(*blk, p),
        nl == p.newline,
        ep@.len() == blk.arms@.len() + 1,
        blk.arms@.len() > 0 ==> ep@[0] == old(is)@.len(),
        blk.arms@.len() == 0 ==> end == old(is)@.len(),
        forall|j: int|
            0 <= j < blk.arms@.len() - 1 ==> #[trigger] ep@[j + 1] == ep@[j] + edge_insns(blk.arms@[j].1, blk.record, nl, wd as int, 0, 0, 0).len(),
        blk.arms@.len() > 0 ==> end == ep@[blk.arms@.len() - 1] + edge_insns(
            blk.arms@[blk.arms@.len() - 1].1,
            blk.record,
            nl,
            wd as int,
            0,
            0,
            0,
        ).len(),
        forall|j: int| 0 <= j < blk.arms@.len() ==> (#[trigger] ep@[j]) + edge_insns(blk.arms@[j].1, blk.record, nl, wd as int, 0, 0, 0).len() <= end,
        end < EMIT_MAX,
        heads_ok(*blk, hs(heads@), ret as int),
        all_ok(old(is)@, p),
        old(is).low(),
    ensures
        final(is)@.len() == end,
        prefix(old(is)@, final(is)@),
        final(is).low(),
        all_ok(final(is)@, p),
        arms_at(final(is)@, *blk, nl, wd as int, ep@, hs(heads@), blk.arms@.len() as int, ret as int),
{
    proof {
        dispatch::lemma_prefix_refl(is@);
    }
    let na = blk.arms.len();
    let mut j: usize = 0;
    while j < na
        invariant
            nl == p.newline,
            wd == p.width_spec(),
            na == blk.arms@.len(),
            j <= na,
            ep@.len() == na + 1,
            forall|j: int| 0 <= j < na - 1 ==> #[trigger] ep@[j + 1] == ep@[j] + edge_insns(blk.arms@[j].1, blk.record, nl, wd as int, 0, 0, 0).len(),
            na > 0 ==> end == ep@[na - 1] + edge_insns(blk.arms@[na - 1].1, blk.record, nl, wd as int, 0, 0, 0).len(),
            forall|j: int| 0 <= j < na ==> (#[trigger] ep@[j]) + edge_insns(blk.arms@[j].1, blk.record, nl, wd as int, 0, 0, 0).len() <= end,
            end < EMIT_MAX,
            blk_saved(*blk, p),
            heads_ok(*blk, hs(heads@), ret as int),
            all_ok(is@, p),
            prefix(old(is)@, is@),
            is.low(),
            j < na ==> is@.len() == ep@[j as int],
            j == na ==> is@.len() == end,
            arms_at(is@, *blk, nl, wd as int, ep@, hs(heads@), j as int, ret as int),
        decreases na - j,
    {
        let ghost v0 = is@;
        let at = ep[j];
        let e = blk.arms[j].1;
        let hd = head_of_exec(e, heads, ret);
        assert(hd == head_of(blk.arms@[j as int].1, hs(heads@), ret as int));
        let ae = edge_exec(e, blk.record, nl, wd, at, ret, hd);
        assert(ae@.len() == edge_insns(e, blk.record, nl, wd as int, 0, 0, 0).len()) by {
            lemma_edge_len_any(e, blk.record, nl, wd as int, at as int, ret as int, hd as int);
        }
        proof {
            reveal(blk_saved);
            lemma_edge_ok(e, blk.record, p, at as int, ret as int, hd as int);
            lemma_at_cat(is@, ae@);
        }
        put_all(is, ae, Ghost(p));
        proof {
            lemma_arms_ext(v0, is@, *blk, nl, wd as int, ep@, hs(heads@), j as int, ret as int);
            lemma_prefix_trans(old(is)@, v0, is@);
            assert(edge_at(is@, blk.arms@[j as int].1, blk.record, nl, wd as int, ep@[j as int] as int, hs(heads@), ret as int));
            if j + 1 < na {
                assert(ep@[j + 1] == ep@[j as int] + edge_insns(blk.arms@[j as int].1, blk.record, nl, wd as int, 0, 0, 0).len());
            }
        }
        j += 1;
    }
}

/// An edge's template has the same length wherever it is and wherever it
/// branches.
pub(crate) proof fn lemma_edge_len_any(e: Edge, rec: Option<Record>, nl: u8, wd: int, q: int, ret: int, head: int)
    ensures
        edge_insns(e, rec, nl, wd as int, q, ret, head).len() == edge_insns(e, rec, nl, wd as int, 0, 0, 0).len(),
{
    match e {
        Edge::Stop => {},
        Edge::Go { looks, saves, wins, .. } => {
            let w = wins_insns(wins, rec, q, ret);
            let w0 = wins_insns(wins, rec, 0, 0);
            assert(w.len() == w0.len());
            lemma_looks_len_any(looks, nl, q + w.len(), ret);
        },
    }
}

/// The looks template has the same length wherever it is and wherever it
/// branches.
proof fn lemma_looks_len_any(lk: u8, nl: u8, q: int, fail: int)
    ensures
        looks_insns(lk, nl, q, fail).len() == looks_insns(lk, nl, 0, 0).len(),
{
    assert forall|q4: int, f: int| #[trigger] word_insns(q4, lk, f).len() == word_insns(0, lk, 0).len() by {
        assert(wcmp_insns(q4 + 10, lk, f).len() == wcmp_insns(10, lk, 0).len());
    }
}

/// The step's record template has the same length wherever it is.
pub(crate) proof fn lemma_recpart_len_any(rec: Option<Record>, n: int, nl: u8, q: int)
    ensures
        recpart_insns(rec, n, nl, q).len() == recpart_insns(rec, n, nl, 0).len(),
{
    match rec {
        None => {},
        Some(r) => if r.looks != 0 {
            let f = q + 1 + looks_insns(r.looks, nl, q + 1, 0).len() + rec_insns(r.saves, n, 0).len() + 1;
            let f0 = 1 + looks_insns(r.looks, nl, 1, 0).len() + rec_insns(r.saves, n, 0).len() + 1;
            lemma_looks_len_any(r.looks, nl, q + 1, f);
            lemma_looks_len_any(r.looks, nl, 1, f0 as int);
        },
    }
}

/// The end template has the same length wherever it is and wherever it
/// branches.
pub(crate) proof fn lemma_endpart_len_any(rec: Option<Record>, n: int, nl: u8, q: int, ret: int)
    ensures
        endpart_insns(rec, n, nl, q, ret).len() == endpart_insns(rec, n, nl, 0, 0).len(),
{
    match rec {
        None => {},
        Some(r) => {
            lemma_looks_len_any(r.looks, nl, q, ret);
        },
    }
}

/// The block's code up to its step's dispatch: the gate and scan, the
/// scalar loop and the record.
spec fn front_facts(is: Seq<Insn>, blk: Block, n: int, nl: u8, pl: Plan, h0: int) -> bool {
    &&& pl.lo@.len() > 0 ==> gate_facts(is, pl.run, plan_shape(pl), h0, h0 + pl.g, h0 + pl.h, h0 + pl.end, h0 + pl.at)
    &&& scalar_facts(is, pl.run, blk.run@.len() > 0, h0 + pl.h, h0 + pl.next, h0 + pl.at, h0 + pl.end)
    &&& at_code(is, h0 + pl.at, recpart_insns(blk.record, n, nl, h0 + pl.at))
}

/// The block's code from its step's dispatch: the dispatch, the edges and
/// the end code.
spec fn back_facts(is: Seq<Insn>, blk: Block, n: int, nl: u8, wd: int, pl: Plan, h0: int, heads: Seq<int>, ret: int) -> bool {
    let na = blk.arms@.len() as int;
    let ep = eabs(pl, h0);
    &&& disp_at(is, h0 + pl.a, pl.step, ep)
    &&& edge_at(is, blk.default, blk.record, nl, wd as int, ep[na] as int, heads, ret)
    &&& arms_at(is, blk, nl, wd as int, ep, heads, na, ret)
    &&& at_code(is, h0 + pl.end, endpart_insns(blk.end, n, nl, h0 + pl.end, ret))
}

/// [`front_facts`] hold in any code it starts.
proof fn lemma_front_ext(x: Seq<Insn>, y: Seq<Insn>, blk: Block, n: int, nl: u8, pl: Plan, h0: int)
    requires
        front_facts(x, blk, n, nl, pl, h0),
        prefix(x, y),
    ensures
        front_facts(y, blk, n, nl, pl, h0),
{
    if pl.lo@.len() > 0 {
        lemma_gate_ext(x, y, pl.run, plan_shape(pl), h0, h0 + pl.g, h0 + pl.h, h0 + pl.end, h0 + pl.at);
    }
    lemma_scalar_ext(x, y, pl.run, blk.run@.len() > 0, h0 + pl.h, h0 + pl.next, h0 + pl.at, h0 + pl.end);
    lemma_at_ext(x, y, h0 + pl.at, recpart_insns(blk.record, n, nl, h0 + pl.at));
}

/// Emits block `blk`'s code up to its step's dispatch, from its head, the
/// end of `is`.
// `cc` is read by the proof, which a plain build erases.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
#[verifier::spinoff_prover]
fn emit_front(is: &mut Ops, blk: &Block, n: u8, nl: u8, Ghost(wd): Ghost<int>, pl: &Plan, cc: usize, Ghost(p): Ghost<Program>)
    requires
        wd == p.width_spec(),
        n as int <= p.width_spec(),
        nl == p.newline,
        !pl.stop,
        1 <= cc <= 256,
        forall|c: int| 0 <= c < cc ==> class_index(p, c),
        plan_lay_ok(*blk, n as int, nl, wd as int, *pl),
        plan_disp_ok(*blk, cc as int, *pl),
        plan_vec_ok(p, *blk, *pl),
        old(is)@.len() >= 4,
        old(is)@.len() + pl.len <= EMIT_MAX,
        all_ok(old(is)@, p),
        old(is).low(),
    ensures
        final(is)@.len() == old(is)@.len() + pl.a,
        prefix(old(is)@, final(is)@),
        final(is).low(),
        all_ok(final(is)@, p),
        front_facts(final(is)@, *blk, n as int, nl, *pl, old(is)@.len() as int),
{
    proof {
        lemma_lay(*blk, n as int, nl, wd as int, *pl);
        lemma_disps(*blk, cc as int, *pl);
        lemma_vec(p, *blk, *pl);
    }
    let h0 = is.len();
    let end = h0 + pl.end;
    let step = h0 + pl.at;
    let ghost s0 = is@;
    if pl.lo.len() > 0 {
        emit_gate(is, &pl.run, &pl.lo, &pl.w, pl.exit, h0 + pl.g, h0 + pl.h, end, step, Ghost(p), Ghost(cc as int));
    } else {
        proof {
            dispatch::lemma_prefix_refl(is@);
        }
    }
    let ghost s1 = is@;
    emit_scalar(is, &pl.run, blk.run.len() > 0, h0 + pl.next, step, end, Ghost(p), Ghost(cc as int));
    let ghost s2 = is@;
    emit_recpart(is, blk, n, nl, step, Ghost(p));
    proof {
        lemma_front_parts(s0, s1, s2, is@, *blk, *pl, h0 as int, end as int, step as int);
    }
}

/// [`emit_front`]'s gate and scalar loop facts, kept as the record's code
/// follows them. Its own lemma, so `emit_front`'s proof stays within its
/// rlimit.
proof fn lemma_front_parts(s0: Seq<Insn>, s1: Seq<Insn>, s2: Seq<Insn>, f: Seq<Insn>, blk: Block, pl: Plan, h0: int, end: int, step: int)
    requires
        prefix(s0, s1),
        prefix(s1, s2),
        prefix(s2, f),
        pl.lo@.len() > 0 ==> gate_facts(s1, pl.run, plan_shape(pl), h0, h0 + pl.g, h0 + pl.h, end, step),
        scalar_facts(s2, pl.run, blk.run@.len() > 0, h0 + pl.h, h0 + pl.next, step, end),
    ensures
        prefix(s0, f),
        pl.lo@.len() > 0 ==> gate_facts(f, pl.run, plan_shape(pl), h0, h0 + pl.g, h0 + pl.h, end, step),
        scalar_facts(f, pl.run, blk.run@.len() > 0, h0 + pl.h, h0 + pl.next, step, end),
{
    lemma_prefix_trans(s1, s2, f);
    lemma_prefix_trans(s0, s1, f);
    if pl.lo@.len() > 0 {
        lemma_gate_ext(s1, f, pl.run, plan_shape(pl), h0, h0 + pl.g, h0 + pl.h, end, step);
    }
    lemma_scalar_ext(s2, f, pl.run, blk.run@.len() > 0, h0 + pl.h, h0 + pl.next, step, end);
}

/// Emits the step's record template ([`recpart_insns`]) at `step`, the end
/// of `is`. Its own function, so `emit_front`'s proof stays within its
/// rlimit.
fn emit_recpart(is: &mut Ops, blk: &Block, n: u8, nl: u8, step: usize, Ghost(p): Ghost<Program>)
    requires
        n as int <= p.width_spec(),
        nl == p.newline,
        step < 0x7D00,
        all_ok(old(is)@, p),
        old(is).low(),
    ensures
        final(is)@ == old(is)@ + recpart_insns(blk.record, n as int, nl, step as int),
        recpart_insns(blk.record, n as int, nl, step as int).len() == recpart_insns(blk.record, n as int, nl, 0).len(),
        at_code(final(is)@, old(is)@.len() as int, recpart_insns(blk.record, n as int, nl, step as int)),
        all_ok(final(is)@, p),
        prefix(old(is)@, final(is)@),
        final(is).low(),
{
    let rp = recpart_exec(blk.record, n, nl, step);
    proof {
        lemma_recpart_ok(blk.record, n as int, p, step as int);
        lemma_recpart_len_any(blk.record, n as int, nl, step as int);
        lemma_at_cat(is@, rp@);
    }
    put_all(is, rp, Ghost(p));
}

/// Emits block `blk`'s code from its step's dispatch, at the end of `is`,
/// with the block's head at `h0` and its edges at `ep`.
#[verifier::spinoff_prover]
// `cc` is read by the proof, which a plain build erases.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn emit_back(is: &mut Ops, blk: &Block, n: u8, nl: u8, wd: u32, pl: &Plan, h0: usize, ep: &Vec<usize>, heads: &Vec<u32>, cc: usize, Ghost(p): Ghost<Program>, ret: usize)
    requires
        wd == p.width_spec(),
        blk_saved(*blk, p),
        n as int <= p.width_spec(),
        nl == p.newline,
        !pl.stop,
        1 <= cc <= 256,
        forall|c: int| 0 <= c < cc ==> class_index(p, c),
        plan_lay_ok(*blk, n as int, nl, wd as int, *pl),
        plan_disp_ok(*blk, cc as int, *pl),
        old(is)@.len() == h0 + pl.a,
        h0 >= 4,
        h0 + pl.len <= EMIT_MAX,
        ep@ == eabs(*pl, h0 as int),
        all_ok(old(is)@, p),
        heads_ok(*blk, hs(heads@), ret as int),
        old(is).low(),
    ensures
        final(is)@.len() == h0 + pl.len,
        prefix(old(is)@, final(is)@),
        final(is).low(),
        all_ok(final(is)@, p),
        back_facts(final(is)@, *blk, n as int, nl, wd as int, *pl, h0 as int, hs(heads@), ret as int),
{
    proof {
        lemma_lay(*blk, n as int, nl, wd as int, *pl);
        lemma_lay_arms(*blk, n as int, nl, wd as int, *pl, h0 as int);
        lemma_disps(*blk, cc as int, *pl);
    }
    let ghost hh = hs(heads@);
    let na = blk.arms.len();
    let end = h0 + pl.end;
    let ghost s3 = is@;
    assert forall|j: int| 0 <= j < pl.step.list@.len() implies class_index(p, (#[trigger] pl.step.list@[j]).0 as int) by {}
    dispatch::emit(is, &pl.step, ep, Ghost(p), Ghost(cc as int));
    let ghost s4 = is@;
    let def = ep[na];
    let hd = head_of_exec(blk.default, heads, ret);
    let de = edge_exec(blk.default, blk.record, nl, wd, def, ret, hd);
    proof {
        reveal(blk_saved);
        lemma_edge_ok(blk.default, blk.record, p, def as int, ret as int, hd as int);
        lemma_edge_len_any(blk.default, blk.record, nl, wd as int, def as int, ret as int, hd as int);
        lemma_at_cat(is@, de@);
    }
    put_all(is, de, Ghost(p));
    let ghost s5 = is@;
    emit_arms(is, blk, nl, wd, ep, heads, end, Ghost(p), ret);
    let ghost s6 = is@;
    let en = endpart_exec(blk.end, n, nl, end, ret);
    proof {
        lemma_endpart_ok(blk.end, n as int, p, end as int, ret as int);
        lemma_endpart_len_any(blk.end, n as int, nl, end as int, ret as int);
        lemma_at_cat(is@, en@);
    }
    put_all(is, en, Ghost(p));
    proof {
        let f = is@;
        lemma_prefix_trans(s5, s6, f);
        lemma_prefix_trans(s4, s5, f);
        lemma_prefix_trans(s3, s4, f);
        lemma_disp_ext(s4, f, h0 + pl.a, pl.step, ep@);
        lemma_at_ext(s5, f, def as int, edge_insns(blk.default, blk.record, nl, wd as int, def as int, ret as int, head_of(blk.default, hh, ret as int)));
        lemma_arms_ext(s6, f, *blk, nl, wd as int, ep@, hh, na as int, ret as int);
    }
}

/// Emits block `b` at its head, the end of `is`, from its layout `pl`,
/// pinning its loop heads' facts.
fn emit_block(
    is: &mut Ops,
    p: &Program,
    b: usize,
    pl: &Plan,
    heads: &Vec<u32>,
    cc: usize, ret: usize)
    requires
        p.slots <= 32,
        b < p.blocks@.len(),
        1 <= cc <= 256,
        forall|c: int| 0 <= c < cc ==> class_index(*p, c),
        plan_ok(*p, b as int, cc as int, *pl),
        old(is)@.len() >= 4,
        old(is)@.len() + pl.len <= EMIT_MAX,
        all_ok(old(is)@, *p),
        heads_ok(p.blocks@[b as int], hs(heads@), ret as int),
        old(is).low(),
    ensures
        final(is)@.len() == old(is)@.len() + pl.len,
        prefix(old(is)@, final(is)@),
        final(is).low(),
        all_ok(final(is)@, *p),
        block_facts(final(is)@, *p, b as int, hs(heads@), *pl, old(is)@.len() as int, ret as int),
{
    let ghost gp = *p;
    let blk = &p.blocks[b];
    let h0 = is.len();
    if pl.stop {
        proof {
            lemma_rel26_wf(h0 as int, ret as int);
            lemma_at_cat(is@, seq![Insn::B { imm: rel26(h0 as int, ret as int) }]);
            reveal(all_ok);
        }
        put(is, Op::Jump { imm: rel26_exec(h0, ret) }, Ghost(gp));
        assert(is@ =~= old(is)@ + seq![Insn::B { imm: rel26(h0 as int, ret as int) }]);
        return;
    }
    proof {
        lemma_lay(*blk, p.slots as int, p.newline, p.width_spec() as int, *pl);
    }
    let ep = abs_positions(&pl.epos, h0, Ghost(pl.end as int));
    assert(ep@ =~= eabs(*pl, h0 as int));
    let ghost s0 = is@;
    emit_front(is, blk, p.slots, p.newline, Ghost(gp.width_spec() as int), pl, cc, Ghost(gp));
    let ghost s1 = is@;
    proof {
        super::lemma_block_saves(gp, b as int);
        reveal(blk_saved);
    }
    emit_back(is, blk, p.slots, p.newline, p.width32(), pl, h0, &ep, heads, cc, Ghost(gp), ret);
    proof {
        lemma_prefix_trans(s0, s1, is@);
        lemma_front_ext(s1, is@, *blk, p.slots as int, p.newline, *pl, h0 as int);
    }
}



/// The labels' arithmetic a layout gives.
proof fn lemma_lay(blk: Block, n: int, nl: u8, wd: int, pl: Plan)
    requires
        plan_lay_ok(blk, n, nl, wd, pl),
    ensures
        ({
            let nr = pl.lo@.len() as int;
            let rd = if blk.run@.len() > 0 { dsize(pl.run) } else { 0 };
            let na = blk.arms@.len() as int;
            let dl = edge_insns(blk.default, blk.record, nl, wd, 0, 0, 0).len() as int;
            &&& nr > 0 ==> pl.g == 4 + rd && pl.h == pl.g + 1 + 5 * nr + 11
            &&& nr == 0 ==> pl.h == 0
            &&& pl.next == pl.h + 4 + rd
            &&& pl.at == if blk.run@.len() > 0 { pl.next + 2 } else { pl.h + 4 }
            &&& pl.a == pl.at + recpart_insns(blk.record, n, nl, 0).len()
            &&& pl.epos@.len() == na + 1
            &&& pl.epos@[na] == pl.a + dsize(pl.step)
            &&& pl.epos@[na] + dl <= pl.end
            &&& na > 0 ==> pl.epos@[0] == pl.epos@[na] + dl
            &&& na == 0 ==> pl.end == pl.epos@[na] + dl
            &&& pl.len == pl.end + endpart_insns(blk.end, n, nl, 0, 0).len()
            &&& pl.len <= 0x8000
            &&& forall|k: int| 0 <= k <= na ==> #[trigger] pl.epos@[k] <= pl.end
        }),
{
    reveal(plan_lay_ok);
    let na = blk.arms@.len() as int;
    assert forall|k: int| 0 <= k <= na implies #[trigger] pl.epos@[k] <= pl.end by {
        if k < na {
            assert(pl.epos@[k] + edge_insns(blk.arms@[k].1, blk.record, nl, wd, 0, 0, 0).len() <= pl.end);
        }
    }
}

/// The arms' positions a layout gives, from the head `h0`.
proof fn lemma_lay_arms(blk: Block, n: int, nl: u8, wd: int, pl: Plan, h0: int)
    requires
        plan_lay_ok(blk, n, nl, wd, pl),
        0 <= h0,
        h0 + pl.len <= EMIT_MAX,
    ensures
        ({
            let ep = eabs(pl, h0);
            let na = blk.arms@.len() as int;
            let end = h0 + pl.end;
            &&& ep.len() == na + 1
            &&& forall|j: int| 0 <= j < na - 1 ==> #[trigger] ep[j + 1] == ep[j] + edge_insns(blk.arms@[j].1, blk.record, nl, wd, 0, 0, 0).len()
            &&& na > 0 ==> end == ep[na - 1] + edge_insns(blk.arms@[na - 1].1, blk.record, nl, wd, 0, 0, 0).len()
            &&& forall|j: int| 0 <= j < na ==> (#[trigger] ep[j]) + edge_insns(blk.arms@[j].1, blk.record, nl, wd, 0, 0, 0).len() <= end
        }),
{
    reveal(plan_lay_ok);
    let na = blk.arms@.len() as int;
    let ep = eabs(pl, h0);
    assert forall|k: int| 0 <= k <= na implies #[trigger] pl.epos@[k] <= pl.end by {
        if k < na {
            assert(pl.epos@[k] + edge_insns(blk.arms@[k].1, blk.record, nl, wd, 0, 0, 0).len() <= pl.end);
        }
    }
    assert forall|j: int| 0 <= j < na - 1 implies #[trigger] ep[j + 1] == ep[j] + edge_insns(blk.arms@[j].1, blk.record, nl, wd, 0, 0, 0).len() by {
        assert(pl.epos@[j + 1] == pl.epos@[j] + edge_insns(blk.arms@[j].1, blk.record, nl, wd, 0, 0, 0).len());
        assert(pl.epos@[j + 1] <= pl.end);
    }
    assert forall|j: int| 0 <= j < na implies (#[trigger] ep[j]) + edge_insns(blk.arms@[j].1, blk.record, nl, wd, 0, 0, 0).len() <= h0 + pl.end by {
        assert(pl.epos@[j] + edge_insns(blk.arms@[j].1, blk.record, nl, wd, 0, 0, 0).len() <= pl.end);
    }
}

/// The dispatches a layout gives.
proof fn lemma_disps(blk: Block, cc: int, pl: Plan)
    requires
        plan_disp_ok(blk, cc, pl),
    ensures
        blk.run@.len() > 0 ==> disp_wf(pl.run, cc, 2) && dsize(pl.run) <= 3 * cc,
        disp_wf(pl.step, cc, blk.arms@.len() + 1 as int),
        dsize(pl.step) <= 3 * cc,
{
    reveal(plan_disp_ok);
}

/// The vector scan a layout gives.
proof fn lemma_vec(p: Program, blk: Block, pl: Plan)
    requires
        plan_vec_ok(p, blk, pl),
    ensures
        pl.lo@.len() <= VECTOR_RANGES,
        pl.w@.len() == pl.lo@.len(),
        pl.lo@.len() > 0 ==> blk.run@.len() > 0 && shape_wf(plan_shape(pl)),
{
    reveal(plan_vec_ok);
}

/// `epos` from `h0`.
fn abs_positions(epos: &Vec<usize>, h0: usize, Ghost(bound): Ghost<int>) -> (ep: Vec<usize>)
    requires
        forall|k: int| 0 <= k < epos@.len() ==> #[trigger] epos@[k] <= bound,
        h0 + bound <= EMIT_MAX,
    ensures
        ep@ == Seq::new(epos@.len(), |k: int| (h0 + epos@[k]) as usize),
{
    let mut ep: Vec<usize> = Vec::with_capacity(epos.len());
    let mut k: usize = 0;
    while k < epos.len()
        invariant
            k <= epos@.len(),
            ep@.len() == k,
            forall|k: int| 0 <= k < epos@.len() ==> #[trigger] epos@[k] <= bound,
            h0 + bound <= EMIT_MAX,
            forall|i: int| 0 <= i < k ==> #[trigger] ep@[i] == (h0 + epos@[i]) as usize,
        decreases epos@.len() - k,
    {
        ep.push(h0 + epos[k]);
        k += 1;
    }
    assert(ep@ =~= Seq::new(epos@.len(), |k: int| (h0 + epos@[k]) as usize));
    ep
}


/// A block's head template is [`all_ok`].
proof fn lemma_head_ok(h: int, end: int, p: Program)
    ensures
        all_ok(head_insns(h, end), p),
{
    reveal(all_ok);
    lemma_rel19_wf(h + 1, end);
}

/// The run's loop back is [`all_ok`].
proof fn lemma_next_ok(q: int, h: int, p: Program)
    ensures
        all_ok(next_insns(q, h), p),
{
    reveal(all_ok);
    lemma_rel26_wf(q + 1, h);
}


// ---------------------------------------------------------------------
// The code a block's facts describe meets `sim::block_ok` (JS3).

/// An instruction the class walk stops at, whatever the flags.
pub(crate) open spec fn plain(i: Insn) -> bool {
    match i {
        Insn::BCond { .. } => false,
        Insn::B { .. } => false,
        Insn::CmpImm { n, .. } => n != 9,
        _ => true,
    }
}

/// The walks stop at a plain instruction.
proof fn lemma_land(is: Seq<Insn>, t: int, c: int, f: nat, stop: int)
    requires
        0 <= t < is.len(),
        t != stop,
        plain(is[t]),
        f >= 1,
    ensures
        forall|fa: int, fb: int| #[trigger] walk_s(is, t, c, fa, fb, f, stop) == Some(t),
        walk0_s(is, t, c, f, stop) == Some(t),
{
}

/// The walks stop at their stop.
proof fn lemma_land_stop(is: Seq<Insn>, t: int, c: int, f: nat)
    requires
        0 <= t < is.len(),
        f >= 1,
    ensures
        forall|fa: int, fb: int| #[trigger] walk_s(is, t, c, fa, fb, f, t) == Some(t),
        walk0_s(is, t, c, f, t) == Some(t),
{
}

/// The walks follow a `b` to a plain instruction.
proof fn lemma_land_b(is: Seq<Insn>, t: int, r: int, c: int, f: nat, stop: int)
    requires
        is.len() <= 0x8000,
        0 <= t < is.len(),
        0 <= r < is.len(),
        t != stop,
        r != stop,
        is[t] == (Insn::B { imm: rel26(t, r) }),
        plain(is[r]),
        f >= 2,
    ensures
        forall|fa: int, fb: int| #[trigger] walk_s(is, t, c, fa, fb, f, stop) == Some(r),
        walk0_s(is, t, c, f, stop) == Some(r),
{
    lemma_rel26(t, r);
    assert forall|fa: int, fb: int| #[trigger] walk_s(is, t, c, fa, fb, f, stop) == Some(r) by {
        assert(walk_s(is, t, c, fa, fb, f, stop) == walk_s(is, r, c, fa, fb, (f - 1) as nat, stop));
    }
    assert(walk0_s(is, t, c, f, stop) == walk0_s(is, r, c, (f - 1) as nat, stop));
}

/// An edge that does not stop at once starts with a plain instruction.
proof fn lemma_edge_first(e: Edge, rec: Option<Record>, nl: u8, wd: int, q: int, ret: int, head: int)
    requires
        !stops_at_once(e, rec),
    ensures
        edge_insns(e, rec, nl, wd, q, ret, head).len() > 0,
        plain(edge_insns(e, rec, nl, wd, q, ret, head)[0]),
{
    match e {
        Edge::Stop => {},
        Edge::Go { looks, saves, wins, .. } => {
            let w = wins_insns(wins, rec, q, ret);
            let q1 = q + w.len();
            let l = part(looks != 0, looks_insns(looks, nl, q1, ret));
            let q2 = q1 + l.len();
            let s = save_insns(saves, 0, wd);
            let q3 = q2 + s.len();
            let t = seq![Insn::AddX2, Insn::B { imm: rel26(q3 + 1, head) }];
            let all = w + l + s + t;
            assert(edge_insns(e, rec, nl, wd, q, ret, head) == all);
            if w.len() > 0 {
                assert(all[0] == w[0]);
            } else if l.len() > 0 {
                assert(all[0] == l[0]);
            } else if s.len() > 0 {
                assert(all[0] == s[0]);
                super::sim::lemma_save_len(saves, 0, wd);
                lemma_save_first(saves, 0, wd);
            } else {
                assert(all[0] == t[0]);
            }
        },
    }
}

/// The save template's instructions are all stores.
proof fn lemma_save_first(saves: u32, k: int, wd: int)
    requires
        0 <= k,
    ensures
        save_insns(saves, k, wd).len() > 0 ==> save_insns(saves, k, wd)[0] is StrX2,
    decreases wd - k,
{
    if k < wd && !super::sim::bit(saves, k) {
        lemma_save_first(saves, k + 1, wd);
    }
}

/// A walk of the code that ends, ends there with all its fuel.
proof fn lemma_full_fuel(is: Seq<Insn>, q: int, c: int, f: nat, stop: int, r: int)
    requires
        walk0_s(is, q, c, f, stop) == Some(r),
        f <= is.len(),
    ensures
        walk0_s(is, q, c, is.len() as nat, stop) == Some(r),
{
    dispatch::lemma_walk0_s_mono(is, q, c, f, is.len() as nat, stop);
}

/// A gated block's gate and scan meet `vsim::gate_ok`.
proof fn lemma_gate(is: Seq<Insn>, p: Program, blk: Block, pl: Plan, h0: int, cc: int)
    requires
        h0 + pl.end < EMIT_MAX,
        is.len() <= 0x8000,
        !pl.stop,
        pl.lo@.len() > 0,
        plan_vec_ok(p, blk, pl),
        plan_disp_ok(blk, cc, pl),
        cc <= 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] p.classes@[u] as int) < cc,
        gate_facts(is, pl.run, plan_shape(pl), h0, h0 + pl.g, h0 + pl.h, h0 + pl.end, h0 + pl.at),
        pl.g == 4 + dsize(pl.run),
        pl.h == pl.g + 1 + 5 * pl.lo@.len() + 11,
        pl.h < pl.at < pl.end,
        0 <= h0,
        h0 + pl.end < is.len(),
    ensures
        gate_ok(is, p, blk, h0, h0 + pl.h, h0 + pl.end, h0 + pl.at),
{
    reveal(plan_vec_ok);
    reveal(plan_disp_ok);
    let g = h0 + pl.g;
    let h = h0 + pl.h;
    let step = h0 + pl.at;
    let sh = plan_shape(pl);
    let pos = seq![g as usize, step as usize];
    assert(pos_ok(pos)) by {
        assert(pos[0] == g && pos[1] == step);
    }
    assert(vec_code(is, p, blk, g + 1, h, sh));
    assert forall|u: int|
        0 <= u < 256 implies #[trigger] walk0_s(is, h0 + 4, p.classes@[u] as int, is.len() as nat, step) == Some(
        if blk.run@.contains(p.classes@[u]) {
            g
        } else {
            step
        },
    ) by {
        let c = p.classes@[u] as int;
        assert((c as u8) == p.classes@[u]);
        lemma_land(is, g, c, 2, step);
        lemma_land_stop(is, step, c, 2);
        let r = if blk.run@.contains(p.classes@[u]) { g } else { step };
        assert(dispatch::target(pl.run, c) == (if blk.run@.contains(c as u8) { 0usize } else { 1usize }));
        dispatch::lemma_walk0(is, h0 + 4, pl.run, pos, cc, c, 2, step, r);
        lemma_full_fuel(is, h0 + 4, c, (2 + dsize(pl.run)) as nat, step, r);
    }
    assert(gate_code(is, p, blk, h0, g, h, h0 + pl.end, step));
}

/// A block's scalar loop meets `sim::run_ok`.
proof fn lemma_run(is: Seq<Insn>, p: Program, blk: Block, pl: Plan, h0: int, cc: int)
    requires
        h0 + pl.end < EMIT_MAX,
        is.len() <= 0x8000,
        !pl.stop,
        plan_disp_ok(blk, cc, pl),
        cc <= 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] p.classes@[u] as int) < cc,
        scalar_facts(is, pl.run, blk.run@.len() > 0, h0 + pl.h, h0 + pl.next, h0 + pl.at, h0 + pl.end),
        pl.next == pl.h + 4 + (if blk.run@.len() > 0 { dsize(pl.run) } else { 0 }),
        pl.at == if blk.run@.len() > 0 { pl.next + 2 } else { pl.h + 4 },
        pl.at < pl.end,
        4 <= h0,
        h0 + pl.end < is.len(),
    ensures
        run_ok(is, p, blk, h0 + pl.h, h0 + pl.end, h0 + pl.next, h0 + pl.at),
{
    reveal(plan_disp_ok);
    lemma_run_at(is, p, blk, pl.run, h0 + pl.h, h0 + pl.next, h0 + pl.at, h0 + pl.end, cc);
}

/// A scalar loop at `h` with run dispatch `run` meets `sim::run_ok`.
proof fn lemma_run_at(is: Seq<Insn>, p: Program, blk: Block, run: Disp, h: int, next: int, step: int, end: int, cc: int)
    requires
        is.len() <= 0x8000,
        blk.run@.len() > 0 ==> disp_wf(run, cc, 2) && forall|c: int|
            0 <= c < cc ==> #[trigger] dispatch::target(run, c) == (if blk.run@.contains(c as u8) { 0usize } else { 1usize }),
        cc <= 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] p.classes@[u] as int) < cc,
        scalar_facts(is, run, blk.run@.len() > 0, h, next, step, end),
        next == h + 4 + (if blk.run@.len() > 0 { dsize(run) } else { 0 }),
        step == if blk.run@.len() > 0 { next + 2 } else { h + 4 },
        0 <= h,
        step < end < is.len(),
        end < EMIT_MAX,
    ensures
        run_ok(is, p, blk, h, end, next, step),
{
    if blk.run@.len() > 0 {
        assert(dsize(run) >= 0) by {
            reveal_with_fuel(dispatch::tsize, 1);
        }
        let pos = seq![next as usize, step as usize];
        assert(pos_ok(pos)) by {
            assert(pos[0] == next && pos[1] == step);
        }
        assert(is[next + 0] == next_insns(next, h)[0]);
        assert forall|u: int|
            0 <= u < 256 implies (#[trigger] walk0_s(is, h + 4, p.classes@[u] as int, is.len() as nat, step) == Some(
            if blk.run@.contains(p.classes@[u]) {
                next
            } else {
                step
            },
        ) || blk.run@.len() == 0) by {
            let c = p.classes@[u] as int;
            assert((c as u8) == p.classes@[u]);
            lemma_land(is, next, c, 2, step);
            lemma_land_stop(is, step, c, 2);
            let r = if blk.run@.contains(p.classes@[u]) { next } else { step };
            dispatch::lemma_walk0(is, h + 4, run, pos, cc, c, 2, step, r);
            lemma_full_fuel(is, h + 4, c, (2 + dsize(run)) as nat, step, r);
        }
    }
}

/// One class's edge: the step dispatch at `a` sends class `cl` to its
/// edge's code at `t`, which meets `sim::edge_ok`.
proof fn lemma_edge_class(
    is: Seq<Insn>,
    p: Program,
    blk: Block,
    heads: Seq<int>,
    d: Disp,
    ep: Seq<usize>,
    a: int,
    cc: int,
    cl: u8, ret: int)
    requires
        is.len() <= 0x8000,
        0 <= ret < is.len(),
        plain(is[ret]),
        disp_at(is, a, d, ep),
        disp_wf(d, cc, ep.len() as int),
        pos_ok(ep),
        cc <= 256,
        (cl as int) < cc,
        4 <= a,
        a + dsize(d) <= is.len(),
        a + dsize(d) <= ep[dispatch::target(d, cl as int) as int] < is.len(),
        edge_at(is, edge_spec(blk, cl), blk.record, p.newline, p.width_spec() as int, ep[dispatch::target(d, cl as int) as int] as int, heads, ret),
        0 <= head_of(edge_spec(blk, cl), heads, ret) < is.len(),
    ensures
        edge_ok(is, p, blk, cl, a, heads, ret),
{
    let c = cl as int;
    let e = edge_spec(blk, cl);
    let t = ep[dispatch::target(d, c) as int] as int;
    let tl = edge_insns(e, blk.record, p.newline, p.width_spec() as int, t, ret, head_of(e, heads, ret));
    let r = if stops_at_once(e, blk.record) { ret } else { t };
    assert(is[t + 0] == tl[0]);
    if stops_at_once(e, blk.record) {
        assert(tl[0] == (Insn::B { imm: rel26(t, ret) }));
        lemma_land_b(is, t, ret, c, 2, -1);
    } else {
        lemma_edge_first(e, blk.record, p.newline, p.width_spec() as int, t, ret, head_of(e, heads, ret));
        lemma_land(is, t, c, 2, -1);
    }
    dispatch::lemma_walk0(is, a, d, ep, cc, c, 2, -1, r);
    lemma_full_fuel(is, a, c, (2 + dsize(d)) as nat, -1, r);
    dispatch::lemma_walk0_s_free(is, a, c, is.len() as nat);
}

/// A block's step dispatch and edges meet `sim::edge_ok` for every class
/// outside its run.
#[verifier::spinoff_prover]
proof fn lemma_edges(is: Seq<Insn>, p: Program, b: int, heads: Seq<int>, pl: Plan, h0: int, cc: int, ret: int)
    requires
        is.len() <= 0x8000,
        0 <= b < p.blocks@.len(),
        !pl.stop,
        plan_disp_ok(p.blocks@[b], cc, pl),
        plan_lay_ok(p.blocks@[b], p.slots as int, p.newline, p.width_spec() as int, pl),
        cc <= 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] p.classes@[u] as int) < cc,
        back_facts(is, p.blocks@[b], p.slots as int, p.newline, p.width_spec() as int, pl, h0, heads, ret),
        0 <= ret < is.len(),
        plain(is[ret]),
        4 <= h0,
        h0 + pl.len <= is.len(),
        h0 + pl.len <= EMIT_MAX,
        0 <= head_of(p.blocks@[b].default, heads, ret) < is.len(),
        forall|j: int| 0 <= j < p.blocks@[b].arms@.len() ==> 0 <= #[trigger] head_of(p.blocks@[b].arms@[j].1, heads, ret) < is.len(),
    ensures
        forall|u: int|
            0 <= u < 256 && !p.blocks@[b].run@.contains(#[trigger] p.classes@[u]) ==> edge_ok(
                is,
                p,
                p.blocks@[b],
                p.classes@[u],
                h0 + pl.a,
                heads,
                ret,
            ),
{
    assert forall|u: int|
        0 <= u < 256 && !p.blocks@[b].run@.contains(#[trigger] p.classes@[u]) implies edge_ok(
        is,
        p,
        p.blocks@[b],
        p.classes@[u],
        h0 + pl.a,
        heads,
        ret,
    ) by {
        lemma_edge_u(is, p, b, heads, pl, h0, cc, ret, u);
    }
}

/// [`lemma_edges`] for one class `p.classes@[u]` outside the block's run:
/// a lemma of its own (#2036), so that the quantifier over the classes
/// does not carry each class's proof.
#[verifier::spinoff_prover]
proof fn lemma_edge_u(is: Seq<Insn>, p: Program, b: int, heads: Seq<int>, pl: Plan, h0: int, cc: int, ret: int, u: int)
    requires
        is.len() <= 0x8000,
        0 <= b < p.blocks@.len(),
        !pl.stop,
        plan_disp_ok(p.blocks@[b], cc, pl),
        plan_lay_ok(p.blocks@[b], p.slots as int, p.newline, p.width_spec() as int, pl),
        cc <= 256,
        forall|v: int| 0 <= v < 256 ==> (#[trigger] p.classes@[v] as int) < cc,
        back_facts(is, p.blocks@[b], p.slots as int, p.newline, p.width_spec() as int, pl, h0, heads, ret),
        0 <= ret < is.len(),
        plain(is[ret]),
        4 <= h0,
        h0 + pl.len <= is.len(),
        h0 + pl.len <= EMIT_MAX,
        0 <= head_of(p.blocks@[b].default, heads, ret) < is.len(),
        forall|j: int| 0 <= j < p.blocks@[b].arms@.len() ==> 0 <= #[trigger] head_of(p.blocks@[b].arms@[j].1, heads, ret) < is.len(),
        0 <= u < 256,
        !p.blocks@[b].run@.contains(p.classes@[u]),
    ensures
        edge_ok(is, p, p.blocks@[b], p.classes@[u], h0 + pl.a, heads, ret),
{
    let blk = p.blocks@[b];
    let nl = p.newline;
    let wd = p.width_spec() as int;
    let na = blk.arms@.len() as int;
    let ep = eabs(pl, h0);
    lemma_lay(blk, p.slots as int, nl, wd, pl);
    lemma_disps(blk, cc, pl);
    assert(pos_ok(ep));
    let cl = p.classes@[u];
    lemma_arm_of(blk, cl, 0);
    let k = arm_of(blk, cl, 0);
    assert(dispatch::target(pl.step, cl as int) as int == k) by {
        reveal(plan_disp_ok);
    }
    if k < na {
        assert(edge_at(is, blk.arms@[k].1, blk.record, nl, wd, ep[k] as int, heads, ret));
        lemma_epos_ge(blk, p.slots as int, nl, wd, pl, k);
    }
    lemma_edge_class(is, p, blk, heads, pl.step, ep, h0 + pl.a, cc, cl, ret);
}

/// An arm's edge code is after the default's.
proof fn lemma_epos_ge(blk: Block, n: int, nl: u8, wd: int, pl: Plan, k: int)
    requires
        plan_lay_ok(blk, n, nl, wd, pl),
        0 <= k < blk.arms@.len(),
    ensures
        pl.epos@[k] >= pl.epos@[blk.arms@.len() as int],
    decreases k,
{
    reveal(plan_lay_ok);
    if k > 0 {
        lemma_epos_ge(blk, n, nl, wd, pl, k - 1);
        assert(pl.epos@[(k - 1) + 1] == pl.epos@[k - 1] + edge_insns(blk.arms@[k - 1].1, blk.record, nl, wd, 0, 0, 0).len());
    }
}

/// A block whose code the emitter laid out meets `sim::code_pre`.
proof fn lemma_block(is: Seq<Insn>, p: Program, b: int, heads: Seq<int>, pl: Plan, cc: int, ret: int)
    requires
        is.len() <= EMIT_MAX,
        p.wf(),
        0 <= b < p.blocks@.len(),
        heads.len() == p.blocks@.len(),
        plan_ok(p, b, cc, pl),
        cc <= 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] p.classes@[u] as int) < cc,
        block_facts(is, p, b, heads, pl, heads[b], ret),
        0 <= ret < is.len(),
        plain(is[ret]),
        4 <= heads[b],
        heads[b] + pl.len <= is.len(),
        0 <= head_of(p.blocks@[b].default, heads, ret) < is.len(),
        forall|j: int| 0 <= j < p.blocks@[b].arms@.len() ==> 0 <= #[trigger] head_of(p.blocks@[b].arms@[j].1, heads, ret) < is.len(),
    ensures
        code_pre(is, p, heads, ret, b, lay_of(pl, heads[b]).0, lay_of(pl, heads[b]).1, lay_of(pl, heads[b]).2),
{
    let blk = p.blocks@[b];
    let h0 = heads[b];
    if pl.stop {
        assert(stop_block(is, p, b, heads, ret));
        return;
    }
    lemma_lay(blk, p.slots as int, p.newline, p.width_spec() as int, pl);
    lemma_block_ok(is, p, b, heads, pl, cc, ret);
}

/// A block's labels are in order.
proof fn lemma_order(blk: Block, n: int, nl: u8, wd: int, pl: Plan, cc: int)
    requires
        plan_lay_ok(blk, n, nl, wd, pl),
        plan_disp_ok(blk, cc, pl),
    ensures
        pl.h < pl.next || blk.run@.len() == 0,
        pl.h + 4 <= pl.at,
        pl.at <= pl.a,
        pl.a < pl.end,
        pl.end < pl.len,
{
    lemma_lay(blk, n, nl, wd, pl);
    lemma_disps(blk, cc, pl);
    reveal(plan_lay_ok);
    assert(edge_insns(blk.default, blk.record, nl, wd, 0, 0, 0).len() >= 1) by {
        lemma_edge_pos(blk.default, blk.record, nl, wd);
    }
    assert(endpart_insns(blk.end, n, nl, 0, 0).len() >= 1);
}

/// An edge's template has a word.
proof fn lemma_edge_pos(e: Edge, rec: Option<Record>, nl: u8, wd: int)
    ensures
        edge_insns(e, rec, nl, wd, 0, 0, 0).len() >= 1,
{
}

/// Where the scalar loop starts, read from the loop back.
proof fn lemma_scalar_head(is: Seq<Insn>, blk: Block, pl: Plan, h0: int)
    requires
        is.len() <= 0x8000,
        scalar_facts(is, pl.run, blk.run@.len() > 0, h0 + pl.h, h0 + pl.next, h0 + pl.at, h0 + pl.end),
        blk.run@.len() == 0 ==> pl.h == 0,
        0 <= h0 + pl.h,
    ensures
        super::vsim::scalar_head(is, blk, h0, h0 + pl.next) == h0 + pl.h,
{
    let h = h0 + pl.h;
    let next = h0 + pl.next;
    if blk.run@.len() > 0 {
        lemma_rel26(next + 1, h);
        assert(is[next + 1] == next_insns(next, h)[1]);
    }
}

/// A block the emitter laid out, not a stopping one, meets `sim::block_ok`.
#[verifier::spinoff_prover]
proof fn lemma_block_ok(is: Seq<Insn>, p: Program, b: int, heads: Seq<int>, pl: Plan, cc: int, ret: int)
    requires
        is.len() <= EMIT_MAX,
        0 <= b < p.blocks@.len(),
        !pl.stop,
        plan_ok(p, b, cc, pl),
        cc <= 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] p.classes@[u] as int) < cc,
        block_facts(is, p, b, heads, pl, heads[b], ret),
        0 <= ret < is.len(),
        plain(is[ret]),
        4 <= heads[b],
        heads[b] + pl.len <= is.len(),
        0 <= head_of(p.blocks@[b].default, heads, ret) < is.len(),
        forall|j: int| 0 <= j < p.blocks@[b].arms@.len() ==> 0 <= #[trigger] head_of(p.blocks@[b].arms@[j].1, heads, ret) < is.len(),
    ensures
        block_ok(is, p, b, heads, ret, heads[b] + pl.end, heads[b] + pl.next, heads[b] + pl.at),
{
    let blk = p.blocks@[b];
    let h0 = heads[b];
    let n = p.slots as int;
    let nl = p.newline;
    let wd = p.width_spec() as int;
    lemma_lay(blk, n, nl, wd, pl);
    lemma_vec(p, blk, pl);
    lemma_order(blk, n, nl, wd, pl, cc);
    let h = h0 + pl.h;
    let next = h0 + pl.next;
    let step = h0 + pl.at;
    let end = h0 + pl.end;
    assert(front_facts(is, blk, n, nl, pl, h0));
    assert(back_facts(is, blk, n, nl, wd, pl, h0, heads, ret));
    lemma_run(is, p, blk, pl, h0, cc);
    if pl.lo@.len() > 0 {
        lemma_gate(is, p, blk, pl, h0, cc);
    }
    lemma_edges(is, p, b, heads, pl, h0, cc, ret);
    lemma_recpart_len_any(blk.record, n, nl, step);
    lemma_scalar_head(is, blk, pl, h0);
    assert(h == h0 || vec_ok(is, p, blk, h0, h) || gate_ok(is, p, blk, h0, h, end, step));
    assert(at_code(is, step, recpart_insns(blk.record, n, nl, step)));
    assert(at_code(is, end, endpart_insns(blk.end, n, nl, end, ret)));
}

/// A recursive template's length is not negative.
proof fn lemma_recpart_nonneg(rec: Option<Record>, n: int, nl: u8)
    ensures
        recpart_insns(rec, n, nl, 0).len() >= 0,
{
}

/// A block's labels (`end`, `next`, `step`) from its head `h0`.
spec fn lay_of(pl: Plan, h0: int) -> (int, int, int) {
    if pl.stop {
        (0, 0, 0)
    } else {
        (h0 + pl.end, h0 + pl.next, h0 + pl.at)
    }
}


// ---------------------------------------------------------------------
// The program's code.

/// The layout of a block no search enters, which has no code.
fn no_plan() -> Plan {
    Plan {
        stop: true,
        lo: Vec::new(),
        w: Vec::new(),
        exit: false,
        run: Disp { eq: false, common: 0, list: Vec::new() },
        step: Disp { eq: false, common: 0, list: Vec::new() },
        h: 0,
        g: 0,
        next: 0,
        at: 0,
        a: 0,
        epos: Vec::new(),
        end: 0,
        len: 0,
    }
}

/// The blocks' layout: each live block's code starts where the one before
/// it ends, from word 4 or later.
spec fn laid(p: Program, cc: int, lv: Seq<bool>, plans: Seq<Plan>, heads: Seq<u32>, starts: Seq<usize>, i: int) -> bool {
    &&& plans.len() == i && heads.len() == i && starts.len() == i + 1
    &&& starts[0] >= 4
    &&& forall|k: int|
        0 <= k < i ==> (#[trigger] lv[k] ==> plan_ok(p, k, cc, plans[k]) && heads[k] as int == starts[k] && starts[k + 1]
            == starts[k] + plans[k].len) && (!lv[k] ==> heads[k] == u32::MAX && starts[k + 1] == starts[k])
}

/// A block's code is at least a word.
proof fn lemma_len_pos(p: Program, b: int, cc: int, pl: Plan)
    requires
        0 <= b < p.blocks@.len(),
        plan_ok(p, b, cc, pl),
    ensures
        pl.len >= 1,
{
    if !pl.stop {
        lemma_order(p.blocks@[b], p.slots as int, p.newline, p.width_spec() as int, pl, cc);
    }
}

/// The blocks' starts rise.
proof fn lemma_starts(p: Program, cc: int, lv: Seq<bool>, plans: Seq<Plan>, heads: Seq<u32>, starts: Seq<usize>, i: int, k: int, j: int)
    requires
        laid(p, cc, lv, plans, heads, starts, i),
        0 <= k <= j <= i,
    ensures
        starts[k] <= starts[j],
    decreases j - k,
{
    if k < j {
        lemma_starts(p, cc, lv, plans, heads, starts, i, k + 1, j);
        if lv[k] {
            assert(starts[k + 1] == starts[k] + plans[k].len);
        } else {
            assert(starts[k + 1] == starts[k]);
        }
    }
}

/// An edge to a live block, or none, goes to a head inside the code.
proof fn lemma_head_edge(p: Program, cc: int, lv: Seq<bool>, plans: Seq<Plan>, heads: Seq<u32>, starts: Seq<usize>, e: Edge, ret: int, top: int)
    requires
        laid(p, cc, lv, plans, heads, starts, p.blocks@.len() as int),
        starts[p.blocks@.len() as int] <= top,
        0 <= ret < top,
        super::edge_wf(e, p.blocks@.len() as int),
        edge_to(e) matches Some(t) ==> lv[t],
    ensures
        0 <= head_of(e, hs(heads), ret) < top,
{
    let nb = p.blocks@.len() as int;
    lemma_starts(p, cc, lv, plans, heads, starts, nb, 0, nb);
    match e {
        Edge::Go { to, .. } => {
            let t = to as int;
            assert(lv[t]);
            lemma_len_pos(p, t, cc, plans[t]);
            lemma_starts(p, cc, lv, plans, heads, starts, nb, t + 1, nb);
            assert(hs(heads)[t] == heads[t] as int);
        },
        Edge::Stop => {},
    }
}

/// The edges of a live block go to heads inside the code.
proof fn lemma_heads(p: Program, cc: int, lv: Seq<bool>, plans: Seq<Plan>, heads: Seq<u32>, starts: Seq<usize>, b: int, ret: int, top: int)
    requires
        p.wf(),
        lv.len() == p.blocks@.len(),
        closed(p, lv),
        laid(p, cc, lv, plans, heads, starts, p.blocks@.len() as int),
        starts[p.blocks@.len() as int] <= top,
        0 <= ret < top,
        0 <= b < p.blocks@.len(),
        lv[b],
    ensures
        0 <= head_of(p.blocks@[b].default, hs(heads), ret) < top,
        forall|j: int| 0 <= j < p.blocks@[b].arms@.len() ==> 0 <= #[trigger] head_of(p.blocks@[b].arms@[j].1, hs(heads), ret) < top,
{
    let nb = p.blocks@.len() as int;
    let blk = p.blocks@[b];
    assert(super::block_wf(blk, nb));
    lemma_head_edge(p, cc, lv, plans, heads, starts, blk.default, ret, top);
    assert forall|j: int| 0 <= j < blk.arms@.len() implies 0 <= #[trigger] head_of(blk.arms@[j].1, hs(heads), ret) < top by {
        assert(super::edge_wf(blk.arms@[j].1, nb));
        assert(edge_to(blk.arms@[j].1) matches Some(t) ==> lv[t]);
        lemma_head_edge(p, cc, lv, plans, heads, starts, blk.arms@[j].1, ret, top);
    }
}

/// The blocks' layout: each live block's plan, its head (`u32::MAX` for
/// the others) and where each block's code starts, the last entry the
/// code's end; `None` past [`EMIT_MAX`] words.
fn layout(p: &Program, cc: usize, lv: &Vec<bool>, s0: usize) -> (r: Option<(Vec<Plan>, Vec<u32>, Vec<usize>)>)
    requires
        4 <= s0 <= EMIT_MAX,
        p.wf(),
        lv@.len() == p.blocks@.len(),
        1 <= cc <= 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] p.classes@[u] as int) < cc,
    ensures
        r matches Some((plans, heads, starts)) ==> laid(*p, cc as int, lv@, plans@, heads@, starts@, p.blocks@.len() as int)
            && starts@[p.blocks@.len() as int] <= EMIT_MAX && starts@[0] == s0,
{
    let ghost gp = *p;
    let nb = p.blocks.len();
    let mut plans: Vec<Plan> = Vec::with_capacity(nb);
    let mut heads: Vec<u32> = Vec::with_capacity(nb);
    let mut starts: Vec<usize> = Vec::with_capacity(nb);
    starts.push(s0);
    let mut at: usize = s0;
    let mut i: usize = 0;
    while i < nb
        invariant
            p.wf(),
            gp == *p,
            nb == p.blocks@.len(),
            lv@.len() == nb,
            1 <= cc <= 256,
            forall|u: int| 0 <= u < 256 ==> (#[trigger] p.classes@[u] as int) < cc,
            i <= nb,
            at <= EMIT_MAX,
            starts@[i as int] == at,
            starts@[0] == s0,
            laid(gp, cc as int, lv@, plans@, heads@, starts@, i as int),
        decreases nb - i,
    {
        if lv[i] {
            let pl = match plan(p, i, cc) {
                Some(pl) => pl,
                None => return None,
            };
            if pl.len > EMIT_MAX - at {
                return None;
            }
            heads.push(at as u32);
            at += pl.len;
            plans.push(pl);
        } else {
            heads.push(u32::MAX);
            plans.push(no_plan());
        }
        starts.push(at);
        i += 1;
    }
    Some((plans, heads, starts))
}

/// Emits every live block after the entry and return code `is0`.
// `starts` is read by the proof, which a plain build erases.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn emit_blocks(
    is: &mut Ops,
    p: &Program,
    cc: usize,
    lv: &Vec<bool>,
    plans: &Vec<Plan>,
    heads: &Vec<u32>,
    starts: &Vec<usize>, ret: usize)
    requires
        p.wf(),
        lv@.len() == p.blocks@.len(),
        closed(*p, lv@),
        1 <= cc <= 256,
        forall|c: int| 0 <= c < cc ==> class_index(*p, c),
        forall|u: int| 0 <= u < 256 ==> (#[trigger] p.classes@[u] as int) < cc,
        laid(*p, cc as int, lv@, plans@, heads@, starts@, p.blocks@.len() as int),
        starts@[p.blocks@.len() as int] <= EMIT_MAX,
        ret < EMIT_MAX,
        old(is)@.len() == starts@[0],
        all_ok(old(is)@, *p),
        old(is).low(),
    ensures
        final(is)@.len() == starts@[p.blocks@.len() as int],
        prefix(old(is)@, final(is)@),
        final(is).low(),
        all_ok(final(is)@, *p),
        forall|k: int|
            0 <= k < p.blocks@.len() && #[trigger] lv@[k] ==> block_facts(final(is)@, *p, k, hs(heads@), plans@[k], starts@[k] as int, ret as int),
{
    let ghost gp = *p;
    let ghost hh = hs(heads@);
    let ghost is0 = is@;
    let nb = p.blocks.len();
    proof {
        dispatch::lemma_prefix_refl(is@);
    }
    let mut i: usize = 0;
    while i < nb
        invariant
            p.wf(),
            gp == *p,
            hh == hs(heads@),
            nb == p.blocks@.len(),
            lv@.len() == nb,
            closed(gp, lv@),
            1 <= cc <= 256,
            forall|c: int| 0 <= c < cc ==> class_index(gp, c),
            forall|u: int| 0 <= u < 256 ==> (#[trigger] p.classes@[u] as int) < cc,
            i <= nb,
            starts@[nb as int] <= EMIT_MAX,
            ret < EMIT_MAX,
            laid(gp, cc as int, lv@, plans@, heads@, starts@, nb as int),
            is@.len() == starts@[i as int],
            all_ok(is@, gp),
            prefix(is0, is@),
            is.low(),
            forall|k: int| 0 <= k < i && #[trigger] lv@[k] ==> block_facts(is@, gp, k, hh, plans@[k], starts@[k] as int, ret as int),
        decreases nb - i,
    {
        if lv[i] {
            let ghost i1 = is@;
            proof {
                lemma_heads(gp, cc as int, lv@, plans@, heads@, starts@, i as int, ret as int, EMIT_MAX as int);
                lemma_starts(gp, cc as int, lv@, plans@, heads@, starts@, nb as int, i as int + 1, nb as int);
                lemma_starts(gp, cc as int, lv@, plans@, heads@, starts@, nb as int, 0, i as int);
            }
            emit_block(is, p, i, &plans[i], heads, cc, ret);
            proof {
                assert forall|k: int| 0 <= k <= i && #[trigger] lv@[k] implies block_facts(is@, gp, k, hh, plans@[k], starts@[k] as int, ret as int) by {
                    if k < i {
                        lemma_block_facts_ext(i1, is@, gp, k, hh, plans@[k], starts@[k] as int, ret as int);
                    }
                }
                lemma_prefix_trans(is0, i1, is@);
            }
        }
        i += 1;
    }
}

/// Code laid out and emitted so meets `sim::native_code` for `p`.
proof fn lemma_native(
    f: Seq<Insn>,
    p: Program,
    cc: int,
    lv: Seq<bool>,
    plans: Seq<Plan>,
    heads: Seq<u32>,
    starts: Seq<usize>,
) -> (lay: Seq<(int, int, int)>)
    requires
        p.wf(),
        lv.len() == p.blocks@.len(),
        closed(p, lv),
        lv[p.start as int],
        1 <= cc <= 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] p.classes@[u] as int) < cc,
        laid(p, cc, lv, plans, heads, starts, p.blocks@.len() as int),
        f.len() == starts[p.blocks@.len() as int] <= EMIT_MAX,
        f[0] == Insn::Bti,
        f[1] == (Insn::B { imm: rel26(1, heads[p.start as int] as int) }),
        at_code(f, 2, ret_insns()),
        forall|k: int| 0 <= k < p.blocks@.len() && #[trigger] lv[k] ==> block_facts(f, p, k, hs(heads), plans[k], starts[k] as int, 2),
    ensures
        native_code(f, p, hs(heads), lay),
{
    let nb = p.blocks@.len() as int;
    let hh = hs(heads);
    let lay = Seq::new(nb as nat, |k: int| if lv[k] { lay_of(plans[k], starts[k] as int) } else { (0int, 0int, 0int) });
    lemma_starts(p, cc, lv, plans, heads, starts, nb, p.start as int + 1, nb);
    lemma_len_pos(p, p.start as int, cc, plans[p.start as int]);
    assert(f[2int + 0] == ret_insns()[0]);
    assert(plain(f[2]));
    assert forall|b: int| 0 <= b < p.blocks@.len() && 0 <= hh[b] < f.len() implies #[trigger] code_pre(
        f,
        p,
        hh,
        2,
        b,
        lay[b].0,
        lay[b].1,
        lay[b].2,
    ) by {
        if !lv[b] {
            assert(heads[b] == u32::MAX);
        }
        lemma_heads(p, cc, lv, plans, heads, starts, b, 2, f.len() as int);
        lemma_starts(p, cc, lv, plans, heads, starts, nb, b + 1, nb);
        lemma_starts(p, cc, lv, plans, heads, starts, nb, 0, b);
        lemma_block(f, p, b, hh, plans[b], cc, 2);
    }
    assert(native_code(f, p, hh, lay));
    lay
}

/// `p` as instructions, each block's first word (`u32::MAX` for a block no
/// search enters) and the facts pinned at its labels; `None` when its code
/// would pass [`EMIT_MAX`] words. The code meets `sim::native_code` for
/// `p` (JS3), and every instruction is [`iok`] (JS7).
#[verifier::spinoff_prover]
pub(crate) fn emit(p: &Program) -> (r: Option<(Ops, Vec<u32>, Ghost<(Seq<(int, int, int)>, Seq<Facts>)>)>)
    requires
        p.wf(),
    ensures
        r matches Some((is, heads, g)) ==> is@.len() <= EMIT_MAX && all_ok(is@, *p) && native_code(is@, *p, hs(heads@), g@.0)
            && cert::lcert(is@, g@.1) && aflags_ok(is@) && is.low(),
{
    let ghost gp = *p;
    let cc = class_count(p);
    let lv = live(p);
    let nb = p.blocks.len();
    let (plans, heads, starts) = match layout(p, cc, &lv, 4) {
        Some(l) => l,
        None => return None,
    };
    let hst = heads[p.start as usize] as usize;
    proof {
        lemma_starts(gp, cc as int, lv@, plans@, heads@, starts@, nb as int, p.start as int + 1, nb as int);
        lemma_len_pos(gp, p.start as int, cc as int, plans@[p.start as int]);
        lemma_rel26(1, hst as int);
    }
    let mut is = Ops::with_capacity(starts[nb]);
    is.push(Op::Entry);
    is.push(Op::Jump { imm: rel26_exec(1, hst) });
    is.push(Op::Answer);
    is.push(Op::Ret);
    let ghost is0 = is@;
    proof {
        reveal(all_ok);
        assert(all_ok(is@, gp));
    }
    emit_blocks(&mut is, p, cc, &lv, &plans, &heads, &starts, RET);
    proof {
        let f = is@;
        dispatch::lemma_prefix_at(is0, f, 0);
        dispatch::lemma_prefix_at(is0, f, 1);
        dispatch::lemma_prefix_at(is0, f, 2);
        dispatch::lemma_prefix_at(is0, f, 3);
        assert(at_code(f, 2, ret_insns()));
        let t = seq![Insn::Bti, Insn::B { imm: rel26(1, heads@[p.start as int] as int) }, Insn::MovX0X6, Insn::Ret];
        assert(at_code(f, 0, t)) by {
            assert forall|j: int| 0 <= j < 4 implies #[trigger] f[0 + j] == t[j] by {
                dispatch::lemma_prefix_at(is0, f, j);
            }
        }
        assert forall|k: int| 0 <= k < nb && #[trigger] lv@[k] implies cert::block_o(f, gp, k, hs(heads@), plans@[k], starts@[k] as int, 2) by {
            cert::lemma_block_o(f, gp, k, hs(heads@), plans@[k], starts@[k] as int, 2);
        }
        cert::lemma_prog_cert(f, gp, cc as int, lv@, plans@, heads@, starts@);
        flags::lemma_prog_flags(f, gp, cc as int, lv@, plans@, heads@, starts@);
    }
    let ghost lay = lemma_native(is@, gp, cc as int, lv@, plans@, heads@, starts@);
    let ghost fs = cert::prog_f(cert::prologue_f(), gp, lv@, plans@, nb as int, false, false);
    Some((is, heads, Ghost((lay, fs))))
}

/// Every instruction of code that is [`all_ok`] is in the subset, and
/// names only slots below the program's width.
proof fn lemma_all_wf(is: Seq<Insn>, p: Program)
    requires
        all_ok(is, p),
    ensures
        forall|q: int| 0 <= q < is.len() ==> wf(#[trigger] is[q]),
        forall|q: int| 0 <= q < is.len() ==> check::within(#[trigger] is[q], p.width_spec()),
{
    reveal(all_ok);
}

/// `p` as aarch64 code (the words `a64::encode` emits) and each block's
/// first word, with the code's certificate proved (`cert::lemma_cert`), not
/// checked; `None` as [`emit`] says. The words are the encodings of code that meets
/// `sim::native_code` for `p` (JS3) and that the certificate covers (JS1,
/// JS2), every instruction of which is [`iok`] (JS7). That code is the
/// operations the emitter built (`op::Ops::ops`), relinked (the ghost's
/// last field, `op::link::relink`), placed (`op::a64_placed`): they are
/// `op::nwf_code` and keep the flags rule, so `op::lin`'s theorems hold of
/// them, and they are `op::x64::x64_code`, the code x86-64's placement
/// and theorems are proved for.
pub(crate) fn encode(p: &Program) -> (r: Option<(Vec<u32>, Vec<u32>, Ghost<(Seq<Insn>, Seq<Facts>, Seq<(int, int, int)>, Seq<Op>)>)>)
    requires
        p.wf(),
    ensures
        r matches Some((ws, heads, g)) ==> ws@.len() <= EMIT_MAX && cert(ws@, g@.0, g@.1, p.width_spec()) && native_code(g@.0, *p, hs(heads@), g@.2)
            && all_ok(g@.0, *p) && nwf_code(g@.3) && g@.0 == a64_placed(g@.3) && nflags_ok(g@.3)
            && regs::file_code(g@.3, regs::File::Lin) && regs::bases_code(g@.3)
            && regs::within_code(g@.3, p.width_spec() as int)
            && super::op::x64::x64_code(g@.3),
{
    let (is, heads, Ghost(g)) = match emit(p) {
        Some(e) => e,
        None => return None,
    };
    let ws = is.words();
    proof {
        lemma_encoded(*p, is, ws@, g.1);
    }
    Some((ws, heads, Ghost((is@, g.1, g.0, link::relink(is.ops())))))
}

/// What [`encode`] and `find::encode_find` ensure of the code beyond its
/// meaning, of operations a linear emitter built and their words `ws`:
/// the certificate, and the relinked operations' premises of `op::lin`'s
/// and `op::x64`'s theorems.
proof fn lemma_encoded(p: Program, is: Ops, ws: Seq<u32>, fs: Seq<Facts>)
    requires
        p.wf(),
        is@.len() <= EMIT_MAX && all_ok(is@, p) && cert::lcert(is@, fs) && aflags_ok(is@) && is.low(),
        is@.len() > 0 && is@[0] == Insn::Bti,
        ws.len() == is@.len(),
        forall|q: int| 0 <= q < is@.len() ==> #[trigger] ws[q] == check::enc(is@[q]),
    ensures
        ws.len() <= EMIT_MAX && cert(ws, is@, fs, p.width_spec()) && nwf_code(link::relink(is.ops()))
            && is@ == a64_placed(link::relink(is.ops())) && nflags_ok(link::relink(is.ops()))
            && regs::file_code(link::relink(is.ops()), regs::File::Lin) && regs::bases_code(link::relink(is.ops()))
            && regs::within_code(link::relink(is.ops()), p.width_spec() as int)
            && super::op::x64::x64_code(link::relink(is.ops())),
{
    lemma_all_wf(is@, p);
    cert::lemma_cert(ws, is@, fs, p.width_spec());
    is.lemma_ops();
    is.lemma_low();
    link::lemma_relink(is.ops(), is@);
    regs::lemma_placed_file(link::relink(is.ops()), is@, regs::File::Lin);
    regs::lemma_placed_bases(link::relink(is.ops()), is@);
    regs::lemma_placed_within(link::relink(is.ops()), is@, p.width_spec());
    link::lemma_relink_into(is.ops(), is@, ws, fs, p.width_spec());
    lemma_encoded_x64(is);
}

/// [`lemma_encoded`]'s x86-64 premise: the relinked operations are
/// `op::x64::x64_code`.
#[verifier::spinoff_prover]
proof fn lemma_encoded_x64(is: Ops)
    requires
        is@.len() <= EMIT_MAX && is.low(),
        forall|w: int| 0 <= w < is@.len() ==> wf(#[trigger] is@[w]),
        is@ == a64_placed(link::relink(is.ops())),
        regs::file_code(link::relink(is.ops()), regs::File::Lin),
        forall|q: int|
            0 <= q < is.ops().len() && super::op::nbranch(#[trigger] link::relink(is.ops())[q]) ==> 1 <= super::op::ntarget(
                q,
                link::relink(is.ops())[q],
            ) < is.ops().len(),
    ensures
        super::op::x64::x64_code(link::relink(is.ops())),
{
    is.lemma_low();
    super::op::x64::lemma_relink_low(is.ops(), is@);
    super::op::x64::lemma_relink_entry(is.ops());
    super::op::x64::lemma_x64_code_of(link::relink(is.ops()), is@.len() as int);
}

/// [`encode`], and the x86-64 bytes of the same operations
/// (`op::x64::xbytes`, by `op::x64::xemit::emit_x64`): the bytes
/// `op::x64::lemma_x64_native` is about, for code meeting every premise
/// it names, with JS7 over them (`templates::xlowered`: every field the
/// pattern can reach is one `templates::xfrom_program` admits). `None` as
/// [`encode`] says, or when memory for the bytes cannot be had.
pub(crate) fn encode_x64(p: &Program) -> (r: Option<
    (Vec<u32>, Vec<u32>, Vec<u8>, Ghost<(Seq<Insn>, Seq<Facts>, Seq<(int, int, int)>, Seq<Op>)>),
>)
    requires
        p.wf(),
    ensures
        r matches Some((ws, heads, xb, g)) ==> ws@.len() <= EMIT_MAX && cert(ws@, g@.0, g@.1, p.width_spec()) && native_code(g@.0, *p, hs(heads@), g@.2)
            && all_ok(g@.0, *p) && nwf_code(g@.3) && g@.0 == a64_placed(g@.3) && nflags_ok(g@.3)
            && regs::file_code(g@.3, regs::File::Lin) && regs::bases_code(g@.3)
            && regs::within_code(g@.3, p.width_spec() as int)
            && super::op::x64::x64_code(g@.3) && super::templates::xlowered(g@.3, *p)
            && xb@ == super::op::x64::xbytes(g@.3),
{
    let (is, heads, Ghost(g)) = match emit(p) {
        Some(e) => e,
        None => return None,
    };
    let ws = is.words();
    proof {
        lemma_encoded(*p, is, ws@, g.1);
        lemma_all_wf(is@, *p);
        super::templates::lemma_x64_lowered(link::relink(is.ops()), *p);
    }
    let xb = match super::op::x64::xemit::emit_x64(&is) {
        Some(b) => b,
        None => return None,
    };
    Some((ws, heads, xb, Ghost((is@, g.1, g.0, link::relink(is.ops())))))
}

} // verus!
#[cfg(test)]
mod tests {
    use super::super::{a64, lower, lower_dense};

    /// The emitter's words and heads are `a64::encode`'s, and it does not
    /// refuse, for every one-pass and dense program in the corpus.
    #[test]
    fn emits_the_encoder_s_words() {
        let (mut n, mut most) = (0, 0);
        let mut same = |p: &super::Program, name: &str| {
            let Some((w, heads)) = a64::encode(p) else {
                return;
            };
            let (e, eh, _) = super::encode(p).unwrap_or_else(|| panic!("{name}: emitter refused"));
            assert_eq!(eh, heads, "{name}: heads");
            assert_eq!(e, w, "{name}: words");
            n += 1;
            most = most.max(w.len());
        };
        super::super::tests::corpus(|re, _, name| {
            let Some(lin) = re.program().linear() else {
                return;
            };
            if let Some(op) = lin.onepass_table() {
                let p = lower(op).unwrap();
                same(&p, name);
            }
            let Some(built) = lin.regex() else { return };
            let Some(d) = super::super::super::dense::build(
                &built.hir,
                lin.facts.newline,
                lin.facts.synthetic,
            ) else {
                return;
            };
            for k in 0..12 {
                if let Some(p) = lower_dense(&d.fwd, k, d.newline) {
                    same(&p, &format!("{name} dense {k}"));
                }
            }
        });
        eprintln!("emitted {n} programs as a64 does; the largest {most} words");
        assert!(n > 200, "{n} programs");
    }

    /// The consumer benchmarks' patterns (bench/consumers) also emit as
    /// `a64::encode` does, each well inside `EMIT_MAX`.
    #[test]
    fn emits_the_bench_patterns() {
        use crate::options::{CASELESS, CompileOptions};
        let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../../bench/consumers/");
        let (mut n, mut most) = (0, 0);
        for (file, col) in [
            ("grep/patterns.txt", 1),
            ("git-grep/patterns.txt", 1),
            ("nginx/routes.txt", 1),
        ] {
            let text = std::fs::read_to_string(format!("{root}{file}")).unwrap();
            for line in text
                .lines()
                .filter(|l| !l.starts_with('#') && !l.is_empty())
            {
                let fields: Vec<&str> = line.splitn(2, '\t').collect();
                let Some(pat) = fields.get(col) else { continue };
                let opts = if fields[0] == "~*" { CASELESS } else { 0 };
                let Ok(re) = crate::Regex::new_tiered_up(
                    pat.as_bytes(),
                    &CompileOptions::with_options(opts),
                ) else {
                    continue;
                };
                let Some(lin) = re.program().linear() else {
                    continue;
                };
                let mut progs = Vec::new();
                if let Some(op) = lin.onepass_table() {
                    progs.extend(lower(op));
                }
                if let Some(built) = lin.regex()
                    && let Some(d) = super::super::super::dense::build(
                        &built.hir,
                        lin.facts.newline,
                        lin.facts.synthetic,
                    )
                {
                    progs.extend((0..12).filter_map(|k| lower_dense(&d.fwd, k, d.newline)));
                }
                for p in progs {
                    let Some((w, heads)) = a64::encode(&p) else {
                        continue;
                    };
                    let (e, eh, _) =
                        super::encode(&p).unwrap_or_else(|| panic!("{pat}: emitter refused"));
                    assert_eq!((e, eh), (w.clone(), heads), "{pat}");
                    n += 1;
                    most = most.max(w.len());
                }
            }
        }
        eprintln!("emitted {n} bench programs as a64 does; the largest {most} words");
        assert!(most < super::EMIT_MAX);
    }
}
