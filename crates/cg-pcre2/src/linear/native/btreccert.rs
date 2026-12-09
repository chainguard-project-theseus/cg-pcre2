//! The certificate (JS1, JS2) of the recursion's templates (BT-recurse,
//! #1515, `btrecurse`): the facts each word holds, from the forms and
//! facts the group scans (a pop that reads only the site), the verbs'
//! repush (`add x16, x6, #FS` under the push guard, a charged call taken
//! by `mov x6, x16`) and the charges already use. The scan's round and the
//! repush loop are loop heads with [`hd`] (a back edge's target): each
//! round pops a frame or takes a charged call, so the credit falls.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btcert::{
    at_f, bd, body_pre, chg_f, gf, hd, hd_at, lctx, lemma_at_f_split, lemma_b_hd, lemma_br,
    lemma_chg, lemma_split, lok, push_f, rs, same,
};
#[cfg(verus_keep_ghost)]
use super::btcheck::{Facts, Shape, fsb};
#[cfg(verus_keep_ghost)]
use super::btenc::{B_ZERO, V0};
#[cfg(verus_keep_ghost)]
use super::btlowered::{cx, lemma_cat, lowered};
#[cfg(verus_keep_ghost)]
use super::btrecurse::{
    call_cost_l, calls_into, end_r, end_r0, lemma_calls_into, lemma_end_code, lemma_rec_len,
    lemma_restore_len, lemma_ret_len, lemma_ret_vars, lemma_rets_len, lemma_tree_len, link_insns,
    list_at, rec_insns, rec_ok, repush_loop, restore_vars, ret_cost_l, ret_insns, ret_len,
    ret_vars, rets_insns, rets_len, scan_round, tree_insns,
};
#[cfg(verus_keep_ghost)]
use super::btrun::lemma_at;
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BtLay, b_to, bail_pc, bc, blink, chg_insns, d0, fsb_l, nsites, nv, push_insns, push_len,
};
#[cfg(verus_keep_ghost)]
use super::check::{Cond, Insn};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Inst, Program};

verus! {

/// The facts of the scan's round ([`scan_round`]): its loop head has
/// [`hd`] (a back edge's target), the pop guard's, then [`gf`].
pub(crate) open spec fn round_f() -> Seq<Facts> {
    seq![
        hd(),
        Facts { sd: true, ..hd() },
        Facts { sd: true, f164: true, ..hd() },
        Facts { sd: true, f164: true, pop: true, fx: true, ..hd() },
    ] + same(13, gf())
}

/// The facts of the repush loop ([`repush_loop`]): its head has [`hd`],
/// the charge's, the push guard's, then [`rs`] past `mov x6, x16`.
pub(crate) open spec fn rloop_f() -> Seq<Facts> {
    seq![
        hd(),
        hd(),
        hd(),
        Facts { s8: true, ..hd() },
        bd(),
        Facts { ad: true, ..bd() },
        Facts { ad: true, f167: true, ..bd() },
        Facts { ad: true, room: true, ..bd() },
        rs(),
        rs(),
    ]
}

/// The facts of the call link's load ([`link_insns`]) from `s`, which has
/// no fact of x16 or of the flags (BT-link S3): `x16 > x4` past the first
/// guard, `x16 <= x7` past the second, the alignment, the frame below in
/// the region, then the frame at x16 in it ([`Facts::fx`]).
pub(crate) open spec fn link_f(s: Facts) -> Seq<Facts> {
    seq![
        s,
        s,
        Facts { f164: true, ..s },
        Facts { g4: true, ..s },
        Facts { g4: true, f167: true, ..s },
        Facts { g4: true, le7: true, ..s },
        Facts { g4: true, le7: true, a9: true, ..s },
        Facts { g4: true, le7: true, a9: true, al16: true, ..s },
        Facts { lk: true, al16: true, ..s },
        Facts { lk: true, al16: true, f164: true, ..s },
        Facts { fx: true, ..s },
    ]
}

/// The facts past a `GroupEnd`'s first link's load: [`bd`]'s (its charge
/// not yet taken by the return's mark) and the frame at x16 in the
/// region.
pub(crate) open spec fn gc() -> Facts {
    Facts { fx: true, ..bd() }
}

/// The facts of the return from the call at `j` ([`ret_insns`]).
pub(crate) open spec fn ret_f(p: Program<u8>, l: BtLay, j: int) -> Seq<Facts> {
    same(2 * ret_vars(l, list_at(p, j), 0).len() + 2int, gf()) + seq![hd(), Facts { s8: true, ..hd() }, bd()]
}

/// The facts of the returns from the calls `cs[i..]` ([`rets_insns`]).
pub(crate) open spec fn rets_f(p: Program<u8>, l: BtLay, cs: Seq<int>, i: int) -> Seq<Facts>
    decreases cs.len() - i,
{
    if i >= cs.len() || i < 0 {
        Seq::empty()
    } else {
        ret_f(p, l, cs[i]) + rets_f(p, l, cs, i + 1)
    }
}

/// The facts of a recursion's template's body ([`rec_insns`]) from
/// [`bd`].
pub(crate) open spec fn rec_f(p: Program<u8>, l: BtLay, k: int) -> Seq<Facts> {
    match p.insts@[k] {
        // BT-link: the link's load before the push, its store after it.
        Inst::Recurse { group, .. } => chg_f(call_cost_l(l, group), bd()) + seq![bd()] + push_f(l, bd()) + seq![rs(), rs()],
        // BT-link S3: the link's load, the first compare, then the
        // return's path from [`bd`] (the head's charge for its push).
        Inst::GroupEnd { group } => {
            let m = calls_into(p, group, 0).len() as int;
            link_f(bd()) + same(2 * m, gc()) + seq![bd(), bd()] + push_f(l, bd()) + link_f(rs()) + same(2 * m, gf())
                + seq![gf()] + rets_f(p, l, calls_into(p, group, 0), 0)
        },
        _ => seq![bd()],
    }
}

/// [`rets_f`]' facts are as many as [`rets_insns`]' words.
proof fn lemma_rets_f_len(p: Program<u8>, l: BtLay, cs: Seq<int>, i: int)
    requires
        0 <= i <= cs.len(),
    ensures
        rets_f(p, l, cs, i).len() == rets_len(p, l, cs, i),
    decreases cs.len() - i,
{
    if i < cs.len() {
        lemma_rets_f_len(p, l, cs, i + 1);
    }
}

/// A recursion's template's facts are as many as its words, the first
/// [`bd`].
pub(crate) proof fn lemma_rec_f_len(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is Recurse || p.insts@[k] is GroupEnd,
        1 <= nv(l),
    ensures
        rec_f(p, l, k).len() == rec_insns(p, l, k, q).len(),
        rec_f(p, l, k)[0] == bd(),
{
    super::btrun::lemma_snap_len(0, nv(l));
    lemma_rec_len(p, l, k, q);
    match p.insts@[k] {
        Inst::GroupEnd { group } => {
            let cs = calls_into(p, group, 0);
            lemma_rets_f_len(p, l, cs, 0);
        },
        Inst::Recurse { group, .. } => {
            assert(call_cost_l(l, group) > 0);
            assert(rec_f(p, l, k)[0] == chg_f(call_cost_l(l, group), bd())[0]);
        },
        _ => {},
    }
}

/// The call link's load at `q` ([`link_insns`]) is certified from
/// [`link_f`] of [`bd`] (`c`) or [`rs`], its first guard to `none`: the
/// bail exit, or a head with [`hd`] past it (BT-link S3).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_link_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int, none: int, c: bool)
    requires
        lctx(is, fs, sh, l),
        l.rec,
        8 <= q,
        at_code(is, q, link_insns(q, l, none)),
        at_f(fs, q, link_f(if c { bd() } else { rs() })),
        q + 11 < fs.len(),
        fs[q + 11] == (Facts { fx: true, ..(if c { bd() } else { rs() }) }) || fs[q + 11] == (if c {
            bd()
        } else {
            rs()
        }),
        none == bail_pc() || (q + 2 < none < fs.len() && fs[none] == hd()),
    ensures
        forall|x: int| q <= x < q + 11 ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(super::btcheck::t_link);
    reveal(super::btcheck::t_cbx9);
    let s = if c { bd() } else { rs() };
    let ts = link_insns(q, l, none);
    let ft = link_f(s);
    lemma_br(q + 2, none);
    lemma_br(q + 4, bail_pc());
    lemma_br(q + 6, bail_pc());
    lemma_br(q + 9, bail_pc());
    assert(fsb(sh) == fsb_l(l));
    assert(fsb_l(l) < 0x1000);
    assert((fsb_l(l) as u32) as int == fsb_l(l));
    assert(blink(l) < sh.bw);
    assert((blink(l) as u32) as int == blink(l));
    assert forall|j: int| 0 <= j < 11 implies fs[q + j] == #[trigger] ft[j] && is[q + j] == ts[j] by {
        lemma_at(is, q, ts, j);
    }
    assert(lok(is, fs, sh, q + 0)) by {
        assert(fs[q + 1] == ft[1]);
    }
    assert(lok(is, fs, sh, q + 1)) by {
        assert(fs[q + 2] == ft[2]);
    }
    assert(lok(is, fs, sh, q + 2)) by {
        assert(fs[q + 3] == ft[3]);
    }
    assert(lok(is, fs, sh, q + 3)) by {
        assert(fs[q + 4] == ft[4]);
    }
    assert(lok(is, fs, sh, q + 4)) by {
        assert(fs[q + 5] == ft[5]);
    }
    assert(lok(is, fs, sh, q + 5)) by {
        assert(fs[q + 6] == ft[6]);
    }
    assert(lok(is, fs, sh, q + 6)) by {
        assert(fs[q + 7] == ft[7]);
    }
    assert(lok(is, fs, sh, q + 7)) by {
        assert(fs[q + 8] == ft[8]);
    }
    assert(lok(is, fs, sh, q + 8)) by {
        assert(fs[q + 9] == ft[9]);
    }
    assert(lok(is, fs, sh, q + 9)) by {
        assert(fs[q + 10] == ft[10]);
    }
    assert(lok(is, fs, sh, q + 10));
    assert forall|x: int| q <= x < q + 11 implies #[trigger] lok(is, fs, sh, x) by {
        assert(lok(is, fs, sh, q + (x - q)));
    }
}

/// The first compare of a `GroupEnd` over `cs[i..]` at `at`
/// (`btsim::ctree_insns`) is certified from [`gc`], to `yes` with
/// [`bd`] (or a recursion condition's to a head with [`hd`], BT-link S4),
/// forward, and on to facts within [`gc`]'s (BT-link S3).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ctree_gc(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    cs: Seq<int>,
    i: int,
    at: int,
    yes: int,
)
    requires
        lctx(is, fs, sh, l),
        0 <= i <= cs.len(),
        8 <= at,
        at_code(is, at, super::btsim::ctree_insns(l, cs, i, at, yes)),
        at_f(fs, at, same(2 * (cs.len() - i), gc())),
        at + 2 * (cs.len() - i) < fs.len(),
        super::btcheck::sub(fs[at + 2 * (cs.len() - i)], gc()),
        !fs[at + 2 * (cs.len() - i)].s8,
        forall|j: int| i <= j < cs.len() ==> 0 <= #[trigger] l.site[cs[j]] < 0x400,
        at + 2 * (cs.len() - i) < yes < fs.len(),
        fs[yes] == bd() || fs[yes] == hd(),
    ensures
        forall|x: int| at <= x < at + 2 * (cs.len() - i) ==> #[trigger] lok(is, fs, sh, x),
    decreases cs.len() - i,
{
    if i < cs.len() {
        let h = seq![Insn::CmpImm { n: 9, imm: l.site[cs[i]] as u32 }, bc(at + 1, Cond::Eq, yes)];
        let t = super::btsim::ctree_insns(l, cs, i, at, yes);
        let rest = super::btsim::ctree_insns(l, cs, i + 1, at + 2, yes);
        assert(t == h + rest);
        lemma_at_code_split(is, at, h, rest);
        assert(same(2 * (cs.len() - i), gc()) =~= same(2, gc()) + same(2 * (cs.len() - (i + 1)), gc()));
        lemma_at_f_split(fs, at, same(2, gc()), same(2 * (cs.len() - (i + 1)), gc()));
        lemma_ctree_gc(is, fs, sh, l, cs, i + 1, at + 2, yes);
        lemma_br(at + 1, yes);
        lemma_at(is, at, t, 0);
        lemma_at(is, at, t, 1);
        assert(fs[at + 0] == gc() && fs[at + 1] == gc());
        if i + 1 < cs.len() {
            assert(fs[at + 2] == same(2 * (cs.len() - (i + 1)), gc())[0]);
        }
        assert(super::btcheck::sub(fs[at + 2], gc()) && !fs[at + 2].s8);
        assert(lok(is, fs, sh, at));
        assert(lok(is, fs, sh, at + 1));
        assert forall|x: int| at <= x < at + 2 * (cs.len() - i) implies #[trigger] lok(is, fs, sh, x) by {
            if x >= at + 2 {
            } else if x == at {
            } else {
                assert(x == at + 1);
            }
        }
    }
}

/// The scan's round at `d` ([`scan_round`]) is certified.
#[verifier::spinoff_prover]
proof fn lemma_round_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, d: int, none: int)
    requires
        lctx(is, fs, sh, l),
        8 <= d,
        at_code(is, d, scan_round(d, l, none)),
        at_f(fs, d, round_f()),
        d + 17 < fs.len(),
        fs[d + 17] == gf(),
        d + 17 <= none < fs.len(),
        fs[none] == hd(),
        0 <= l.c0 < 0x100 && 0 <= l.e0 < 0x100 && 1 <= l.m0 <= 0x100,
    ensures
        forall|x: int| d <= x < d + 17 ==> #[trigger] lok(is, fs, sh, x),
{
    assert(round_fc(false) =~= round_f());
    assert((Facts { ch: false, ..gf() }) == gf());
    assert((Facts { ch: false, ..hd() }) == hd());
    lemma_round_cert_c(is, fs, sh, l, d, none, false);
}

/// [`round_f`] with the path fact `ch` (a call charged that no frame has
/// taken yet) `c` throughout (BT-recurse-v: a verb's scan, the call its
/// resume charged held for the push back of the call's mark): the round
/// neither charges nor pushes, so the fact holds along every edge.
pub(crate) open spec fn round_fc(c: bool) -> Seq<Facts> {
    seq![
        Facts { ch: c, ..hd() },
        Facts { sd: true, ch: c, ..hd() },
        Facts { sd: true, f164: true, ch: c, ..hd() },
        Facts { sd: true, f164: true, pop: true, fx: true, ch: c, ..hd() },
    ] + same(13, Facts { ch: c, ..gf() })
}

/// The scan's round at `d` ([`scan_round`]) is certified from
/// [`round_fc`] of `c`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_round_cert_c(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, d: int, none: int, c: bool)
    requires
        lctx(is, fs, sh, l),
        8 <= d,
        at_code(is, d, scan_round(d, l, none)),
        at_f(fs, d, round_fc(c)),
        d + 17 < fs.len(),
        fs[d + 17] == (Facts { ch: c, ..gf() }),
        d + 17 <= none < fs.len(),
        fs[none] == (Facts { ch: c, ..hd() }),
        0 <= l.c0 < 0x100 && 0 <= l.e0 < 0x100 && 1 <= l.m0 <= 0x100,
    ensures
        forall|x: int| d <= x < d + 17 ==> #[trigger] lok(is, fs, sh, x),
{
    let ts = scan_round(d, l, none);
    let ft = round_fc(c);
    let g = Facts { ch: c, ..gf() };
    lemma_br(d + 2, none);
    lemma_br(d + 7, d);
    lemma_br(d + 9, d + 14);
    lemma_br(d + 11, d);
    lemma_br(d + 13, d);
    lemma_br(d + 14, d + 17);
    lemma_br(d + 16, d);
    assert(fsb(sh) == fsb_l(l));
    assert(fsb_l(l) < 0x1000);
    assert((fsb_l(l) as u32) as int == fsb_l(l));
    assert forall|j: int| 0 <= j < 17 implies fs[d + j] == #[trigger] ft[j] && is[d + j] == ts[j] by {
        lemma_at(is, d, ts, j);
    }
    assert forall|j: int| 4 <= j < 17 implies #[trigger] ft[j] == g by {}
    assert(lok(is, fs, sh, d + 0)) by {
        assert(fs[d + 1] == ft[1]);
    }
    assert(lok(is, fs, sh, d + 1)) by {
        assert(fs[d + 2] == ft[2]);
    }
    assert(lok(is, fs, sh, d + 2)) by {
        assert(fs[d + 3] == ft[3]);
    }
    assert(lok(is, fs, sh, d + 3)) by {
        assert(fs[d + 4] == ft[4]);
    }
    assert forall|j: int| 4 <= j < 17 implies #[trigger] lok(is, fs, sh, d + j) by {
        assert(fs[d + j] == g);
        if j < 16 {
            assert(fs[d + j + 1] == ft[j + 1]);
        }
    }
    assert forall|x: int| d <= x < d + 17 implies #[trigger] lok(is, fs, sh, x) by {
        assert(lok(is, fs, sh, d + (x - d)));
    }
}

/// The repush loop at `u` ([`repush_loop`]) is certified, given [`hd`] at
/// `done`, past its second word.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rloop_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, u: int, done: int)
    requires
        lctx(is, fs, sh, l),
        8 <= u,
        at_code(is, u, repush_loop(u, l, done)),
        at_f(fs, u, rloop_f()),
        u + 1 < done < fs.len(),
        fs[done] == hd(),
    ensures
        forall|x: int| u <= x < u + 10 ==> #[trigger] lok(is, fs, sh, x),
{
    let ts = repush_loop(u, l, done);
    let ft = rloop_f();
    lemma_br(u + 1, done);
    lemma_br(u + 3, bail_pc());
    lemma_br(u + 6, bail_pc());
    lemma_br(u + 9, u);
    assert(fsb(sh) == fsb_l(l));
    assert(fsb_l(l) < 0x1000);
    assert((fsb_l(l) as u32) as int == fsb_l(l));
    assert forall|j: int| 0 <= j < 10 implies fs[u + j] == #[trigger] ft[j] && is[u + j] == ts[j] by {
        lemma_at(is, u, ts, j);
    }
    assert(lok(is, fs, sh, u + 0)) by {
        assert(fs[u + 1] == ft[1]);
    }
    assert(lok(is, fs, sh, u + 1)) by {
        assert(fs[u + 2] == ft[2]);
    }
    assert(lok(is, fs, sh, u + 2)) by {
        assert(fs[u + 3] == ft[3]);
    }
    assert(lok(is, fs, sh, u + 3)) by {
        assert(fs[u + 4] == ft[4]);
    }
    assert(lok(is, fs, sh, u + 4)) by {
        assert(fs[u + 5] == ft[5]);
    }
    assert(lok(is, fs, sh, u + 5)) by {
        assert(fs[u + 6] == ft[6]);
    }
    assert(lok(is, fs, sh, u + 6)) by {
        assert(fs[u + 7] == ft[7]);
    }
    assert(lok(is, fs, sh, u + 7)) by {
        assert(fs[u + 8] == ft[8]);
    }
    assert(lok(is, fs, sh, u + 8)) by {
        assert(fs[u + 9] == ft[9]);
    }
    assert(lok(is, fs, sh, u + 9));
    assert forall|x: int| u <= x < u + 10 implies #[trigger] lok(is, fs, sh, x) by {
        assert(lok(is, fs, sh, u + (x - u)));
    }
}

/// Where the compare tree's `i`th test goes: its call's return, past the
/// returns before it from `rj` on.
pub(crate) open spec fn tree_to(p: Program<u8>, l: BtLay, cs: Seq<int>, i: int, j: int, rj: int) -> int {
    rj + rets_len(p, l, cs, i) - rets_len(p, l, cs, j)
}

/// The compare tree over `cs[i..]` at `at` ([`tree_insns`]) is certified,
/// given [`gf`] at each call's return and after it.
#[verifier::spinoff_prover]
proof fn lemma_tree_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    p: Program<u8>,
    cs: Seq<int>,
    i: int,
    at: int,
    rj: int,
)
    requires
        lctx(is, fs, sh, l),
        0 <= i <= cs.len(),
        8 <= at,
        at_code(is, at, tree_insns(p, l, cs, i, at, rj)),
        at_f(fs, at, same(2 * (cs.len() - i), gf())),
        at + 2 * (cs.len() - i) < fs.len(),
        fs[at + 2 * (cs.len() - i)] == gf(),
        forall|j: int| i <= j < cs.len() ==> 0 <= #[trigger] l.site[cs[j]] < 0x400,
        forall|j: int|
            i <= j < cs.len() ==> at + 2 * (cs.len() - i) < #[trigger] tree_to(p, l, cs, i, j, rj) < fs.len() && fs[tree_to(
                p,
                l,
                cs,
                i,
                j,
                rj,
            )] == gf(),
    ensures
        forall|x: int| at <= x < at + 2 * (cs.len() - i) ==> #[trigger] lok(is, fs, sh, x),
    decreases cs.len() - i,
{
    if i < cs.len() {
        let t = tree_insns(p, l, cs, i, at, rj);
        let rest = tree_insns(p, l, cs, i + 1, at + 2, rj + ret_len(p, l, cs[i]));
        assert(t == seq![Insn::CmpImm { n: 9, imm: l.site[cs[i]] as u32 }, bc(at + 1, Cond::Eq, rj)] + rest);
        lemma_at_code_split(is, at, seq![Insn::CmpImm { n: 9, imm: l.site[cs[i]] as u32 }, bc(at + 1, Cond::Eq, rj)], rest);
        assert(same(2 * (cs.len() - i), gf()) =~= same(2, gf()) + same(2 * (cs.len() - (i + 1)), gf()));
        lemma_at_f_split(fs, at, same(2, gf()), same(2 * (cs.len() - (i + 1)), gf()));
        assert(tree_to(p, l, cs, i, i, rj) == rj);
        assert forall|j: int| i + 1 <= j < cs.len() implies #[trigger] tree_to(p, l, cs, i + 1, j, rj + ret_len(p, l, cs[i]))
            == tree_to(p, l, cs, i, j, rj) by {}
        lemma_tree_cert(is, fs, sh, l, p, cs, i + 1, at + 2, rj + ret_len(p, l, cs[i]));
        lemma_br(at + 1, rj);
        lemma_at(is, at, t, 0);
        lemma_at(is, at, t, 1);
        assert(fs[at + 0] == gf() && fs[at + 1] == gf());
        assert(fs[at + 2] == gf());
        assert(lok(is, fs, sh, at));
        assert(lok(is, fs, sh, at + 1));
        assert forall|x: int| at <= x < at + 2 * (cs.len() - i) implies #[trigger] lok(is, fs, sh, x) by {
            if x >= at + 2 {
            } else if x == at {
            } else {
                assert(x == at + 1);
            }
        }
    }
}

/// The return from the call at `j`, at `at` ([`ret_insns`]), is
/// certified.
#[verifier::spinoff_prover]
proof fn lemma_ret_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, j: int, at: int)
    requires
        lctx(is, fs, sh, l),
        8 <= at,
        0 <= j < p.insts@.len(),
        p.insts@[j] is Recurse,
        rec_ok(p, l, j),
        at_code(is, at, ret_insns(p, l, j, at)),
        at_f(fs, at, ret_f(p, l, j)),
        hd_at(fs, l, j + 1),
        at + ret_len(p, l, j) <= fs.len(),
    ensures
        forall|x: int| at <= x < at + ret_len(p, l, j) ==> #[trigger] lok(is, fs, sh, x),
{
    let list = list_at(p, j);
    let vs = ret_vars(l, list, 0);
    let n2: int = 2 * vs.len() as int;
    let u = at + n2 + 2;
    let rv = restore_vars(vs, 0);
    let ld = seq![Insn::FrLdr { t: 11, k: 2 }, Insn::StrBlk { t: 11, k: blink(l) as u32 }];
    let g = seq![Insn::SubsW8 { imm: ret_cost_l(l, list) as u32 }, bc(u + 1, Cond::Lo, bail_pc()), b_to(u + 2, l.heads[j + 1])];
    let t = ret_insns(p, l, j, at);
    lemma_restore_len(vs, 0);
    lemma_ret_vars(l, list, 0);
    assert(t == rv + ld + g);
    lemma_at_code_split(is, at, rv + ld, g);
    lemma_at_code_split(is, at, rv, ld);
    let f = ret_f(p, l, j);
    let g1 = same(n2 + 2, gf());
    let g3 = seq![hd(), Facts { s8: true, ..hd() }, bd()];
    assert(f == g1 + g3);
    lemma_at_f_split(fs, at, g1, g3);
    super::btcert::lemma_same(fs, at, n2 + 2, gf());
    assert(fs[u + 0] == g3[0]);
    assert(fs[u + 1] == g3[1]);
    assert(fs[u + 2] == g3[2]);
    // The restore: each variable's load from the frame at x16, its store.
    assert forall|i: int| 0 <= i < vs.len() implies #[trigger] lok(is, fs, sh, at + 2 * i) && lok(is, fs, sh, at + 2 * i + 1) by {
        lemma_restore_at(vs, i);
        lemma_at(is, at, rv, 2 * i);
        lemma_at(is, at, rv, 2 * i + 1);
        assert(fs[at + 2 * i] == gf() && fs[at + 2 * i + 1] == gf() && fs[at + 2 * i + 2] == gf());
        assert(0 <= vs[i] < l.nslots + l.nregs);
    }
    // BT-link: the call's frame's word 2 into the link.
    assert(rec_ok(p, l, j));
    assert(l.rec && sh.slo <= blink(l) < sh.shi);
    assert(lok(is, fs, sh, at + n2)) by {
        lemma_at(is, at, rv + ld, n2);
        assert(fs[at + n2] == gf() && fs[at + n2 + 1] == gf());
    }
    assert(lok(is, fs, sh, at + n2 + 1)) by {
        lemma_at(is, at, rv + ld, n2 + 1);
        assert(fs[at + n2 + 1] == gf() && fs[u] == hd());
    }
    // The return's charge and its branch past the call.
    lemma_br(u + 1, bail_pc());
    lemma_at(is, u, g, 0);
    lemma_at(is, u, g, 1);
    lemma_at(is, u, g, 2);
    assert(ret_cost_l(l, list) >= 2);
    assert(lok(is, fs, sh, u));
    assert(lok(is, fs, sh, u + 1));
    lemma_b_hd(is, fs, sh, l, u + 2, l.heads[j + 1], bd());
    assert forall|x: int| at <= x < at + ret_len(p, l, j) implies #[trigger] lok(is, fs, sh, x) by {
        if x < at + n2 {
            let i = (x - at) / 2;
            assert(0 <= i < vs.len() && (x == at + 2 * i || x == at + 2 * i + 1)) by (nonlinear_arith)
                requires
                    at <= x < at + n2,
                    n2 == 2 * vs.len(),
                    i == (x - at) / 2,
            ;
            assert(0 <= i < vs.len());
            assert(lok(is, fs, sh, at + 2 * i) && lok(is, fs, sh, at + 2 * i + 1));
        }
    }
}

/// [`restore_vars`]' words at `2i` and `2i + 1`.
proof fn lemma_restore_at(vs: Seq<int>, i: int)
    requires
        0 <= i < vs.len(),
    ensures
        restore_vars(vs, 0)[2 * i] == (Insn::FrLdr { t: 11, k: (4 + vs[i]) as u32 }),
        restore_vars(vs, 0)[2 * i + 1] == (Insn::StrBlk { t: 11, k: (V0 + vs[i]) as u32 }),
{
    lemma_restore_from(vs, 0, i);
}

/// [`restore_vars`] from `a`, word `2(i - a)`.
proof fn lemma_restore_from(vs: Seq<int>, a: int, i: int)
    requires
        0 <= a <= i < vs.len(),
    ensures
        restore_vars(vs, a)[2 * (i - a)] == (Insn::FrLdr { t: 11, k: (4 + vs[i]) as u32 }),
        restore_vars(vs, a)[2 * (i - a) + 1] == (Insn::StrBlk { t: 11, k: (V0 + vs[i]) as u32 }),
    decreases i - a,
{
    lemma_restore_len(vs, a);
    if a < i {
        lemma_restore_from(vs, a + 1, i);
        lemma_restore_len(vs, a + 1);
    }
}

/// The returns from `cs[i..]` at `at` ([`rets_insns`]) are certified.
#[verifier::spinoff_prover]
proof fn lemma_rets_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, cs: Seq<int>, i: int, at: int)
    requires
        lctx(is, fs, sh, l),
        8 <= at,
        0 <= i <= cs.len(),
        forall|j: int|
            0 <= j < cs.len() ==> 0 <= #[trigger] cs[j] < p.insts@.len() && p.insts@[cs[j]] is Recurse && rec_ok(p, l, cs[j])
                && hd_at(fs, l, cs[j] + 1),
        at_code(is, at, rets_insns(p, l, cs, i, at)),
        at_f(fs, at, rets_f(p, l, cs, i)),
        at + rets_len(p, l, cs, i) <= fs.len(),
    ensures
        forall|x: int| at <= x < at + rets_len(p, l, cs, i) ==> #[trigger] lok(is, fs, sh, x),
    decreases cs.len() - i,
{
    if i < cs.len() {
        let a = ret_insns(p, l, cs[i], at);
        let b = rets_insns(p, l, cs, i + 1, at + ret_len(p, l, cs[i]));
        lemma_ret_len(p, l, cs[i], at);
        lemma_at_code_split(is, at, a, b);
        let fa = ret_f(p, l, cs[i]);
        let fb = rets_f(p, l, cs, i + 1);
        assert(fa.len() == ret_len(p, l, cs[i]));
        lemma_at_f_split(fs, at, fa, fb);
        lemma_ret_cert(is, fs, sh, l, p, cs[i], at);
        lemma_rets_cert(is, fs, sh, l, p, cs, i + 1, at + ret_len(p, l, cs[i]));
    }
}

/// A recursion's template's body at `q` is certified (BT-recurse).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_rec(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        body_pre(is, fs, sh, l, p, k, q, e),
        p.insts@[k] is Recurse || p.insts@[k] is GroupEnd,
        k + 1 < p.insts@.len() ==> l.heads[k + 1] == e,
        forall|j: int| 0 <= j && j + 1 < p.insts@.len() && #[trigger] p.insts@[j] is Recurse ==> hd_at(fs, l, j + 1),
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] super::btsim::inst_ok(p, l, j),
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    if p.insts@[k] is Recurse {
        lemma_body_call(is, fs, sh, l, p, k, q, e);
    } else {
        lemma_body_end(is, fs, sh, l, p, k, q, e);
    }
}

/// [`lemma_body_rec`] for a call.
#[verifier::spinoff_prover]
proof fn lemma_body_call(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        body_pre(is, fs, sh, l, p, k, q, e),
        p.insts@[k] is Recurse,
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    super::btcert::lemma_body_eq(p, l, k, q);
    reveal(super::btsim::inst_ok);
    assert(rec_ok(p, l, k));
    super::btrun::lemma_snap_len(0, nv(l));
    assert(fsb(sh) == fsb_l(l));
    lemma_rec_len(p, l, k, q);
    match p.insts@[k] {
        Inst::Recurse { group, target, .. } => {
            let c = chg_insns(q, call_cost_l(l, group));
            let ld = seq![Insn::LdrBlk { t: 14, k: blink(l) as u32 }];
            let pu = push_insns(q + 3, l.site[k], l);
            let tl = seq![
                Insn::StrBlk { t: 16, k: blink(l) as u32 },
                b_to(q + 4 + push_len(l), l.heads[target as int]),
            ];
            assert(rec_insns(p, l, k, q) == c + ld + pu + tl);
            lemma_at_code_split(is, q, c + ld + pu, tl);
            lemma_at_code_split(is, q, c + ld, pu);
            lemma_at_code_split(is, q, c, ld);
            let fc = chg_f(call_cost_l(l, group), bd());
            let fl = seq![bd()];
            let fp = push_f(l, bd());
            let ft = seq![rs(), rs()];
            assert(rec_f(p, l, k) == fc + fl + fp + ft);
            lemma_at_f_split(fs, q, fc + fl + fp, ft);
            lemma_at_f_split(fs, q, fc + fl, fp);
            lemma_at_f_split(fs, q, fc, fl);
            assert(super::btsim::goes_to(p.insts@[k], k, target as int));
            assert(hd_at(fs, l, target as int));
            let t0 = q + 3 + push_len(l);
            assert(fs[t0 + 0] == ft[0] && fs[t0 + 1] == ft[1]);
            assert(super::btcheck::sub(fs[t0], rs()));
            lemma_split(is, fs, sh, l, q + 3, l.site[k], true, 0);
            // The call's charge, from [`bd`], and the link's load.
            lemma_br(q + 1, bail_pc());
            lemma_at(is, q, c, 0);
            lemma_at(is, q, c, 1);
            lemma_at(is, q + 2, ld, 0);
            assert(fs[q + 0] == fc[0] && fs[q + 1] == fc[1] && fs[q + 2] == fl[0] && fs[q + 3] == fp[0]);
            assert(l.rec && blink(l) < sh.bw);
            assert(lok(is, fs, sh, q));
            assert(lok(is, fs, sh, q + 1));
            assert(lok(is, fs, sh, q + 2));
            // The link's store, within the stores' range, and on.
            assert(l.rec && sh.slo <= blink(l) < sh.shi);
            lemma_at(is, t0, tl, 0);
            lemma_at(is, t0, tl, 1);
            assert(lok(is, fs, sh, t0));
            lemma_b_hd(is, fs, sh, l, t0 + 1, l.heads[target as int], rs());
            assert forall|x: int| q <= x < e implies #[trigger] lok(is, fs, sh, x) by {
                if x == q {
                } else if x == q + 1 {
                } else if x == q + 2 {
                }
            }
        },
        _ => {},
    }
}

/// [`lemma_body_rec`] for a called group's end (BT-link S3): the link's
/// load, the first compare and its `b` on, the link into x14 and the
/// return's mark's push here; the rest in [`lemma_end_back`].
#[verifier::spinoff_prover]
proof fn lemma_body_end(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        body_pre(is, fs, sh, l, p, k, q, e),
        p.insts@[k] is GroupEnd,
        k + 1 < p.insts@.len() ==> l.heads[k + 1] == e,
        forall|j: int| 0 <= j && j + 1 < p.insts@.len() && #[trigger] p.insts@[j] is Recurse ==> hd_at(fs, l, j + 1),
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] super::btsim::inst_ok(p, l, j),
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    hide(super::btsim::body_insns);
    // BT-napl: a `GroupEnd` has none of `btnapl`'s templates.
    hide(super::btnapl::own_n);
    hide(super::btnapl::end_insns);
    hide(super::btnapl::start_insns);
    hide(super::btnapl::start_n);
    hide(crate::vm::spec_napl::look_n_at);
    // The push's words are `lemma_split`'s (BT-mark part 2).
    hide(super::btsim::push_insns);
    // Nor BT-scs's templates, nor a repeated literal's (headroom).
    hide(super::btscs::own_s);
    hide(super::btreplit::rlit_at);
    hide(crate::vm::spec::look1_at);
    hide(crate::vm::spec::local_item);
    // Nor BT-propw's property and its possessive repeat (headroom).
    hide(super::btpropwr::pwrep_at);
    hide(super::btpropwr::pwrep_body);
    hide(super::btpropwr::pwrep_set);
    hide(super::btpropw::pw_set);
    let group = p.insts@[k]->GroupEnd_group;
    assert(p.insts@[k] == (Inst::GroupEnd { group }));
    super::btsim::lemma_push_insns_len(end_r(q, calls_into(p, group, 0).len() as int) + 1, l.site[k], l);
    super::btnl::lemma_body_eq_rec(p, l, k, q);
    lemma_end_ok(p, l, k);
    lemma_rec_len(p, l, k, q);
    let cs = calls_into(p, group, 0);
    let m = cs.len() as int;
    let nx = l.heads[k + 1];
    let r = end_r(q, m);
    let a = r + 1 + push_len(l);
    let r0 = end_r0(l, q, m);
    lemma_end_split(is, fs, l, p, k, q, group);
    lemma_calls_sites(p, l, group);
    assert(rec_ok(p, l, k));
    assert(l.heads[k + 1] == e && e <= l.back && fs[e] == hd());
    lemma_rets_len_pos(p, l, cs, 0);
    // The link's load, to the next head with no open call.
    if m > 0 {
        assert(fs[(q + 11) + 0] == same(2 * m, gc())[0]);
    }
    assert(fs[q + 11 + 2 * m] == bd());
    assert(fs[q + 11] == gc() || fs[q + 11] == bd());
    lemma_link_cert(is, fs, sh, l, q, nx, true);
    // The first compare, to the return's path, and its `b` on.
    lemma_ctree_gc(is, fs, sh, l, cs, 0, q + 11, r);
    lemma_at(is, q + 11 + 2 * m, seq![b_to(q + 11 + 2 * m, nx)], 0);
    lemma_b_hd(is, fs, sh, l, q + 11 + 2 * m, nx, bd());
    // The link into x14, the return's mark's push.
    assert(fs[(r + 1) + 0] == push_f(l, bd())[0]);
    assert(fs[r + 1] == bd());
    lemma_end_link_lok(is, fs, sh, l, r);
    assert(fs[a + 0] == link_f(rs())[0]);
    assert(fs[a] == rs());
    lemma_split(is, fs, sh, l, r + 1, l.site[k], true, 0);
    lemma_end_back(is, fs, sh, l, p, k, q, e);
    assert forall|x: int| q <= x < e implies #[trigger] lok(is, fs, sh, x) by {
        if x < q + 11 {
        } else if x < q + 11 + 2 * m {
        } else if x == q + 11 + 2 * m {
        } else if x == r {
        } else if x < a {
        } else {
        }
    }
}

/// [`lemma_body_end`] past the return's mark's push: the link's load
/// again, the compare tree and its `b` to the bail exit, and the returns.
#[verifier::spinoff_prover]
proof fn lemma_end_back(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int, e: int)
    requires
        body_pre(is, fs, sh, l, p, k, q, e),
        p.insts@[k] is GroupEnd,
        k + 1 < p.insts@.len() ==> l.heads[k + 1] == e,
        forall|j: int| 0 <= j && j + 1 < p.insts@.len() && #[trigger] p.insts@[j] is Recurse ==> hd_at(fs, l, j + 1),
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] super::btsim::inst_ok(p, l, j),
    ensures
        forall|x: int|
            end_r(q, calls_into(p, p.insts@[k]->GroupEnd_group, 0).len() as int) + 1 + push_len(l) <= x < e ==> #[trigger] lok(
                is,
                fs,
                sh,
                x,
            ),
{
    hide(super::btsim::body_insns);
    hide(super::btnapl::own_n);
    hide(super::btnapl::end_insns);
    hide(super::btnapl::start_insns);
    hide(super::btnapl::start_n);
    hide(crate::vm::spec_napl::look_n_at);
    hide(super::btsim::push_insns);
    hide(super::btscs::own_s);
    hide(super::btreplit::rlit_at);
    hide(crate::vm::spec::look1_at);
    hide(crate::vm::spec::local_item);
    hide(super::btnapla::acc_t);
    let group = p.insts@[k]->GroupEnd_group;
    assert(p.insts@[k] == (Inst::GroupEnd { group }));
    super::btnl::lemma_body_eq_rec(p, l, k, q);
    lemma_end_ok(p, l, k);
    lemma_rec_len(p, l, k, q);
    let cs = calls_into(p, group, 0);
    let m = cs.len() as int;
    let r = end_r(q, m);
    let a = r + 1 + push_len(l);
    let t2 = a + 11;
    let r0 = end_r0(l, q, m);
    lemma_end_split(is, fs, l, p, k, q, group);
    assert(rec_ok(p, l, k));
    lemma_rets_len_pos(p, l, cs, 0);
    assert(fs[(t2) + 0] == same(2 * m, gf())[0] || m == 0);
    assert(fs[t2 + 2 * m] == gf());
    lemma_link_cert(is, fs, sh, l, a, bail_pc(), false);
    lemma_end_tree(is, fs, sh, l, p, group, t2, r0);
    assert(lok(is, fs, sh, t2 + 2 * m)) by {
        lemma_at(is, t2 + 2 * m, seq![b_to(t2 + 2 * m, bail_pc())], 0);
        lemma_br(t2 + 2 * m, bail_pc());
    }
    lemma_end_rets(is, fs, sh, l, p, group, r0);
    assert forall|x: int| a <= x < e implies #[trigger] lok(is, fs, sh, x) by {
        if x < t2 {
        } else if x < t2 + 2 * m {
        } else if x == t2 + 2 * m {
        } else {
        }
    }
}

/// The calls into `group` have sites below 0x400.
proof fn lemma_calls_sites(p: Program<u8>, l: BtLay, group: u32)
    requires
        nsites(l) <= 1023,
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] super::btsim::inst_ok(p, l, j),
    ensures
        forall|j: int|
            0 <= j < calls_into(p, group, 0).len() ==> 0 <= #[trigger] l.site[calls_into(p, group, 0)[j]] < 0x400,
{
    let cs = calls_into(p, group, 0);
    lemma_calls_into(p, group, 0);
    reveal(super::btsim::inst_ok);
    assert forall|j: int| 0 <= j < cs.len() implies 0 <= #[trigger] l.site[cs[j]] < 0x400 by {
        assert(super::btsim::inst_ok(p, l, cs[j]));
    }
}

/// The link into x14 at `q` before the return's mark's push (BT-link
/// S2) is certified.
#[verifier::spinoff_prover]
proof fn lemma_end_link_lok(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, q: int)
    requires
        lctx(is, fs, sh, l),
        l.rec,
        0 <= q,
        q + 1 < is.len(),
        at_code(is, q, seq![Insn::LdrBlk { t: 14, k: blink(l) as u32 }]),
        fs[q] == bd(),
        fs[q + 1] == bd(),
    ensures
        lok(is, fs, sh, q),
{
    lemma_at(is, q, seq![Insn::LdrBlk { t: 14, k: blink(l) as u32 }], 0);
    assert(blink(l) < sh.bw);
    assert((blink(l) as u32) as int == blink(l));
}

/// What `btsim::inst_ok` says of a `GroupEnd`, on its own (so that
/// [`lemma_body_end`] does not carry `inst_ok`'s whole match).
proof fn lemma_end_ok(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        super::btsim::inst_ok(p, l, k),
        p.insts@[k] is GroupEnd,
    ensures
        rec_ok(p, l, k),
        0 <= l.site[k] < nsites(l),
{
    reveal(super::btsim::inst_ok);
}

/// A `GroupEnd`'s words and facts, piece by piece.
#[verifier::spinoff_prover]
proof fn lemma_end_split(is: Seq<Insn>, fs: Seq<Facts>, l: BtLay, p: Program<u8>, k: int, q: int, group: u32)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] == (Inst::GroupEnd { group }),
        1 <= nv(l),
        at_code(is, q, rec_insns(p, l, k, q)),
        at_f(fs, q, rec_f(p, l, k)),
    ensures
        ({
            let cs = calls_into(p, group, 0);
            let m = cs.len() as int;
            let nx = l.heads[k + 1];
            let r = end_r(q, m);
            let a = r + 1 + push_len(l);
            let t2 = a + 11;
            let r0 = end_r0(l, q, m);
            &&& at_code(is, q, link_insns(q, l, nx)) && at_f(fs, q, link_f(bd()))
            &&& at_code(is, q + 11, super::btsim::ctree_insns(l, cs, 0, q + 11, r)) && at_f(fs, q + 11, same(2 * m, gc()))
            &&& at_code(is, q + 11 + 2 * m, seq![b_to(q + 11 + 2 * m, nx)]) && fs[q + 11 + 2 * m] == bd()
            &&& at_code(is, r, seq![Insn::LdrBlk { t: 14, k: blink(l) as u32 }]) && fs[r] == bd()
            &&& at_code(is, r + 1, push_insns(r + 1, l.site[k], l)) && at_f(fs, r + 1, push_f(l, bd()))
            &&& at_code(is, a, link_insns(a, l, bail_pc())) && at_f(fs, a, link_f(rs()))
            &&& at_code(is, t2, tree_insns(p, l, cs, 0, t2, r0)) && at_f(fs, t2, same(2 * m, gf()))
            &&& at_code(is, t2 + 2 * m, seq![b_to(t2 + 2 * m, bail_pc())]) && fs[t2 + 2 * m] == gf()
            &&& at_code(is, r0, rets_insns(p, l, cs, 0, r0)) && at_f(fs, r0, rets_f(p, l, cs, 0))
            &&& rec_insns(p, l, k, q).len() == r0 + rets_len(p, l, cs, 0) - q
            &&& push_insns(r + 1, l.site[k], l).len() == push_len(l)
            &&& r0 == t2 + 2 * m + 1
            &&& fs[q + 11 + 2 * m] == bd()
        }),
{
    super::btrun::lemma_snap_len(0, nv(l));
    let cs = calls_into(p, group, 0);
    let m = cs.len() as int;
    let nx = l.heads[k + 1];
    let r = end_r(q, m);
    let a = r + 1 + push_len(l);
    let t2 = a + 11;
    let r0 = end_r0(l, q, m);
    lemma_end_code(is, l, p, k, q, group);
    let f1 = link_f(bd());
    let f2 = same(2 * m, gc());
    let f3 = seq![bd(), bd()];
    let f4 = push_f(l, bd());
    let f5 = link_f(rs());
    let f6 = same(2 * m, gf());
    let f7 = seq![gf()];
    let f8 = rets_f(p, l, cs, 0);
    lemma_rets_f_len(p, l, cs, 0);
    assert(rec_f(p, l, k) == f1 + f2 + f3 + f4 + f5 + f6 + f7 + f8);
    lemma_at_f_split(fs, q, f1 + f2 + f3 + f4 + f5 + f6 + f7, f8);
    lemma_at_f_split(fs, q, f1 + f2 + f3 + f4 + f5 + f6, f7);
    lemma_at_f_split(fs, q, f1 + f2 + f3 + f4 + f5, f6);
    lemma_at_f_split(fs, q, f1 + f2 + f3 + f4, f5);
    lemma_at_f_split(fs, q, f1 + f2 + f3, f4);
    lemma_at_f_split(fs, q, f1 + f2, f3);
    lemma_at_f_split(fs, q, f1, f2);
    assert(fs[(q + 11 + 2 * m) + 0] == f3[0]);
    assert(fs[(q + 11 + 2 * m) + 1] == f3[1]);
    assert(fs[(t2 + 2 * m) + 0] == f7[0]);
}

/// The compare tree of the `GroupEnd` of `group` at `found` is certified,
/// its tests to the returns from `r0`.
#[verifier::spinoff_prover]
proof fn lemma_end_tree(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    p: Program<u8>,
    group: u32,
    found: int,
    r0: int,
)
    requires
        lctx(is, fs, sh, l),
        8 <= found,
        nsites(l) <= 1023,
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] super::btsim::inst_ok(p, l, j),
        at_code(is, found, tree_insns(p, l, calls_into(p, group, 0), 0, found, r0)),
        at_f(fs, found, same(2 * calls_into(p, group, 0).len() as int, gf())),
        found + 2 * calls_into(p, group, 0).len() < r0,
        fs[found + 2 * calls_into(p, group, 0).len()] == gf(),
        at_f(fs, r0, rets_f(p, l, calls_into(p, group, 0), 0)),
        r0 + rets_len(p, l, calls_into(p, group, 0), 0) <= fs.len(),
    ensures
        forall|x: int| found <= x < found + 2 * calls_into(p, group, 0).len() ==> #[trigger] lok(is, fs, sh, x),
{
    let cs = calls_into(p, group, 0);
    let m = cs.len() as int;
    lemma_calls_into(p, group, 0);
    reveal(super::btsim::inst_ok);
    assert forall|j: int| 0 <= j < m implies 0 <= #[trigger] l.site[cs[j]] < 0x400 by {
        assert(super::btsim::inst_ok(p, l, cs[j]));
    }
    assert forall|j: int| 0 <= j < m implies found + 2 * m < #[trigger] tree_to(p, l, cs, 0, j, r0) < fs.len() && fs[tree_to(
        p,
        l,
        cs,
        0,
        j,
        r0,
    )] == gf() by {
        lemma_rets_split(is, fs, p, l, cs, 0, j, r0);
    }
    lemma_tree_cert(is, fs, sh, l, p, cs, 0, found, r0);
}

/// The returns of the `GroupEnd` of `group` from `r0` are certified.
#[verifier::spinoff_prover]
proof fn lemma_end_rets(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, group: u32, r0: int)
    requires
        lctx(is, fs, sh, l),
        8 <= r0,
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] super::btsim::inst_ok(p, l, j),
        forall|j: int| 0 <= j && j + 1 < p.insts@.len() && #[trigger] p.insts@[j] is Recurse ==> hd_at(fs, l, j + 1),
        at_code(is, r0, rets_insns(p, l, calls_into(p, group, 0), 0, r0)),
        at_f(fs, r0, rets_f(p, l, calls_into(p, group, 0), 0)),
        r0 + rets_len(p, l, calls_into(p, group, 0), 0) <= fs.len(),
    ensures
        forall|x: int| r0 <= x < r0 + rets_len(p, l, calls_into(p, group, 0), 0) ==> #[trigger] lok(is, fs, sh, x),
{
    let cs = calls_into(p, group, 0);
    lemma_calls_into(p, group, 0);
    reveal(super::btsim::inst_ok);
    assert forall|j: int|
        0 <= j < cs.len() implies 0 <= #[trigger] cs[j] < p.insts@.len() && p.insts@[cs[j]] is Recurse && rec_ok(p, l, cs[j])
        && hd_at(fs, l, cs[j] + 1) by {
        assert(super::btsim::inst_ok(p, l, cs[j]));
    }
    lemma_rets_cert(is, fs, sh, l, p, cs, 0, r0);
}

// ---- JS7 ----

/// The returns from `cs[i..]` carry no value of the pattern: loads, stores,
/// the repush loop and the charges.
proof fn lemma_rets_lowered(p: Program<u8>, l: BtLay, cs: Seq<int>, i: int, at: int)
    requires
        0 <= i <= cs.len(),
    ensures
        lowered(rets_insns(p, l, cs, i, at), cx(l)),
    decreases cs.len() - i,
{
    if i < cs.len() {
        let j = cs[i];
        let vs = ret_vars(l, list_at(p, j), 0);
        lemma_restore_lowered(vs, 0, cx(l));
        let u = at + 2 * vs.len() + 2;
        let a = restore_vars(vs, 0);
        let b = seq![
            Insn::FrLdr { t: 11, k: 2 },
            Insn::StrBlk { t: 11, k: blink(l) as u32 },
            Insn::SubsW8 { imm: ret_cost_l(l, list_at(p, j)) as u32 },
            bc(u + 1, Cond::Lo, bail_pc()),
            b_to(u + 2, l.heads[j + 1]),
        ];
        assert(lowered(b, cx(l)));
        lemma_cat(a, b, cx(l));
        assert(ret_insns(p, l, j, at) == a + b);
        lemma_rets_lowered(p, l, cs, i + 1, at + ret_len(p, l, j));
        lemma_cat(ret_insns(p, l, j, at), rets_insns(p, l, cs, i + 1, at + ret_len(p, l, j)), cx(l));
    }
}

/// A restore carries no value of the pattern.
proof fn lemma_restore_lowered(vs: Seq<int>, i: int, c: super::btenc::Ctx)
    requires
        0 <= i <= vs.len(),
    ensures
        lowered(restore_vars(vs, i), c),
    decreases vs.len() - i,
{
    if i < vs.len() {
        lemma_restore_lowered(vs, i + 1, c);
        let h = seq![Insn::FrLdr { t: 11, k: (4 + vs[i]) as u32 }, Insn::StrBlk { t: 11, k: (V0 + vs[i]) as u32 }];
        assert(lowered(h, c));
        lemma_cat(h, restore_vars(vs, i + 1), c);
    }
}

/// The compare tree's immediates are its calls' sites, below the sites.
proof fn lemma_tree_lowered(p: Program<u8>, l: BtLay, cs: Seq<int>, i: int, at: int, rj: int)
    requires
        0 <= i <= cs.len(),
        forall|j: int| i <= j < cs.len() ==> 0 <= #[trigger] l.site[cs[j]] < nsites(l),
    ensures
        lowered(tree_insns(p, l, cs, i, at, rj), cx(l)),
    decreases cs.len() - i,
{
    if i < cs.len() {
        lemma_tree_lowered(p, l, cs, i + 1, at + 2, rj + ret_len(p, l, cs[i]));
        let h = seq![Insn::CmpImm { n: 9, imm: l.site[cs[i]] as u32 }, bc(at + 1, Cond::Eq, rj)];
        assert(l.site[cs[i]] < nsites(l));
        assert(lowered(h, cx(l)));
        lemma_cat(h, tree_insns(p, l, cs, i + 1, at + 2, rj + ret_len(p, l, cs[i])), cx(l));
    }
}

/// A recursion's template carries no value of the pattern but sites below
/// the layout's (JS7, `templates::from_program_bt`).
pub(crate) proof fn lemma_rec_lowered(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        super::btsim::inst_ok(p, l, k),
        p.insts@[k] is Recurse || p.insts@[k] is GroupEnd,
        nsites(l) <= 1023,
        forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] super::btsim::inst_ok(p, l, j),
    ensures
        lowered(rec_insns(p, l, k, q), cx(l)),
{
    reveal(super::btsim::inst_ok);
    assert(rec_ok(p, l, k));
    let c = cx(l);
    match p.insts@[k] {
        Inst::Recurse { group, target, .. } => {
            let a0 = chg_insns(q, call_cost_l(l, group));
            let ld = seq![Insn::LdrBlk { t: 14, k: blink(l) as u32 }];
            let a = a0 + ld;
            let pu = push_insns(q + 3, l.site[k], l);
            let b = seq![
                Insn::StrBlk { t: 16, k: blink(l) as u32 },
                b_to(q + 4 + push_len(l), l.heads[target as int]),
            ];
            assert(lowered(a0, c));
            assert(lowered(ld, c));
            lemma_cat(a0, ld, c);
            lowered_push(q + 3, l.site[k], l);
            assert(lowered(b, c));
            lemma_cat(a, pu, c);
            lemma_cat(a + pu, b, c);
            assert(rec_insns(p, l, k, q) == a + pu + b);
        },
        Inst::GroupEnd { group } => {
            let cs = calls_into(p, group, 0);
            lemma_calls_into(p, group, 0);
            let m = cs.len() as int;
            let nx = l.heads[k + 1];
            let r = end_r(q, m);
            let a = r + 1 + push_len(l);
            let t2 = a + 11;
            let r0 = end_r0(l, q, m);
            let a1 = link_insns(q, l, nx);
            let ct = super::btsim::ctree_insns(l, cs, 0, q + 11, r);
            let b1 = seq![b_to(q + 11 + 2 * m, nx)];
            let ld = seq![Insn::LdrBlk { t: 14, k: blink(l) as u32 }];
            let pu = push_insns(r + 1, l.site[k], l);
            let a4 = link_insns(a, l, bail_pc());
            let tr = tree_insns(p, l, cs, 0, t2, r0);
            let b2 = seq![b_to(t2 + 2 * m, bail_pc())];
            let rt = rets_insns(p, l, cs, 0, r0);
            assert(lowered(a1, c));
            assert(lowered(a4, c));
            assert(lowered(b1, c));
            assert(lowered(b2, c));
            assert(lowered(ld, c));
            lowered_push(r + 1, l.site[k], l);
            assert forall|j: int| 0 <= j < m implies 0 <= #[trigger] l.site[cs[j]] < nsites(l) by {
                assert(super::btsim::inst_ok(p, l, cs[j]));
            }
            super::btcondr::lemma_ctree_lowered(l, cs, 0, q + 11, r);
            lemma_tree_lowered(p, l, cs, 0, t2, r0);
            lemma_rets_lowered(p, l, cs, 0, r0);
            lemma_cat(a1, ct, c);
            lemma_cat(a1 + ct, b1, c);
            lemma_cat(a1 + ct + b1, ld, c);
            lemma_cat(a1 + ct + b1 + ld, pu, c);
            lemma_cat(a1 + ct + b1 + ld + pu, a4, c);
            lemma_cat(a1 + ct + b1 + ld + pu + a4, tr, c);
            lemma_cat(a1 + ct + b1 + ld + pu + a4 + tr, b2, c);
            lemma_cat(a1 + ct + b1 + ld + pu + a4 + tr + b2, rt, c);
            assert(rec_insns(p, l, k, q) == a1 + ct + b1 + ld + pu + a4 + tr + b2 + rt);
        },
        _ => {},
    }
}

/// A push for site `s` carries only its site, below the layout's.
proof fn lowered_push(q: int, s: int, l: BtLay)
    requires
        0 <= s < nsites(l),
        nsites(l) <= 1023,
    ensures
        lowered(push_insns(q, s, l), cx(l)),
{
    super::btlowered::lemma_push(q, s, l);
}

/// The returns' facts from `cs[i..]` at `at` hold [`gf`] at the first
/// word of `cs[j]`'s return, `j >= i`.
proof fn lemma_rets_split(is: Seq<Insn>, fs: Seq<Facts>, p: Program<u8>, l: BtLay, cs: Seq<int>, i: int, j: int, at: int)
    requires
        0 <= i <= j < cs.len(),
        at_f(fs, at, rets_f(p, l, cs, i)),
    ensures
        at <= tree_to(p, l, cs, i, j, at) < at + rets_len(p, l, cs, i),
        fs[tree_to(p, l, cs, i, j, at)] == gf(),
    decreases j - i,
{
    let fa = ret_f(p, l, cs[i]);
    let fb = rets_f(p, l, cs, i + 1);
    lemma_rets_f_len(p, l, cs, i + 1);
    lemma_rets_len_pos(p, l, cs, i + 1);
    assert(fa.len() == ret_len(p, l, cs[i]));
    lemma_at_f_split(fs, at, fa, fb);
    if i == j {
        assert(fs[at + 0] == fa[0]);
    } else {
        lemma_rets_split(is, fs, p, l, cs, i + 1, j, at + ret_len(p, l, cs[i]));
    }
}

/// [`rets_len`] is not negative.
proof fn lemma_rets_len_pos(p: Program<u8>, l: BtLay, cs: Seq<int>, i: int)
    requires
        0 <= i <= cs.len(),
    ensures
        rets_len(p, l, cs, i) >= 0,
    decreases cs.len() - i,
{
    if i < cs.len() {
        lemma_rets_len_pos(p, l, cs, i + 1);
    }
}

/// A recursion's instruction is laid out with the call link's word
/// (BT-link, [`rec_ok`]).
pub(crate) proof fn lemma_rec_lay(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= k < p.insts@.len(),
        super::btsim::inst_ok(p, l, k),
        p.insts@[k] is Recurse || p.insts@[k] is GroupEnd,
    ensures
        l.rec,
{
    reveal(super::btsim::inst_ok);
}

/// A call's or a return's mark's resume template at `q` is certified: a
/// charged step, the link's store, back.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_res_rec(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: BtLay, p: Program<u8>, k: int, q: int)
    requires
        lctx(is, fs, sh, l),
        0 <= k < p.insts@.len(),
        p.insts@[k] is Recurse || p.insts@[k] is GroupEnd,
        // BT-link: the layout has the call link's word.
        l.rec,
        l.back < q,
        q == l.res[l.site[k]],
        at_code(is, q, super::btsim::resume_insns(p, l, k)),
        at_f(fs, q, super::btcert::res_f(p, l, k)),
        q + super::btsim::resume_insns(p, l, k).len() <= is.len(),
    ensures
        super::btcert::res_f(p, l, k).len() == super::btsim::resume_insns(p, l, k).len() >= 1,
        super::btcert::res_f(p, l, k)[0] == rs(),
        forall|x: int| q <= x < q + super::btsim::resume_insns(p, l, k).len() ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(super::btsim::resume_insns);
    reveal(super::btcert::res_f);
    let r = super::btsim::resume_insns(p, l, k);
    let c = chg_insns(q, 1);
    let tl = seq![
        Insn::AddImm { d: 11, n: 14, imm: 0 },
        Insn::StrBlk { t: 11, k: blink(l) as u32 },
        b_to(q + 4, l.back),
    ];
    assert(r == c + tl);
    lemma_at_code_split(is, q, c, tl);
    let ft = seq![bd(), bd(), bd()];
    lemma_at_f_split(fs, q, chg_f(1, rs()), ft);
    assert(fs[q + 2 + 0] == ft[0] && fs[q + 2 + 1] == ft[1] && fs[q + 2 + 2] == ft[2]);
    lemma_chg(is, fs, sh, l, q, 1, rs());
    // BT-link: x14 (the frame's word 2) into the link, within the stores'
    // range.
    assert(sh.slo <= blink(l) < sh.shi);
    lemma_at(is, q + 2, tl, 0);
    lemma_at(is, q + 2, tl, 1);
    lemma_at(is, q + 2, tl, 2);
    assert(lok(is, fs, sh, q + 2));
    assert(lok(is, fs, sh, q + 3));
    lemma_b_hd(is, fs, sh, l, q + 4, l.back, bd());
    assert forall|x: int| q <= x < q + r.len() implies #[trigger] lok(is, fs, sh, x) by {
        if x >= q + 2 {
            assert(x == q + 2 || x == q + 3 || x == q + 4);
        }
    }
}

} // verus!
